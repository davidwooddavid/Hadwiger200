import HadwigerConstant.SmallGraphs.PrivateKnittingAssembly

/-! # Retaining exactly the labelled branches of each private clique model -/

namespace HadwigerConstant.SmallGraphs
open Graph
open scoped Classical BigOperators
noncomputable section
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {L : Type v} [Fintype L] [DecidableEq L]
  {G : SimpleGraph V} {t cap : ℕ} (A : L → Finset (Fin t))

abbrev LabelOccurrence := Σ l : L, (A l)

def occurrenceLabel (o : LabelOccurrence A) : Fin t := o.2.val

/-- Each retained label uses its own branch of the actual private model. -/
noncomputable def retainedBranchIndex (hSize : ∀ l, (A l).card ≤ cap) (l : L) : (A l) ↪ Fin cap where
  toFun a := Fin.castLE (by simpa only [Fintype.card_coe] using hSize l) (Fintype.equivFin (A l) a)
  inj' := by
    intro a b he
    apply (Fintype.equivFin (A l)).injective
    exact Fin.ext (congrArg (fun x : Fin cap => x.val) he)

noncomputable def liftedPrivateModel (T : L → Finset V)
    (hMinor : ∀ l, HasCliqueMinor (G.induce (T l : Set V)) cap) (l : L) :
    MinorModel G (⊤ : SimpleGraph (Fin cap)) :=
  (inducedMinorModel G (T l : Set V)).comp (hMinor l).some.toMinorModel

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
lemma liftedPrivateModel_within (T : L → Finset V)
    (hMinor : ∀ l, HasCliqueMinor (G.induce (T l : Set V)) cap) (l : L) (a : Fin cap) :
    (liftedPrivateModel T hMinor l).branch a ⊆ (T l : Set V) := by
  rintro x ⟨v, _, hx⟩
  exact (Set.mem_singleton_iff.mp hx).symm ▸ v.property

noncomputable def retainedPiece (T : L → Finset V)
    (hMinor : ∀ l, HasCliqueMinor (G.induce (T l : Set V)) cap)
    (hSize : ∀ l, (A l).card ≤ cap) (o : LabelOccurrence A) : Set V :=
  (liftedPrivateModel T hMinor o.1).branch (retainedBranchIndex A hSize o.1 o.2)

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
lemma retainedPiece_connected (T : L → Finset V)
    (hMinor : ∀ l, HasCliqueMinor (G.induce (T l : Set V)) cap)
    (hSize : ∀ l, (A l).card ≤ cap) (o : LabelOccurrence A) :
    (G.induce (retainedPiece A T hMinor hSize o)).Connected :=
  (liftedPrivateModel T hMinor o.1).connected _

omit [Fintype V] [DecidableEq V] [Fintype L] in
lemma retainedPiece_disjoint (T : L → Finset V)
    (hT : Pairwise fun l m => Disjoint (T l) (T m))
    (hMinor : ∀ l, HasCliqueMinor (G.induce (T l : Set V)) cap)
    (hSize : ∀ l, (A l).card ≤ cap) :
    Pairwise fun o p => Disjoint (retainedPiece A T hMinor hSize o) (retainedPiece A T hMinor hSize p) := by
  intro o p hop
  by_cases he : o.1 = p.1
  · rcases o with ⟨l, a⟩
    rcases p with ⟨m, b⟩
    dsimp at he
    subst m
    have hab : a ≠ b := fun h => hop (Sigma.ext rfl (heq_of_eq h))
    exact (liftedPrivateModel T hMinor l).disjoint
      (fun h => hab ((retainedBranchIndex A hSize l).injective h))
  · exact (Finset.disjoint_coe.mpr (hT he)).mono
      (liftedPrivateModel_within T hMinor o.1 _) (liftedPrivateModel_within T hMinor p.1 _)

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
lemma retainedPiece_pair_coverage (T : L → Finset V)
    (hMinor : ∀ l, HasCliqueMinor (G.induce (T l : Set V)) cap)
    (hSize : ∀ l, (A l).card ≤ cap)
    (hCover : ∀ a b : Fin t, a ≠ b → ∃ l, a ∈ A l ∧ b ∈ A l) :
    ∀ a b : Fin t, a ≠ b → ∃ o p : LabelOccurrence A,
      occurrenceLabel A o = a ∧ occurrenceLabel A p = b ∧
      ∃ x ∈ retainedPiece A T hMinor hSize o, ∃ y ∈ retainedPiece A T hMinor hSize p, G.Adj x y := by
  intro a b hab
  obtain ⟨l, ha, hb⟩ := hCover a b hab
  let o : LabelOccurrence A := ⟨l, ⟨a, ha⟩⟩
  let p : LabelOccurrence A := ⟨l, ⟨b, hb⟩⟩
  refine ⟨o, p, rfl, rfl, ?_⟩
  apply (liftedPrivateModel T hMinor l).adjacent
  change retainedBranchIndex A hSize l ⟨a, ha⟩ ≠ retainedBranchIndex A hSize l ⟨b, hb⟩
  intro he
  exact hab (congrArg Subtype.val ((retainedBranchIndex A hSize l).injective he))

omit [DecidableEq L] in
/-- Exact count of the actual retained branches before choosing anchors. -/
lemma labelOccurrence_card : Fintype.card (LabelOccurrence A) = ∑ l, (A l).card := by
  simp only [LabelOccurrence, Fintype.card_sigma, Fintype.card_coe]

omit [DecidableEq L] in
/-- A label occurs once for each line whose retained label set contains it. -/
lemma labelOccurrence_fiber_card (a : Fin t) :
    (Finset.univ.filter (fun o : LabelOccurrence A => occurrenceLabel A o = a)).card =
      (Finset.univ.filter (fun l => a ∈ A l)).card := by
  let e : {o : LabelOccurrence A // occurrenceLabel A o = a} ≃ {l : L // a ∈ A l} :=
    { toFun := fun o => ⟨o.val.1, Eq.mp (congrArg (fun b : Fin t => b ∈ A o.val.1) (show o.val.2.val = a from o.property)) o.val.2.property⟩
      invFun := fun l => ⟨⟨l.val, ⟨a, l.property⟩⟩, rfl⟩
      left_inv := by
        intro o
        rcases o with ⟨⟨l,b⟩, he⟩
        apply Subtype.ext
        dsimp only
        exact congrArg (fun c : (A l) => (⟨l, c⟩ : LabelOccurrence A)) (Subtype.ext he.symm)
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_subtype] using Fintype.card_congr e

end
end HadwigerConstant.SmallGraphs
