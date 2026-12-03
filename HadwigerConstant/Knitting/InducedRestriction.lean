import HadwigerConstant.Knitting.InducedGood

/-!
# Restricting contained realisations to their induced graph

The nested separators in Section4 use several induced vertex types. This
reverse adapter complements InducedGood: explicit containment lets a
realisation on the original labels be interpreted in the induced graph.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {G : SimpleGraph V}

omit [DecidableEq V] in
/-- A contained branch is connected in its exact induced subtype graph. -/
lemma connected_restrict {A C : Set V} (hCA : C ⊆ A) (hC : (G.induce C).Connected) :
    ((G.induce A).induce (Subtype.val ⁻¹' C)).Connected := by
  let f : G.induce C →g (G.induce A).induce (Subtype.val ⁻¹' C) :=
    { toFun := fun x => ⟨⟨x.val, hCA x.property⟩, x.property⟩
      map_rel' := fun h => h }
  apply hC.map f
  intro x
  exact ⟨⟨x.val.val, x.property⟩, rfl⟩

/-- Pull contained branches back to an induced graph, keeping every named
terminal in the specified subtype group. -/
def ContainedRealisation.restrict {A : Set V} {groups : I → Finset V}
    (R : ContainedRealisation G A groups) (target : I → Finset A)
    (hterminal : ∀ i v, v ∈ target i → v.val ∈ groups i) :
    TerminalRealisation (G.induce A) target where
  model :=
    { branch := fun i => Subtype.val ⁻¹' R.model.branch i
      connected := fun i => connected_restrict (R.within i) (R.model.connected i)
      disjoint := by
        intro i j hij
        exact (R.model.disjoint hij).preimage Subtype.val
      adjacent := by intro i j h; exact h.elim }
  contains i v hv := R.contains i (hterminal i v hv)

/-- Goodness with branches explicitly contained in A gives the literal
induced-graph goodness on the roots lying in A. -/
theorem good_induced_of_goodWithin {A : Set V} [DecidablePred (· ∈ A)]
    {roots : Finset V} {a s : ℕ} (hs : 1 ≤ s)
    (h : GoodWithin G A roots a s) :
    Good (G.induce A) (roots.subtype (fun v => v ∈ A)) a s := by
  intro P hP
  let groups (p : P.parts) : Finset V := p.val.image Subtype.val
  have hcard (p : P.parts) : (groups p).card = p.val.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hne (p : P.parts) : (groups p).Nonempty :=
    (P.nonempty_of_mem_parts p.property).image _
  have hd : Pairwise fun p q => Disjoint (groups p) (groups q) := by
    intro p q hpq
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp hy
    have heq : v = w := Subtype.ext (hvx.trans hwx.symm)
    subst w
    exact Finset.disjoint_left.mp
      (P.disjoint p.property q.property (fun heq => hpq (Subtype.ext heq))) hv hw
  have hsub (p : P.parts) : groups p ⊆ roots := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_subtype.mp (P.subset p.property hv)
  have hadmissible : AdmissibleFamily groups a s := by
    constructor
    · intro p
      rw [hcard]
      exact hP.1 p.val p.property
    · simp_rw [hcard]
      rw [Finset.univ_eq_attach]
      rw [Finset.filter_attach (fun p : Finset A => 2 ≤ p.card) P.parts]
      simpa using hP.2
  obtain ⟨R⟩ := h.realises_family hs groups hne hd hsub hadmissible
  exact ⟨R.restrict (fun p : P.parts => p.val)
    (fun p v hv => Finset.mem_image.mpr ⟨v, hv, rfl⟩)⟩

/-- The two precise conventions for side-contained goodness are equivalent
when all the named roots belong to the inducing vertex set. -/
theorem goodWithin_iff_good_induced {A : Set V} [DecidablePred (· ∈ A)]
    {roots : Finset V} (hroots : (roots : Set V) ⊆ A) {a s : ℕ} (hs : 1 ≤ s) :
    GoodWithin G A roots a s ↔ Good (G.induce A) (roots.subtype (fun v => v ∈ A)) a s :=
  ⟨good_induced_of_goodWithin hs, goodWithin_of_induced roots hroots hs⟩

end HadwigerConstant.Knitting
