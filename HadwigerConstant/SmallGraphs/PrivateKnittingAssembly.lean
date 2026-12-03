import HadwigerConstant.SmallGraphs.PrivateModelAssembly
import HadwigerConstant.Combinatorics.GreedyRepresentatives
import HadwigerConstant.Knitting.Families
import HadwigerConstant.Graph.MinorTransport

/-! # Greedy anchor neighbours and the actual knitted private assembly -/

namespace HadwigerConstant.SmallGraphs
open Graph Knitting
open scoped Classical BigOperators
noncomputable section
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {O : Type v} [Fintype O]
  {G : SimpleGraph V} {t m s : ℕ}

omit [Fintype V] in
/-- The exact deterministic assembly following sg:complement. Its inputs
are the actual labelled private branches and universality of the residual
host. Every anchor, distinct neighbour, group and final branch is built. -/
theorem private_model_of_universal (S : Finset V) (piece : O → Set V) (label : O → Fin t)
    (hpiece : ∀ o, (G.induce (piece o)).Connected)
    (hdisjoint : Pairwise fun o p => Disjoint (piece o) (piece p))
    (hout : ∀ o x, x ∈ piece o → x ∉ S)
    (hPair : ∀ a b : Fin t, a ≠ b → ∃ o p, label o = a ∧ label p = b ∧
      ∃ x ∈ piece o, ∃ y ∈ piece p, G.Adj x y)
    (hFiberNonempty : ∀ a, (Finset.univ.filter (fun o => label o = a)).Nonempty)
    (hFiberBound : ∀ a, (Finset.univ.filter (fun o => label o = a)).card ≤ s)
    (hTotal : (∑ a : Fin t, (Finset.univ.filter (fun o => label o = a)).card) ≤ m)
    (hNeighbours : ∀ o x, x ∈ piece o → Fintype.card O ≤ (S.filter (G.Adj x)).card)
    (hUniversal : Universal (G.induce (S : Set V)) m t s) : Nonempty (CliqueModel G t) := by
  let anchor : O → V := fun o => (Classical.choice (hpiece o).nonempty).val
  have hAnchor (o : O) : anchor o ∈ piece o := (Classical.choice (hpiece o).nonempty).property
  obtain ⟨f, hf, hfm⟩ := Combinatorics.greedy_distinct_representatives
    (fun o => S.filter (G.Adj (anchor o))) (fun o => hNeighbours o (anchor o) (hAnchor o))
  let fS : O → (S : Set V) := fun o => ⟨f o, (Finset.mem_filter.mp (hfm o)).1⟩
  have hfS : Function.Injective fS := fun o p he => hf (congrArg Subtype.val he)
  let group : Fin t → Finset (S : Set V) := fun a =>
    (Finset.univ.filter (fun o => label o = a)).image fS
  have hGroupCard (a : Fin t) : (group a).card = (Finset.univ.filter (fun o => label o = a)).card :=
    Finset.card_image_of_injective _ hfS
  have hGroupNonempty (a : Fin t) : (group a).Nonempty := (hFiberNonempty a).image fS
  have hGroupDisjoint : Pairwise fun a b => Disjoint (group a) (group b) := by
    intro a b hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    obtain ⟨o, ho, hox⟩ := Finset.mem_image.mp hxa
    obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hxb
    have hop := hfS (hox.trans hpx.symm)
    have hla := (Finset.mem_filter.mp ho).2
    have hlb := (Finset.mem_filter.mp hp).2
    exact hab (hla.symm.trans ((congrArg label hop).trans hlb))
  have hAdmissible : AdmissibleFamily group t s := by
    constructor
    · intro a
      rw [hGroupCard]
      exact hFiberBound a
    · exact (Finset.card_filter_le _ _).trans (by simp)
  have hCount : (∑ a, (group a).card) ≤ m := by simp_rw [hGroupCard]; exact hTotal
  obtain ⟨R⟩ := hUniversal.realises_family group hGroupNonempty hGroupDisjoint hAdmissible hCount
  let base : MinorModel G (⊥ : SimpleGraph (Fin t)) := (inducedMinorModel G (S : Set V)).comp R.model
  have hBaseWithin (a : Fin t) : base.branch a ⊆ (S : Set V) := by
    rintro x ⟨v, _, hx⟩
    exact (Set.mem_singleton_iff.mp hx).symm ▸ v.property
  have hBasePiece (a : Fin t) (o : O) : Disjoint (base.branch a) (piece o) := by
    apply Set.disjoint_left.mpr
    intro x hx hp
    exact hout o x hp (hBaseWithin a hx)
  have hAttach (o : O) : ∃ x ∈ base.branch (label o), ∃ y ∈ piece o, G.Adj x y := by
    have hfGroup : fS o ∈ group (label o) := Finset.mem_image.mpr
      ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have hfBase : f o ∈ base.branch (label o) :=
      ⟨fS o, R.contains (label o) hfGroup, Set.mem_singleton _⟩
    exact ⟨f o, hfBase, anchor o, hAnchor o, (Finset.mem_filter.mp (hfm o)).2.symm⟩
  exact ⟨assemble_private_model piece label hpiece hdisjoint base hBasePiece hAttach hPair⟩

end
end HadwigerConstant.SmallGraphs
