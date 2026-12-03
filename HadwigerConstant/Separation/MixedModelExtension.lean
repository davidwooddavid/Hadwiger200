import HadwigerConstant.Separation.ModelExtension

/-! # The actual mixed batch preserves every model invariant -/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph History Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a : ℕ}
variable {S : FootprintState V a} {B : FirstBatch G t S}

noncomputable def newTipEquiv (M : MixedBatch B) (e : Fin a ≃ S.tips) : Fin a ≃ M.nextState.tips := by
  let f : Fin a → M.nextState.tips := fun i =>
    ⟨((M.labelledPaths e).path (i, true)).start, by
      change ((M.labelledPaths e).path (i, true)).start ∈ M.globalTips
      rw [← M.labelled_new_starts_tips e]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    have heq : ((M.labelledPaths e).path (i, true)).start =
        ((M.labelledPaths e).path (j, true)).start := congrArg (fun x : M.nextState.tips => x.val) hij
    have hidx : (i, true) ≠ (j, true) := fun h => hne (congrArg Prod.fst h)
    have hvj : ((M.labelledPaths e).path (i, true)).start ∈
        ((M.labelledPaths e).path (j, true)).vertices := by
      rw [heq]
      exact ((M.labelledPaths e).path (j, true)).start_mem
    exact Set.disjoint_left.mp ((M.labelledPaths e).disjoint hidx)
      ((M.labelledPaths e).path (i, true)).start_mem hvj
  have hs : Function.Surjective f := by
    intro x
    have hx : x.val ∈ M.globalTips := x.property
    rw [← M.labelled_new_starts_tips e] at hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    exact ⟨i, Subtype.ext hi⟩
  exact Equiv.ofBijective f ⟨hf, hs⟩

/-- The model update is supported in exactly the next history footprint.
The new-tip assignment is bijective and retains the same native new paths. -/
theorem extend_mixed_model (M : MixedBatch B) (e : Fin a ≃ S.tips)
    {H : SimpleGraph (Fin a)} (N : MinorModel G H)
    (hNF : ∀ i, N.branch i ⊆ (S.footprint : Set V))
    (hRoot : N.RootedAt (fun i => (e i).val)) (I : Finset (Fin a))
    (hW : Woven (G.induce (B.district : Set V)) I.card a) :
    ∃ N' : MinorModel G (H ⊔ cliqueOn I),
      (∀ i, N.branch i ⊆ N'.branch i) ∧
      N'.RootedAt (fun i => (newTipEquiv M e i).val) ∧
      ∀ i, N'.branch i ⊆ (M.nextState.footprint : Set V) := by
  obtain ⟨N', hRetain, hTips, hWithin⟩ := extend_model (M.labelledPaths e) N hNF hRoot
    B.district_disjoint I hW
  refine ⟨N', hRetain, hTips, ?_⟩
  intro i v hv
  rcases hWithin i hv with (hvF | hvJ) | ⟨x, hvP⟩
  · exact M.old_footprint_retained hvF
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hvJ))
  · exact Finset.mem_union_right _ ((MinCost.mem_systemVertices M.globalSystem v).mpr
      (M.labelled_path_in_system e x hvP))

assert_no_sorry newTipEquiv
assert_no_sorry extend_mixed_model
#print axioms extend_mixed_model
end HadwigerConstant.Separation
