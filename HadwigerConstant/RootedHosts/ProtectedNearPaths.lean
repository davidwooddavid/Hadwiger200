import HadwigerConstant.RootedHosts.ProtectedRightHypotheses
import HadwigerConstant.Paths.SeparatorReachability
import HadwigerConstant.Graph.SeparationLeftExtension

/-!
# The actual near-side paths in the protected-spare tight-cut reduction

A smaller separator in G[A] extends across B. Its new near side is a
subset of A and therefore still avoids every original avoided input.
The original separation hypothesis rules out that smaller separator.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HadwigerConstant.RootedHosts
open Graph History Paths Paths.Menger
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k ell Δ : ℕ} {roots : Fin k → V}

/-- The manuscript's k disjoint root-to-separator paths, chosen minimum
so that no path meets the target separator before its last vertex. -/
theorem InputFamily.exists_near_paths (C : InputFamily G roots ell)
    (hC : C.Hypotheses Δ) (T : Separation G)
    (hRoots : rootSet roots ⊆ T.left)
    (hAvoid : Δ < (Finset.univ.filter fun i => Disjoint (C.set i) T.left).card) :
    ∃ Q : PathSystem (G.induce (T.left : Set V))
      (liftFinset (T.left : Set V) (rootSet roots) : Set (T.left : Set V))
      (liftFinset (T.left : Set V) T.separator : Set (T.left : Set V)) k,
      Q.IsMinimum := by
  let A : Set V := (T.left : Set V)
  let H := G.induce A
  let S₀ := liftFinset A (rootSet roots)
  let X₀ := liftFinset A T.separator
  have hSA : (rootSet roots : Set V) ⊆ A := hRoots
  have hXA : (T.separator : Set V) ⊆ A := fun _ hv => (Finset.mem_inter.mp hv).1
  have hnone : NoSmallSeparator H (S₀ : Set A) (X₀ : Set A) k := by
    intro Z hZ
    apply (survives_iff_not_separates Z).mpr
    intro hSepZ
    let U := reachableSeparation (G := H) (A := (S₀ : Set A)) Z
    have hSep : T.separator ⊆ U.right.image Subtype.val := by
      intro v hv
      let x : A := ⟨v, hXA hv⟩
      have hxX : x ∈ X₀ := (mem_liftFinset A T.separator x).mpr hv
      have hxNot := not_mem_reachableSide_of_end hSepZ hxX
      have hxRight : x ∈ U.right := by
        change x ∈ (reachableSide H (S₀ : Set A) Z).toFinsetᶜ
        simpa only [Finset.mem_compl, Set.mem_toFinset] using hxNot
      exact Finset.mem_image.mpr ⟨x, hxRight, rfl⟩
    let L := T.extendFar U hSep
    have hRootsL : rootSet roots ⊆ L.left := by
      intro v hv
      let x : A := ⟨v, hSA hv⟩
      have hxS : x ∈ S₀ := (mem_liftFinset A (rootSet roots) x).mpr hv
      have hxU : x ∈ U.left := reachableSeparation_rooted Z Set.Subset.rfl hxS
      exact Finset.mem_image.mpr ⟨x, hxU, rfl⟩
    have hOrder : L.order < k := by
      rw [Separation.extendFar_order]
      change U.separator.card < k
      rw [reachableSeparation_separator]
      exact hZ
    have hLeft : L.left ⊆ T.left := by
      intro v hv
      obtain ⟨x, _hx, rfl⟩ := Finset.mem_image.mp hv
      exact x.property
    have hSub : (Finset.univ.filter fun i => Disjoint (C.set i) T.left) ⊆
        (Finset.univ.filter fun i => Disjoint (C.set i) L.left) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hi).2.mono_right hLeft⟩
    exact (not_lt_of_ge ((Finset.card_le_card hSub).trans (hC.2 L hRootsL hOrder))) hAvoid
  obtain ⟨P, _hP⟩ := Extraction.vertex_menger hnone
  exact PathSystem.exists_minimum ⟨P⟩

assert_no_sorry InputFamily.exists_near_paths
#print axioms InputFamily.exists_near_paths
end HadwigerConstant.RootedHosts
