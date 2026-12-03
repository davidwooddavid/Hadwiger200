import HadwigerConstant.RootedHosts.ProtectedHallCut

/-! # The actual matching from nonsingleton inputs to non-roots in10.1 -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k ell Δ : ℕ} {roots : Fin k → V}
namespace InputFamily

/-- Hall's theorem is applied to the actual outside-root neighbourhoods.
A deficient set produces the exact smaller rooted separation in the paper. -/
theorem exists_large_matching (C : InputFamily G roots ell) (hC : C.Hypotheses Δ)
    (hEdges : C.EdgeNormalForm) (hRoots : Function.Injective roots)
    (hCover : ∀ v, ∃ i, v ∈ C.set i) (hr : Δ < ell - 3*k/2) :
    ∃ f : C.largeVertices → V, Function.Injective f ∧
      (∀ x, G.Adj x.val (f x)) ∧ ∀ x, f x ∉ rootSet roots := by
  let target (x : C.largeVertices) : Finset V := G.neighborFinset x.val \ rootSet roots
  have hHall : ∀ A : Finset C.largeVertices, A.card ≤ (A.biUnion target).card := by
    intro A
    by_contra hn
    let X := A.image Subtype.val
    let Y := A.biUnion target
    have hDeficient : Y.card < X.card := by
      have hXC : X.card = A.card := Finset.card_image_of_injective _ Subtype.val_injective
      change ¬ A.card ≤ Y.card at hn
      omega
    have hXC : X ⊆ C.largeVertices := by
      intro v hv
      obtain ⟨x, _hx, rfl⟩ := Finset.mem_image.mp hv
      exact x.property
    have hXR : X ⊆ rootSet roots := hXC.trans (C.large_subset_roots hEdges)
    have hRY : Disjoint (rootSet roots) Y := by
      apply Finset.disjoint_left.mpr
      intro v hvR hvY
      obtain ⟨x, _hxA, hv⟩ := Finset.mem_biUnion.mp hvY
      exact (Finset.mem_sdiff.mp hv).2 hvR
    have hN : ∀ x ∈ X, ∀ y, G.Adj x y → y ∉ rootSet roots → y ∈ Y := by
      intro x hx y hxy hyR
      obtain ⟨x₀, hxA, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨x₀, hxA, Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset _ _).mpr hxy, hyR⟩⟩
    let T := hallSeparation (rootSet roots) X Y hXR hN
    have hOrder : T.order < k := by
      rw [hallSeparation_order _ _ _ hXR hN hRY, rootSet_card roots hRoots]
      have hXk : X.card ≤ k := by
        have h := Finset.card_le_card hXR
        simpa only [rootSet_card roots hRoots] using h
      omega
    have hRootLeft : rootSet roots ⊆ T.left := Finset.subset_union_left
    have hBound := hC.2 T hRootLeft hOrder
    have hCL : C.largeVertices ⊆ T.left := (C.large_subset_roots hEdges).trans hRootLeft
    have hLower := C.avoided_inputs_lower hCover hEdges T.left hCL
    have hLeftCard : T.left.card = k + Y.card := by
      change (rootSet roots ∪ Y).card = k + Y.card
      rw [Finset.card_union_of_disjoint hRY, rootSet_card roots hRoots]
    have hXc : X.card ≤ C.largeVertices.card := Finset.card_le_card hXC
    have hSingletons := C.singleton_count_lower hEdges hRoots hCover
    have hCOrder : C.largeVertices.card ≤ Fintype.card V := Finset.card_le_univ _
    rw [hLeftCard] at hLower
    omega
  obtain ⟨f, hf, ht⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' target).mp hHall
  refine ⟨f, hf, ?_, ?_⟩
  · intro x
    exact (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (ht x)).1
  · intro x
    exact (Finset.mem_sdiff.mp (ht x)).2

assert_no_sorry exists_large_matching
#print axioms exists_large_matching
end InputFamily
end HadwigerConstant.RootedHosts
