import HadwigerConstant.Separation.InitialHistory

/-! # Constructing the initial saved system in both separation cases -/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph History Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a : ℕ}

noncomputable def emptyComplementIso : (G.induce (((∅ : Finset V) : Set V)ᶜ)) ≃g G where
  toEquiv :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, by simp⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

/-- Vertex Menger supplies all prescribed roots, including roots already
in H. Minimum length is taken with all possible finishes in H free. -/
theorem exists_rooted_initial_system (H : Finset V) (roots : Fin a → V)
    (hRoots : Function.Injective roots) (hG : VertexConnected G a) (hHsize : a ≤ H.card) :
    Nonempty (MinimumInitialSystem G H roots) := by
  let A := (((∅ : Finset V) : Set V)ᶜ)
  let R : Finset V := Finset.univ.image roots
  let R₀ := liftFinset A R
  let H₀ := liftFinset A H
  have hR : R.card = a := by
    dsimp [R]
    rw [Finset.card_image_of_injective _ hRoots, Finset.card_univ, Fintype.card_fin]
  have hRA : (R : Set V) ⊆ A := by intro v _; simp [A]
  have hHA : (H : Set V) ⊆ A := by intro v _; simp [A]
  have hR₀ : R₀.card = a := (liftFinset_card A R hRA).trans hR
  have hH₀ : H₀.card = H.card := liftFinset_card A H hHA
  have hG₀ : VertexConnected (G.induce A) a := hG.iso (emptyComplementIso (G := G)).symm
  obtain ⟨P, _⟩ := hasABPaths_of_vertexConnected hG₀ R₀ H₀
    (by rw [hR₀]) (by rwa [hR₀, hH₀])
  let P₀ := P.reindex (finCongr hR₀.symm)
  let Q : PathSystem (G.induce A) {v : A | v.val ∈ Set.range roots} (H₀ : Set A) a :=
    { path := P₀.path
      start_mem := by
        intro i
        have hr := (mem_liftFinset A R (P₀.path i).start).mp (P₀.start_mem i)
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hr
        exact ⟨j, hj⟩
      finish_mem := P₀.finish_mem
      disjoint := P₀.disjoint }
  obtain ⟨Q₀, hQ₀⟩ := PathSystem.exists_minimum ⟨Q⟩
  exact ⟨⟨Q₀, hQ₀⟩⟩

omit [Fintype V] in
/-- In the unrooted case the initial region supplies a distinct roots
and the minimum system consists entirely of their one-vertex paths. -/
theorem exists_unrooted_initial_system (H : Finset V) (hHsize : a ≤ H.card) :
    ∃ roots : Fin a → V, Function.Injective roots ∧ Nonempty (MinimumInitialSystem G H roots) := by
  obtain ⟨W, hWH, hWcard⟩ := Finset.exists_subset_card_eq hHsize
  let e : Fin a ≃ W := Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_coe, hWcard])
  let roots : Fin a → V := fun i => (e i).val
  have hRoots : Function.Injective roots := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  let A := (((∅ : Finset V) : Set V)ᶜ)
  let v (i : Fin a) : A := ⟨roots i, by simp [A]⟩
  let Q : PathSystem (G.induce A) {x : A | x.val ∈ Set.range roots}
      (liftFinset A H : Set A) a :=
    { path i := Menger.trivialPath (v i)
      start_mem i := ⟨i, rfl⟩
      finish_mem i := (mem_liftFinset A H _).mpr (hWH (e i).property)
      disjoint := by
        intro i j hij
        rw [Menger.trivialPath_vertices, Menger.trivialPath_vertices]
        apply Set.disjoint_singleton.mpr
        intro hv
        exact hij (hRoots (congrArg (fun x : A => x.val) hv)) }
  have hLength : Q.length = 0 := by simp [PathSystem.length, Q, GraphPath.length, Menger.trivialPath]
  have hMin : Q.IsMinimum := by intro P; rw [hLength]; exact Nat.zero_le _
  exact ⟨roots, hRoots, ⟨⟨Q, hMin⟩⟩⟩

assert_no_sorry emptyComplementIso
assert_no_sorry exists_rooted_initial_system
assert_no_sorry exists_unrooted_initial_system
#print axioms exists_rooted_initial_system
end HadwigerConstant.Separation
