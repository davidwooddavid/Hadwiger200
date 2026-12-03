import HadwigerConstant.RootedHosts.ProtectedInduce

/-! # Exact root avoidance and adjacency after retaining whole input sets -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph History
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {k ell : ℕ} {roots : Fin k → V}

lemma free_lift_iff (A : Set V) (hR : ∀ i, roots i ∈ A) (C : Finset V) (hC : (C : Set V) ⊆ A) :
    Disjoint (liftFinset A C) (rootSet (restrictRoots roots A hR)) ↔ Disjoint C (rootSet roots) := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro v hvC hvR
    let v₀ : A := ⟨v, hC hvC⟩
    have hvC₀ := (mem_liftFinset A C v₀).mpr hvC
    obtain ⟨i, hi⟩ := (mem_rootSet roots v).mp hvR
    have hvR₀ : v₀ ∈ rootSet (restrictRoots roots A hR) :=
      (mem_rootSet _ _).mpr ⟨i, Subtype.ext hi⟩
    exact Finset.disjoint_left.mp h hvC₀ hvR₀
  · intro h
    apply Finset.disjoint_left.mpr
    intro v hvC hvR
    obtain ⟨i, hi⟩ := (mem_rootSet (restrictRoots roots A hR) v).mp hvR
    have hvR₀ : v.val ∈ rootSet roots := (mem_rootSet roots v.val).mpr ⟨i, congrArg Subtype.val hi⟩
    exact Finset.disjoint_left.mp h ((mem_liftFinset A C v).mp hvC) hvR₀

lemma adjacent_lift_iff (A : Set V) (C D : Finset V)
    (hC : (C : Set V) ⊆ A) (hD : (D : Set V) ⊆ A) :
    AdjacentSets (G.induce A) (liftFinset A C : Set A) (liftFinset A D : Set A) ↔
      AdjacentSets G (C : Set V) (D : Set V) := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x.val, (mem_liftFinset A C x).mp hx, y.val, (mem_liftFinset A D y).mp hy, hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨⟨x, hC hx⟩, (mem_liftFinset A C _).mpr hx, ⟨y, hD hy⟩, (mem_liftFinset A D _).mpr hy, hxy⟩

lemma InputFamily.induce_freeIndices (C : InputFamily G roots ell) (A : Set V)
    (hR : ∀ i, roots i ∈ A) (hC : ∀ i, (C.set i : Set V) ⊆ A) :
    (C.induce A hR hC).freeIndices = C.freeIndices := by
  ext i
  simp only [InputFamily.mem_freeIndices]
  exact free_lift_iff A hR (C.set i) (hC i)

assert_no_sorry free_lift_iff
assert_no_sorry adjacent_lift_iff
assert_no_sorry InputFamily.induce_freeIndices
end HadwigerConstant.RootedHosts
