import HadwigerConstant.RootedHosts.ProtectedInduce
import HadwigerConstant.Graph.MinorTransport

/-! # Lifting whole protected spares from an induced graph -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph History
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {k ell Δ r : ℕ}
variable {roots : Fin k → V} {C : Fin ell → Finset V}

noncomputable def ProtectedOutput.lift_induced (A : Set V) (hR : ∀ i, roots i ∈ A)
    (hC : ∀ i, (C i : Set V) ⊆ A)
    (D : ProtectedOutput (G := G.induce A) (restrictRoots roots A hR) (fun i => liftFinset A (C i)) Δ r) :
    ProtectedOutput (G := G) roots C Δ r := by
  let M := (inducedMinorModel G A).comp D.model
  have hImage (j : Fin k ⊕ Fin r) : M.branch j = Subtype.val '' D.model.branch j := by
    ext v
    constructor
    · rintro ⟨w, hw, hwv⟩
      exact ⟨w, hw, (Set.mem_singleton_iff.mp hwv).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, Set.mem_singleton _⟩
  have hAdj (i : Fin k) (h : Fin r) :
      AdjacentSets G (M.branch (.inl i)) (M.branch (.inr h)) ↔
      AdjacentSets (G.induce A) (D.model.branch (.inl i)) (D.model.branch (.inr h)) := by
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      rw [hImage] at hx hy
      obtain ⟨x₀, hx₀, rfl⟩ := hx
      obtain ⟨y₀, hy₀, rfl⟩ := hy
      exact ⟨x₀, hx₀, y₀, hy₀, hxy⟩
    · rintro ⟨x, hx, y, hy, hxy⟩
      have hxM : x.val ∈ M.branch (.inl i) := by rw [hImage]; exact ⟨x, hx, rfl⟩
      have hyM : y.val ∈ M.branch (.inr h) := by rw [hImage]; exact ⟨y, hy, rfl⟩
      exact ⟨x.val, hxM, y.val, hyM, hxy⟩
  refine
    { model := M
      rooted := ?_
      source := D.source
      contains := ?_
      avoids_roots := ?_
      misses := ?_ }
  · intro i
    rw [hImage]
    exact ⟨restrictRoots roots A hR i, D.rooted i, rfl⟩
  · intro h v hv
    rw [hImage]
    exact ⟨⟨v, hC _ hv⟩, D.contains h ((mem_liftFinset A (C (D.source h)) _).mpr hv), rfl⟩
  · intro h
    apply Finset.disjoint_left.mpr
    intro v hvC hvR
    let v₀ : A := ⟨v, hC _ hvC⟩
    have hvC₀ : v₀ ∈ liftFinset A (C (D.source h)) := (mem_liftFinset _ _ _).mpr hvC
    obtain ⟨i, hi⟩ := (mem_rootSet roots v).mp hvR
    have hvR₀ : v₀ ∈ rootSet (restrictRoots roots A hR) :=
      (mem_rootSet _ _).mpr ⟨i, Subtype.ext hi⟩
    exact Finset.disjoint_left.mp (D.avoids_roots h) hvC₀ hvR₀
  · intro i
    have hEq : (Finset.univ.filter fun h => ¬ AdjacentSets G (M.branch (.inl i)) (M.branch (.inr h))) =
        (Finset.univ.filter fun h => ¬ AdjacentSets (G.induce A) (D.model.branch (.inl i)) (D.model.branch (.inr h))) := by
      ext h
      simp only [Finset.mem_filter, hAdj]
    rw [hEq]
    exact D.misses i

assert_no_sorry ProtectedOutput.lift_induced
#print axioms ProtectedOutput.lift_induced
end HadwigerConstant.RootedHosts
