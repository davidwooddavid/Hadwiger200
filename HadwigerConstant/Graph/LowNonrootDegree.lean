import HadwigerConstant.Graph.IncidentEdges

/-!
# The low-degree non-root from saturated incident mass

Section4 obtains rho=lambda*n0+1 by deleting a non-root edge. A crossing
root/non-root edge and n0>=2 then force a non-root of degree at most
2lambda. This proof uses the exact partial degree-sum identity.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The final averaging step before choosing the dense closed neighbourhood.
Its graph-deletion inputs are explicit, so they cannot be silently assumed. -/
theorem exists_low_degree_nonroot (roots : Finset V) (mass : ℕ)
    (hnonroots : 2 ≤ rootsᶜ.card)
    (hrho : rho G rootsᶜ = mass * rootsᶜ.card + 1)
    (hcross : 0 < edgeCount (cutGraph G rootsᶜ)) :
    ∃ v ∈ rootsᶜ, G.degree v ≤ 2 * mass := by
  by_contra hn
  push Not at hn
  have hsum : rootsᶜ.card * (2 * mass + 1) ≤ ∑ v ∈ rootsᶜ, G.degree v := by
    have h := Finset.sum_le_sum (fun v (hv : v ∈ rootsᶜ) =>
      show 2 * mass + 1 ≤ G.degree v by have h := hn v hv; omega)
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hidentity := twice_rho_eq_degree_sum_add_cut G rootsᶜ
  rw [hrho] at hidentity
  nlinarith

/-- The first mass condition rules out having a single non-root when
lambda is at least the number of roots, as used in the same averaging step. -/
theorem nonroots_card_ge_two (roots : Finset V) (mass : ℕ) (hsize : roots.card ≤ mass)
    (hfirst : (mass : ℝ) * rootsᶜ.card < (rho G rootsᶜ : ℝ)) : 2 ≤ rootsᶜ.card := by
  have hnat : mass * rootsᶜ.card < rho G rootsᶜ := by exact_mod_cast hfirst
  by_contra hsmall
  have hcases : rootsᶜ.card = 0 ∨ rootsᶜ.card = 1 := by omega
  rcases hcases with hzero | hone
  · have heq : rootsᶜ = ∅ := Finset.card_eq_zero.mp hzero
    simp [heq] at hnat
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hone
    have hrho : rho G rootsᶜ = G.degree v := by rw [hv, rho_singleton]
    have hdegree := G.degree_lt_card_verts v
    have hcount := Finset.card_compl roots
    rw [hrho, hone, Nat.mul_one] at hnat
    omega

end HadwigerConstant.Graph
