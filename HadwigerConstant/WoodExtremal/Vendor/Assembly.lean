import HadwigerConstant.WoodExtremal.Vendor.Red2
import HadwigerConstant.WoodExtremal.Vendor.Core

/-!
# Admissible sequences, certified pairs and Lemma 8

Section 4 of the paper.  For `t ≥ 4`, a sequence `k₁, …, k_{t-3}` of positive integers with
charged costs `L₁, …, L_{t-3}` is *admissible for `t` with respect to `V` and `R`* if it satisfies
the hypotheses of Lemma 7 with `m = t - 2`.  A pair `(V, D)` is *certified for `t`* if `D ≥ V`, or
if some `D' ≤ D` and some sequence with charged costs admissible for `t` with respect to `V` and
`2D' - V + 1` exist.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

universe u

/-- The sequence `k` with charged costs `L` (values at `1, …, t-3`) is admissible for `t` with
respect to `V` and `R`. -/
def Admissible (t : ℕ) (V R : ℤ) (k L : ℕ → ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ t - 3 → 1 ≤ k i) ∧ (∀ i, 1 ≤ i → i ≤ t - 3 → 1 ≤ L i) ∧
    (S L (t - 3) : ℤ) ≤ R ∧ R < V ∧
    (∀ i, 1 ≤ i → i ≤ t - 3 → ellR (k i) (pi V R L i) ≤ L i) ∧ Cond2 V R k L (t - 2)

/-- The pair `(V, D)` is certified for `t`. -/
def Certified (t : ℕ) (V D : ℤ) : Prop :=
  V ≤ D ∨ ∃ D' : ℤ, D' ≤ D ∧ ∃ k L : ℕ → ℕ, Admissible t V (2 * D' - V + 1) k L

/-- **Lemma 8.** For every integer `t ≥ 4`, every real number `c > 0`, every positive integer
`n₀ ≤ ⌊c⌋` and every density function `Φ` for `c` and `n₀` such that `(V(n), D(n))` is certified
for `t` for every integer `n` with `n₀ + 1 ≤ n ≤ N` and `Φ(n) ≤ C(n, 2)`, every graph `G` with
`d(G) ≥ c` has a `K_t` minor. -/
theorem lemma_assembly (t : ℕ) (ht : 4 ≤ t) (c : ℝ) (hc : 0 < c) (n0 : ℕ) (hn0 : 1 ≤ n0)
    (hn0c : n0 ≤ ⌊c⌋₊) (Φ : ℕ → ℤ) (hΦ : IsDensityFn c n0 Φ)
    (hcert : ∀ n : ℕ, n0 + 1 ≤ n → n ≤ Ntop c → Φ n ≤ ((n.choose 2 : ℕ) : ℤ) →
      Certified t (Vfn Φ n) (Dfn Φ n))
    {X : Type u} [Fintype X] (G : SimpleGraph X) (hd : c ≤ density G) : HasKMinor G t := by
  classical
  -- Lemma 3
  obtain ⟨W, instW, instEqW, G₁, instAdj, z, hG₁G, hv1, hv2, hδ, hK1⟩ := lemma_red1 G c hc hd
  -- Lemma 4
  obtain ⟨Y, instY, instEqY, J, instAdjJ, u, hJ, hn1, hnN, hΦn, hG₀ne, hG₀V, hG₀δ, hK2⟩ :=
    lemma_red2 c hc n0 hn0 hn0c Φ hΦ (G₁.induce (G₁.neighborSet z)) hv1 hv2 hδ
  set n := Fintype.card Y
  set G₀ := J.induce (J.neighborSet u)
  have hc' := hcert n hn1 hnN hΦn
  -- `D(n) ≤ δ(G₀) ≤ v(G₀) - 1 ≤ V(n) - 1`
  haveI : Nonempty ↥(J.neighborSet u) := Fintype.card_pos_iff.mp hG₀ne
  obtain ⟨w0⟩ := (inferInstance : Nonempty ↥(J.neighborSet u))
  have hDV : Dfn Φ n < Vfn Φ n := by
    have h2' : (G₀.degree w0 : ℤ) < Fintype.card ↥(J.neighborSet u) := by
      exact_mod_cast G₀.degree_lt_card_verts w0
    have h1 : Dfn Φ n ≤ (G₀.degree w0 : ℤ) := by convert hG₀δ w0
    omega
  rcases hc' with hVD | ⟨D', hD', k, L, hk, hL1, hcost, hRV, hLl, h2⟩
  · omega
  -- Lemma 7 with `m = t - 2`
  have hcore : HasKMinor G₀ (t - 2) :=
    lemma_core (t - 2) (by omega) (2 * D' - Vfn Φ n + 1) (Vfn Φ n) hRV k L
      (fun i h1 h2 => hk i h1 (by omega)) (fun i h1 h2 => hL1 i h1 (by omega))
      (by rw [show t - 2 - 1 = t - 3 by omega]; exact hcost)
      (fun i h1 h2 => hLl i h1 (by omega)) h2 G₀ hG₀ne hG₀V
      (fun x => by
        have h1 : Dfn Φ n ≤ (G₀.degree x : ℤ) := by convert hG₀δ x
        omega)
  have h1 := hK2 (t - 2) (by omega) hcore
  have h2 := hK1 (t - 2 + 1) (by omega) h1
  rwa [show t - 2 + 1 + 1 = t by omega] at h2

end KtMinor45
