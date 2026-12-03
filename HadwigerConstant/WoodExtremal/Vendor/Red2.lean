import HadwigerConstant.WoodExtremal.Vendor.Red1

/-!
# Lemma 4 (the second reduction, with a density function)

Section 2 of the paper.  `N = ⌈2c + 1⌉ - 1` (`Ntop`), density functions (`IsDensityFn`, with
condition (1) as the field `upper`), `V(n) = ⌊2Φ(n)/n⌋` (`Vfn`), `D(n) = Φ(n) - Φ(n-1)` (`Dfn`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

universe u

/-- `log(1 + y) ≥ y - y²/2` for `y ≥ 0`. -/
lemma log_one_add_ge {y : ℝ} (hy : 0 ≤ y) : y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
  have h1 : 2 * y / (2 + y) ≤ Real.log (1 + y) := by
    have := Real.le_log_one_add_of_nonneg hy
    rwa [add_comm y 2] at this
  have h2 : y - y ^ 2 / 2 ≤ 2 * y / (2 + y) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hy 3]
  linarith

/-- `N := ⌈2c + 1⌉ - 1`. -/
noncomputable def Ntop (c : ℝ) : ℕ := ⌈2 * c + 1⌉₊ - 1

/-- For `c > 0`, `N` is the largest integer less than `2c + 1`. -/
lemma lt_iff_le_Ntop {c : ℝ} (hc : 0 < c) (n : ℕ) : (n : ℝ) < 2 * c + 1 ↔ n ≤ Ntop c := by
  unfold Ntop
  have h1 : 1 ≤ ⌈2 * c + 1⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; linarith)
  rw [← Nat.lt_ceil]
  omega

/-- `N ≥ ⌊c⌋ + 1`. -/
lemma floor_succ_le_Ntop {c : ℝ} (hc : 0 < c) : ⌊c⌋₊ + 1 ≤ Ntop c := by
  rw [← lt_iff_le_Ntop hc]
  have h := Nat.floor_le hc.le
  push_cast
  linarith

/-- A **density function for `c` and `n₀`**: a function `Φ` that is non-decreasing on
`{n₀, …, N}`, with `Φ(n₀) > C(n₀, 2)` and condition (1). -/
structure IsDensityFn (c : ℝ) (n0 : ℕ) (Φ : ℕ → ℤ) : Prop where
  mono : ∀ n m : ℕ, n0 ≤ n → n ≤ m → m ≤ Ntop c → Φ n ≤ Φ m
  init : ((n0.choose 2 : ℕ) : ℤ) < Φ n0
  /-- condition (1) -/
  upper : ∀ n : ℕ, ⌊c⌋₊ + 1 ≤ n → n ≤ Ntop c → Φ n ≤ ⌈((n : ℝ) * ⌊c⌋₊) / 2⌉

/-- `V(n) = ⌊2Φ(n)/n⌋`. -/
noncomputable def Vfn (Φ : ℕ → ℤ) (n : ℕ) : ℤ := ⌊(2 * (Φ n : ℝ)) / n⌋

/-- `D(n) = Φ(n) - Φ(n-1)`. -/
def Dfn (Φ : ℕ → ℤ) (n : ℕ) : ℤ := Φ n - Φ (n - 1)

/-- **Lemma 4.** For every real `c > 0`, every positive integer `n₀ ≤ ⌊c⌋` and every density
function `Φ` for `c` and `n₀`, every graph `H₂` with `c < v(H₂) < 2c + 1` and `δ(H₂) ≥ ⌊c⌋` has a
minor `J` with a vertex `u` such that `n := v(J)` satisfies `n₀ + 1 ≤ n ≤ N` and `Φ(n) ≤ C(n, 2)`,
the graph `G₀ := J[N_J(u)]` is non-null with `v(G₀) ≤ V(n)` and `δ(G₀) ≥ D(n)`, and, for every
integer `s ≥ 1`, if `G₀` has a `K_s` minor, then `H₂` has a `K_{s+1}` minor. -/
theorem lemma_red2 (c : ℝ) (hc : 0 < c) (n0 : ℕ) (hn0 : 1 ≤ n0) (hn0c : n0 ≤ ⌊c⌋₊)
    (Φ : ℕ → ℤ) (hΦ : IsDensityFn c n0 Φ)
    {W : Type u} [Fintype W] (H₂ : SimpleGraph W) [DecidableRel H₂.Adj]
    (hv1 : c < Fintype.card W) (hv2 : (Fintype.card W : ℝ) < 2 * c + 1)
    (hδ : ∀ w, ⌊c⌋₊ ≤ H₂.degree w) :
    ∃ (X : Type u) (_ : Fintype X) (_ : DecidableEq X) (J : SimpleGraph X)
      (_ : DecidableRel J.Adj) (u : X),
      IsMinor J H₂ ∧
      n0 + 1 ≤ Fintype.card X ∧ Fintype.card X ≤ Ntop c ∧
      Φ (Fintype.card X) ≤ ((Fintype.card X).choose 2 : ℕ) ∧
      0 < Fintype.card (J.neighborSet u) ∧
      (Fintype.card (J.neighborSet u) : ℤ) ≤ Vfn Φ (Fintype.card X) ∧
      (∀ w, Dfn Φ (Fintype.card X) ≤ ((J.induce (J.neighborSet u)).degree w : ℤ)) ∧
      ∀ s, 1 ≤ s → HasKMinor (J.induce (J.neighborSet u)) s → HasKMinor H₂ (s + 1) := by
  classical
  set N := Ntop c with hNdef
  -- the class `𝒟`
  let P : ℕ → ℕ → Prop := fun n e => n0 ≤ n ∧ n ≤ N ∧ Φ n ≤ (e : ℤ)
  -- `H₂ ∈ 𝒟`
  set n₂ := Fintype.card W with hn₂
  have hn₂N : n₂ ≤ N := (lt_iff_le_Ntop hc n₂).mp hv2
  have hn₂c : ⌊c⌋₊ + 1 ≤ n₂ := by
    have : ⌊c⌋₊ < n₂ := (Nat.floor_lt hc.le).mpr hv1
    omega
  have hH₂ : P n₂ (eC H₂) := by
    refine ⟨by omega, hn₂N, ?_⟩
    have hedge := min_degree_mul_le H₂ ⌊c⌋₊ hδ
    have h1 := hΦ.upper n₂ hn₂c hn₂N
    have h2 : ⌈((n₂ : ℝ) * ⌊c⌋₊) / 2⌉ ≤ (eC H₂ : ℤ) := by
      rw [Int.ceil_le]
      have : ((⌊c⌋₊ * n₂ : ℕ) : ℝ) ≤ ((2 * eC H₂ : ℕ) : ℝ) := by exact_mod_cast hedge
      push_cast at this ⊢
      linarith
    exact h1.trans h2
  -- `J`: a minor of `H₂` in `𝒟` with `v + e` minimum
  obtain ⟨X, instX, J, hJH, ⟨hn0n, hnN, hΦe⟩, hmin⟩ := exists_minimal_minor H₂ P hH₂
  set n : ℕ := Fintype.card X with hndef
  set e : ℕ := eC J with hedef
  have hchoose : e ≤ n.choose 2 := by
    rw [hedef, eC_eq_card]; exact J.card_edgeFinset_le_card_choose_two
  -- `n ≥ n₀ + 1`
  have hn1 : n0 + 1 ≤ n := by
    by_contra hlt
    have hnn : n = n0 := by omega
    have h1 := hΦ.init
    rw [← hnn] at h1
    have : (e : ℤ) ≤ ((n.choose 2 : ℕ) : ℤ) := by exact_mod_cast hchoose
    omega
  -- a smaller minor of `J` with `n - 1` vertices has fewer than `Φ(n-1)` edges
  have hnot : ∀ {Y : Type u} [Fintype Y] (J' : SimpleGraph Y), IsMinor J' J →
      Fintype.card Y = n - 1 → Fintype.card Y + eC J' < n + e → (eC J' : ℤ) < Φ (n - 1) := by
    intro Y _ J' hJ' hY hlt
    by_contra hge
    push Not at hge
    have := hmin J' (hJ'.trans hJH) ⟨by omega, by omega, by rw [hY]; exact hge⟩
    omega
  have hmono : Φ (n - 1) ≤ Φ n := hΦ.mono (n - 1) n (by omega) (by omega) hnN
  have hΦpos : 1 ≤ Φ n := by
    have h1 := hΦ.init
    have h2 := hΦ.mono n0 n le_rfl (by omega) hnN
    omega
  -- `J` has an edge, and deleting it gives `e - 1 < Φ(n)`; so `e = Φ(n)`
  have he1 : 1 ≤ e := by omega
  have heq : (e : ℤ) = Φ n := by
    obtain ⟨d, hd⟩ : ∃ d : Sym2 X, d ∈ J.edgeFinset := by
      have : 0 < J.edgeFinset.card := by rw [← eC_eq_card]; omega
      exact Finset.card_pos.mp this
    induction d using Sym2.ind with
    | h x y =>
      have hadj : J.Adj x y := by simpa using hd
      have h1 := eC_delete_edge J hadj
      by_contra hne
      have hlt : Φ n ≤ ((eC (J.deleteEdges {s(x, y)}) : ℕ) : ℤ) := by
        have : (e : ℤ) = eC (J.deleteEdges {s(x, y)}) + 1 := by rw [hedef, ← h1]; push_cast; ring
        omega
      have := hmin (J.deleteEdges {s(x, y)}) ((isMinor_of_le (J.deleteEdges_le _)).trans hJH)
        ⟨hn0n, hnN, hlt⟩
      omega
  -- deleting a vertex `x`: `deg(x) > D(n)`
  have hdeg : ∀ x, Dfn Φ n < J.degree x := by
    intro x
    have h1 := eC_delete_vertex J x
    have hZ := hnot (J.induce (({x} : Set X)ᶜ)) (isMinor_induce J _)
      (card_compl_singleton x) (by rw [card_compl_singleton]; omega)
    unfold Dfn
    have : ((eC (J.induce (({x} : Set X)ᶜ)) : ℕ) : ℤ) + J.degree x = e := by exact_mod_cast h1
    omega
  -- contracting an edge `xw`: `tr(xw) ≥ D(n)`
  have hcontr : ∀ x w, J.Adj x w → Dfn Φ n ≤ tr J x w := by
    intro x w hxw
    have hC := hnot (contract J x w) (isMinor_contract J hxw) (card_compl_singleton w)
      (by
        have := (isMinor_contract J hxw).eC_le
        rw [card_compl_singleton]; omega)
    have hle := eC_contract_ge J hxw
    have hle' : (e : ℤ) ≤ eC (contract J x w) + 1 + tr J x w := by exact_mod_cast hle
    unfold Dfn
    omega
  -- a vertex `u` of minimum degree, and `G₀ = J[N(u)]`
  have hn0' : 0 < n := by omega
  have hne : Nonempty X := Fintype.card_pos_iff.mp hn0'
  obtain ⟨u, -, hu⟩ := Finset.exists_min_image Finset.univ (fun x => J.degree x)
    Finset.univ_nonempty
  have hdu : J.degree u * n ≤ 2 * e := min_degree_mul_le J _ (fun w => hu w (Finset.mem_univ _))
  refine ⟨X, instX, inferInstance, J, inferInstance, u, hJH, hn1, hnN, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← heq]; exact_mod_cast hchoose
  · rw [card_neighborSet]
    have := hdeg u
    unfold Dfn at this
    omega
  · -- `v(G₀) ≤ V(n)`
    rw [card_neighborSet]
    unfold Vfn
    rw [Int.le_floor]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0'
    rw [le_div_iff₀ hnR]
    have h1 : ((J.degree u * n : ℕ) : ℝ) ≤ ((2 * e : ℕ) : ℝ) := by exact_mod_cast hdu
    have heqR : ((e : ℤ) : ℝ) = ((Φ n : ℤ) : ℝ) := by rw [heq]
    push_cast at h1 heqR ⊢
    linarith
  · intro w
    rw [degree_induce_neighborSet]
    exact hcontr u w w.2
  · intro s hs hK
    exact (lemma_apex J s hs u hK).of_isMinor hJH

end KtMinor45
