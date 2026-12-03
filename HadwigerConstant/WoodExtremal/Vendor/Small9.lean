import HadwigerConstant.WoodExtremal.Vendor.Runs
import HadwigerConstant.WoodExtremal.Vendor.LogBounds

/-!
# Lemma 9: soundness of the certificate checks

For a fixed `t` with `4 ≤ t ≤ 400`, the data consist of an integer `f ≥ t - 2`, a list of
certificates `(V, D', runs)`, a table `D*(V)` for `0 ≤ V ≤ f` and a table of the increments
`D(n) = Φ(n) - Φ(n-1)` for `t - 1 ≤ n ≤ 2f`, with `Φ(t-2) = C(t-2, 2) + 1`.  The kernel checks
that every certificate is valid (so `(V, D')` is certified for `t`), that every pair `(V, D*(V))` is
certified (`D*(V) ≥ V`, or it is covered by a certificate, using the monotonicity of certified
pairs), and that `Φ` satisfies condition (1) for `c = f` and `D(n) ≥ D*(V(n))` whenever
`Φ(n) ≤ C(n, 2)`.  Then `Φ` is a density function for `f` and `t - 2`, and Lemma 8 applies.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

open Finset

universe u

/-! ## Certificates -/

lemma digs_succ (n x : ℕ) :
    digs (n + 1) x = if x = 0 then [] else x % 8192 :: digs n (x / 8192) := rfl

lemma certOK_sound (t x : ℕ) (ht : 4 ≤ t) (h : certOK t x = true) :
    Certified t (cV x) (cD x) := by
  unfold certOK at h
  rw [show (200 : ℕ) = 199 + 1 from rfl, digs_succ] at h
  by_cases hx : x = 0
  · simp [hx] at h
  rw [if_neg hx, show (199 : ℕ) = 198 + 1 from rfl, digs_succ] at h
  by_cases hx2 : x / 8192 = 0
  · simp [hx2] at h
  rw [if_neg hx2] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hVD, hruns⟩ := h
  have hadm := runsOK_sound t _ _ ht _ hruns
  have hcast : (((2 * (x / 8192 % 8192) + 1 - x % 8192 : ℕ)) : ℤ) =
      2 * ((cD x : ℕ) : ℤ) - ((cV x : ℕ) : ℤ) + 1 := by
    unfold cV cD; push_cast [Nat.cast_sub hVD]; ring
  rw [hcast] at hadm
  exact Or.inr ⟨_, le_rfl, _, _, hadm⟩

/-- Soundness of `dsScan`: every pair `(V, D*(V))` in the range is certified. -/
lemma dsScan_sound (t : ℕ) (ht : 4 ≤ t) (DS : ℕ) (certs : List ℕ)
    (hc : ∀ x ∈ certs, certOK t x = true) :
    ∀ (fuel cnt V : ℕ) (pr : Option ℕ) (rest : List ℕ),
    (∀ x, pr = some x → x ∈ certs) → (∀ x ∈ rest, x ∈ certs) →
    dsScan DS cnt fuel V pr rest = true →
    ∀ V', V ≤ V' → V' < V + cnt → Certified t V' (dig DS V') := by
  have hcov : ∀ (c : Option ℕ) (V D : ℕ), (∀ x, c = some x → x ∈ certs) → covers c V D = true →
      Certified t V D := by
    intro c V D hmem h
    cases c with
    | none => simp [covers] at h
    | some x =>
      have hcert := certOK_sound t x ht (hc x (hmem x rfl))
      simp only [covers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      have := hcert.cover (V := (V : ℤ)) (D := (D : ℤ)) (by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        · right; refine ⟨by exact_mod_cast h1, ?_⟩
          have : ((cD x + (V - cV x) : ℕ) : ℤ) ≤ D := by exact_mod_cast h2
          push_cast [Nat.cast_sub h1] at this; linarith)
      exact this
  intro fuel
  induction fuel with
  | zero =>
    intro cnt V pr rest hpr hrest h V' h1 h2
    cases cnt with
    | zero => omega
    | succ cnt => simp [dsScan] at h
  | succ fuel ih =>
    intro cnt V pr rest hpr hrest h V' h1 h2
    cases cnt with
    | zero => omega
    | succ cnt =>
      cases rest with
      | cons c rs =>
        simp only [dsScan] at h
        split_ifs at h with hcV
        · exact ih (cnt + 1) V (some c) rs (fun x hx => by cases hx; exact hrest c (by simp))
            (fun x hx => hrest x (by simp [hx])) h V' h1 h2
        · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
          obtain ⟨hV, hnext⟩ := h
          by_cases hVV : V' = V
          · subst hVV
            rcases hV with (hV | hV) | hV
            · exact Or.inl (by exact_mod_cast hV)
            · exact hcov pr _ _ hpr hV
            · exact hcov (some c) _ _ (fun x hx => by cases hx; exact hrest c (by simp)) hV
          · exact ih cnt (V + 1) pr (c :: rs) hpr hrest hnext V' (by omega) (by omega)
      | nil =>
        simp only [dsScan, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        obtain ⟨hV, hnext⟩ := h
        by_cases hVV : V' = V
        · subst hVV
          rcases hV with hV | hV
          · exact Or.inl (by exact_mod_cast hV)
          · exact hcov pr _ _ hpr hV
        · exact ih cnt (V + 1) pr [] hpr hrest hnext V' (by omega) (by omega)

/-! ## The density function -/

/-- `Φ(n)`: `Φ(n) = Φ₀` for `n < n₁`, and `Φ(n) = Φ(n-1) + dig DT (n - n₁)` for `n ≥ n₁`. -/
def phiT (DT n1 Φ0 : ℕ) : ℕ → ℕ
  | 0 => Φ0
  | n + 1 => if n + 1 < n1 then Φ0 else phiT DT n1 Φ0 n + dig DT (n + 1 - n1)

lemma phiT_succ (DT n1 Φ0 n : ℕ) (hn : n1 ≤ n + 1) :
    phiT DT n1 Φ0 (n + 1) = phiT DT n1 Φ0 n + dig DT (n + 1 - n1) := by
  rw [phiT, if_neg (by omega)]

lemma phiT_lt (DT n1 Φ0 n : ℕ) (hn : n < n1) : phiT DT n1 Φ0 n = Φ0 := by
  cases n with
  | zero => rfl
  | succ n => rw [phiT, if_pos hn]

lemma phiT_mono (DT n1 Φ0 : ℕ) {n m : ℕ} (h : n ≤ m) : phiT DT n1 Φ0 n ≤ phiT DT n1 Φ0 m := by
  induction m with
  | zero => rw [Nat.le_zero.mp h]
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · have := ih (by omega)
      by_cases h2 : n1 ≤ m + 1
      · rw [phiT_succ DT n1 Φ0 m h2]; omega
      · rw [phiT_lt DT n1 Φ0 (m + 1) (by omega), phiT_lt DT n1 Φ0 n (by omega)]
    · rw [show n = m + 1 by omega]

/-- Soundness of `phiScan`. -/
lemma phiScan_sound (DT DS f n1 Φ0 : ℕ) (hn1 : 1 ≤ n1) :
    ∀ (cnt n : ℕ), n1 ≤ n → phiScan DT DS f n1 cnt n (phiT DT n1 Φ0 (n - 1)) = true →
    ∀ m, n ≤ m → m < n + cnt →
      (f + 1 ≤ m → 2 * phiT DT n1 Φ0 m ≤ m * f + 1) ∧
      (ch2 m < phiT DT n1 Φ0 m ∨ dig DS (2 * phiT DT n1 Φ0 m / m) ≤ dig DT (m - n1)) := by
  intro cnt
  induction cnt with
  | zero => intro n _ _ m h1 h2; omega
  | succ cnt ih =>
    intro n hn h m h1 h2
    have hstep : phiT DT n1 Φ0 n = phiT DT n1 Φ0 (n - 1) + dig DT (n - n1) := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [phiT_succ DT n1 Φ0 n' hn]; simp
    simp only [phiScan, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc1, hc2⟩, hrest⟩ := h
    by_cases hm : m = n
    · subst hm
      rw [hstep]
      exact ⟨hc1, hc2⟩
    · rw [← hstep] at hrest
      exact ih (n + 1) (by omega) (by simpa using hrest) m (by omega) (by omega)

/-! ## The range `4 ≤ t ≤ 400`, one value of `t` -/

lemma ch2_eq (n : ℕ) : ch2 n = n.choose 2 := by
  unfold ch2; rw [Nat.choose_two_right]

lemma Ntop_nat (f : ℕ) : Ntop (f : ℝ) = 2 * f := by
  unfold Ntop
  have : (2 * (f : ℝ) + 1) = ((2 * f + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [this, Nat.ceil_natCast]; omega

/-- **Lemma 9 for one value of `t`**, from data that pass the checks. -/
theorem lemma_small_of_data (t f : ℕ) (certs : List ℕ) (DS DT fuel : ℕ) (ht : 4 ≤ t)
    (htf : t - 2 ≤ f)
    (h1 : certs.all (certOK t) = true) (h2 : dsScan DS (f + 1) fuel 0 none certs = true)
    (h3 : phiScan DT DS f (t - 1) (2 * f - (t - 2)) (t - 1) ((t - 2) * (t - 3) / 2 + 1) = true)
    {X : Type u} [Fintype X] (G : SimpleGraph X) (hd : (f : ℝ) ≤ density G) :
    HasKMinor G t := by
  classical
  have hc : ∀ x ∈ certs, certOK t x = true := by simpa using h1
  set Φ0 := (t - 2) * (t - 3) / 2 + 1 with hΦ0
  set Φn : ℕ → ℕ := phiT DT (t - 1) Φ0 with hΦn
  have hDS := dsScan_sound t ht DS certs hc fuel (f + 1) 0 none certs (by simp) (fun x hx => hx) h2
  have hphi := phiScan_sound DT DS f (t - 1) Φ0 (by omega) (2 * f - (t - 2)) (t - 1) le_rfl
    (by rw [phiT_lt DT (t - 1) Φ0 (t - 1 - 1) (by omega)]; exact h3)
  have hf0 : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by omega)
  have hfl : ⌊(f : ℝ)⌋₊ = f := Nat.floor_natCast f
  have hN := Ntop_nat f
  let Φ : ℕ → ℤ := fun n => (Φn n : ℤ)
  have hΦ0' : Φn (t - 2) = Φ0 := phiT_lt DT (t - 1) Φ0 (t - 2) (by omega)
  have hdens : IsDensityFn (f : ℝ) (t - 2) Φ := by
    refine ⟨?_, ?_, ?_⟩
    · intro n m h1 h2 h3
      show (Φn n : ℤ) ≤ (Φn m : ℤ)
      exact_mod_cast phiT_mono DT (t - 1) Φ0 h2
    · show (((t - 2).choose 2 : ℕ) : ℤ) < (Φn (t - 2) : ℤ)
      rw [hΦ0', ← ch2_eq]
      unfold ch2
      have : (t - 2) * (t - 2 - 1) = (t - 2) * (t - 3) := by congr 1
      rw [this]
      exact_mod_cast Nat.lt_succ_self _
    · intro n hn1 hn2
      rw [hfl] at hn1
      rw [hN] at hn2
      have := (hphi n (by omega) (by omega)).1 (by omega)
      show (Φn n : ℤ) ≤ ⌈((n : ℝ) * (⌊(f : ℝ)⌋₊ : ℕ)) / 2⌉
      rw [hfl]
      rw [Int.le_ceil_iff]
      have h' : ((2 * Φn n : ℕ) : ℝ) ≤ ((n * f + 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h' ⊢
      linarith
  refine lemma_assembly t ht (f : ℝ) hf0 (t - 2) (by omega) (by rw [hfl]; omega) Φ hdens ?_ G hd
  intro n hn1 hn2 hn3
  rw [hN] at hn2
  obtain ⟨hc1, hc2⟩ := hphi n (by omega) (by omega)
  have hn3' : Φn n ≤ n.choose 2 := by
    have : (Φn n : ℤ) ≤ ((n.choose 2 : ℕ) : ℤ) := hn3
    exact_mod_cast this
  have hnotC : ¬ ch2 n < Φn n := by
    rw [ch2_eq]; omega
  have hD : dig DS (2 * Φn n / n) ≤ dig DT (n - (t - 1)) := hc2.resolve_left hnotC
  -- `V(n) = ⌊2Φ(n)/n⌋ ≤ f`
  have hn0 : 0 < n := by omega
  have hV : Vfn Φ n = ((2 * Φn n / n : ℕ) : ℤ) := by
    unfold Vfn
    have : (2 * ((Φn n : ℤ) : ℝ)) / (n : ℝ) = ((2 * Φn n : ℕ) : ℝ) / ((n : ℕ) : ℝ) := by push_cast; ring
    rw [this, Int.floor_div_natCast, Int.floor_natCast]
    push_cast; ring
  have hDn : Dfn Φ n = (dig DT (n - (t - 1)) : ℤ) := by
    unfold Dfn
    have := phiT_succ DT (t - 1) Φ0 (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at this
    show (Φn n : ℤ) - (Φn (n - 1) : ℤ) = _
    rw [hΦn, this]; push_cast; ring
  have hVf : 2 * Φn n / n ≤ f := by
    by_cases hnf : f + 1 ≤ n
    · have h : 2 * Φn n ≤ n * f + 1 := hc1 hnf
      have h' : 2 * Φn n < (f + 1) * n := lt_of_le_of_lt h (by nlinarith)
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hn0).mpr h')
    · have h3 : Φn n ≤ n.choose 2 := hn3'
      have h4 : 2 * n.choose 2 = n * (n - 1) := by
        rw [← ch2_eq]; unfold ch2; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have : 2 * Φn n ≤ n * (n - 1) := by omega
      have : 2 * Φn n / n ≤ n - 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hn0]; nlinarith
      omega
  have hcert := hDS (2 * Φn n / n) (Nat.zero_le _) (by rw [zero_add]; exact Nat.lt_succ_of_le hVf)
  rw [hV, hDn]
  exact hcert.mono le_rfl (by exact_mod_cast hD)

end KtMinor45

namespace KtMinor45

/-- The check `f ≤ 4.5 t √(log t)`, with a rational lower bound for `log t`. -/
def fchk (t f : ℕ) : Bool := decide (4 * (f : ℚ) ^ 2 ≤ 81 * (t : ℚ) ^ 2 * logLo t)

lemma fbound_of_fchk (t f : ℕ) (ht : 1 ≤ t) (h : fchk t f = true) :
    (f : ℝ) ≤ 4.5 * t * √(Real.log t) := by
  unfold fchk at h
  rw [decide_eq_true_eq] at h
  have hl := (log_sound (t : ℚ) (by exact_mod_cast ht)).1
  have h' : ((4 * (f : ℚ) ^ 2 : ℚ) : ℝ) ≤ ((81 * (t : ℚ) ^ 2 * logLo t : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h' hl
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast ht)
  have h2 : (2 * (f : ℝ)) ^ 2 ≤ (9 * t * √(Real.log t)) ^ 2 := by
    rw [mul_pow (9 * (t : ℝ)), Real.sq_sqrt hlog0]
    have : (0 : ℝ) ≤ 81 * (t : ℝ) ^ 2 := by positivity
    nlinarith
  have h3 : 2 * (f : ℝ) ≤ 9 * t * √(Real.log t) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp h2
  linarith

end KtMinor45
