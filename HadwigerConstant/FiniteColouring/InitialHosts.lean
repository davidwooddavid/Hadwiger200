import HadwigerConstant.FiniteColouring.HostContradiction

/-! # Exact initial hosts for the two finite colouring bounds -/
set_option autoImplicit false
namespace HadwigerConstant.FiniteColouring
open Graph RootedHosts Separation Recursion Arithmetic.Assembly Arithmetic.EntryMargins
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t : ℕ}

theorem list_finite_large (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t) :
    (listChromaticNumber G : ℝ) ≤ listLeadingCoefficient*t+10000*(paperReserveThreshold : ℝ)+2000 := by
  by_contra! hχ
  have htR : (0 : ℝ)<t := (Real.exp_pos _).trans_le ht
  have ht1 : 1 ≤ t := by exact_mod_cast (show (0 : ℝ)<t from htR)
  have hM := list_initial_threshold
  have hReserve : (0 : ℝ) ≤ 10000*(paperReserveThreshold : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hM.le htR.le
  have hEntry : (51+2 : ℝ)*(4*t : ℕ)+1 ≤ listChromaticNumber G := by
    push_cast
    nlinarith
  have hExtract := improved_list_bound G 51 t (4*t) (by norm_num) ht
    (by push_cast;linarith) (by push_cast;linarith) hno
  obtain ⟨F,hF,hχF⟩ := hExtract.whole hEntry
  have hLoss : normalizedLoss (4*t : ℕ) t 51=(t : ℝ)*listInitialHostLoss := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    simpa only [listInitialHostLoss,one_mul] using
      (normalized_loss_scaling (q:=4) (θ:=1) (a:=(t : ℝ)) (σ:=51) (ne_of_gt htR))
  change (listChromaticNumber G : ℝ)-normalizedLoss (4*t : ℕ) t 51 ≤
    (listChromaticNumber (G.induce (F : Set V)) : ℝ) at hχF
  rw [hLoss] at hχF
  have hHostχ : (historyCoefficient+finalCoefficient true)*t+10000*(paperReserveThreshold : ℝ)+2000 ≤
      (colourKind true).value (G.induce (F : Set V)) := by
    change (historyCoefficient+listFinalCoefficient)*t+10000*(paperReserveThreshold : ℝ)+2000 ≤
      (listChromaticNumber (G.induce (F : Set V)) : ℝ)
    dsimp [listLeadingCoefficient] at hχ
    nlinarith
  exact no_large_final_host hF ht (noCliqueMinor_induce G (F : Set V) hno) hHostχ

theorem ordinary_finite_large (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t) :
    (chromaticNumberNat G : ℝ) ≤ ordinaryLeadingCoefficient*t+10000*(paperReserveThreshold : ℝ)+2000 := by
  by_contra! hχ
  let B : ℝ := ordinaryLeadingCoefficient*t+10000*(paperReserveThreshold : ℝ)+2000
  let R : ℕ := ⌊B⌋₊+1
  have htR : (0 : ℝ)<t := (Real.exp_pos _).trans_le ht
  have ht1 : 1 ≤ t := by exact_mod_cast (show (0 : ℝ)<t from htR)
  have hM : (100 : ℝ)<ordinaryLeadingCoefficient := by rw [ordinary_leading_exact];norm_num
  have hReserve : (0 : ℝ) ≤ 10000*(paperReserveThreshold : ℝ) := by positivity
  have hB : 0 ≤ B := by dsimp [B];positivity
  have hR : B<(R : ℝ) := by simpa only [R,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one B
  have hRG : R ≤ chromaticNumberNat G := by
    have hf : ⌊B⌋₊<chromaticNumberNat G := (Nat.floor_lt hB).2 hχ
    dsimp [R]
    omega
  have hRt : 100*t ≤ R := by
    have hm := mul_le_mul_of_nonneg_right hM.le htR.le
    have hr : (100 : ℝ)*t ≤ R := by dsimp [B] at hR;linarith
    exact_mod_cast hr
  have hR2 : 2 ≤ R := by omega
  obtain ⟨Q,hQ⟩ := exists_chromatic_minimal_minor G R hRG
  have hCritical := CriticalConnectivity.criticalConnectivityStatement Q.Vertex Q.graph R hR2 hQ.contractionCritical
  have hConn : VertexConnected Q.graph (4*t) := hCritical.mono _ (by omega)
  have hHostχ : (historyCoefficient+finalCoefficient false)*t+10000*(paperReserveThreshold : ℝ)+2000 ≤
      (colourKind false).value Q.graph := by
    change (historyCoefficient+ordinaryFinalCoefficient)*t+10000*(paperReserveThreshold : ℝ)+2000 ≤
      (chromaticNumberNat Q.graph : ℝ)
    rw [hQ.1]
    exact hR.le
  exact no_large_final_host hConn ht (fun h => hno (Q.model.hasCliqueMinor h)) hHostχ

assert_no_sorry list_finite_large
assert_no_sorry ordinary_finite_large
#print axioms ordinary_finite_large
end HadwigerConstant.FiniteColouring
