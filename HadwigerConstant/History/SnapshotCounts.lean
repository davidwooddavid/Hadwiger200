import HadwigerConstant.History.Exceptions

/-!
# The small set formed from all actual snapshot exceptions

The count retains both path families and all snapshots. This proves the
graph-counting implication in `hist:size` from the paper's three finite
ledger bounds. Construction of those ledgers from rounds is separate.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths Deletion Arithmetic.HistoryEstimates
open scoped Classical
universe u
variable {V : Type u} {I J K : Type} [Fintype V] [DecidableEq V]
  [Fintype I] [Fintype J] [Fintype K] (G : SimpleGraph V)

noncomputable def smallSet (X₀ : Finset V) (P : I → GraphPath G) (Q : J → GraphPath G)
    (snapshots : K → Finset V) (t : ℕ) (η : ℝ) : Finset V :=
  X₀ ∪ Finset.univ.biUnion (fun i => exceptional G P (snapshots i) t η ∪ exceptional G Q (snapshots i) t η)

theorem smallSet_card_bound (hNP : NorinPostleStatement.{u})
    (X₀ : Finset V) (P : I → GraphPath G) (Q : J → GraphPath G)
    (hP : Pairwise (fun i j => Disjoint (P i).vertices (P j).vertices))
    (hQ : Pairwise (fun i j => Disjoint (Q i).vertices (Q j).vertices))
    (snapshots : K → Finset V) (t : ℕ) (ht : 3 ≤ t) (hno : ¬ HasCliqueMinor G t)
    (η : ℝ) (hη : 0 < η) :
    ((smallSet G X₀ P Q snapshots t η).card : ℝ) ≤ X₀.card +
      Fintype.card K * incidenceCoefficient t η * ((Fintype.card I + Fintype.card J : ℕ) : ℝ) := by
  have hunion := Finset.card_union_le X₀ (Finset.univ.biUnion
    (fun i => exceptional G P (snapshots i) t η ∪ exceptional G Q (snapshots i) t η))
  have hbi : (Finset.univ.biUnion
      (fun i => exceptional G P (snapshots i) t η ∪ exceptional G Q (snapshots i) t η)).card ≤
      ∑ i : K, (exceptional G P (snapshots i) t η ∪ exceptional G Q (snapshots i) t η).card :=
    Finset.card_biUnion_le
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset K)) =>
    two_family_exceptional_bound G hNP P Q hP hQ (snapshots i) t ht hno η hη)
  have hsum' : (∑ i : K, ((exceptional G P (snapshots i) t η ∪ exceptional G Q (snapshots i) t η).card : ℝ)) ≤
      Fintype.card K * incidenceCoefficient t η * ((Fintype.card I + Fintype.card J : ℕ) : ℝ) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hsum
  have hbi' : (((Finset.univ.biUnion
      (fun i => exceptional G P (snapshots i) t η ∪ exceptional G Q (snapshots i) t η)).card : ℕ) : ℝ) ≤
      ∑ i : K, ((exceptional G P (snapshots i) t η ∪ exceptional G Q (snapshots i) t η).card : ℝ) := by
    exact_mod_cast hbi
  have hunion' : ((smallSet G X₀ P Q snapshots t η).card : ℝ) ≤ X₀.card +
      (((Finset.univ.biUnion
        (fun i => exceptional G P (snapshots i) t η ∪ exceptional G Q (snapshots i) t η)).card : ℕ) : ℝ) := by
    exact_mod_cast hunion
  linarith

theorem smallSet_small (hNP : NorinPostleStatement.{u})
    (X₀ : Finset V) (P : I → GraphPath G) (Q : J → GraphPath G)
    (hP : Pairwise (fun i j => Disjoint (P i).vertices (P j).vertices))
    (hQ : Pairwise (fun i j => Disjoint (Q i).vertices (Q j).vertices))
    (snapshots : K → Finset V) (t : ℕ) (ht : Real.exp 740 ≤ (t : ℝ))
    (hno : ¬ HasCliqueMinor G t)
    (hX₀ : (X₀.card : ℝ) ≤ historyRounds (Real.log t) * (t : ℝ) ^ (53 / 50 : ℝ) +
      (8 * historyRounds (Real.log t) + 3) * t)
    (hpaths : ((Fintype.card I + Fintype.card J : ℕ) : ℝ) ≤
      (3 * historyRounds (Real.log t) + 1) * t)
    (hsnap : (Fintype.card K : ℝ) ≤ 2 * historyRounds (Real.log t) + 1) :
    (1 + incidenceCoefficient t (1 / 1000)) * (smallSet G X₀ P Q snapshots t (1 / 1000)).card ≤
      (t : ℝ) ^ (6 / 5 : ℝ) := by
  have htpos : 0 < (t : ℝ) := (Real.exp_pos _).trans_le ht
  have hlog : 740 ≤ Real.log t := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 740) ht
  have ht3 : 3 ≤ t := by
    have h := Real.add_one_le_exp (740 : ℝ)
    exact_mod_cast (show (3 : ℝ) ≤ t by linarith)
  let R := historyRounds (Real.log t)
  let f := incidenceCoefficient t (1 / 1000)
  have hf : 0 ≤ f := by
    rw [show f = incidenceFactor (Real.log t) from incidenceCoefficient_star t]
    exact (incidence_factor_bound hlog).1
  have hR : 0 ≤ R := (history_rounds_bound hlog).1
  have hcount := smallSet_card_bound G hNP X₀ P Q hP hQ snapshots t ht3 hno (1 / 1000) (by norm_num)
  have hprod : Fintype.card K * f * ((Fintype.card I + Fintype.card J : ℕ) : ℝ) ≤
      (2 * R + 1) * f * ((3 * R + 1) * t) := by
    gcongr
  have hXbound : ((smallSet G X₀ P Q snapshots t (1 / 1000)).card : ℝ) ≤
      R * (t : ℝ) ^ (53 / 50 : ℝ) + (8 * R + 3) * t + (3 * R + 1) * (2 * R + 1) * t * f := by
    change ((smallSet G X₀ P Q snapshots t (1 / 1000)).card : ℝ) ≤
      X₀.card + Fintype.card K * f * ((Fintype.card I + Fintype.card J : ℕ) : ℝ) at hcount
    change (X₀.card : ℝ) ≤ R * (t : ℝ) ^ (53 / 50 : ℝ) + (8 * R + 3) * t at hX₀
    nlinarith only [hcount, hX₀, hprod]
  have hactual := actual_history_budget_rpow hlog
  rw [Real.exp_log htpos, ← incidenceCoefficient_star (t : ℝ)] at hactual
  have hscaled := mul_le_mul_of_nonneg_left hXbound (show 0 ≤ 1 + f by linarith)
  exact hscaled.trans hactual.le

assert_no_sorry smallSet_card_bound
assert_no_sorry smallSet_small
#print axioms smallSet_small
end HadwigerConstant.History
