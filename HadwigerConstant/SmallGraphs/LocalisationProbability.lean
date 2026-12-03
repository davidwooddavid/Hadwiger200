import HadwigerConstant.SmallGraphs.LocalisationBlowup
import HadwigerConstant.Probability.RandomSets

/-!
# A fixed connected leaf with large expected fractional chromatic number

This is the probabilistic half of paper `sg:localisation`. The actual finite
decomposition is fixed before the random surviving set is drawn. One event
is tested for every separator and every leaf, with multiplicities retained.
The positive-mass simultaneous outcome feeds the checked blow-up contradiction.
-/

namespace HadwigerConstant.SmallGraphs

open Graph Probability
open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
/-- An induced graph has fractional chromatic number at most the number
of its actual vertices, including the empty induced graph. -/
theorem fractional_induce_le_card (G : SimpleGraph V) (X : Finset V) :
    fractionalChromaticNumber (G.induce (X : Set V)) ≤ (X.card : ℝ) := by
  have h := fractionalChromaticNumber_le_card (G.induce (X : Set V))
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
  exact h

/-- The full fixed-host conclusion of `sg:localisation` from its stated
survival estimate and two already proved concentration tails.
All parameters and probability bounds are explicit. Nguyen extraction is
the sole external graph-theorem proposition input. -/
theorem localisation_of_concentration (hNguyen : NguyenExtraction.{u})
    (G : SimpleGraph V) (P : PMF (Finset V)) (k : ℕ)
    (r θ ξ τ δ π ε : ℝ) (hr : 0 < r) (hδ : 0 < δ) (hπ : 0 ≤ π) (hε : 0 ≤ ε)
    (hsurvival : ∀ v, (P.toOuterMeasure {W | v ∈ W}).toReal ≤ π)
    (hkp : (k : ℝ) * π ≤ θ * r) (hθξ : θ < ξ)
    (hthreshold : (49 / 16 : ℝ) * (θ + δ) < τ)
    (hgap : ξ + 4 * δ < τ - 2 * θ)
    (hsize : ∀ X : Finset V,
      (P.toOuterMeasure {W | δ * r ≤ |((X ∩ W).card : ℝ) -
        expect P (fun W => ((X ∩ W).card : ℝ))|}).toReal ≤ ε)
    (hfractional : ∀ X : Finset V,
      (P.toOuterMeasure {W | δ * r ≤ |fractionalChromaticNumber (G.induce ((X ∩ W : Finset V) : Set V)) -
        expect P (fun W => fractionalChromaticNumber (G.induce ((X ∩ W : Finset V) : Set V)))|}).toReal ≤ ε)
    (hbudget : (2 * (Fintype.card V : ℝ) ^ 2 + 1) * ε < 1)
    (hwhole : ∀ W ∈ P.support, τ * r < fractionalChromaticNumber (G.induce (W : Set V))) :
    ∃ H : Finset V, VertexConnected (G.induce (H : Set V)) k ∧
      ξ * r < expect P (fun W => fractionalChromaticNumber (G.induce ((H ∩ W : Finset V) : Set V))) := by
  by_contra hn
  have hmeans (H : Finset V) (hH : VertexConnected (G.induce (H : Set V)) k) :
      expect P (fun W => fractionalChromaticNumber (G.induce ((H ∩ W : Finset V) : Set V))) ≤ ξ * r := by
    exact le_of_not_gt (fun h => hn ⟨H, hH, h⟩)
  have hθ : 0 ≤ θ := by
    have hkπ : 0 ≤ (k : ℝ) * π := by positivity
    nlinarith
  have hcardMean (X : Finset V) (hX : X.card ≤ k) :
      expect P (fun W => ((X ∩ W).card : ℝ)) ≤ θ * r := by
    apply (expect_card_inter_le P X π (fun v _ => hsurvival v)).trans
    have hXreal : (X.card : ℝ) ≤ k := by exact_mod_cast hX
    exact (mul_le_mul_of_nonneg_right hXreal hπ).trans hkp
  have hcardFailure (X : Finset V) (hX : X.card ≤ k) :
      (P.toOuterMeasure {W | ¬ ((X ∩ W).card : ℝ) < (θ + δ) * r}).toReal ≤ ε := by
    rw [add_mul]
    exact (upper_tail_le_centered_tail P (fun W => ((X ∩ W).card : ℝ)) (θ * r) (δ * r)
      (hcardMean X hX)).trans (hsize X)
  have hfracFailure (X : Finset V) (hX : VertexConnected (G.induce (X : Set V)) k) :
      (P.toOuterMeasure {W | ¬ fractionalChromaticNumber (G.induce ((X ∩ W : Finset V) : Set V)) <
        (ξ + δ) * r}).toReal ≤ ε := by
    rw [add_mul]
    exact (upper_tail_le_centered_tail P
      (fun W => fractionalChromaticNumber (G.induce ((X ∩ W : Finset V) : Set V)))
      (ξ * r) (δ * r) (hmeans X hX)).trans (hfractional X)
  obtain ⟨D⟩ := SeparationDecomposition.exists_decomposition G k Finset.univ
  let Tests := Fin D.separatorSets.length ⊕ Fin D.leafSets.length
  let good : Tests → Finset V → Prop := fun i W =>
    match i with
    | .inl s => ((D.separatorSets.get s ∩ W).card : ℝ) < (θ + δ) * r
    | .inr l => if (D.leafSets.get l).card ≤ k then
        ((D.leafSets.get l ∩ W).card : ℝ) < (θ + δ) * r
      else fractionalChromaticNumber (G.induce ((D.leafSets.get l ∩ W : Finset V) : Set V)) < (ξ + δ) * r
  have hfailure (i : Tests) : (P.toOuterMeasure {W | ¬ good i W}).toReal ≤ ε := by
    cases i with
    | inl s =>
        exact hcardFailure _ (D.separator_small _ (List.get_mem _ _)).le
    | inr l =>
        by_cases hsmall : (D.leafSets.get l).card ≤ k
        · simpa only [good, if_pos hsmall] using hcardFailure _ hsmall
        · have hconn := (D.leaf_stop _ (List.get_mem _ _)).resolve_left hsmall
          simpa only [good, if_neg hsmall] using hfracFailure _ hconn
  have hcount : (Fintype.card Tests : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ 2 + 1 := by
    have h := D.separator_leaf_length_le (Fintype.card V : ℝ) (by simp)
    simpa only [Tests, Fintype.card_sum, Fintype.card_fin] using h
  have hsum : (∑ i : Tests, (P.toOuterMeasure {W | ¬ good i W}).toReal) < 1 := by
    calc
      _ ≤ ∑ _i : Tests, ε := Finset.sum_le_sum (fun i _ => hfailure i)
      _ = (Fintype.card Tests : ℝ) * ε := by simp
      _ ≤ (2 * (Fintype.card V : ℝ) ^ 2 + 1) * ε := mul_le_mul_of_nonneg_right hcount hε
      _ < 1 := hbudget
  obtain ⟨W, hW, hgood⟩ := exists_support_forall_of_sum_failure_lt_one P good hsum
  apply localisation_blowup_contradiction hNguyen D W
    (a := (θ + δ) * r) (b := (ξ + δ) * r) (c := τ * r)
  · positivity
  · have h := mul_lt_mul_of_pos_right hthreshold hr
    nlinarith
  · have h := mul_lt_mul_of_pos_right hgap hr
    nlinarith
  · exact hwhole W hW
  · intro Z hZ
    obtain ⟨s, rfl⟩ := List.mem_iff_get.mp hZ
    exact hgood (.inl s)
  · intro L hL
    obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hL
    have hg := hgood (.inr l)
    by_cases hsmall : (D.leafSets.get l).card ≤ k
    · have hcard : ((D.leafSets.get l ∩ W).card : ℝ) < (θ + δ) * r := by
        simpa only [good, if_pos hsmall] using hg
      apply (fractional_induce_le_card G _).trans_lt
      apply hcard.trans
      nlinarith
    · simpa only [good, if_neg hsmall] using hg

end

end HadwigerConstant.SmallGraphs
