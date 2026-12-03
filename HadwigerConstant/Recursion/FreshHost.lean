import HadwigerConstant.Recursion.Statement
import HadwigerConstant.Separation.OrdinaryExtraction

/-! # Constructing the fresh induced host after attachment-path deletion -/
set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Graph Separation Arithmetic.Assembly Arithmetic.EntryMargins
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

def initialConnectivity (listCase : Bool) (a : ℕ) : ℕ := if listCase then 4*a else a
noncomputable def initialExtractionLoss (listCase : Bool) : ℝ := if listCase then 10 else 2

theorem fresh_induced_host (listCase : Bool) {a : ℕ} (ha : 1 ≤ a)
    (D : Finset V)
    (hχ : recursiveCoefficient listCase*a+10000*(paperReserveThreshold : ℝ) ≤
      (colourKind listCase).value (G.induce ((Dᶜ : Finset V) : Set V))) :
    ∃ F : Finset V, Disjoint F D ∧
      VertexConnected (G.induce (F : Set V)) (initialConnectivity listCase a) ∧
      (recursiveCoefficient listCase-initialExtractionLoss listCase)*a+10000*(paperReserveThreshold : ℝ) ≤
        (colourKind listCase).value (G.induce (F : Set V)) := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hReserve : (0 : ℝ) ≤ 10000*(paperReserveThreshold : ℝ) := by positivity
  cases listCase with
  | false =>
    simp only [colourKind,Bool.false_eq_true,if_false,ColouringKind.value] at hχ
    have hC : (280 : ℝ) ≤ recursiveCoefficient false := by
      norm_num [recursiveCoefficient,ordinaryRecursiveCoefficient]
    have hmul := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg a)
    have hEntry : (4 : ℝ)*a+1 ≤ chromaticNumberNat (G.induce ((Dᶜ : Finset V) : Set V)) := by
      change recursiveCoefficient false*a+10000*(paperReserveThreshold : ℝ) ≤
        (chromaticNumberNat (G.induce ((Dᶜ : Finset V) : Set V)) : ℝ) at hχ
      linarith
    obtain ⟨F,hFD,hF,hχF⟩ := (ordinary_bound G a ha).after_deletion D hEntry
    refine ⟨F,hFD,hF,?_⟩
    change (recursiveCoefficient false-2)*a+10000*(paperReserveThreshold : ℝ) ≤
      (chromaticNumberNat (G.induce (F : Set V)) : ℝ)
    change (chromaticNumberNat (G.induce ((Dᶜ : Finset V) : Set V)) : ℝ)-2*a ≤
      (chromaticNumberNat (G.induce (F : Set V)) : ℝ) at hχF
    nlinarith
  | true =>
    simp only [colourKind,if_true,ColouringKind.value] at hχ
    have hC : (280 : ℝ) ≤ recursiveCoefficient true := by
      norm_num [recursiveCoefficient,listRecursiveCoefficient]
    have hmul := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg a)
    have hEntry : (4 : ℝ)*(4*a)+1 ≤ listChromaticNumber (G.induce ((Dᶜ : Finset V) : Set V)) := by
      change recursiveCoefficient true*a+10000*(paperReserveThreshold : ℝ) ≤
        (listChromaticNumber (G.induce ((Dᶜ : Finset V) : Set V)) : ℝ) at hχ
      linarith
    have hak : 1 ≤ 4*a := by omega
    obtain ⟨F,hFD,hF,hχF⟩ := (basic_list_bound G (4*a) hak).after_deletion D (by
      simpa only [Nat.cast_mul,Nat.cast_ofNat,ColouringKind.value] using hEntry)
    refine ⟨F,hFD,hF,?_⟩
    change (recursiveCoefficient true-10)*a+10000*(paperReserveThreshold : ℝ) ≤
      (listChromaticNumber (G.induce (F : Set V)) : ℝ)
    change (listChromaticNumber (G.induce ((Dᶜ : Finset V) : Set V)) : ℝ)-5*((4*a : ℕ) : ℝ)/2 ≤
      (listChromaticNumber (G.induce (F : Set V)) : ℝ) at hχF
    norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hχF
    nlinarith

/-- The colouring lower bound forces more than4a actual fresh vertices,
including in the ordinary case where connectivity alone is only a. -/
lemma fresh_order {W : Type u} [Fintype W] (H : SimpleGraph W) (listCase : Bool)
    {a : ℕ} (ha : 1 ≤ a)
    (hχ : (recursiveCoefficient listCase-initialExtractionLoss listCase)*a+
      10000*(paperReserveThreshold : ℝ) ≤ (colourKind listCase).value H) :
    4*a < Fintype.card W := by
  have hC : (5 : ℝ) < recursiveCoefficient listCase-initialExtractionLoss listCase := by
    cases listCase <;> norm_num [recursiveCoefficient,ordinaryRecursiveCoefficient,
      listRecursiveCoefficient,initialExtractionLoss]
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hmul := mul_lt_mul_of_pos_right hC (show (0 : ℝ)<a by linarith)
  have hReserve : (0 : ℝ) ≤ 10000*(paperReserveThreshold : ℝ) := by positivity
  have hv := ((colourKind listCase).value_le_list H).trans (listChromaticNumber_le_card H)
  have hvR : ((colourKind listCase).value H : ℝ) ≤ Fintype.card W := by
    simpa only [Nat.card_eq_fintype_card] using (show ((colourKind listCase).value H : ℝ) ≤ Nat.card W by exact_mod_cast hv)
  exact_mod_cast (show (4 : ℝ)*a < Fintype.card W by nlinarith)

assert_no_sorry fresh_induced_host
#print axioms fresh_induced_host
end HadwigerConstant.Recursion
