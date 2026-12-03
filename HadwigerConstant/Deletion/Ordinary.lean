import HadwigerConstant.Deletion.Strong
import HadwigerConstant.Graph.RealParameters

/-!
# Ordinary colouring of the deleted set from one palette

This is paper Corollary `del:ordinary` (6.8), conditional on the same
explicit Norin--Postle and small-graph inputs as6.7. The actual largest
core and peeling construction colour the entire deleted set from one
palette. The remaining graph uses a disjoint palette.
-/

set_option autoImplicit false
namespace HadwigerConstant.Deletion
open Graph Extraction Arithmetic.SmallGraphCoefficient
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem colorable_of_complement (G : SimpleGraph V) (D : Finset V) (a b : ℕ)
    (hD : (G.induce (D : Set V)).Colorable a)
    (hR : (G.induce ((Dᶜ : Finset V) : Set V)).Colorable b) : G.Colorable (a + b) := by
  obtain ⟨cD⟩ := hD
  obtain ⟨cR⟩ := hR
  let f (x : V) : Fin a ⊕ Fin b :=
    if hx : x ∈ D then .inl (cD ⟨x, hx⟩) else .inr (cR ⟨x, Finset.mem_compl.mpr hx⟩)
  have hf : G.Coloring (Fin a ⊕ Fin b) := SimpleGraph.Coloring.mk f (by
    intro x y hxy heq
    by_cases hx : x ∈ D
    · by_cases hy : y ∈ D
      · apply cD.valid (show (G.induce (D : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
        exact Sum.inl_injective (by simpa only [f, dif_pos hx, dif_pos hy] using heq)
      · simp only [f, dif_pos hx, dif_neg hy, reduceCtorEq] at heq
    · by_cases hy : y ∈ D
      · simp only [f, dif_neg hx, dif_pos hy, reduceCtorEq] at heq
      · apply cR.valid (show (G.induce ((Dᶜ : Finset V) : Set V)).Adj
          ⟨x, Finset.mem_compl.mpr hx⟩ ⟨y, Finset.mem_compl.mpr hy⟩ from hxy)
        exact Sum.inr_injective (by simpa only [f, dif_neg hx, dif_neg hy] using heq))
  simpa only [Fintype.card_sum, Fintype.card_fin] using hf.colorable

theorem ordinary_deletion (hNP : NorinPostleStatement.{u}) (hSmall : SmallGraphChoosableStatement.{u})
    (G : SimpleGraph V) (t : ℕ) (ht : Real.exp 740 ≤ (t : ℝ))
    (hno : ¬ HasCliqueMinor G t) (X Y : Finset V) (hXY : Disjoint X Y) (dY lam : ℝ)
    (_hdY : 0 ≤ dY) (hlam : smallGraphL ≤ lam)
    (hthreshold : 2 * dY + 1 + 1 / 1000 + 1 / 10000 ≤ lam)
    (hsize : (1 + incidenceCoefficient t (1 / 1000)) * X.card ≤ (t : ℝ) ^ (6 / 5 : ℝ))
    (hdensity : ∀ Q ⊆ Y, (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ dY * (t : ℝ) * Q.card) :
    chromaticNumberNat (G.induce ((X ∪ Y : Finset V) : Set V)) ≤ ⌈lam * (t : ℝ)⌉₊ ∧
      (chromaticNumberNat G : ℝ) - ⌈lam * (t : ℝ)⌉₊ ≤
        (chromaticNumberNat (G.induce (((X ∪ Y)ᶜ : Finset V) : Set V)) : ℝ) := by
  have htpos : 0 < (t : ℝ) := (Real.exp_pos _).trans_le ht
  have ht3 : 3 ≤ t := by
    have hexp := Real.add_one_le_exp (740 : ℝ)
    exact_mod_cast (show (3 : ℝ) ≤ t by linarith)
  let Q := largestCore G X Y ((lam - 1 / 10000) * t)
  let Z := X ∪ Q
  let Y' := Y \ Q
  have hQ : IsCore G X Y ((lam - 1 / 10000) * t) Q := largestCore_isCore G X Y _
  have hZY : Disjoint Z Y' := by
    apply Finset.disjoint_left.mpr
    intro v hvZ hvY
    obtain ⟨hvY, hvQ⟩ := Finset.mem_sdiff.mp hvY
    rcases Finset.mem_union.mp hvZ with hvX | hvQ'
    · exact Finset.disjoint_left.mp hXY hvX hvY
    · exact hvQ hvQ'
  have hcover : Z ∪ Y' = X ∪ Y := by
    dsimp only [Z, Y']
    rw [Finset.union_assoc, Finset.union_sdiff_of_subset hQ.1]
  have hZ : (Z.card : ℝ) ≤ (t : ℝ) ^ (6 / 5 : ℝ) :=
    largestCore_enlarged_bound hNP G t ht3 hno X Y hXY dY lam _ hthreshold hdensity hsize
  let U := ⌈lam * (t : ℝ)⌉₊
  have hU : lam * (t : ℝ) ≤ (U : ℝ) := Nat.le_ceil _
  have hUpos : 0 < U := by
    have hLpos : 0 < smallGraphL := by norm_num [smallGraphL]
    have hp : 0 < lam * (t : ℝ) := mul_pos (hLpos.trans_le hlam) htpos
    have hone : 1 ≤ U := Nat.one_le_ceil_iff.mpr hp
    omega
  have hsmall := hSmall Z (G.induce (Z : Set V)) t ht (noCliqueMinor_induce G (Z : Set V) hno)
    (by simpa only [Fintype.card_coe] using hZ)
  obtain ⟨c⟩ := (hsmall.mono (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right hlam htpos.le))).colorable
  let L : V → Finset (Fin U) := fun _ => Finset.univ
  let f₀ (x : V) : Fin U := if hx : x ∈ Z then c ⟨x, hx⟩ else ⟨0, hUpos⟩
  have hf₀ : IsPartialColoring G L Z f₀ := by
    refine ⟨fun _ _ => Finset.mem_univ _, ?_⟩
    intro x hx y hy hxy heq
    apply c.valid (show (G.induce (Z : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
    simpa only [f₀, dif_pos hx, dif_pos hy] using heq
  have hpeel : ∀ S ⊆ Y', S.Nonempty → ∃ x ∈ S,
      ((Z ∪ S).filter (fun y => G.Adj x y)).card < (L x).card := by
    intro S hS hSne
    obtain ⟨x, hx, hdegree⟩ := largestCore_peeling G X Y ((lam - 1 / 10000) * t) S hS hSne
    refine ⟨x, hx, ?_⟩
    have hdegree' : ((((Z ∪ S).filter (fun y => G.Adj x y)).card : ℕ) : ℝ) < U := by
      change (((Z ∪ S).filter (fun y => G.Adj x y)).card : ℝ) < (lam - 1 / 10000) * t at hdegree
      nlinarith
    simpa only [L, Finset.card_univ, Fintype.card_fin] using (Nat.cast_lt.mp hdegree')
  obtain ⟨f, hf, _⟩ := peeling_extension Z Y' hZY f₀ hf₀ hpeel
  have hDcolor : (G.induce ((X ∪ Y : Finset V) : Set V)).Colorable U := by
    rw [← hcover]
    exact ⟨SimpleGraph.Coloring.mk (fun x => f x.val) (fun {x y} hxy =>
      hf.2 x.val x.property y.val y.property hxy)⟩
  refine ⟨chromaticNumberNat_le_iff_colorable.mpr hDcolor, ?_⟩
  have hwhole := colorable_of_complement G (X ∪ Y) U _ hDcolor
    (colorable_chromaticNumberNat (G.induce (((X ∪ Y)ᶜ : Finset V) : Set V)))
  have hchi := chromaticNumberNat_le_iff_colorable.mpr hwhole
  have hchi' : (chromaticNumberNat G : ℝ) ≤ U +
      (chromaticNumberNat (G.induce (((X ∪ Y)ᶜ : Finset V) : Set V)) : ℝ) := by exact_mod_cast hchi
  linarith

theorem ordinary_deletion_standard_loss (hNP : NorinPostleStatement.{u})
    (hSmall : SmallGraphChoosableStatement.{u}) (G : SimpleGraph V) (t : ℕ)
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (X Y : Finset V) (hXY : Disjoint X Y) (dY : ℝ) (hdY : 0 ≤ dY)
    (hdYupper : dY ≤ 7511 / 1000)
    (hsize : (1 + incidenceCoefficient t (1 / 1000)) * X.card ≤ (t : ℝ) ^ (6 / 5 : ℝ))
    (hdensity : ∀ Q ⊆ Y, (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ dY * (t : ℝ) * Q.card) :
    (chromaticNumberNat (G.induce ((X ∪ Y : Finset V) : Set V)) : ℝ) ≤ (18628 / 1000 : ℝ) * t ∧
      (chromaticNumberNat G : ℝ) -
        (chromaticNumberNat (G.induce (((X ∪ Y)ᶜ : Finset V) : Set V)) : ℝ) ≤ (18628 / 1000 : ℝ) * t := by
  obtain ⟨hD, hrest⟩ := ordinary_deletion hNP hSmall G t ht hno X Y hXY dY smallGraphL hdY le_rfl
    (by norm_num only [smallGraphL]; linarith) hsize hdensity
  have hlarge : (1000 : ℝ) ≤ t := by
    have h74 : Real.exp 74 ≤ (t : ℝ) :=
      (Real.exp_le_exp.mpr (by norm_num : (74 : ℝ) ≤ 740)).trans ht
    linarith [exp_seventy_four_gt]
  have hceil : (⌈smallGraphL * (t : ℝ)⌉₊ : ℝ) < smallGraphL * t + 1 :=
    Nat.ceil_lt_add_one (by norm_num only [smallGraphL]; positivity)
  have hceilBound : (⌈smallGraphL * (t : ℝ)⌉₊ : ℝ) ≤ (18628 / 1000 : ℝ) * t := by
    norm_num only [smallGraphL] at hceil ⊢
    linarith
  have hD' : (chromaticNumberNat (G.induce ((X ∪ Y : Finset V) : Set V)) : ℝ) ≤
      ⌈smallGraphL * (t : ℝ)⌉₊ := by exact_mod_cast hD
  exact ⟨hD'.trans hceilBound, by linarith⟩

assert_no_sorry colorable_of_complement
assert_no_sorry ordinary_deletion
assert_no_sorry ordinary_deletion_standard_loss
#print axioms ordinary_deletion
#print axioms ordinary_deletion_standard_loss
end HadwigerConstant.Deletion
