import HadwigerConstant.Graph.BlowupCorrespondence
import HadwigerConstant.Graph.BlowupDescent
import HadwigerConstant.Graph.NguyenInput

/-!
# The deterministic blow-up contradiction in localisation

This is the last half of paper `sg:localisation`, after one actual outcome
has made every restricted separator and leaf small. A common blow-up scale
is chosen for all actual leaves. Nguyen extraction is the only explicit
external graph-theorem input. Descent through the original decomposition
then contradicts its restricted leaf chromatic bounds.
-/

namespace HadwigerConstant.SmallGraphs

open Graph
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The deterministic contradiction at the end of paper `sg:localisation`.
The real parameters are the restricted separator bound `a`, leaf bound `b`
and whole-graph lower bound `c`. Their strict margins absorb the sole
rounding in `k' = ceil(a ℓ)`. -/
theorem localisation_blowup_contradiction (hNguyen : NguyenExtraction.{u})
    {k : ℕ} (D : SeparationDecomposition G k Finset.univ) (W : Finset V)
    {a b c : ℝ} (ha : 0 < a) (hthreshold : (49 / 16 : ℝ) * a < c)
    (hgap : b < c - 2 * a)
    (hwhole : c < fractionalChromaticNumber (G.induce (W : Set V)))
    (hcuts : ∀ Z ∈ D.separatorSets, ((Z ∩ W).card : ℝ) < a)
    (hleaves : ∀ L ∈ D.leafSets,
      fractionalChromaticNumber (G.induce ((L ∩ W : Finset V) : Set V)) < b) : False := by
  let Leaves := ↥D.leafSets.toFinset
  let leafVertices (L : Leaves) := ((L.val ∩ W : Finset V) : Set V)
  let leafGraphs (L : Leaves) := G.induce (leafVertices L)
  let Δ : ℝ := c - (49 / 16 : ℝ) * a
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith
  let M := Nat.ceil ((49 / 16 : ℝ) / Δ)
  obtain ⟨ℓ, hℓ, hM, heq⟩ := exists_large_common_blowup_chromaticNumber_eq
    (fun L : Leaves => leafVertices L) leafGraphs M
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hlarge : (49 / 16 : ℝ) ≤ Δ * ℓ := by
    have hceil : (49 / 16 : ℝ) / Δ ≤ (M : ℝ) := Nat.le_ceil _
    have hMreal : (M : ℝ) ≤ ℓ := by exact_mod_cast hM
    have hm := (div_le_iff₀ hΔ).mp (hceil.trans hMreal)
    simpa only [mul_comm] using hm
  let k' := Nat.ceil (a * ℓ)
  have hk' : 1 ≤ k' := Nat.ceil_pos.mpr (mul_pos ha hℓR)
  have hceil : (k' : ℝ) < a * ℓ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hceilLower : a * ℓ ≤ (k' : ℝ) := Nat.le_ceil _
  let B := cliqueBlowup (G.induce (W : Set V)) ℓ
  have hχlower : c * ℓ < (chromaticNumberNat B : ℝ) := by
    have hfrac := mul_fractionalChromaticNumber_le_blowup_chromaticNumber
      (G := G.induce (W : Set V)) ℓ hℓ
    exact (mul_lt_mul_of_pos_right hwhole hℓR).trans_le (by simpa only [B, mul_comm] using hfrac)
  have hχthreshold : (49 / 16 : ℝ) * k' ≤ (chromaticNumberNat B : ℝ) := by
    dsimp [Δ] at hlarge
    nlinarith
  obtain ⟨J, hJconn, hJχ⟩ := hNguyen _ B k' hk' hχthreshold
  let f : J.coe →g cliqueBlowup G ℓ := (induceBlowupHom G W ℓ).comp J.hom
  have hf : Function.Injective f :=
    (induceBlowupHom_injective G W ℓ).comp Subtype.val_injective
  have hJupper : (chromaticNumberNat J.coe : ℝ) < b * ℓ := by
    refine D.chromaticNumber_le_leaf_bound f hf hJconn W
      (fun x => x.val.1.property) (fun _ => Finset.mem_univ _) ?_ (b * ℓ) ?_
    · intro Z hZ
      have hz : ((Z ∩ W).card : ℝ) * ℓ < (k' : ℝ) :=
        (mul_lt_mul_of_pos_right (hcuts Z hZ) hℓR).trans_le hceilLower
      have hzNat : (Z ∩ W).card * ℓ < k' := by exact_mod_cast hz
      omega
    · intro L hL
      let l : Leaves := ⟨L, List.mem_toFinset.mpr hL⟩
      have heql := heq l
      change (chromaticNumberNat (cliqueBlowup (G.induce ((L ∩ W : Finset V) : Set V)) ℓ) : ℝ) =
        (ℓ : ℝ) * fractionalChromaticNumber (G.induce ((L ∩ W : Finset V) : Set V)) at heql
      rw [heql]
      simpa only [mul_comm] using mul_lt_mul_of_pos_right (hleaves L hL) hℓR
  have hJlower : b * ℓ < (chromaticNumberNat J.coe : ℝ) := by
    have hgapℓ := mul_lt_mul_of_pos_right hgap hℓR
    dsimp [B] at hχlower hJχ
    nlinarith
  exact (lt_irrefl _ (hJlower.trans hJupper))

end

end HadwigerConstant.SmallGraphs
