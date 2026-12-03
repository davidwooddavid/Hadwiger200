import HadwigerConstant.BollobasThomason.IntegerMinor
import HadwigerConstant.WoodExtremal.ModelBridge
import HadwigerConstant.WoodExtremal.Vendor.Small

/-!
# The exact controlled-order minor used in the paper

This proves pre:bt by the actual logarithmic-potential minor construction.
For d>6 the integer parameter is ceil(d)-1 and the two retained apex
vertices give the stated order and minimum degree. For 3<=d<=6 an actual
triangle minor already satisfies both conclusions.
-/

namespace HadwigerConstant.BollobasThomason
open Graph
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]
set_option maxHeartbeats 1500000

lemma wood_density_eq (G : SimpleGraph V) : KtMinor45.density G = Graph.density G := by
  unfold KtMinor45.density KtMinor45.densOf Graph.density
  by_cases hn : Fintype.card V = 0
  · simp [hn]
  · rw [if_neg hn, KtMinor45.eC_eq_card]
    rfl

/-- Paper pre:bt, with an actual graph minor and the exact real coefficient. -/
theorem controlled_minor (G : SimpleGraph V) (d : ℝ) (hd : 3 ≤ d)
    (hden : d ≤ Graph.density G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W),
      Nonempty (MinorModel G H) ∧ (Fintype.card W : ℝ) ≤ d+2 ∧
      (Fintype.card W : ℝ)+(3/10 : ℝ)*d-2 ≤ 2*(H.minDegree : ℝ) := by
  have hdenW : d ≤ KtMinor45.density G := by rwa [wood_density_eq]
  by_cases hbig : 6 < d
  · let k := Nat.ceil d-1
    have hceil : 1 ≤ Nat.ceil d := by
      have h := Nat.le_ceil d
      by_contra hz
      have hz0 : Nat.ceil d = 0 := by omega
      rw [hz0] at h
      norm_num at h
      linarith
    have hkcast : (k : ℝ) = (Nat.ceil d : ℝ)-1 := by
      dsimp [k]
      rw [Nat.cast_sub hceil]
      norm_num
    have hklower : d-1 ≤ (k : ℝ) := by rw [hkcast]; linarith [Nat.le_ceil d]
    have hkupper : (k : ℝ) < d := by
      rw [hkcast]
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ d)]
    have hk : 3 ≤ k := by
      have hkr : (3 : ℝ) ≤ k := by linarith
      exact_mod_cast hkr
    obtain ⟨W, instW, H, hM, hcard, hmargin⟩ :=
      controlled_minor_integer G k hk (hkupper.le.trans hdenW)
    letI : Fintype W := instW
    have hcardR : (Fintype.card W : ℝ) ≤ (k : ℝ)+2 := by exact_mod_cast hcard
    have hmarginR : (Fintype.card W : ℝ)+(Nat.floor (beta*k) : ℝ) ≤
        2*(H.minDegree : ℝ)+1 := by exact_mod_cast hmargin
    have hround := real_density_margin hbig hklower
    exact ⟨W, instW, H, hM, by linarith, by linarith⟩
  · have hsmall : d ≤ 6 := le_of_not_gt hbig
    obtain ⟨M⟩ := woodHasKMinor_iff_hasCliqueMinor.mp
      (KtMinor45.theorem_t3 G (by linarith : 1 < KtMinor45.density G))
    let H : SimpleGraph (ULift.{u} (Fin 3)) := ⊤
    let J : MinorModel G H := {
      branch := fun i => M.branch i.down
      connected := fun i => M.connected i.down
      disjoint := by
        intro i j hij
        exact M.disjoint (fun he => hij (ULift.ext _ _ he))
      adjacent := by
        intro i j hij
        exact M.adjacent i.down j.down (fun he =>
          (show i ≠ j by simpa [H] using hij) (ULift.ext _ _ he)) }
    refine ⟨ULift.{u} (Fin 3), inferInstance, H, ⟨J⟩, ?_, ?_⟩
    · norm_num only [Fintype.card_ulift, Fintype.card_fin, Nat.cast_ofNat]
      linarith
    · have hdelta : @SimpleGraph.minDegree (ULift.{u} (Fin 3)) H inferInstance
          (fun a b => Classical.propDecidable (H.Adj a b)) = 2 := by
        convert (show (⊤ : SimpleGraph (ULift.{u} (Fin 3))).minDegree = 2 by simp) using 1; congr!
      rw [hdelta]
      norm_num
      linarith

end
end HadwigerConstant.BollobasThomason
