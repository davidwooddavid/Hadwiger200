import HadwigerConstant.Recursion.FreshHost
import HadwigerConstant.Recursion.ScaledHost
import HadwigerConstant.RootedHosts.NamedOrdinaryHost

/-! # The fresh host admits every required rooted complete minor -/
set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Graph RootedHosts Separation Arithmetic.Assembly Arithmetic.EntryMargins Arithmetic.RootedTargetParameters
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {listCase : Bool} {a h : ℕ}

theorem fresh_rooted_complete
    (hIH : ∀ b<a, WeavingAt.{u} listCase b)
    (ha0 : paperReserveThreshold<a) (hah : a ≤ h)
    (hF : VertexConnected G (initialConnectivity listCase a))
    (hχ : (recursiveCoefficient listCase-initialExtractionLoss listCase)*a+
      10000*(paperReserveThreshold : ℝ) ≤ (colourKind listCase).value G)
    (hNP : Deletion.NorinPostleStatement.{u}) (hSmall : Deletion.SmallGraphChoosableStatement.{u})
    (hWood : WoodExtremalStatement.{u}) (hRoot : RootCliqueStatement.{u})
    (hCritical : CriticalConnectivityStatement.{u})
    (hno : ¬ HasCliqueMinor G h)
    (hTarget : ∀ t : ℕ, Real.exp 740 ≤ (t : ℝ) →
      MassedRootedTargetStatement.{u} (cliqueMatchingTarget (smallCliqueSize t) t)
        (smallCliqueSize t+2*t) ((52/5 : ℝ)*t)) : RootedComplete G (Fin a) := by
  have haR : (10 : ℝ)^10 ≤ a :=
    paper_reserve_threshold_large.le.trans (by exact_mod_cast ha0.le)
  have haN : (10 : ℕ)^10 ≤ a := by exact_mod_cast haR
  have ha2 : 2 ≤ a := by omega
  cases listCase with
  | true =>
    apply rooted_complete_from_recursive_host hIH ha0 hah hF
    · simpa only [initialExtractionLoss,initialHostLoss,if_true] using hχ
    · exact hNP
    · exact hSmall
    · exact hWood
    · exact hRoot
    · exact hno
    · exact hTarget
  | false =>
    intro roots hRoots
    have hχF : (recursiveCoefficient false-2)*a+10000*(paperReserveThreshold : ℝ) ≤
        (chromaticNumberNat G : ℝ) := hχ
    have hC : (100 : ℝ) ≤ recursiveCoefficient false-2 := by
      norm_num [recursiveCoefficient,ordinaryRecursiveCoefficient]
    have hReserve : (0 : ℝ) ≤ 10000*(paperReserveThreshold : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg a)
    have h75 : 75*a ≤ chromaticNumberNat G := by
      exact_mod_cast (show (75 : ℝ)*a ≤ chromaticNumberNat G by nlinarith)
    obtain ⟨H⟩ := ordinary_host_named hCritical ha2 hF h75 roots hRoots
    have hnoH : ¬ HasCliqueMinor H.graph h := fun hm => hno (H.model.hasCliqueMinor hm)
    have hFloor : 3*a/2 ≤ chromaticNumberNat G := by omega
    have hChr : (chromaticNumberNat G : ℝ)-((3*a/2 : ℕ) : ℝ) ≤ chromaticNumberNat H.graph := by
      have hh : ((chromaticNumberNat G-3*a/2 : ℕ) : ℝ) ≤ chromaticNumberNat H.graph := by exact_mod_cast H.chromatic
      rw [Nat.cast_sub hFloor] at hh
      exact hh
    have hFloorR : ((3*a/2 : ℕ) : ℝ) ≤ (3/2 : ℝ)*a := by
      have hdiv : 2*(3*a/2) ≤ 3*a := by omega
      have hdivR : (2 : ℝ)*(3*a/2 : ℕ) ≤ 3*a := by exact_mod_cast hdiv
      linarith
    have hHostχ : (recursiveCoefficient false-initialHostLoss false)*a+
        10000*(paperReserveThreshold : ℝ) ≤ (colourKind false).value H.graph := by
      change (recursiveCoefficient false-7/2)*a+10000*(paperReserveThreshold : ℝ) ≤
        (chromaticNumberNat H.graph : ℝ)
      nlinarith
    have hComplete := rooted_complete_from_recursive_host hIH ha0 hah H.connectivity hHostχ
      hNP hSmall hWood hRoot hnoH hTarget
    let r : Fin a→H.vertices := fun i => ⟨roots i,H.roots_mem i⟩
    have hr : Function.Injective r := by
      intro i j hij
      exact hRoots (congrArg (fun v : H.vertices => v.val) hij)
    obtain ⟨N,hN⟩ := hComplete r hr
    exact ⟨H.model.comp N,H.model.comp_rootedAt N hN H.rooted⟩

end HadwigerConstant.Recursion
