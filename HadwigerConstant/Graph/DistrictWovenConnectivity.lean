import HadwigerConstant.Graph.DistrictWoven

/-! The literal real-valued connectivity form of8.9. The null graph is
excluded by its positive connectivity premise, rather than assumed away. -/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open Arithmetic.RootedTargetParameters
open scoped Classical
universe u

theorem district_woven_of_connectivity
    (t : ℕ) (hlarge : Real.exp 740 ≤ (t : ℝ))
    (hTarget : MassedRootedTargetStatement.{u} (cliqueMatchingTarget (smallCliqueSize t) t)
      (smallCliqueSize t + 2 * t) ((52 / 5 : ℝ) * t))
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hκ : (201 / 100 : ℝ) * t ≤ (vertexConnectivity G : ℝ))
    (hedges : (52 / 5 : ℝ) * t * Fintype.card V ≤ (edgeCount G : ℝ))
    (s q : ℕ) (hs : 1 ≤ s) (hss : s ≤ smallCliqueSize t) (hqt : q ≤ t) :
    Woven G s q := by
  classical
  have htpos : 0 < (t : ℝ) := (Real.exp_pos _).trans_le hlarge
  by_cases hV : Nonempty V
  · letI := hV
    have hc : ⌈(201 / 100 : ℝ) * t⌉₊ ≤ vertexConnectivity G := Nat.ceil_le.mpr hκ
    have hG : VertexConnected G ⌈(201 / 100 : ℝ) * t⌉₊ :=
      (vertexConnected_iff_le_vertexConnectivity G).mpr hc
    exact district_woven_of_massed_target t hlarge hTarget G hG hedges s q hs hss hqt
  · letI : IsEmpty V := not_nonempty_iff.mp hV
    rw [vertexConnectivity_of_isEmpty] at hκ
    norm_num at hκ
    nlinarith only [hκ, htpos]

end HadwigerConstant.Graph
