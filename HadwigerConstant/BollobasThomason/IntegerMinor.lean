import HadwigerConstant.Graph.Degeneracy
import HadwigerConstant.BollobasThomason.PotentialNeighbourhood
import HadwigerConstant.BollobasThomason.Apex
import HadwigerConstant.BollobasThomason.MinorBridge
import HadwigerConstant.WoodExtremal.Vendor.Red1

/-!
# The integer Bollobas--Thomason controlled-order minor

Both minimum minors and both retained apex vertices are actual graph models.
The source potential argument gives the coefficient beta = .37. Its integer
form is then converted separately to the paper's real 0.3d formulation.
-/

namespace HadwigerConstant.BollobasThomason
open Graph
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]
set_option maxHeartbeats 1500000

theorem controlled_minor_integer (G : SimpleGraph V) (k : ℕ) (hk : 3 ≤ k)
    (hd : (k : ℝ) ≤ KtMinor45.density G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W),
      Nonempty (MinorModel G H) ∧ Fintype.card W ≤ k+2 ∧
      Fintype.card W+Nat.floor (beta*k) ≤ 2*H.minDegree+1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨X, instX, instEqX, H1, instAdj1, z, hH1, hLower, hUpper, hDegree, _⟩ :=
    KtMinor45.lemma_red1 G (k : ℝ) hk0 hd
  letI : Fintype X := instX
  let N := H1.neighborSet z
  let G2 := H1.induce N
  have hNpos : 0 < Fintype.card N := by
    exact_mod_cast (hk0.trans hLower)
  have hN : Nonempty N := Fintype.card_pos_iff.mp hNpos
  have hNupper : Fintype.card N ≤ 2*k := by
    have h' : Fintype.card N < 2*k+1 := by exact_mod_cast hUpper
    omega
  have hdeg2 : ∀ v : N, k ≤ Nat.card (G2.neighborSet v) := by
    intro v
    simpa only [Nat.floor_natCast, degree_eq_nat_card_neighborSet] using hDegree v
  have hclass := potentialClass_of_min_degree G2 k hk hN
    (fun v => by rw [degree_eq_nat_card_neighborSet]; exact hdeg2 v) hNupper
  obtain ⟨Y, instY, H3, hMin⟩ := exists_potential_minimum G2 (beta*k) hclass
  letI : Fintype Y := instY
  have hb : 1 < beta*(k : ℝ) := by
    have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
    norm_num [beta]
    linarith
  have hOrder3 : Fintype.card Y ≤ 2*k := hMin.minor.card_le.trans hNupper
  have hOrder3R : (Fintype.card Y : ℝ) ≤ 2*(k : ℝ) := by exact_mod_cast hOrder3
  have hOrder3pos : (0 : ℝ) < Fintype.card Y := by linarith [hMin.order_gt hb]
  obtain ⟨v, hv⟩ := hMin.exists_neighbourhood_order_bound hb
  have hg := logarithmic_degree_bound hk0 hOrder3pos hOrder3R
  have hvk : H3.degree v ≤ k := by
    have hlt : (H3.degree v : ℝ) < (k : ℝ)+1 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
  let K := H3.induce (H3.neighborSet v)
  have hK : Nonempty (H3.neighborSet v) := by
    apply Fintype.card_pos_iff.mp
    rw [KtMinor45.card_neighborSet]
    exact hMin.degree_pos hb v
  have hmargin : ∀ w : H3.neighborSet v,
      Fintype.card (H3.neighborSet v)+Nat.floor (beta*k) ≤ 2*K.degree w+3 := by
    intro w
    simpa only [KtMinor45.card_neighborSet] using hMin.neighbourhood_degree_margin hb v hv.le w
  let M3 : MinorModel G2 H3 := woodMinorToMinorModel hMin.minor
  let inner : MinorModel G2 (apexGraph K) := M3.comp (neighbourhoodApexModel H3 v)
  let outer : MinorModel H1 (apexGraph (apexGraph K)) := liftNeighbourhoodApex z inner
  let M : MinorModel G (apexGraph (apexGraph K)) := (woodMinorToMinorModel hH1).comp outer
  refine ⟨Option (Option (H3.neighborSet v)), inferInstance, apexGraph (apexGraph K), ⟨M⟩, ?_, ?_⟩
  · simp only [Fintype.card_option, KtMinor45.card_neighborSet]
    omega
  · obtain ⟨w, hw⟩ := (apexGraph (apexGraph K)).exists_minimal_degree_vertex
    rw [hw]
    exact two_apex_degree_margin K (Nat.floor (beta*k)) hK hmargin w

end
end HadwigerConstant.BollobasThomason
