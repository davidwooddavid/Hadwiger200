import HadwigerConstant.Districts.SmallDenseCore
import HadwigerConstant.Districts.ConsequencesDensity
import HadwigerConstant.Graph.ThomasWollanInput

/-! # Full junction extraction, manuscript dist:junction8.5 -/

set_option autoImplicit false
namespace HadwigerConstant.Districts
open Graph
open scoped Classical
universe u

/-- The complete junction lemma. The exact TW theorem is an explicit
external input. The graph itself and all its numerical bounds are constructed. -/
theorem junction (hNP : Deletion.NorinPostleStatement.{u})
    (hWood : WoodExtremalStatement.{u}) (hTW : ThomasWollanStatement.{u})
    {V : Type u} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (hlarge : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hchi : 30 * t < listChromaticNumber G) :
    ∃ J : Finset V, J.Nonempty ∧ Linked (G.induce (J : Set V)) t ∧
      (627 / 100 : ℝ) * t < ((G.induce (J : Set V)).minDegree : ℝ) ∧
      (6 : ℝ) * t < J.card ∧ (J.card : ℝ) < (10 : ℝ) ^ 16 * t * Real.log t ∧
      (10 : ℝ) ^ 16 * t * Real.log t < (t : ℝ) ^ (53 / 50 : ℝ) := by
  obtain ⟨ht, _⟩ := large_t_domain hlarge
  have htpos : 0 < t := by omega
  have htR : (1000 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨F, hF, hFcard, hFdegree⟩ := small_dense_from_list hNP hWood G t hlarge false hno hchi
  norm_num [Arithmetic.DistrictParameters.parameterA] at hFdegree
  letI : Nonempty (F : Set V) := hF.to_subtype
  have hdf : (627 / 100 : ℝ) * t < density (G.induce (F : Set V)) := by
    have hd := density_of_minDegree (G := G.induce (F : Set V))
      ((G.induce (F : Set V)).minDegree : ℝ) le_rfl
    nlinarith
  let k := 2 * t - 1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hcast : (k : ℝ) = (2 : ℝ) * t - 1 := by
    dsimp [k]
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hmu : (2 : ℝ) * k ≤ (627 / 100 : ℝ) * t := by rw [hcast]; linarith
  obtain ⟨B, hB, hconn, hmin, hdensity⟩ := Mader.extraction_at_density
    (G.induce (F : Set V)) k hk ((627 / 100 : ℝ) * t) hmu hdf.le
  have hpsi := Mader.psi_antitone_connectivity (μ := (627 / 100 : ℝ) * t)
    (k := (k : ℝ)) (l := (2 : ℝ) * t) (Nat.cast_nonneg _) (by rw [hcast]; linarith) (by linarith)
  have hden : (5 : ℝ) * t < density ((G.induce (F : Set V)).induce (B : Set (F : Set V))) :=
    ((junction_psi_bound t htpos).trans_le hpsi).trans hdensity
  let J := flatSet F B
  have hJ : J.Nonempty := flatSet_nonempty F B hB
  have hc : B.card ≤ F.card := by
    have h : B.card ≤ Fintype.card (F : Set V) := Finset.card_le_univ B
    rwa [Mader.card_induced_finset] at h
  have hJcard : (J.card : ℝ) < (10 : ℝ) ^ 16 * t * Real.log t := by
    have hJc : J.card ≤ F.card := by dsimp [J]; rw [flatSet_card]; exact hc
    exact (Nat.cast_le.mpr hJc).trans_lt hFcard
  have hkplus : k + 1 = 2 * t := by dsimp [k]; omega
  have hconnJ : VertexConnected (G.induce (J : Set V)) (2 * t) := by
    have h := hconn.iso (flattenIso G F B)
    rwa [hkplus] at h
  have hdenJ : (5 : ℝ) * t < density (G.induce (J : Set V)) := by
    rwa [density_iso (flattenIso G F B)] at hden
  have hminJ : (627 / 100 : ℝ) * t < ((G.induce (J : Set V)).minDegree : ℝ) := by
    have hn : (627 / 100 : ℝ) * t <
        (((G.induce (F : Set V)).induce (B : Set (F : Set V))).minDegree : ℝ) := by
      convert hmin using 1
      congr 2
    rw [minDegree_iso (flattenIso G F B)] at hn
    exact hn
  have hn : (0 : ℝ) < J.card := by exact_mod_cast Finset.card_pos.mpr hJ
  have heJ : 5 * (t : ℝ) * J.card ≤ (edgeCount (G.induce (J : Set V)) : ℝ) := by
    unfold density at hdenJ
    rw [Mader.card_induced_finset] at hdenJ
    exact ((lt_div_iff₀ hn).mp hdenJ).le
  have hlinked : Linked (G.induce (J : Set V)) t := hTW (J : Set V) (G.induce (J : Set V))
    t (by omega) hconnJ (by
      rw [Mader.card_induced_finset]
      exact_mod_cast heJ)
  letI : Nonempty (J : Set V) := hJ.to_subtype
  have hmincard : ((G.induce (J : Set V)).minDegree : ℝ) < J.card := by
    exact_mod_cast (by simpa only [Mader.card_induced_finset] using (G.induce (J : Set V)).minDegree_lt_card)
  refine ⟨J, hJ, hlinked, hminJ, ?_, hJcard, district_order_bound t hlarge⟩
  linarith

end HadwigerConstant.Districts
