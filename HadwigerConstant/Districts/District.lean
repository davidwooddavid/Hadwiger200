import HadwigerConstant.Graph.RealParameters
import HadwigerConstant.Districts.SmallDenseCore
import HadwigerConstant.Districts.ConsequencesDensity

/-! # Full district extraction, manuscript dist:district8.4 -/

set_option autoImplicit false
namespace HadwigerConstant.Districts
open Graph
open scoped Classical
universe u

/-- The complete district lemma, with exact ceiling connectivity and
actual induced vertex set in the original graph. -/
theorem district (hNP : Deletion.NorinPostleStatement.{u})
    (hWood : WoodExtremalStatement.{u})
    {V : Type u} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (hlarge : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hchi : 52 * t < listChromaticNumber G) :
    ∃ D : Finset V, D.Nonempty ∧
      VertexConnected (G.induce (D : Set V)) ⌈(201 / 100 : ℝ) * t⌉₊ ∧
      (104 / 10 : ℝ) * t * D.card < (edgeCount (G.induce (D : Set V)) : ℝ) ∧
      (D.card : ℝ) < (10 : ℝ) ^ 16 * t * Real.log t ∧
      (10 : ℝ) ^ 16 * t * Real.log t < (t : ℝ) ^ (53 / 50 : ℝ) := by
  obtain ⟨ht, _⟩ := large_t_domain hlarge
  have htpos : 0 < t := by omega
  have htR : (1000 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨F, hF, hFcard, hFdegree⟩ := small_dense_from_list hNP hWood G t hlarge true hno hchi
  norm_num [Arithmetic.DistrictParameters.parameterA] at hFdegree
  letI : Nonempty (F : Set V) := hF.to_subtype
  have hdf : (577 / 50 : ℝ) * t < density (G.induce (F : Set V)) := by
    have hd := density_of_minDegree (G := G.induce (F : Set V))
      ((G.induce (F : Set V)).minDegree : ℝ) le_rfl
    nlinarith
  let k := ⌈(201 / 100 : ℝ) * t⌉₊ - 1
  obtain ⟨hk, hkr, hkeq⟩ := district_connectivity_rounding t (by omega)
  change 1 ≤ k at hk
  change (k : ℝ) < (201 / 100 : ℝ) * t at hkr
  have hmu : (2 : ℝ) * k ≤ (577 / 50 : ℝ) * t := by linarith
  obtain ⟨B, hB, hconn, _hmin, hdensity⟩ := Mader.extraction_at_density
    (G.induce (F : Set V)) k hk ((577 / 50 : ℝ) * t) hmu hdf.le
  have hpsi := Mader.psi_antitone_connectivity (μ := (577 / 50 : ℝ) * t)
    (k := (k : ℝ)) (l := (201 / 100 : ℝ) * t) (Nat.cast_nonneg _) hkr.le (by linarith)
  have hden : (104 / 10 : ℝ) * t < density ((G.induce (F : Set V)).induce (B : Set (F : Set V))) :=
    ((district_psi_bound t htpos).trans_le hpsi).trans hdensity
  let D := flatSet F B
  have hD : D.Nonempty := flatSet_nonempty F B hB
  have hc : B.card ≤ F.card := by
    have h : B.card ≤ Fintype.card (F : Set V) := Finset.card_le_univ B
    rwa [Mader.card_induced_finset] at h
  have hDcard : (D.card : ℝ) < (10 : ℝ) ^ 16 * t * Real.log t := by
    have hDc : D.card ≤ F.card := by dsimp [D]; rw [flatSet_card]; exact hc
    exact (Nat.cast_le.mpr hDc).trans_lt hFcard
  have hconnD : VertexConnected (G.induce (D : Set V)) (k + 1) := hconn.iso (flattenIso G F B)
  have hdenD : (104 / 10 : ℝ) * t < density (G.induce (D : Set V)) := by
    rwa [density_iso (flattenIso G F B)] at hden
  have hn : (0 : ℝ) < D.card := by exact_mod_cast Finset.card_pos.mpr hD
  have heD : (104 / 10 : ℝ) * t * D.card < (edgeCount (G.induce (D : Set V)) : ℝ) := by
    unfold density at hdenD
    rw [Mader.card_induced_finset] at hdenD
    exact (lt_div_iff₀ hn).mp hdenD
  refine ⟨D, hD, ?_, heD, hDcard, district_order_bound t hlarge⟩
  rwa [hkeq] at hconnD

/-- The ordinary-colouring hypothesis in the final sentence of8.4. -/
theorem district_of_chromatic (hNP : Deletion.NorinPostleStatement.{u})
    (hWood : WoodExtremalStatement.{u})
    {V : Type u} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (hlarge : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hchi : 52 * t < chromaticNumberNat G) :
    ∃ D : Finset V, D.Nonempty ∧
      VertexConnected (G.induce (D : Set V)) ⌈(201 / 100 : ℝ) * t⌉₊ ∧
      (104 / 10 : ℝ) * t * D.card < (edgeCount (G.induce (D : Set V)) : ℝ) ∧
      (D.card : ℝ) < (10 : ℝ) ^ 16 * t * Real.log t ∧
      (10 : ℝ) ^ 16 * t * Real.log t < (t : ℝ) ^ (53 / 50 : ℝ) :=
  district hNP hWood G t hlarge hno (hchi.trans_le (chromaticNumberNat_le_listChromaticNumber G))

end HadwigerConstant.Districts
