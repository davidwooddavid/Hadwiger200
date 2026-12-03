import HadwigerConstant.Nguyen.ChromaticBound
import HadwigerConstant.Nguyen.Connectivity
import HadwigerConstant.Graph.NguyenInput

/-!
# The exact Nguyen49/16 extraction theorem

This discharges the named NguyenExtraction proposition. The palette has
exactly chi(G)-1 colours, so its empty template is inextensible. A minimal
actual induced domain is connected by the two-side template argument and
has the required chromatic number by the fully constructed reduction and
ranked-colouring contradiction.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical
noncomputable section
universe u

/-- The exact finite-graph statement cited as Nguyen in paper3.3. Every
upstream template, connectivity and chromatic argument is proved in the
imported modules. No Nguyen premise remains. -/
theorem nguyen_extraction : Graph.NguyenExtraction.{u} := by
  intro V _ _ G k hk hthreshold
  let c := chromaticNumberNat G
  have hreal : (49 : ℝ) * k ≤ 16 * c := by
    change (49 / 16 : ℝ) * k ≤ (c : ℝ) at hthreshold
    linarith
  have hscaled : 49 * k ≤ 16 * c := by exact_mod_cast hreal
  have hc : 3 * k + 1 ≤ c := by nlinarith
  let C := Finset.range (c - 1)
  have hCcard : C.card = c - 1 := Finset.card_range _
  have hC : 3 * k ≤ C.card := by rw [hCcard]; omega
  have hkd : k ≤ 16 * (C.card - 3 * k + 1) := by
    rw [hCcard]
    have hbase : c - 1 - 3 * k + 1 + 3 * k = c := by omega
    nlinarith
  have hNoColour : ¬ ∃ g : V → ℕ, IsPartialColoring G (fun _ => C) Finset.univ g := by
    rintro ⟨g, hg⟩
    let f : V → Fin (c - 1) := fun v =>
      ⟨g v, Finset.mem_range.mp (hg.1 v (Finset.mem_univ _))⟩
    have hf : G.Coloring (Fin (c - 1)) := SimpleGraph.Coloring.mk f (by
      intro v w hAdj heq
      exact hg.2 v (Finset.mem_univ _) w (Finset.mem_univ _) hAdj (congrArg Fin.val heq))
    have hsmall : c ≤ c - 1 := chromaticNumberNat_le_iff_colorable.mpr ⟨hf⟩
    omega
  have hInextensible : Inextensible G C k Finset.univ :=
    ⟨Template.empty G C Finset.univ, Template.empty_witness G C Finset.univ k hk hNoColour⟩
  obtain ⟨W, _, hminimal⟩ := exists_minimallyInextensible G C k Finset.univ hInextensible
  have hconnected := (minimallyInextensible_connected k hk (by omega) hminimal).1
  have hchromatic := chromatic_bound_of_inextensible k hk hC hkd hminimal.1
  let J : G.Subgraph := (⊤ : G.Subgraph).induce (W : Set V)
  have hJ : G.induce (W : Set V) = J.coe := SimpleGraph.induce_eq_coe_induce_top _
  refine ⟨J, ?_, ?_⟩
  · rw [← hJ]
    convert hconnected using 1 <;> rfl
  · rw [← hJ]
    have hNat : c + 2 ≤ chromaticNumberNat (G.induce (W : Set V)) + 2 * k := by
      rw [hCcard] at hchromatic
      omega
    have hNatReal : (c : ℝ) + 2 ≤ (chromaticNumberNat (G.induce (W : Set V)) : ℝ) + 2 * k := by
      exact_mod_cast hNat
    change (c : ℝ) - 2 * k + 2 ≤ (chromaticNumberNat (G.induce (W : Set V)) : ℝ)
    linarith

end
end HadwigerConstant.Nguyen
