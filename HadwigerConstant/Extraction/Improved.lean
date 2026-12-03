import HadwigerConstant.Extraction.ReservedTemplateResult

/-!
# The full improved list-chromatic connectivity extraction

This is paper Lemma `ext2:improved` (7.7). Its contradiction applies the
complete reserved template with empty precolouring and forbidden sets.
The exact integer ceiling is retained before deriving the strict real
E_sigma(k,h) bound.
-/

set_option autoImplicit false
namespace HadwigerConstant.Extraction
open Graph Arithmetic.Assembly
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem improved_extraction (G : SimpleGraph V) (σ : ℝ) (h k : ℕ)
    (hσ : 9 ≤ σ) (hh : Real.exp 740 ≤ (h : ℝ))
    (hk : 3 * (h : ℝ) / 2 ≤ k) (hk8 : (k : ℝ) ≤ 8 * h)
    (hno : ¬ HasCliqueMinor G h)
    (hchi : (σ + 2) * k + 1 ≤ (listChromaticNumber G : ℝ)) :
    ∃ K : Finset V, VertexConnected (G.induce (K : Set V)) k ∧
      (listChromaticNumber G : ℝ) - normalizedLoss k h σ <
        (listChromaticNumber (G.induce (K : Set V)) : ℝ) := by
  classical
  let r := listChromaticNumber G
  let lam := reservedTemplateLoss σ h k
  let m := r - 1 - lam
  have hhpos : 0 < (h : ℝ) := (Real.exp_pos _).trans_le hh
  have hkpos : 0 < (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by
    have hkn : 0 < k := by exact_mod_cast hkpos
    omega
  obtain ⟨hlower, hlamE, hE⟩ := reservedTemplateLoss_bounds hσ hh hk
  change (lam : ℝ) < normalizedLoss k h σ at hlamE
  have hlam3 : lam < 3 * k := by exact_mod_cast (hlamE.trans hE)
  have hr11 : 11 * k + 1 ≤ r := by
    exact_mod_cast (show 11 * (k : ℝ) + 1 ≤ r by dsimp [r]; nlinarith)
  have hmplus : m + lam = r - 1 := by dsimp [m]; omega
  have hmp1 : m + 1 = r - lam := by dsimp [m]; omega
  have hu : (σ + 2) * k ≤ (m + lam : ℕ) := by
    rw [hmplus, Nat.cast_sub (show 1 ≤ r by omega)]
    norm_num only [Nat.cast_one]
    dsimp [r]
    linarith
  have hex : ∃ K : Finset V, VertexConnected (G.induce (K : Set V)) k ∧
      m + 1 ≤ listChromaticNumber (G.induce (K : Set V)) := by
    by_contra hn
    push Not at hn
    have hhosts : ∀ K : Finset V, VertexConnected (G.induce (K : Set V)) k →
        (lowDegreeVertices G K (m + lam - k)).card ≤ 2 * k →
        Choosable (G.induce (K : Set V)) m := by
      intro K hc _
      exact listChromaticNumber_le_iff_choosable.mp (by have hbound := hn K hc; omega)
    have hchoosable : Choosable G (r - 1) := by
      intro L hL
      have hpre : IsPartialColoring G L ∅ (fun _ => 0) := ⟨by simp, by simp⟩
      have hsize : ∀ x ∈ (Finset.univ : Finset V), m + lam ≤ (L x).card := by
        intro x _
        exact hmplus ▸ hL x
      have hforbid : ∀ x ∈ (Finset.univ : Finset V) \ ∅, (∅ : Finset ℕ).card < k := by
        intro x _
        simp only [Finset.card_empty]
        omega
      have hbudget : cost k ∅ (fun _ : V => (∅ : Finset ℕ)) Finset.univ ≤ 2 * k ^ 2 := by
        simp [cost, vertexCost]
      obtain ⟨g, hg, _, _⟩ := reserved_extension_template σ h k m lam hσ hh hk hk8 hu
        hlower hno hhosts Finset.univ ∅ (Finset.empty_subset _) (fun _ => 0) hpre
        (fun _ => ∅) hsize hforbid hbudget
      exact ⟨SimpleGraph.Coloring.mk g (fun {x y} hxy =>
        hg.2 x (Finset.mem_univ x) y (Finset.mem_univ y) hxy),
        fun x => hg.1 x (Finset.mem_univ x)⟩
    have hle := listChromaticNumber_le_iff_choosable.mpr hchoosable
    change r ≤ r - 1 at hle
    omega
  obtain ⟨K, hK, hbound⟩ := hex
  refine ⟨K, hK, ?_⟩
  rw [hmp1] at hbound
  have hcast : ((r - lam : ℕ) : ℝ) ≤
      (listChromaticNumber (G.induce (K : Set V)) : ℝ) := by exact_mod_cast hbound
  rw [Nat.cast_sub (show lam ≤ r by omega)] at hcast
  change (r : ℝ) - normalizedLoss k h σ < _
  linarith

assert_no_sorry improved_extraction
#print axioms improved_extraction
end HadwigerConstant.Extraction
