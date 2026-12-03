import HadwigerConstant.Extraction.Template

/-!
# Basic list-chromatic connectivity extraction

This proves the whole statement of paper Lemma `del:extraction` (7.2).
Its contradiction uses the just-proved template specialization with
empty precolouring and forbidden sets. The exact integer loss is kept
before deriving the strict5k/2 bound over the reals.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

open Graph

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Paper `del:extraction`7.2. The induced host is actually constructed
through the template contradiction, with the paper's exact integer loss
and strict real loss. -/
theorem basic_extraction (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hchi : 4 * k ≤ listChromaticNumber G) :
    ∃ K : Finset V, VertexConnected (G.induce (K : Set V)) k ∧
      listChromaticNumber G - templateLoss k ≤ listChromaticNumber (G.induce (K : Set V)) ∧
      (listChromaticNumber G : ℝ) - 5 * (k : ℝ) / 2 <
        (listChromaticNumber (G.induce (K : Set V)) : ℝ) := by
  classical
  let r := listChromaticNumber G
  let m := r - templateLoss k - 1
  obtain ⟨hmloss, hmplus, hm, _⟩ := extraction_parameters k r hk hchi
  have hex : ∃ K : Finset V, VertexConnected (G.induce (K : Set V)) k ∧
      m + 1 ≤ listChromaticNumber (G.induce (K : Set V)) := by
    by_contra hn
    push Not at hn
    have hhosts : ∀ K : Finset V, VertexConnected (G.induce (K : Set V)) k →
        Choosable (G.induce (K : Set V)) m := by
      intro K hc
      exact listChromaticNumber_le_iff_choosable.mp (by have h := hn K hc; omega)
    have hchoosable : Choosable G (r - 1) := by
      intro L hL
      have hpre : IsPartialColoring G L ∅ (fun _ => 0) := by
        exact ⟨by simp, by simp⟩
      have hsize : ∀ x ∈ (Finset.univ : Finset V), m + templateLoss k ≤ (L x).card := by
        intro x _
        exact hmloss ▸ hL x
      have hforbid : ∀ x ∈ (Finset.univ : Finset V) \ ∅, (∅ : Finset ℕ).card < k := by
        intro x _
        simp only [Finset.card_empty]
        omega
      have hbudget : cost k ∅ (fun _ : V => (∅ : Finset ℕ)) Finset.univ ≤ 2 * k ^ 2 := by
        simp [cost, vertexCost]
      obtain ⟨g, hg, _, _⟩ := extension_of_connected_hosts k m hk hm hhosts
        Finset.univ ∅ (Finset.empty_subset _) (fun _ => 0) hpre (fun _ => ∅)
        hsize hforbid hbudget
      exact ⟨SimpleGraph.Coloring.mk g (fun {x y} hxy =>
        hg.2 x (Finset.mem_univ x) y (Finset.mem_univ y) hxy),
        fun x => hg.1 x (Finset.mem_univ x)⟩
    have hle := listChromaticNumber_le_iff_choosable.mpr hchoosable
    dsimp [r] at hle
    have hpositive : 1 ≤ listChromaticNumber G := by omega
    omega
  obtain ⟨K, hK, hbound⟩ := hex
  have hbound' : r - templateLoss k ≤ listChromaticNumber (G.induce (K : Set V)) := by
    exact hmplus ▸ hbound
  refine ⟨K, hK, hbound', ?_⟩
  have hloss := extraction_strict_loss k r hk hchi
  have hcast : ((r - templateLoss k : ℕ) : ℝ) ≤
      (listChromaticNumber (G.induce (K : Set V)) : ℝ) := by exact_mod_cast hbound'
  exact hloss.trans_le hcast

end HadwigerConstant.Extraction
