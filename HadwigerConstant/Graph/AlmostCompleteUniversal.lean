import HadwigerConstant.Graph.AlmostCompleteDeletion
import HadwigerConstant.Graph.CliqueMatchingUniversal
import HadwigerConstant.Arithmetic.RootedTargetMargins

/-!
# Universality of the nearly complete side in Lemma8.8

The side has order greater than6.38t and degree at least its order
minus floor(2.01t). These actual graph bounds imply both deletion
properties and all attachment margins of the final rooted construction.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open Arithmetic.RootedTargetParameters
open scoped Classical
universe u

set_option maxHeartbeats 800000 in
theorem almost_complete_target_universal (hWood : WoodExtremalStatement.{u})
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t : ℕ) (hlarge : Real.exp 740 ≤ (t : ℝ))
    (hn : (638 / 100 : ℝ) * t < Fintype.card V)
    (hdegree : ∀ v, Fintype.card V ≤ G.degree v + ⌊(201 / 100 : ℝ) * t⌋₊) :
    TargetUniversal G (cliqueMatchingTarget (smallCliqueSize t) t) := by
  let s := smallCliqueSize t
  let H := s + 2 * t
  let m := s + t
  let p := targetP0 t
  let k := ⌊(201 / 100 : ℝ) * t⌋₊
  rcases target_case_margins t hlarge with
    ⟨ht1, hm2, hHupper, hHmass, hfloorH, hfloor2H, hcapacity, hdensityMargin,
      hcase2a, hcase2b, hattach⟩
  obtain ⟨hs4, _⟩ := small_clique_bounds t hlarge
  obtain ⟨hp2, _⟩ := target_p0_bounds t hlarge
  have htpos : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hk : (k : ℝ) ≤ (201 / 100 : ℝ) * t := Nat.floor_le (by positivity)
  have hdegree3 : ∀ v, 3 * (t : ℝ) < (G.degree v : ℝ) := by
    intro v
    have hd : (Fintype.card V : ℝ) ≤ G.degree v + k := by exact_mod_cast hdegree v
    linarith
  have hdegreeAttach : ∀ v, p + (s + 2 * t) + s ≤ G.degree v := by
    intro v
    have hd := hdegree3 v
    have hreal : ((p + (s + 2 * t) + s : ℕ) : ℝ) ≤ G.degree v := by
      push_cast
      linarith
    exact_mod_cast hreal
  have horder : s + 2 * t + p ≤ Fintype.card V := by
    have hreal : ((s + 2 * t + p : ℕ) : ℝ) ≤ Fintype.card V := by
      push_cast
      linarith
    exact_mod_cast hreal
  apply clique_matching_universal_of_two_properties hWood G s t p (by omega) hp2 horder
    (targetGamma t)
  · unfold targetGamma
    dsimp only [s]
    have hnonneg : 0 ≤ (smallCliqueSize t : ℝ) * Real.sqrt (Real.log (smallCliqueSize t)) := by positivity
    nlinarith only [hnonneg]
  · dsimp only [p, targetP0]
    push_cast
    have := Nat.le_ceil (100 * targetGamma t)
    linarith
  · exact hdegreeAttach
  · intro Y hY
    have hcard : (Yᶜ.card : ℝ) + H = Fintype.card V := by
      have hsum := Finset.card_compl_add_card Y
      rw [hY] at hsum
      exact_mod_cast hsum
    have hnAfter : (437 / 100 : ℝ) * t < Yᶜ.card := by
      linarith
    have hbig : 50 * k ≤ 49 * Fintype.card ((Yᶜ : Finset V) : Set V) := by
      rw [Districts.Mader.card_induced_finset]
      have hreal : 50 * (k : ℝ) ≤ 49 * Yᶜ.card := by linarith
      exact_mod_cast hreal
    have hquad := quadratic_density_of_nearly_complete
      (G.induce ((Yᶜ : Finset V) : Set V)) k (nearly_complete_delete G k hdegree Y) hbig
    simpa only [Districts.Mader.card_induced_finset] using hquad
  · intro S hS
    have horder4 : 4 * m + p ≤ Fintype.card V := by
      have hreal : ((4 * m + p : ℕ) : ℝ) ≤ Fintype.card V := by
        push_cast
        linarith
      exact_mod_cast hreal
    have hhalf : 2 * k + 2 * m + p ≤ Fintype.card V + 3 := by
      have hreal : ((2 * k + 2 * m + p : ℕ) : ℝ) ≤ Fintype.card V + 3 := by
        push_cast
        linarith
      exact_mod_cast hreal
    exact linked_after_delete_nearly_complete G k m p hm2 hdegree horder4 hhalf S hS

end HadwigerConstant.Graph
