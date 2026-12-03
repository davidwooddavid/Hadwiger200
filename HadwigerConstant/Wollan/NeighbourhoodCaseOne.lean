import HadwigerConstant.Wollan.NeighbourhoodDensity
import HadwigerConstant.Graph.NeighbourhoodCaseProperties
import HadwigerConstant.Graph.CliqueMatchingUniversal
import HadwigerConstant.Arithmetic.RootedTargetMargins

/-!
# The highly connected neighbourhood case of Lemma8.8

The actual closed neighbourhood satisfies the two deletion properties.
The final clique-and-matching construction then makes that neighbourhood
universal, contradicting the minimal-pair obstruction in the full proof.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting Arithmetic.RootedTargetParameters
open scoped Classical
universe u

set_option maxHeartbeats 800000 in
theorem neighbourhood_case_one (hWood : WoodExtremalStatement.{u})
    (t : ℕ) (hlarge : Real.exp 740 ≤ (t : ℝ)) (C : FiniteRootedGraph.{u})
    (h : IsMinimal (cliqueMatchingTarget (smallCliqueSize t) t) ((52 / 5 : ℝ) * t) C)
    (v : C.Vertex) (hv : v ∉ C.roots)
    (hlow : (C.graph.degree v : ℝ) ≤ 2 * ((52 / 5 : ℝ) * t))
    (hconn : VertexConnected
      (C.graph.induce (closedNeighbourhood C.graph v : Set C.Vertex))
      (⌊(201 / 100 : ℝ) * t⌋₊ + 1)) :
    TargetUniversal (C.graph.induce (closedNeighbourhood C.graph v : Set C.Vertex))
      (cliqueMatchingTarget (smallCliqueSize t) t) := by
  let s := smallCliqueSize t
  let H := s + 2 * t
  let m := s + t
  let p := targetP0 t
  let mass := (52 / 5 : ℝ) * t
  let D := C.graph.induce (closedNeighbourhood C.graph v : Set C.Vertex)
  rcases target_case_margins t hlarge with
    ⟨ht1, hm2, hHupper, hHmass, hfloorH, hfloor2H, hcapacity, hdensityMargin,
      hcase2a, hcase2b, hattach⟩
  obtain ⟨hs4, hsupper⟩ := small_clique_bounds t hlarge
  obtain ⟨hp2, hpupper⟩ := target_p0_bounds t hlarge
  have hroots : C.roots.card ≤ H := by
    simpa only [cliqueMatchingLabels_card] using h.1.1
  have hrootsR : (C.roots.card : ℝ) ≤ H := by exact_mod_cast hroots
  have hsize : (C.roots.card : ℝ) ≤ mass := hrootsR.trans hHmass
  have hmass0 : 0 ≤ mass := (Nat.cast_nonneg C.roots.card).trans hsize
  have hfloor : C.roots.card ≤ Nat.floor mass := (Nat.le_floor_iff hmass0).mpr hsize
  obtain ⟨hdv, hdegrees, hnonroot⟩ := closed_neighbourhood_degrees C h hsize v hv
  have hnCard : Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) = C.graph.degree v + 1 := by
    rw [Districts.Mader.card_induced_finset, closedNeighbourhood_card]
  have hn : mass < (Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) : ℝ) := by
    rw [hnCard]
    dsimp only [mass]
    push_cast
    linarith
  have htpos : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hn0 : 0 < Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) := by
    rw [hnCard]
    omega
  have htbig : (10 : ℝ) ^ 10 < t :=
    Arithmetic.EntryMargins.exp_740_gt_arithmetic_threshold.trans_le hlarge
  have hnupper : (Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) : ℝ) ≤
      (2081 / 100 : ℝ) * t := by
    rw [hnCard]
    push_cast
    dsimp [mass] at *
    linarith
  have hdegree : ∀ x : (closedNeighbourhood C.graph v : Set C.Vertex),
      3 * (t : ℝ) < (D.degree x : ℝ) := by
    intro x
    have hd := hdegrees x
    have hdR : (Nat.floor mass : ℝ) - C.roots.card + 2 ≤ D.degree x := by
      exact_mod_cast hd
    linarith
  have hsum := closed_neighbourhood_density C h hsize v hv
  have hrootSq : (C.roots.card : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 :=
    (sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr hrootsR
  have hdense : (5007 / 1000 : ℝ) * t *
      Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) < (edgeCount D : ℝ) := by
    apply neighbourhood_density_margin htpos (Nat.cast_nonneg H) (by
      dsimp [H, s]
      push_cast
      linarith) hn
    have hsumD : (Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) : ℝ) * mass ≤
        2 * (edgeCount D : ℝ) + (C.roots.card : ℝ) ^ 2 := by
      simpa only [← Nat.card_eq_fintype_card] using hsum
    dsimp only [mass] at hsumD
    linarith only [hsumD, hrootSq]
  have hcapConn : VertexConnected D (2 * m + p) := hconn.mono _ hcapacity
  have hnatDense : (5 * m + p) *
      Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) ≤ edgeCount D := by
    have hprod := mul_lt_mul_of_pos_right hdensityMargin
      (show (0 : ℝ) < Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) by exact_mod_cast hn0)
    have hreal : ((5 * m + p : ℕ) : ℝ) *
        Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) ≤ edgeCount D :=
      (hprod.trans hdense).le
    exact_mod_cast hreal
  have hdegreeAttach : ∀ x : (closedNeighbourhood C.graph v : Set C.Vertex),
      p + (s + 2 * t) + s ≤ D.degree x := by
    intro x
    have hd := hdegree x
    have hreal : ((p + (s + 2 * t) + s : ℕ) : ℝ) ≤ D.degree x := by
      push_cast
      linarith
    exact_mod_cast hreal
  have horder : s + 2 * t + p ≤ Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) := by
    let x : (closedNeighbourhood C.graph v : Set C.Vertex) := ⟨v, Finset.mem_insert_self _ _⟩
    have hd := hdegreeAttach x
    have hdn := D.degree_lt_card_verts x
    omega
  apply clique_matching_universal_of_two_properties hWood D s t p (by omega) hp2 horder
    (targetGamma t)
  · unfold targetGamma
    dsimp [s]
    have hnonneg : 0 ≤ (smallCliqueSize t : ℝ) * Real.sqrt (Real.log (smallCliqueSize t)) := by positivity
    nlinarith only [hnonneg]
  · dsimp [p, targetP0]
    push_cast
    have := Nat.le_ceil (100 * targetGamma t)
    linarith
  · exact hdegreeAttach
  · intro Y hY
    exact neighbourhood_delete_quadratic D t H (by omega) hn0 hnupper hHupper hdense Y hY
  · intro S hS
    exact linked_after_delete_of_density D m p (by omega) hcapConn hnatDense S hS

end HadwigerConstant.Wollan
