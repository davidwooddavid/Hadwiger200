import HadwigerConstant.Wollan.NeighbourhoodDegrees
import HadwigerConstant.Graph.SeparationDenseSide
import HadwigerConstant.Graph.SeparationExistence
import HadwigerConstant.Graph.AlmostCompleteUniversal

/-!
# The separated neighbourhood case of Lemma8.8

An actual small separation has non-root vertices on both strict sides.
The opposite side bounds the chosen side's order. Removing its roots
leaves more than6.38t vertices with a uniform non-neighbour deficit,
so the exact KKY case constructs a universal induced subgraph.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting Arithmetic.RootedTargetParameters
open scoped Classical
universe u

set_option maxHeartbeats 1000000 in
theorem neighbourhood_case_two (hWood : WoodExtremalStatement.{u})
    (t : ℕ) (hlarge : Real.exp 740 ≤ (t : ℝ)) (C : FiniteRootedGraph.{u})
    (h : IsMinimal (cliqueMatchingTarget (smallCliqueSize t) t) ((52 / 5 : ℝ) * t) C)
    (v : C.Vertex) (hv : v ∉ C.roots)
    (hlow : (C.graph.degree v : ℝ) ≤ 2 * ((52 / 5 : ℝ) * t))
    (hnot : ¬ VertexConnected
      (C.graph.induce (closedNeighbourhood C.graph v : Set C.Vertex))
      (⌊(201 / 100 : ℝ) * t⌋₊ + 1)) :
    ∃ J : Finset (closedNeighbourhood C.graph v : Set C.Vertex),
      TargetUniversal ((C.graph.induce (closedNeighbourhood C.graph v : Set C.Vertex)).induce
        (J : Set (closedNeighbourhood C.graph v : Set C.Vertex)))
        (cliqueMatchingTarget (smallCliqueSize t) t) := by
  let s := smallCliqueSize t
  let H := s + 2 * t
  let k := ⌊(201 / 100 : ℝ) * t⌋₊
  let mass := (52 / 5 : ℝ) * t
  let q := Nat.floor mass
  let D := C.graph.induce (closedNeighbourhood C.graph v : Set C.Vertex)
  let R : Finset (closedNeighbourhood C.graph v : Set C.Vertex) :=
    C.roots.subtype (fun x => x ∈ closedNeighbourhood C.graph v)
  rcases target_case_margins t hlarge with
    ⟨ht1, hm2, hHupper, hHmass, hfloorH, hfloor2H, hcapacity, hdensityMargin,
      hcase2a, hcase2b, hattach⟩
  have hroots : C.roots.card ≤ H := by
    simpa only [cliqueMatchingLabels_card] using h.1.1
  have hrootsR : (C.roots.card : ℝ) ≤ H := by exact_mod_cast hroots
  have hsize : (C.roots.card : ℝ) ≤ mass := hrootsR.trans hHmass
  have hmass0 : 0 ≤ mass := (Nat.cast_nonneg C.roots.card).trans hsize
  have hfloor : C.roots.card ≤ q := (Nat.le_floor_iff hmass0).mpr hsize
  obtain ⟨hdv, hdegrees, hnonroot⟩ := closed_neighbourhood_degrees C h hsize v hv
  have hnCard : Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) = C.graph.degree v + 1 := by
    rw [Districts.Mader.card_induced_finset, closedNeighbourhood_card]
  have hn : mass < (Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) : ℝ) := by
    rw [hnCard]
    dsimp only [mass]
    push_cast
    linarith
  have hqlo : mass < (q : ℝ) + 1 := Nat.lt_floor_add_one mass
  have hk : (k : ℝ) ≤ (201 / 100 : ℝ) * t := Nat.floor_le (by positivity)
  have htbig : (10 : ℝ) ^ 10 < t :=
    Arithmetic.EntryMargins.exp_740_gt_arithmetic_threshold.trans_le hlarge
  have hnUpper : Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) ≤ 2 * q + 2 := by
    have hdLt : (C.graph.degree v : ℝ) < ((2 * q + 2 : ℕ) : ℝ) := by
      push_cast
      dsimp only [mass] at hqlo
      linarith
    have hdNat : C.graph.degree v < 2 * q + 2 := by exact_mod_cast hdLt
    omega
  have hcard : k + 1 < Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) := by
    rw [hnCard]
    have hreal : (k : ℝ) < C.graph.degree v := by linarith
    have hnat : k < C.graph.degree v := by exact_mod_cast hreal
    omega
  obtain ⟨T, hT, hsmall⟩ := exists_separation_of_not_vertexConnected (G := D) (k + 1) hcard hnot
  have hRcard : R.card ≤ C.roots.card := by
    rw [Finset.card_subtype]
    exact Finset.card_filter_le _ _
  have hmin : ∀ x, R.card + k ≤ D.degree x := by
    intro x
    have hd := hdegrees x
    have hqH : 2 * H + k ≤ q + 2 := by
      have hstrict : 2 * H + k < q + 3 := by exact_mod_cast hfloor2H
      omega
    dsimp only [D]
    dsimp only [q, mass] at hqH hfloor
    omega
  have hnonrootD : ∀ x ∉ R, q + 1 ≤ D.degree x := by
    intro x hxR
    apply hnonroot x
    simpa only [R, Finset.mem_subtype] using hxR
  obtain ⟨hJ, hJlower, hmissing⟩ := T.dense_nonroot_left hT R q k hnUpper (by omega) hmin hnonrootD
  let J := (T.left \ T.right) \ R
  have hJlarge : (638 / 100 : ℝ) * t < Fintype.card (J : Set (closedNeighbourhood C.graph v : Set C.Vertex)) := by
    rw [Districts.Mader.card_induced_finset]
    have hJlowerR : (q : ℝ) + 2 ≤ J.card + k + R.card := by exact_mod_cast hJlower
    have hRbound : (R.card : ℝ) ≤ H := by exact_mod_cast hRcard.trans hroots
    change (H : ℝ) < (20001 / 10000 : ℝ) * t at hHupper
    dsimp only [mass] at hqlo
    linarith
  have hJdegree : ∀ x : (J : Set (closedNeighbourhood C.graph v : Set C.Vertex)),
      Fintype.card (J : Set (closedNeighbourhood C.graph v : Set C.Vertex)) ≤
        (D.induce (J : Set (closedNeighbourhood C.graph v : Set C.Vertex))).degree x + k := by
    intro x
    have hd := degree_bound_of_missing D J k (hmissing J (Finset.Subset.refl _)) x
    rw [Districts.Mader.card_induced_finset]
    simp only [degree_eq_nat_card_neighborSet] at hd ⊢
    omega
  exact ⟨J, almost_complete_target_universal hWood
    (D.induce (J : Set (closedNeighbourhood C.graph v : Set C.Vertex))) t hlarge hJlarge hJdegree⟩

end HadwigerConstant.Wollan
