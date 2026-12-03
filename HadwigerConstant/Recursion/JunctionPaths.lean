import HadwigerConstant.Recursion.JunctionReserve
import HadwigerConstant.History.Exceptions
import HadwigerConstant.History.Shorten
import HadwigerConstant.History.NeighbourCounting
import HadwigerConstant.Paths.Geodesic
import HadwigerConstant.Paths.MinCostDensity
import HadwigerConstant.Paths.ConnectedPacking

/-!
# Actual minimum terminal-to-junction paths and their deletion sets

The first vertices are removed before contraction, exactly as in11.1.
The exceptional set is first formed outside the path footprint. Taking
its union with Z and J gives the same X as excluding Z and J first.
-/
set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Graph Paths History Deletion
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
variable {Z J : Finset V}

noncomputable def footprint (P : PathSystem G (Z : Set V) (J : Set V) Z.card) : Finset V :=
  P.vertices.toFinset
noncomputable def shortened (P : PathSystem G (Z : Set V) (J : Set V) Z.card) (i : Fin Z.card) :=
  afterStart (P.path i)
noncomputable def pathExceptions (P : PathSystem G (Z : Set V) (J : Set V) Z.card) (h : ℕ) : Finset V :=
  exceptional G (shortened P) (footprint P) h (1/1000)
noncomputable def deletionX (P : PathSystem G (Z : Set V) (J : Set V) Z.card) (h : ℕ) : Finset V :=
  Z ∪ J ∪ pathExceptions P h
noncomputable def deletionY (P : PathSystem G (Z : Set V) (J : Set V) Z.card) (h : ℕ) : Finset V :=
  footprint P \ deletionX P h

/-- This is the literal X obtained when exceptions are first restricted
outside Z and J, as in the manuscript. The intermediate definition
therefore changes no vertex in the actual deleted set. -/
lemma deletionX_literal (P : PathSystem G (Z : Set V) (J : Set V) Z.card) (h : ℕ) :
    deletionX P h = Z ∪ J ∪ (pathExceptions P h \ (Z ∪ J)) := by
  ext v
  simp only [deletionX,Finset.mem_union,Finset.mem_sdiff]
  tauto

lemma shortened_pos (P : PathSystem G (Z : Set V) (J : Set V) Z.card)
    (hZJ : Disjoint Z J) (i : Fin Z.card) : 0 < (P.path i).length :=
  path_length_pos_of_disjoint_ends (P.path i) (by simpa only [Finset.disjoint_coe] using hZJ)
    (P.start_mem i) (P.finish_mem i)

lemma shortened_subset (P : PathSystem G (Z : Set V) (J : Set V) Z.card)
    (hZJ : Disjoint Z J) (i : Fin Z.card) : (shortened P i).vertices ⊆ (P.path i).vertices :=
  afterStart_subset _ (shortened_pos P hZJ i)

lemma shortened_disjoint (P : PathSystem G (Z : Set V) (J : Set V) Z.card)
    (hZJ : Disjoint Z J) : Pairwise (fun i j => Disjoint (shortened P i).vertices (shortened P j).vertices) := by
  intro i j hij
  exact (P.disjoint hij).mono (shortened_subset P hZJ i) (shortened_subset P hZJ j)

lemma shortened_contained (P : PathSystem G (Z : Set V) (J : Set V) Z.card)
    (hZJ : Disjoint Z J) (i : Fin Z.card) : (shortened P i).vertices ⊆ (footprint P : Set V) := by
  intro v hv
  exact Set.mem_toFinset.mpr (⟨i,shortened_subset P hZJ i hv⟩)

lemma deletion_disjoint (P : PathSystem G (Z : Set V) (J : Set V) Z.card) (h : ℕ) :
    Disjoint (deletionX P h) (deletionY P h) := by
  apply Finset.disjoint_left.mpr
  intro v hx hy
  exact (Finset.mem_sdiff.mp hy).2 hx

lemma deletion_outside_footprint (P : PathSystem G (Z : Set V) (J : Set V) Z.card)
    (h : ℕ) {v : V} (hv : v ∉ deletionX P h ∪ deletionY P h) : v ∉ P.vertices := by
  intro hvP
  have hnotX : v ∉ deletionX P h := fun hh => hv (Finset.mem_union_left _ hh)
  have hvY : v ∈ deletionY P h := Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr hvP,hnotX⟩
  exact hv (Finset.mem_union_right _ hvY)

lemma path_exceptions_card (hNP : NorinPostleStatement.{u})
    (P : PathSystem G (Z : Set V) (J : Set V) Z.card) (hZJ : Disjoint Z J)
    (h : ℕ) (hh : 3 ≤ h) (hno : ¬ HasCliqueMinor G h) :
    ((pathExceptions P h).card : ℝ) ≤ incidenceCoefficient h (1/1000)*Z.card := by
  have he := exceptional_card_bound G hNP (shortened P) (shortened_disjoint P hZJ)
    (footprint P) h hh hno (1/1000) (by norm_num)
  simpa only [pathExceptions,Fintype.card_fin] using he

/-- Every exterior vertex has fewer than3.003h neighbours in the actual
remaining path vertices, using only shortened paths and their exceptions. -/
lemma deletion_exterior (P : PathSystem G (Z : Set V) (J : Set V) Z.card)
    (hP : P.IsMinimum) (hZJ : Disjoint Z J) (h : ℕ)
    (v : V) (hv : v ∉ deletionX P h ∪ deletionY P h) :
    (((deletionY P h).filter (G.Adj v)).card : ℝ) ≤ (3003/1000 : ℝ)*h := by
  let part (i : Fin Z.card) := (shortened P i).vertices.toFinset
  have hvP := deletion_outside_footprint P h hv
  have hvX : v ∉ deletionX P h := fun hh => hv (Finset.mem_union_left _ hh)
  have hne : v ∉ exceptional G (shortened P) (footprint P) h (1/1000) := by
    intro he
    exact hvX (Finset.mem_union_right _ he)
  have hCover : ∀ w ∈ neighboursInto G v (deletionY P h), ∃ i, w ∈ part i := by
    intro w hw
    have hwY := (Finset.mem_filter.mp hw).1
    obtain ⟨hwF,hwX⟩ := Finset.mem_sdiff.mp hwY
    obtain ⟨i,hi⟩ := (Set.mem_toFinset.mp hwF)
    refine ⟨i,Set.mem_toFinset.mpr ?_⟩
    change w ∈ (afterStart (P.path i)).vertices
    rw [afterStart_vertices _ (shortened_pos P hZJ i)]
    refine ⟨hi,?_⟩
    intro he
    have hwZ : w ∈ Z := by simpa only [Set.mem_singleton_iff] using he ▸ P.start_mem i
    exact hwX (Finset.mem_union_left _ (Finset.mem_union_left _ hwZ))
  have hBound (i : Fin Z.card) : ((part i).filter (G.Adj v)).card ≤ 3 := by
    have hsub : (part i).filter (G.Adj v) ⊆ (P.path i).neighborsOn v := by
      intro w hw
      obtain ⟨hw,hadj⟩ := Finset.mem_filter.mp hw
      simp only [GraphPath.neighborsOn,Finset.mem_filter,List.mem_toFinset]
      exact ⟨shortened_subset P hZJ i (Set.mem_toFinset.mp hw),hadj⟩
    exact (Finset.card_le_card hsub).trans (hP.neighborsOn_le_three P v hvP i)
  have hc := neighbours_charged_lt G (shortened P) part (footprint P) v (deletionY P h) 3
    (fun _ _ hh => Set.mem_toFinset.mp hh)
    (fun i _ => shortened_contained P hZJ i) hCover hBound (by norm_num)
    h (1/1000) (by simpa only [footprint,Set.mem_toFinset] using hvP) hne
  dsimp [neighboursInto] at hc
  linarith

lemma deletion_path_density (P : PathSystem G (Z : Set V) (J : Set V) Z.card)
    (hP : P.IsMinimum) (hZ : 1 ≤ Z.card) (h : ℕ) (Q : Finset V) (hQ : Q ⊆ deletionY P h) :
    (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ (3/2 : ℝ)*Z.card*Q.card := by
  have hs : (Q : Set V) ⊆ P.vertices := by
    intro v hv
    exact Set.mem_toFinset.mp (Finset.mem_sdiff.mp (hQ hv)).1
  have hd := MinCost.path_density P hP hZ (Q : Set V) hs
  have hd' : (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ ((3*(Z.card : ℝ)-1)/2)*Q.card := by
    simpa only [edgeCount,SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_coe_finset] using hd
  have hnonneg : (0 : ℝ) ≤ Q.card := by positivity
  nlinarith

assert_no_sorry deletion_exterior
assert_no_sorry deletion_path_density
#print axioms deletion_exterior
end HadwigerConstant.Recursion
