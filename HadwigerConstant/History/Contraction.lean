import HadwigerConstant.Deletion.CrossCounts
import HadwigerConstant.Paths.Systems

/-!
# Contracting one disjoint saved path family

For the history exceptional-set count, each path is contracted to one
vertex and every outside vertex is retained separately. This file
constructs the actual contraction graph and its minor model. The graph
also applies to arbitrary disjoint nonempty connected blocks.
-/

set_option autoImplicit false
namespace HadwigerConstant.History.BlockContraction
open Graph Paths Deletion
open scoped Classical
universe u
variable {V : Type u} {I : Type} (G : SimpleGraph V) (B : I → Set V)

abbrev Outside := {v : V // ∀ i, v ∉ B i}
abbrev Vertex := I ⊕ Outside B

def block : Vertex B → Set V
  | .inl i => B i
  | .inr v => {v.val}

def contractedGraph : SimpleGraph (Vertex B) where
  Adj x y := x ≠ y ∧ ∃ v ∈ block B x, ∃ w ∈ block B y, G.Adj v w
  symm := ⟨by
    rintro x y ⟨hne, v, hv, w, hw, hvw⟩
    exact ⟨hne.symm, w, hw, v, hv, hvw.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem block_disjoint (hB : Pairwise (fun i j => Disjoint (B i) (B j))) :
    Pairwise (fun x y => Disjoint (block B x) (block B y)) := by
  intro x y hxy
  cases x with
  | inl i =>
    cases y with
    | inl j => exact hB (fun h => hxy (congrArg Sum.inl h))
    | inr v =>
      apply Set.disjoint_left.mpr
      intro w hw hv
      have he : w = v.val := Set.mem_singleton_iff.mp hv
      exact v.property i (he ▸ hw)
  | inr v =>
    cases y with
    | inl i =>
      apply Set.disjoint_left.mpr
      intro w hv hw
      have he : w = v.val := Set.mem_singleton_iff.mp hv
      exact v.property i (he ▸ hw)
    | inr w =>
      apply Set.disjoint_left.mpr
      intro z hzv hzw
      apply hxy
      apply congrArg Sum.inr
      exact Subtype.ext ((Set.mem_singleton_iff.mp hzv).symm.trans (Set.mem_singleton_iff.mp hzw))

def model (hconn : ∀ i, (G.induce (B i)).Connected)
    (hB : Pairwise (fun i j => Disjoint (B i) (B j))) : MinorModel G (contractedGraph G B) where
  branch := block B
  connected x := by
    cases x with
    | inl i => exact hconn i
    | inr v => exact (singletonCliqueModel G v.val).connected 0
  disjoint := block_disjoint B hB
  adjacent _ _ h := h.2

theorem noCliqueMinor_contracted (hconn : ∀ i, (G.induce (B i)).Connected)
    (hB : Pairwise (fun i j => Disjoint (B i) (B j))) {t : ℕ}
    (hno : ¬ HasCliqueMinor G t) : ¬ HasCliqueMinor (contractedGraph G B) t :=
  fun h => hno ((model G B hconn hB).hasCliqueMinor h)

variable [Fintype I]

noncomputable def touching (v : V) : Finset I :=
  Finset.univ.filter (fun i => ∃ w ∈ B i, G.Adj v w)

theorem inr_adj_inl (v : Outside B) (i : I) :
    (contractedGraph G B).Adj (.inr v) (.inl i) ↔ i ∈ touching G B v.val := by
  constructor
  · rintro ⟨_, w, hw, z, hz, hwz⟩
    have he : w = v.val := Set.mem_singleton_iff.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, he ▸ hwz⟩
  · intro h
    obtain ⟨z, hz, hvz⟩ := (Finset.mem_filter.mp h).2
    exact ⟨by simp, v.val, Set.mem_singleton _, z, hz, hvz⟩

omit [Fintype I] in
theorem path_model (P : I → GraphPath G)
    (hP : Pairwise (fun i j => Disjoint (P i).vertices (P j).vertices)) :
    Nonempty (MinorModel G (contractedGraph G (fun i => (P i).vertices))) :=
  ⟨model G (fun i => (P i).vertices) (fun i => (P i).connected_vertices) hP⟩

assert_no_sorry block_disjoint
assert_no_sorry noCliqueMinor_contracted
assert_no_sorry inr_adj_inl
assert_no_sorry path_model
#print axioms path_model
end HadwigerConstant.History.BlockContraction
