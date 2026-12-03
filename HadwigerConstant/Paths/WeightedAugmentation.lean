import HadwigerConstant.Paths.WeightedLevelIntervals
import HadwigerConstant.Paths.WeightedExterior

/-!
# The deleted set and sparse new vertices of weighted augmentation

The exceptional vertices are exactly the non-C positive intervals whose
left endpoints are at most one above the gate. Conservation forces all
these endpoints to equal that level and bounds their number by a. The
same conservation bound supplies the paper's induced-subset edge charge.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit

open scoped Classical
open Flows
open Graph

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {W C T K : Finset V} {a : ℕ}

noncomputable def Certificate.deleted {P : MixedSystem G W C T a} (C₀ : Certificate K P) : Finset V :=
  Finset.univ.filter (fun v => v ∈ P.vertices ∧ v ∉ K ∧ v ∉ C ∧ C₀.minus v ≤ C₀.gate + 1)

theorem Certificate.deleted_subset {P : MixedSystem G W C T a} (C₀ : Certificate K P) :
    ∀ v ∈ C₀.deleted, v ∈ P.vertices ∧ v ∉ K ∧ v ∉ C := by
  intro v hv
  obtain ⟨_, hvP, hvK, hvC, _⟩ := Finset.mem_filter.mp hv
  exact ⟨hvP, hvK, hvC⟩

theorem Certificate.deleted_card {P : MixedSystem G W C T a}
    (C₀ : Certificate K P) (P₀ : MixedSystem G W C T 0)
    (hK : P₀.vertices ⊆ (K : Set V)) (hCK : Disjoint C K) : C₀.deleted.card ≤ a := by
  have hs : C₀.deleted ⊆ C₀.positiveCrossing (C₀.gate + 2) := by
    intro v hv
    obtain ⟨_, hvP, hvK, hvC, hl⟩ := Finset.mem_filter.mp hv
    have heq : C₀.minus v = C₀.gate + 1 :=
      le_antisymm hl (C₀.nonC_positive_left P₀ hK hCK v hvP hvK hvC)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvP, hvK,
      by linarith, by linarith [C₀.positive_length v hvP hvK]⟩
  exact (Finset.card_le_card hs).trans (C₀.positive_crossing_bound P₀ hK _)

/-- Paper 6.6(i), with every domain exclusion explicit. -/
theorem Certificate.unused_C_no_neighbor {P : MixedSystem G W C T a}
    (C₀ : Certificate K P) (hTK : T ⊆ K) (hCK : Disjoint C K)
    (v : V) (hvC : v ∈ C) (hvP : v ∉ P.vertices)
    (u : V) (huP : u ∈ P.vertices) (huK : u ∉ K) (huC : u ∉ C) (huE : u ∉ C₀.deleted) :
    ¬ G.Adj v u := by
  intro hadj
  have hvK : v ∉ K := fun hv => Finset.disjoint_left.mp hCK hvC hv
  have hvT : v ∉ T := fun hv => hvK (hTK hv)
  have hg := C₀.gate_forward v hvC
  have hf := C₀.vertex_forward v hvP
  simp only [outsideWeight, if_neg hvK] at hf
  have he := C₀.graph_forward v u hadj hvT huC
  apply huE
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huP, huK, huC, by linarith⟩

/-- Paper 6.6(iii), for every induced vertex subset of U minus C. -/
theorem Certificate.new_vertices_density {P : MixedSystem G W C T a}
    (C₀ : Certificate K P) (P₀ : MixedSystem G W C T 0)
    (hK : P₀.vertices ⊆ (K : Set V)) (hTK : T ⊆ K) (ha : 1 ≤ a)
    (S : Set V) (hS : ∀ v ∈ S, v ∈ P.vertices ∧ v ∉ K ∧ v ∉ C) :
    (edgeCount (G.induce S) : ℝ) ≤ ((3 * (a : ℝ) - 1) / 2) * Fintype.card S := by
  let left : S → ℝ := fun v => C₀.minus v.val
  let right : S → ℝ := fun v => C₀.plus v.val
  have hlen : ∀ v : S, left v + 1 ≤ right v := by
    intro v
    exact C₀.positive_length v (hS v v.property).1 (hS v v.property).2.1
  have hcross : ∀ r : ℝ, (Finset.univ.filter (fun v : S => left v < r ∧ r ≤ right v)).card ≤ a := by
    intro r
    let F := Finset.univ.filter (fun v : S => left v < r ∧ r ≤ right v)
    have hsub : F.image Subtype.val ⊆ C₀.positiveCrossing r := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨_, hl, hr⟩ := Finset.mem_filter.mp hw
      obtain ⟨hvP, hvK, _⟩ := hS w w.property
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvP, hvK, hl, hr⟩
    have h := (Finset.card_le_card hsub).trans (C₀.positive_crossing_bound P₀ hK r)
    rwa [Finset.card_image_iff.mpr Subtype.val_injective.injOn] at h
  have hadj : ∀ v w : S, (G.induce S).Adj v w → left v ≤ right w ∧ left w ≤ right v := by
    intro v w hvw
    have hvT : v.val ∉ T := fun hv => (hS v v.property).2.1 (hTK hv)
    have hwT : w.val ∉ T := fun hw => (hS w w.property).2.1 (hTK hw)
    exact ⟨C₀.graph_forward w v hvw.symm hwT (hS v v.property).2.2,
      C₀.graph_forward v w hvw hvT (hS w w.property).2.2⟩
  have hn := Graph.edge_count_of_level_bounds (G.induce S) left right a hlen hcross hadj
  have ha' : 1 ≤ 3 * a := by omega
  have hr : (2 : ℝ) * edgeCount (G.induce S) ≤ (3 * (a : ℝ) - 1) * Fintype.card S := by
    exact_mod_cast hn
  linarith

assert_no_sorry Certificate.deleted_card
assert_no_sorry Certificate.unused_C_no_neighbor
assert_no_sorry Certificate.new_vertices_density
#print axioms Certificate.new_vertices_density

end HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit
