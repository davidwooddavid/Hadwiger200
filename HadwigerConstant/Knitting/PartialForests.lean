import HadwigerConstant.Knitting.TerminalTrees

/-!
# Actual partial terminal forests and their lexicographic choice

Components retain an owner terminal group, a nonempty terminal subset
and an actual terminal tree. Disjoint component supports form the
paper's forests, grouped by their owners. The initial family has one
isolated terminal tree per terminal, and the two minimisation criteria
are component count followed by total vertex order.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting

open scoped Classical

universe u v
variable {V : Type u} {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}

structure ForestPiece (G : SimpleGraph V) (groups : I → Finset V) where
  owner : I
  roots : Finset V
  roots_sub : roots ⊆ groups owner
  tree : TerminalTree G roots

structure PartialForest (G : SimpleGraph V) (groups : I → Finset V) where
  components : Finset (ForestPiece G groups)
  disjoint : ∀ A ∈ components, ∀ B ∈ components, A ≠ B → Disjoint A.tree.vertices B.tree.vertices
  covers : ∀ i r, r ∈ groups i → ∃ A ∈ components, A.owner = i ∧ r ∈ A.roots

namespace PartialForest

noncomputable def vertices (F : PartialForest G groups) : Finset V :=
  F.components.biUnion (fun A => A.tree.vertices)

noncomputable def order (F : PartialForest G groups) : ℕ := F.vertices.card

noncomputable def ownerComponents (F : PartialForest G groups) (i : I) : Finset (ForestPiece G groups) :=
  F.components.filter (fun A => A.owner = i)

noncomputable def ownerVertices (F : PartialForest G groups) (i : I) : Finset V :=
  (F.ownerComponents i).biUnion (fun A => A.tree.vertices)

theorem component_subset (F : PartialForest G groups) (A : ForestPiece G groups) (hA : A ∈ F.components) :
    A.tree.vertices ⊆ F.vertices := Finset.subset_biUnion_of_mem (fun B => B.tree.vertices) hA

theorem roots_mem_vertices (F : PartialForest G groups) (i : I) (r : V) (hr : r ∈ groups i) : r ∈ F.vertices := by
  obtain ⟨A, hA, _, hrA⟩ := F.covers i r hr
  exact F.component_subset A hA (A.tree.contains hrA)

/-- The terminals of a component are exactly the terminals of its owner that lie in it. -/
theorem roots_exact (F : PartialForest G groups) (A : ForestPiece G groups) (hA : A ∈ F.components) :
    A.roots = groups A.owner ∩ A.tree.vertices := by
  apply Finset.Subset.antisymm
  · intro r hr
    exact Finset.mem_inter.mpr ⟨A.roots_sub hr, A.tree.contains hr⟩
  · intro r hr
    obtain ⟨hrG, hrA⟩ := Finset.mem_inter.mp hr
    obtain ⟨B, hB, _, hrB⟩ := F.covers A.owner r hrG
    have hBA : B = A := by
      by_contra hne
      exact Finset.disjoint_left.mp (F.disjoint B hB A hA hne) (B.tree.contains hrB) hrA
    simpa [hBA] using hrB

theorem component_avoids_other_group (F : PartialForest G groups) (A : ForestPiece G groups)
    (hA : A ∈ F.components) (i : I) (hi : i ≠ A.owner) : Disjoint A.tree.vertices (groups i) := by
  apply Finset.disjoint_left.mpr
  intro r hrA hri
  obtain ⟨B, hB, howner, hrB⟩ := F.covers i r hri
  have hne : A ≠ B := by
    intro h
    apply hi
    exact howner.symm.trans (congrArg ForestPiece.owner h).symm
  exact Finset.disjoint_left.mp (F.disjoint A hA B hB hne) hrA (B.tree.contains hrB)

def IsMinimum (F : PartialForest G groups) (bound : ℕ) : Prop :=
  F.order ≤ bound ∧ ∀ F' : PartialForest G groups, F'.order ≤ bound →
    F.components.card ≤ F'.components.card ∧
      (F.components.card = F'.components.card → F.order ≤ F'.order)

/-- The paper's two successive natural-number minima require no finite search axiom. -/
theorem exists_minimum (bound : ℕ)
    (hex : ∃ F : PartialForest G groups, F.order ≤ bound) :
    ∃ F : PartialForest G groups, F.IsMinimum bound := by
  have hcomp : ∃ c : ℕ, ∃ F : PartialForest G groups, F.order ≤ bound ∧ F.components.card = c := by
    obtain ⟨F, hF⟩ := hex
    exact ⟨F.components.card, F, hF, rfl⟩
  have horder : ∃ n : ℕ, ∃ F : PartialForest G groups,
      F.order ≤ bound ∧ F.components.card = Nat.find hcomp ∧ F.order = n := by
    obtain ⟨F, hF, hcard⟩ := Nat.find_spec hcomp
    exact ⟨F.order, F, hF, hcard, rfl⟩
  obtain ⟨F, hF, hcard, hsize⟩ := Nat.find_spec horder
  refine ⟨F, hF, ?_⟩
  intro F' hF'
  have hc : F.components.card ≤ F'.components.card := by
    rw [hcard]
    exact Nat.find_min' hcomp ⟨F', hF', rfl⟩
  refine ⟨hc, ?_⟩
  intro heq
  rw [hsize]
  exact Nat.find_min' horder ⟨F', hF', heq.symm.trans hcard, rfl⟩

end PartialForest

variable [Fintype I]

noncomputable def singletonForestPiece (G : SimpleGraph V) (groups : I → Finset V)
    (r : Σ i, ↥(groups i)) : ForestPiece G groups where
  owner := r.1
  roots := {r.2.val}
  roots_sub := Finset.singleton_subset_iff.mpr r.2.property
  tree := singletonTerminalTree G r.2.val

noncomputable def singletonPartialForest (G : SimpleGraph V) (groups : I → Finset V)
    (hdisj : Pairwise fun i j => Disjoint (groups i) (groups j)) : PartialForest G groups where
  components := Finset.univ.image (singletonForestPiece G groups)
  disjoint := by
    intro A hA B hB hne
    obtain ⟨⟨i, x⟩, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨⟨j, y⟩, _, rfl⟩ := Finset.mem_image.mp hB
    simp only [singletonForestPiece, singletonTerminalTree_vertices]
    apply Finset.disjoint_singleton.mpr
    intro hxy
    have hij : i = j := by
      by_contra hij
      exact Finset.disjoint_left.mp (hdisj hij) x.property (hxy ▸ y.property)
    subst j
    have hsub : x = y := Subtype.ext hxy
    subst y
    exact hne rfl
  covers := by
    intro i r hr
    refine ⟨singletonForestPiece G groups ⟨i, ⟨r, hr⟩⟩,
      Finset.mem_image.mpr ⟨⟨i, ⟨r, hr⟩⟩, Finset.mem_univ _, rfl⟩, rfl, ?_⟩
    exact Finset.mem_singleton_self _

theorem singletonPartialForest_vertices (hdisj : Pairwise fun i j => Disjoint (groups i) (groups j)) :
    (singletonPartialForest G groups hdisj).vertices = Finset.univ.biUnion groups := by
  ext r
  simp only [PartialForest.vertices, singletonPartialForest, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨A, ⟨⟨i, x⟩, rfl⟩, hr⟩
    have he : r = x.val := by simpa [singletonForestPiece] using hr
    exact ⟨i, he.symm ▸ x.property⟩
  · rintro ⟨i, hr⟩
    refine ⟨singletonForestPiece G groups ⟨i, ⟨r, hr⟩⟩, ⟨⟨i, ⟨r, hr⟩⟩, rfl⟩, ?_⟩
    simp [singletonForestPiece]

assert_no_sorry PartialForest.exists_minimum
assert_no_sorry singletonPartialForest_vertices
#print axioms PartialForest.exists_minimum

end HadwigerConstant.Knitting
