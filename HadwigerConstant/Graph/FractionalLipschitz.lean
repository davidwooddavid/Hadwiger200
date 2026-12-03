import HadwigerConstant.Graph.FractionalChromaticNumber
import HadwigerConstant.Graph.IndexedIndependentWeights
import Mathlib.Data.Finset.SymmDiff

/-!
# Changing an induced vertex set costs at most one per vertex

Paper `sg:concentration` uses that adding or deleting a vertex changes the
fractional chromatic number by at most one. This file proves the full finite-set
version directly. Restrict an optimal colouring on `B` to `A∩B`, then add one
singleton colour for each vertex of `A\B`. Coincident projected independent
sets have their weights added. No unproved graph-isomorphism identification
or fractional-colouring subadditivity is used.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical symmDiff

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

/-- Restrict an independent set of `G[B]` to `A∩B` and express it on the actual
vertex type of `G[A]`, as in the deletion step of `sg:concentration`. -/
def inducedIntersectionProjection (A B : Finset V) (I : Finset (B : Set V)) :
    Finset (A : Set V) :=
  Finset.univ.filter (fun x => ∃ hB : x.val ∈ B, (⟨x.val, hB⟩ : (B : Set V)) ∈ I)

/-- Restricting the vertex set preserves independence in paper `sg:concentration`. -/
theorem inducedIntersectionProjection_independent (A B : Finset V) (I : Finset (B : Set V))
    (hI : (G.induce (B : Set V)).IsIndepSet (I : Set (B : Set V))) :
    (G.induce (A : Set V)).IsIndepSet (inducedIntersectionProjection A B I : Set (A : Set V)) := by
  intro x hx y hy hxy hadj
  obtain ⟨hxB, hxI⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨hyB, hyI⟩ := (Finset.mem_filter.mp hy).2
  have hne : (⟨x.val, hxB⟩ : (B : Set V)) ≠ ⟨y.val, hyB⟩ := by
    intro h
    have heq := congrArg Subtype.val h
    exact hxy (Subtype.ext heq)
  exact hI hxI hyI hne hadj

/-- Membership of a surviving vertex is unchanged by the deletion projection
in paper `sg:concentration`. -/
theorem mem_inducedIntersectionProjection (A B : Finset V) (I : Finset (B : Set V))
    (x : (A : Set V)) (hxB : x.val ∈ B) :
    x ∈ inducedIntersectionProjection A B I ↔ (⟨x.val, hxB⟩ : (B : Set V)) ∈ I := by
  simp only [inducedIntersectionProjection, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hB, hI⟩
    exact hI
  · intro hI
    exact ⟨hxB, hI⟩

/-- The fractional weights after the deletion step of paper `sg:concentration`. -/
def FractionalColoring.projectToInduced {B : Finset V}
    (c : FractionalColoring (G.induce (B : Set V))) (A : Finset V) :
    IndependentSetWeights (G.induce (A : Set V)) :=
  c.weights.map (inducedIntersectionProjection A B) (inducedIntersectionProjection_independent A B)

/-- Deleting vertices preserves total fractional weight in `sg:concentration`,
including weights whose projections coincide or become empty. -/
theorem FractionalColoring.projectToInduced_total {B : Finset V}
    (c : FractionalColoring (G.induce (B : Set V))) (A : Finset V) :
    (c.projectToInduced A).total = c.total := c.weights.total_map _ _

/-- Every surviving vertex keeps exactly its original fractional coverage
in the deletion step of paper `sg:concentration`. -/
theorem FractionalColoring.projectToInduced_marginal {B : Finset V}
    (c : FractionalColoring (G.induce (B : Set V))) (A : Finset V)
    (x : (A : Set V)) (hxB : x.val ∈ B) :
    (c.projectToInduced A).marginal x = c.weights.marginal ⟨x.val, hxB⟩ := by
  rw [FractionalColoring.projectToInduced, IndependentSetWeights.marginal_map]
  apply Finset.sum_congr rfl
  intro I _
  simp only [mem_inducedIntersectionProjection A B I x hxB]
  by_cases h : (⟨x.val, hxB⟩ : (B : Set V)) ∈ I <;> simp [h]

/-- One singleton colour for each added vertex in paper `sg:concentration`. -/
def outsideSingletonWeights (G : SimpleGraph V) (A B : Finset V) :
    IndependentSetWeights (G.induce (A : Set V)) :=
  IndependentSetWeights.ofIndexed (fun x : (A : Set V) => {x})
    (fun _ => by simp [SimpleGraph.IsIndepSet])
    (fun x => if x.val ∈ B then 0 else 1) (fun _ => by split_ifs <;> norm_num)

/-- Each added vertex receives one singleton unit in paper `sg:concentration`. -/
theorem outsideSingletonWeights_marginal (A B : Finset V) (x : (A : Set V)) :
    (outsideSingletonWeights G A B).marginal x = if x.val ∈ B then 0 else 1 := by
  rw [outsideSingletonWeights, IndependentSetWeights.marginal_ofIndexed]
  simp

/-- The exact total cost of adding `A\B` in paper `sg:concentration`. -/
theorem outsideSingletonWeights_total (A B : Finset V) :
    (outsideSingletonWeights G A B).total = ((A \ B).card : ℝ) := by
  rw [outsideSingletonWeights, IndependentSetWeights.total_ofIndexed]
  let Q : Finset (A : Set V) := Finset.univ.filter (fun x => x.val ∉ B)
  have hcount : (∑ x : (A : Set V), if x.val ∈ B then (0 : ℝ) else 1) = (Q.card : ℝ) := by
    simpa only [Q, ite_not] using
      (Finset.sum_boole (R := ℝ) (fun x : (A : Set V) => x.val ∉ B) Finset.univ)
  have himage : Q.image Subtype.val = A \ B := by
    ext v
    constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_sdiff.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩
    · intro hv
      obtain ⟨hvA, hvB⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_image.mpr ⟨⟨v, hvA⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩, rfl⟩
  have hcard : Q.card = (A \ B).card := by
    rw [← Finset.card_image_of_injective Q Subtype.val_injective, himage]
  rw [hcard] at hcount
  exact hcount

/-- The directed induced-set deletion/addition bound used in `sg:concentration`. -/
theorem fractionalChromaticNumber_induce_le_add_sdiff (A B : Finset V) :
    fractionalChromaticNumber (G.induce (A : Set V)) ≤
      fractionalChromaticNumber (G.induce (B : Set V)) + ((A \ B).card : ℝ) := by
  let c := minimumFractionalColoring (G.induce (B : Set V))
  let w := c.projectToInduced A
  let z := outsideSingletonWeights G A B
  let colour : FractionalColoring (G.induce (A : Set V)) :=
    { weights := w.add z
      cover x := by
        rw [IndependentSetWeights.marginal_add]
        by_cases hxB : x.val ∈ B
        · have hcover : 1 ≤ w.marginal x := by
            rw [FractionalColoring.projectToInduced_marginal c A x hxB]
            exact c.cover ⟨x.val, hxB⟩
          exact hcover.trans (le_add_of_nonneg_right (z.marginal_nonneg x))
        · have hz : z.marginal x = 1 := by
            rw [outsideSingletonWeights_marginal, if_neg hxB]
          rw [hz]
          linarith [w.marginal_nonneg x] }
  calc
    fractionalChromaticNumber (G.induce (A : Set V)) ≤ colour.total :=
      fractionalChromaticNumber_le_total _ colour
    _ = c.total + ((A \ B).card : ℝ) := by
      change (w.add z).total = _
      rw [IndependentSetWeights.total_add, FractionalColoring.projectToInduced_total,
        outsideSingletonWeights_total]
    _ = _ := rfl

/-- The exact fractional-chromatic sensitivity used in paper `sg:concentration`.
Adding or deleting each vertex costs at most one. -/
theorem abs_fractionalChromaticNumber_induce_sub_le_symmDiff (A B : Finset V) :
    |fractionalChromaticNumber (G.induce (A : Set V)) -
      fractionalChromaticNumber (G.induce (B : Set V))| ≤ ((A ∆ B).card : ℝ) := by
  have hAB := fractionalChromaticNumber_induce_le_add_sdiff (G := G) A B
  have hBA := fractionalChromaticNumber_induce_le_add_sdiff (G := G) B A
  have hleft : ((A \ B).card : ℝ) ≤ ((A ∆ B).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card (show A \ B ⊆ A ∆ B from
      fun x hx => Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx))))
  have hright : ((B \ A).card : ℝ) ≤ ((A ∆ B).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card (show B \ A ⊆ A ∆ B from
      fun x hx => Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hx))))
  rw [abs_le]
  constructor <;> linarith

end

end HadwigerConstant.Graph
