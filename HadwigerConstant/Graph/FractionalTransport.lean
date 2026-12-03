import HadwigerConstant.Graph.FractionalChromaticNumber
import HadwigerConstant.Graph.InducedFlatten

/-! # Literal transport of fractional colourings and independent induced sets -/

namespace HadwigerConstant.Graph
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Transport each independent set through a graph isomorphism, adding its
weight to the image independent set. -/
def IndependentSetWeights.mapIso (c : IndependentSetWeights G) (e : G ≃g H) :
    IndependentSetWeights H :=
  c.map (fun I => I.image e) (by
    intro I hI x hx y hy hne hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact hI hx' hy' (fun he => hne (congrArg e he)) (e.map_rel_iff.mp hxy))

theorem IndependentSetWeights.mapIso_total (c : IndependentSetWeights G) (e : G ≃g H) :
    (c.mapIso e).total = c.total := c.total_map _ _

theorem IndependentSetWeights.mapIso_marginal (c : IndependentSetWeights G)
    (e : G ≃g H) (x : V) : (c.mapIso e).marginal (e x) = c.marginal x := by
  rw [IndependentSetWeights.mapIso, IndependentSetWeights.marginal_map]
  simp only [Finset.mem_image, e.injective.eq_iff, exists_eq_right, IndependentSetWeights.marginal]

/-- The transported fractional colouring retains every vertex constraint. -/
def FractionalColoring.mapIso (c : FractionalColoring G) (e : G ≃g H) :
    FractionalColoring H where
  weights := c.weights.mapIso e
  cover y := by
    have h := c.weights.mapIso_marginal e (e.symm y)
    simp only [e.apply_symm_apply] at h
    rw [h]
    exact c.cover _

theorem FractionalColoring.mapIso_total (c : FractionalColoring G) (e : G ≃g H) :
    (c.mapIso e).total = c.total := c.weights.mapIso_total e

/-- Fractional chromatic number is invariant under an actual graph isomorphism. -/
theorem fractionalChromaticNumber_iso (e : G ≃g H) :
    fractionalChromaticNumber G = fractionalChromaticNumber H := by
  apply le_antisymm
  · calc
      _ ≤ ((minimumFractionalColoring H).mapIso e.symm).total :=
        fractionalChromaticNumber_le_total G _
      _ = _ := (minimumFractionalColoring H).mapIso_total e.symm
  · calc
      _ ≤ ((minimumFractionalColoring G).mapIso e).total :=
        fractionalChromaticNumber_le_total H _
      _ = _ := (minimumFractionalColoring G).mapIso_total e

omit [Fintype V] [Fintype W] in
/-- The literal image of an independent set in an induced graph is independent
in the original graph. -/
theorem independent_flatSet (G : SimpleGraph V) (A : Finset V) (I : Finset (A : Set V))
    (hI : (G.induce (A : Set V)).IsIndepSet (I : Set (A : Set V))) :
    G.IsIndepSet (flatSet A I : Set V) := by
  intro x hx y hy hne hxy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
  exact hI hx' hy' (fun he => hne (congrArg Subtype.val he)) hxy

end
end HadwigerConstant.Graph
