import HadwigerConstant.Graph.Massed

/-!
# Adding edges only between roots

Section4 maximises the root-edge count of a minimal massed counterexample.
Adding edges whose ends are both roots preserves the two mass conditions.
Separations of the larger graph restrict to separations of the old graph,
and no added edge is incident with a rooted separation's far-side vertices.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

/-- Restrict a separation after deleting edges, keeping its actual sides. -/
def Separation.ofLE (T : Separation H) (hGH : G ≤ H) : Separation G where
  left := T.left
  right := T.right
  cover := T.cover
  no_cross := by
    intro x hx hxr y hy hyl hxy
    exact T.no_cross x hx hxr y hy hyl (hGH hxy)

/-- Neighbourhood agreement at Y preserves exactly the edges incident with Y. -/
lemma incidentEdges_congr_on (Y : Finset V)
    (h : ∀ v ∈ Y, ∀ w, G.Adj v w ↔ H.Adj v w) : incidentEdges G Y = incidentEdges H Y := by
  ext ⟨⟨a, b⟩⟩
  simp only [mem_incidentEdges_pair]
  constructor
  · rintro ⟨hab, ha | hb⟩
    · exact ⟨(h a ha b).mp hab, Or.inl ha⟩
    · exact ⟨((h b hb a).mp hab.symm).symm, Or.inr hb⟩
  · rintro ⟨hab, ha | hb⟩
    · exact ⟨(h a ha b).mpr hab, Or.inl ha⟩
    · exact ⟨((h b hb a).mpr hab.symm).symm, Or.inr hb⟩

/-- A root-only edge addition changes no incident count away from the roots. -/
lemma rho_eq_of_root_addition (roots Y : Finset V) (hdisjoint : Disjoint Y roots)
    (hGH : G ≤ H) (hadded : ∀ v w, H.Adj v w → G.Adj v w ∨ v ∈ roots ∧ w ∈ roots) :
    rho G Y = rho H Y := by
  unfold rho
  rw [incidentEdges_congr_on Y]
  intro v hv w
  constructor
  · exact fun h => hGH h
  · intro hvw
    rcases hadded v w hvw with h | h
    · exact h
    · exact (Finset.disjoint_left.mp hdisjoint hv h.1).elim

/-- The exact mass-condition preservation used before the rigid-separation argument. -/
theorem Massed.root_addition {roots : Finset V} {mass : ℝ} (hG : Massed G roots mass)
    (hGH : G ≤ H) (hadded : ∀ v w, H.Adj v w → G.Adj v w ∨ v ∈ roots ∧ w ∈ roots) :
    Massed H roots mass := by
  refine ⟨?_, ?_⟩
  · have hrho : rho G rootsᶜ = rho H rootsᶜ :=
      rho_eq_of_root_addition roots rootsᶜ
        (Finset.disjoint_left.mpr (fun _ hv hvr => (Finset.mem_compl.mp hv) hvr)) hGH hadded
    rw [← hrho]
    exact hG.1
  · intro T hT hroots horder
    have hdisjoint : Disjoint (T.right \ T.left) roots := by
      apply Finset.disjoint_left.mpr
      intro v hv hvr
      exact (Finset.mem_sdiff.mp hv).2 (hroots hvr)
    rw [← rho_eq_of_root_addition roots (T.right \ T.left) hdisjoint hGH hadded]
    exact hG.2 (T.ofLE hGH) hT hroots horder

end HadwigerConstant.Graph
