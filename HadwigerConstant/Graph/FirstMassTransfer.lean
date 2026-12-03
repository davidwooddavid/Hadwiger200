import HadwigerConstant.Graph.IncidentDecomposition
import HadwigerConstant.Graph.MassedExtraction

/-!
# The first mass inequality after removing a far side

In Section4 the second mass condition pays for the vertices removed from
a rigid separation. Exact vertex and edge decompositions leave a strict
first mass inequality on the near side. Adding clique edges there can
only increase the remaining incident count.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

/-- Adding graph edges cannot decrease any incident-edge count. -/
lemma rho_le_of_le (hGH : G ≤ H) (Y : Finset V) : rho G Y ≤ rho H Y := by
  apply Finset.card_le_card
  rintro ⟨⟨v, w⟩⟩ he
  obtain ⟨hvw, hY⟩ := (mem_incidentEdges_pair G Y v w).mp he
  exact (mem_incidentEdges_pair H Y v w).mpr ⟨hGH hvw, hY⟩

lemma Separation.nonroots_card_decomposition (T : Separation G) (roots : Finset V)
    (hroots : roots ⊆ T.left) :
    rootsᶜ.card = (T.right \ T.left).card + (T.left \ roots).card := by
  have heq : rootsᶜ = (T.right \ T.left) ∪ (T.left \ roots) := by
    ext v
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    have hcover := T.mem_left_or_right v
    have hr : v ∈ roots → v ∈ T.left := fun h => hroots h
    tauto
  have hd : Disjoint (T.right \ T.left) (T.left \ roots) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp hw).1
  rw [heq, Finset.card_union_of_disjoint hd]

/-- Strict first mass survives restriction to the near side, even after
an arbitrary edge addition. This is the displayed subtraction in Section4. -/
theorem Separation.first_mass_near (T : Separation G) (roots : Finset V)
    (hroots : roots ⊆ T.left) (mass : ℝ)
    (hfirst : mass * rootsᶜ.card < (rho G rootsᶜ : ℝ))
    (hfar : (rho G (T.right \ T.left) : ℝ) ≤ mass * (T.right \ T.left).card)
    (hGH : G ≤ H) :
    mass * (T.left \ roots).card <
      (rho (H.induce (T.left : Set V))
        ((T.left \ roots).subtype (fun v => v ∈ (T.left : Set V))) : ℝ) := by
  have hedge : (rho G rootsᶜ : ℝ) = (rho G (T.right \ T.left) : ℝ) +
      rho (G.induce (T.left : Set V))
        ((T.left \ roots).subtype (fun v => v ∈ (T.left : Set V))) := by
    exact_mod_cast T.rho_decomposition G roots hroots
  have hcard : (rootsᶜ.card : ℝ) = ((T.right \ T.left).card : ℝ) + (T.left \ roots).card := by
    exact_mod_cast T.nonroots_card_decomposition roots hroots
  have hmono : (rho (G.induce (T.left : Set V))
      ((T.left \ roots).subtype (fun v => v ∈ (T.left : Set V))) : ℝ) ≤
      rho (H.induce (T.left : Set V))
        ((T.left \ roots).subtype (fun v => v ∈ (T.left : Set V))) := by
    exact_mod_cast rho_le_of_le (G := G.induce (T.left : Set V))
      (H := H.induce (T.left : Set V)) (fun _ _ h => hGH h) _
  rw [hcard] at hfirst
  nlinarith

omit [Fintype V] in
/-- The complement of the retained roots consists exactly of near non-roots. -/
lemma subtype_roots_compl (A roots : Finset V) :
    (roots.subtype (fun v => v ∈ (A : Set V)))ᶜ =
      (A \ roots).subtype (fun v => v ∈ (A : Set V)) := by
  ext v
  simp only [Finset.mem_compl, Finset.mem_subtype, Finset.mem_sdiff]
  have hv := v.property
  tauto

/-- The same strict inequality in the literal induced rooted-pair convention. -/
theorem Separation.first_mass_near_roots (T : Separation G) (roots : Finset V)
    (hroots : roots ⊆ T.left) (mass : ℝ)
    (hfirst : mass * rootsᶜ.card < (rho G rootsᶜ : ℝ))
    (hfar : (rho G (T.right \ T.left) : ℝ) ≤ mass * (T.right \ T.left).card)
    (hGH : G ≤ H) :
    mass * (roots.subtype (fun v => v ∈ (T.left : Set V)))ᶜ.card <
      (rho (H.induce (T.left : Set V))
        (roots.subtype (fun v => v ∈ (T.left : Set V)))ᶜ : ℝ) := by
  rw [subtype_roots_compl]
  have hcard : ((T.left \ roots).subtype (fun v => v ∈ (T.left : Set V))).card =
      (T.left \ roots).card := by
    rw [Finset.card_subtype]
    apply congrArg Finset.card
    exact Finset.filter_eq_self.mpr (fun _ h => (Finset.mem_sdiff.mp h).1)
  rw [hcard]
  exact T.first_mass_near roots hroots mass hfirst hfar hGH

/-- When the first condition holds but massedness fails, the second
condition has an explicit strict violating separation. -/
theorem exists_violation_of_not_massed (roots : Finset V) (mass : ℝ)
    (hfirst : mass * rootsᶜ.card < (rho G rootsᶜ : ℝ))
    (hbad : ¬ Massed G roots mass) : ∃ T : Separation G, ViolatesMass G roots mass T := by
  by_contra hn
  apply hbad
  refine ⟨hfirst, ?_⟩
  intro T hT hroots horder
  by_contra hbound
  exact hn ⟨T, hT, hroots, horder, lt_of_not_ge hbound⟩

end HadwigerConstant.Graph
