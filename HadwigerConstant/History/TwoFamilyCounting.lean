import HadwigerConstant.History.NeighbourCounting

/-!
# Combining the two separate contraction families

A neighbour can lie on both families. Assign it to the first family
whenever possible and otherwise to the mixed family. This finite
partition avoids counting intersections as if the families were
mutually disjoint.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {I J : Type} [Fintype I] [Fintype J]
  (G : SimpleGraph V)

theorem two_family_charged_lt
    (P : I → GraphPath G) (Q : J → GraphPath G) (part : I → Finset V) (partQ : J → Finset V)
    (snapshot : Finset V) (v : V) (D : Finset V)
    (hpart : ∀ i, (part i : Set V) ⊆ (P i).vertices)
    (hpartQ : ∀ i, (partQ i : Set V) ⊆ (Q i).vertices)
    (hcontained : ∀ i, (part i).Nonempty → (P i).vertices ⊆ (snapshot : Set V))
    (hcontainedQ : ∀ i, (partQ i).Nonempty → (Q i).vertices ⊆ (snapshot : Set V))
    (hcover : ∀ w ∈ D, (∃ i, w ∈ part i) ∨ (∃ i, w ∈ partQ i))
    (hadj : ∀ w ∈ D, G.Adj v w)
    (hbound : ∀ i, ((part i).filter (G.Adj v)).card ≤ 3)
    (hboundQ : ∀ i, ((partQ i).filter (G.Adj v)).card ≤ 3)
    (t : ℕ) (η : ℝ) (hv : v ∉ snapshot)
    (hne : v ∉ exceptional G P snapshot t η) (hneQ : v ∉ exceptional G Q snapshot t η) :
    (D.card : ℝ) < 6 * ((1 + η) * t) := by
  classical
  let D₁ := D.filter (fun w => ∃ i, w ∈ part i)
  let D₂ := D \ D₁
  have hc₁ := neighbours_charged_le G P part snapshot v D₁ 3 hpart hcontained
    (fun w hw => (Finset.mem_filter.mp hw).2)
    (fun w hw => hadj w (Finset.mem_filter.mp hw).1) hbound
  have hc₂ := neighbours_charged_le G Q partQ snapshot v D₂ 3 hpartQ hcontainedQ
    (by
      intro w hw
      obtain ⟨hwD, hwNot⟩ := Finset.mem_sdiff.mp hw
      rcases hcover w hwD with hp | hq
      · exact (hwNot (Finset.mem_filter.mpr ⟨hwD, hp⟩)).elim
      · exact hq)
    (fun w hw => hadj w (Finset.mem_sdiff.mp hw).1) hboundQ
  have hcard : D.card = D₁.card + D₂.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun w => ∃ i, w ∈ part i) D)
    dsimp [D₁, D₂]
    omega
  have htP := nonexceptional_touching_lt G P snapshot v hv t η hne
  have htQ := nonexceptional_touching_lt G Q snapshot v hv t η hneQ
  have hc₁R : (D₁.card : ℝ) ≤ 3 * (touchingContained G P snapshot v).card := by exact_mod_cast hc₁
  have hc₂R : (D₂.card : ℝ) ≤ 3 * (touchingContained G Q snapshot v).card := by exact_mod_cast hc₂
  have hcardR : (D.card : ℝ) = D₁.card + D₂.card := by exact_mod_cast hcard
  nlinarith

assert_no_sorry two_family_charged_lt
#print axioms two_family_charged_lt
end HadwigerConstant.History
