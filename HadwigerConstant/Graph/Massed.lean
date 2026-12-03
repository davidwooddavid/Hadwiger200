import HadwigerConstant.Graph.IncidentEdges
import HadwigerConstant.Graph.Separation

/-!
# Massed pairs and the final knitting mass inequality

The two mass conditions follow Sections3--4. The first is strict. The
second is imposed only on nontrivial separations rooted at the terminal
set and of order smaller than its size.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The paper's lambda-massed pair with prescribed root set. -/
def Massed (roots : Finset V) (mass : ℝ) : Prop :=
  mass * (rootsᶜ.card : ℝ) < (rho G rootsᶜ : ℝ) ∧
    ∀ T : Separation G, T.Nontrivial → roots ⊆ T.left → T.order < roots.card →
      (rho G (T.right \ T.left) : ℝ) ≤ mass * (T.right \ T.left).card

/-- The strict first mass inequality forces a non-root vertex. -/
lemma Massed.nonroots_nonempty {roots : Finset V} {mass : ℝ} (h : Massed G roots mass) :
    rootsᶜ.Nonempty := by
  by_contra hnone
  have heq : rootsᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnone
  have hfirst := h.1
  simp [heq] at hfirst

/-- The mass conditions at the end of Section4 follow from connectivity and
the stated minimum-degree bound. Strictness uses a genuine crossing edge. -/
theorem massed_of_vertexConnected {m : ℕ} (hG : VertexConnected G m)
    (roots : Finset V) (hroots : roots.Nonempty) (hsize : roots.card ≤ m)
    (mass : ℝ) (hdegree : ∀ v, 2 * mass ≤ (G.degree v : ℝ)) : Massed G roots mass := by
  have hm : 0 < m := lt_of_lt_of_le (Finset.card_pos.mpr hroots) hsize
  have hproper : roots.card < Fintype.card V := lt_of_le_of_lt hsize hG.1
  have hnonroots : rootsᶜ.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_compl]
    omega
  refine ⟨?_, ?_⟩
  · exact rho_gt_of_degree_bound G (VertexConnected.connected G hG hm) rootsᶜ hnonroots
      (by simpa using hroots) mass (fun v _ => hdegree v)
  · intro T hT _ horder
    have hlarge := T.order_ge_of_vertexConnected hG hT
    have hsmall : T.order < m := lt_of_lt_of_le horder hsize
    exact (not_lt_of_ge hlarge hsmall).elim

end HadwigerConstant.Graph
