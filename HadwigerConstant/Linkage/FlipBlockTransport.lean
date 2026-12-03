import HadwigerConstant.Linkage.FlipRouteTransport
import HadwigerConstant.Linkage.Treacherous

/-! # Retaining an actual three-vertex block away from a flip base -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

/-- If the middle of a recorded three-vertex block avoids a flip's
three-vertex base, the entire block survives at the same positions. -/
lemma block_after_flip (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (a : ℕ)
    (l : Fin k) (q : GraphPath G) (hq : L.route l = some q)
    (w : V) (hw : w ∉ L.vertices) (d : ℕ) (hd : d + 2 ≤ q.length) (hl hr)
    (havoid : p.walk.getVert (a + 1) ∉
      ({q.walk.getVert d, q.walk.getVert (d + 1), q.walk.getVert (d + 2)} : Finset V)) :
    ∃ r : GraphPath G, (flip hL l q hq w hw d hd hl hr).route j = some r ∧
      p.length = r.length ∧ ∀ n, a ≤ n → n ≤ a + 2 → r.walk.getVert n = p.walk.getVert n := by
  obtain ⟨r, hrRoute, hlen, hget⟩ := route_after_flip hL l q hq w hw d hd hl hr j p hp
  refine ⟨r, hrRoute, hlen, ?_⟩
  intro n hnlow hnhigh
  have hnot : ¬ (j = l ∧ n = d + 1) := by
    rintro ⟨hjl, hnd⟩
    subst l
    have hpq : p = q := Option.some.inj (hp.symm.trans hq)
    subst q
    apply havoid
    have hpos : a + 1 = d ∨ a + 1 = d + 1 ∨ a + 1 = d + 2 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hpos with h | h | h
    · exact Or.inl (congrArg p.walk.getVert h)
    · exact Or.inr (Or.inl (congrArg p.walk.getVert h))
    · exact Or.inr (Or.inr (congrArg p.walk.getVert h))
  rw [hget n, if_neg hnot]

end HadwigerConstant.Linkage.ThomasWollan.Partial
