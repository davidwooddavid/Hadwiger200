import HadwigerConstant.Linkage.Flip

/-! # Exact indexed vertices of a literal TW flip -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan
open Graph Paths
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The flip changes exactly the middle indexed vertex. This identity
retains the actual path order needed for reverse and commuting flips. -/
theorem flipWalk_getVert (p : GraphPath G) (v : V) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft hright) (n : ℕ) :
    (flipWalk p v a hleft hright).getVert n = if n = a + 1 then v else p.walk.getVert n := by
  have ha' : a ≤ p.walk.length := by change a + 2 ≤ p.walk.length at ha; omega
  rw [flipWalk, SimpleGraph.Walk.getVert_append, SimpleGraph.Walk.take_length, Nat.min_eq_left ha']
  by_cases hna : n < a
  · rw [if_pos hna, SimpleGraph.Walk.take_getVert, Nat.min_eq_right hna.le, if_neg (by omega : n ≠ a + 1)]
  · rw [if_neg hna]
    by_cases hnaeq : n = a
    · subst n
      simp only [Nat.sub_self, SimpleGraph.Walk.getVert_zero, if_neg (by omega : a ≠ a + 1)]
    · by_cases hnext : n = a + 1
      · subst n
        have hsub : a + 1 - a = 1 := by omega
        rw [hsub, if_pos rfl]
        rfl
      · rw [if_neg hnext]
        have hnlarge : a + 2 ≤ n := by omega
        rw [SimpleGraph.Walk.getVert_cons _ _ (by omega : n - a ≠ 0),
          SimpleGraph.Walk.getVert_cons _ _ (by omega : n - a - 1 ≠ 0), SimpleGraph.Walk.drop_getVert]
        congr 1
        omega

namespace Partial
open scoped Classical
variable [DecidableEq V] {k bound : ℕ} {ends : Fin k → Bool → V} {L : Partial G ends bound}

lemma flippedPath_getVert (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft hright) (n : ℕ) :
    (flippedPath hL j p hp v hv a ha hleft hright).walk.getVert n =
      if n = a + 1 then v else p.walk.getVert n := flipWalk_getVert p v a ha hleft hright n

lemma ext_routes {K : Partial G ends bound} (h : ∀ i, L.route i = K.route i) : L = K := by
  cases L
  cases K
  cases funext h
  rfl

end Partial
end HadwigerConstant.Linkage.ThomasWollan
