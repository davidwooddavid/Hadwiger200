import HadwigerConstant.Linkage.RoutePatches

/-! # Exact route transport across a single actual flip -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

/-- Every route after a flip comes from a route of the same length before
it, with the one specified vertex-coordinate changed. -/
lemma route_before_flip (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ)
    (ha : a + 2 ≤ p.length) (hl hr) (l : Fin k) (q : GraphPath G)
    (hq : (flip hL j p hp v hv a ha hl hr).route l = some q) :
    ∃ r : GraphPath G, L.route l = some r ∧ r.length = q.length ∧
      ∀ n, q.walk.getVert n = if l = j ∧ n = a + 1 then v else r.walk.getVert n := by
  by_cases hlj : l = j
  · subst l
    have hq' : flippedPath hL j p hp v hv a ha hl hr = q := by
      have hh : some (flippedPath hL j p hp v hv a ha hl hr) = some q := by
        change Function.update L.route j (some (flippedPath hL j p hp v hv a ha hl hr)) j = some q at hq
        simpa only [Function.update_self] using hq
      exact Option.some.inj hh
    subst q
    refine ⟨p, hp, ?_, ?_⟩
    · exact (flippedPath_length hL j p hp v hv a ha hl hr).symm
    · intro n
      simpa only [true_and] using flippedPath_getVert hL j p hp v hv a ha hl hr n
  · have hq' : L.route l = some q := by
      simpa only [flip_route_other hL j p hp v hv a ha hl hr l hlj] using hq
    refine ⟨q, hq', rfl, ?_⟩
    intro n
    simp only [hlj, false_and, if_false]

/-- Every resolved old route has a resolved new route with the same
length and the exact single-coordinate update. -/
lemma route_after_flip (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ)
    (ha : a + 2 ≤ p.length) (hl hr) (l : Fin k) (r : GraphPath G)
    (hrOld : L.route l = some r) :
    ∃ q : GraphPath G, (flip hL j p hp v hv a ha hl hr).route l = some q ∧
      r.length = q.length ∧
      ∀ n, q.walk.getVert n = if l = j ∧ n = a + 1 then v else r.walk.getVert n := by
  by_cases hlj : l = j
  · subst l
    have hrp : r = p := Option.some.inj (hrOld.symm.trans hp)
    subst r
    refine ⟨flippedPath hL j p hp v hv a ha hl hr, ?_, ?_, ?_⟩
    · change Function.update L.route j (some (flippedPath hL j p hp v hv a ha hl hr)) j = _
      exact Function.update_self _ _ _
    · exact (flippedPath_length hL j p hp v hv a ha hl hr).symm
    · intro n
      simpa only [true_and] using flippedPath_getVert hL j p hp v hv a ha hl hr n
  · refine ⟨r, ?_, rfl, ?_⟩
    · rw [flip_route_other hL j p hp v hv a ha hl hr l hlj]
      exact hrOld
    · intro n
      simp only [hlj, false_and, if_false]

end HadwigerConstant.Linkage.ThomasWollan.Partial
