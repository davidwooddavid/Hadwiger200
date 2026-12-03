import HadwigerConstant.Linkage.FlipIndices
import HadwigerConstant.Linkage.FlipFootprint
import HadwigerConstant.Linkage.FlipInverse

/-! # Actual single-coordinate updates of the partial linkage path data -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V}

noncomputable def routeVertex (L : Partial G ends bound) (i : Fin k) (n : ℕ) : Option V :=
  (L.route i).map (fun p => p.walk.getVert n)

omit [DecidableEq V] in
lemma path_eq_of_getVert {p q : GraphPath G} (hs : p.start = q.start) (ht : p.finish = q.finish)
    (h : ∀ n, p.walk.getVert n = q.walk.getVert n) : p = q := by
  cases p with
  | mk ps pt pw hp =>
    cases q with
    | mk qs qt qw hq =>
      change ps = qs at hs
      change pt = qt at ht
      cases hs
      cases ht
      have hw : pw = qw := SimpleGraph.Walk.ext_getVert h
      cases hw
      rfl

/-- Exact indexed route data determine the whole partial linkage. -/
lemma ext_routeVertex {L K : Partial G ends bound}
    (h : ∀ i n, L.routeVertex i n = K.routeVertex i n) : L = K := by
  apply ext_routes
  intro i
  cases hp : L.route i with
  | none =>
    cases hq : K.route i with
    | none => rfl
    | some q =>
      have hc := h i 0
      simp only [routeVertex, hp, hq, Option.map_none, Option.map_some] at hc
      cases hc
  | some p =>
    cases hq : K.route i with
    | none =>
      have hc := h i 0
      simp only [routeVertex, hp, hq, Option.map_none, Option.map_some] at hc
      cases hc
    | some q =>
      have hget (n : ℕ) : p.walk.getVert n = q.walk.getVert n := by
        have hc := h i n
        simpa only [routeVertex, hp, hq, Option.map_some, Option.some.injEq] using hc
      have hs : p.start = q.start := (L.start i p hp).trans (K.start i q hq).symm
      have ht : p.finish = q.finish := (L.finish i p hp).trans (K.finish i q hq).symm
      exact congrArg some (path_eq_of_getVert hs ht hget)

/-- A literal coordinate patch, proved below for every actual flip. -/
def Patches (L K : Partial G ends bound) (j : Fin k) (a : ℕ) (v : V) : Prop :=
  ∀ i n, K.routeVertex i n = if i = j ∧ n = a then some v else L.routeVertex i n

lemma flip_patches {L : Partial G ends bound} (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft hright) : Patches L (flip hL j p hp v hv a ha hleft hright) j (a + 1) v := by
  intro i n
  by_cases hij : i = j
  · subst i
    change (Function.update L.route j (some (flippedPath hL j p hp v hv a ha hleft hright)) j).map
      (fun q => q.walk.getVert n) = _
    rw [Function.update_self]
    simp only [Option.map_some, routeVertex, hp, Option.map_some, true_and]
    rw [flippedPath_getVert]
    split_ifs <;> rfl
  · rw [routeVertex, flip_route_other hL j p hp v hv a ha hleft hright i hij]
    simp only [hij, false_and, if_false]
    rfl

/-- Two different actual coordinate patches commute whenever both
orders of the actual operations have been constructed. -/
theorem Patches.commute {L K J K' J' : Partial G ends bound}
    {j l : Fin k} {a b : ℕ} {v w : V}
    (hLK : Patches L K j a v) (hKJ : Patches K J l b w)
    (hLK' : Patches L K' l b w) (hK'J' : Patches K' J' j a v)
    (hdiff : j ≠ l ∨ a ≠ b) : J = J' := by
  apply ext_routeVertex
  intro i n
  rw [hKJ i n, hLK i n, hK'J' i n, hLK' i n]
  by_cases hj : i = j ∧ n = a
  · have hl : ¬ (i = l ∧ n = b) := by
      rintro ⟨hil, hnb⟩
      rcases hdiff with hdiff | hdiff
      · exact hdiff (hj.1.symm.trans hil)
      · exact hdiff (hj.2.symm.trans hnb)
    simp only [if_pos hj, if_neg hl]
  · by_cases hl : i = l ∧ n = b
    · simp only [if_neg hj, if_pos hl]
    · simp only [if_neg hj, if_neg hl]

end HadwigerConstant.Linkage.ThomasWollan.Partial
