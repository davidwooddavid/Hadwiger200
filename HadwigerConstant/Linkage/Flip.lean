import HadwigerConstant.Linkage.SideBounds
import HadwigerConstant.Linkage.FlipWalk

/-!
# Actual one-vertex flips of minimum TW partial linkages

The replacement walk has the old length. Minimum partial-linkage order
forces its simple-path pruning to retain that length, hence the literal
replacement walk is already simple. This proves the actual flip operation
without assuming existence of a flipped path or its optimality.
-/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

theorem IsMinimum.flip_walk_simple (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft : G.Adj v (p.walk.getVert a)) (hright : G.Adj v (p.walk.getVert (a + 2))) :
    (flipWalk p v a hleft hright).IsPath := by
  let w := flipWalk p v a hleft hright
  let q : GraphPath G := ⟨p.start, p.finish, w.bypass, w.bypass_isPath⟩
  have hwlen : w.length = p.length := flipWalk_length p v a ha hleft hright
  have hqlen : q.length ≤ p.length := w.length_bypass_le_length.trans_eq hwlen
  have hqsub : q.walk.support.toFinset ⊆ insert v (L.branch j) := by
    intro x hx
    have hxw : x ∈ w.support := w.support_bypass_subset_support (List.mem_toFinset.mp hx)
    rcases flipWalk_support_subset p v a hleft hright x hxw with hxp | hxv
    · exact Finset.mem_insert_of_mem ((branch_some j p hp).symm ▸ List.mem_toFinset.mpr hxp)
    · exact Finset.mem_insert.mpr (Or.inl hxv)
  have hnoshort := hL.no_shorter_replacement j hp v hv q (L.start j p hp) (L.finish j p hp)
    (hqlen.trans (L.length j p hp)) hqsub
  have hreverse : p.length ≤ q.length := le_of_not_gt hnoshort
  have hwb : w.length ≤ w.bypass.length := by
    change w.length ≤ q.length
    rw [hwlen]
    exact hreverse
  have heq := w.bypass_eq_self_of_length_le_length_bypass hwb
  change w.IsPath
  rw [← heq]
  exact w.bypass_isPath

noncomputable def flippedPath (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft : G.Adj v (p.walk.getVert a)) (hright : G.Adj v (p.walk.getVert (a + 2))) : GraphPath G where
  start := p.start
  finish := p.finish
  walk := flipWalk p v a hleft hright
  simple := hL.flip_walk_simple j p hp v hv a ha hleft hright

lemma flippedPath_length (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft hright) : (flippedPath hL j p hp v hv a ha hleft hright).length = p.length :=
  flipWalk_length p v a ha hleft hright

lemma flippedPath_subset (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft hright) : (flippedPath hL j p hp v hv a ha hleft hright).walk.support.toFinset ⊆ insert v (L.branch j) := by
  intro x hx
  rcases flipWalk_support_subset p v a hleft hright x (List.mem_toFinset.mp hx) with hxp | hxv
  · exact Finset.mem_insert_of_mem ((branch_some j p hp).symm ▸ List.mem_toFinset.mpr hxp)
  · exact Finset.mem_insert.mpr (Or.inl hxv)

noncomputable def flip (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft : G.Adj v (p.walk.getVert a)) (hright : G.Adj v (p.walk.getVert (a + 2))) : Partial G ends bound :=
  L.replace j v hv (flippedPath hL j p hp v hv a ha hleft hright)
    (L.start j p hp) (L.finish j p hp)
    ((flippedPath_length hL j p hp v hv a ha hleft hright).le.trans (L.length j p hp))
    (flippedPath_subset hL j p hp v hv a ha hleft hright)

lemma flip_resolvedCount (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft hright) : (flip hL j p hp v hv a ha hleft hright).resolvedCount = L.resolvedCount :=
  L.replace_resolvedCount j hp v hv _ _ _ _ _

lemma flip_order (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft hright) : (flip hL j p hp v hv a ha hleft hright).order = L.order := by
  have h := L.replace_order_identity j v hv (flippedPath hL j p hp v hv a ha hleft hright)
    (L.start j p hp) (L.finish j p hp)
    ((flippedPath_length hL j p hp v hv a ha hleft hright).le.trans (L.length j p hp))
    (flippedPath_subset hL j p hp v hv a ha hleft hright)
  rw [branch_some j p hp, List.toFinset_card_of_nodup p.simple.support_nodup,
    List.toFinset_card_of_nodup (flippedPath hL j p hp v hv a ha hleft hright).simple.support_nodup,
    SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support] at h
  have hlen := flippedPath_length hL j p hp v hv a ha hleft hright
  change (flippedPath hL j p hp v hv a ha hleft hright).walk.length = p.walk.length at hlen
  rw [hlen] at h
  change (flip hL j p hp v hv a ha hleft hright).order + _ = L.order + _ at h
  omega

lemma flip_minimum (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft hright) : (flip hL j p hp v hv a ha hleft hright).IsMinimum :=
  hL.congr (flip_resolvedCount hL j p hp v hv a ha hleft hright) (flip_order hL j p hp v hv a ha hleft hright)

end HadwigerConstant.Linkage.ThomasWollan.Partial
