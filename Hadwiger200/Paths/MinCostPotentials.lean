import Mathlib

/-!
# Finite shortest-path potentials

The residual-potential step in paper `path:density` needs finite directed
shortest paths with possibly negative arc costs. This file constructs
potentials from the absence of negative simple directed cycles. A route
may start at any node with cost zero, which is equivalent to adjoining
the paper's new zero-cost source. The construction minimises over the
finite set of vertex-simple routes and proves the arc inequalities.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.MinCost

universe u
variable {N : Type u}

/-- Cost along a directed vertex list. Empty and singleton routes have cost zero. -/
def routeCost (cost : N → N → ℝ) : List N → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => cost x y + routeCost cost (y :: rest)

@[simp] theorem routeCost_nil (cost : N → N → ℝ) : routeCost cost [] = 0 := rfl
@[simp] theorem routeCost_singleton (cost : N → N → ℝ) (v : N) :
    routeCost cost [v] = 0 := rfl

/-- Split a route at a specified occurrence of a vertex. -/
theorem routeCost_split (cost : N → N → ℝ) (before after : List N) (v : N) :
    routeCost cost (before ++ v :: after) =
      routeCost cost (before ++ [v]) + routeCost cost (v :: after) := by
  induction before with
  | nil => simp
  | cons x before ih =>
      cases before with
      | nil => simp [routeCost]
      | cons y before => simp [routeCost] at ih ⊢; linarith

/-- Appending one final arc adds precisely its arc cost. -/
theorem routeCost_append (cost : N → N → ℝ) (route : List N) (x y : N)
    (hlast : route.getLast? = some x) :
    routeCost cost (route ++ [y]) = routeCost cost route + cost x y := by
  induction route with
  | nil => simp at hlast
  | cons a rest ih =>
      cases rest with
      | nil =>
          have hax : a = x := by simpa using hlast
          subst a
          simp [routeCost]
      | cons b rest =>
          have hl : (b :: rest).getLast? = some x := by simpa using hlast
          have hi := ih hl
          simp [routeCost] at hi ⊢
          linarith

/-- The exact directed-cycle condition needed for residual shortest paths. -/
def NoNegativeSimpleCycles (arc : N → N → Prop) (cost : N → N → ℝ) : Prop :=
  ∀ v rest, (v :: rest).Nodup → (v :: rest ++ [v]).IsChain arc →
    0 ≤ routeCost cost (v :: rest ++ [v])

variable [Fintype N]

/-- All simple valid routes ending at the specified node, including its singleton route. -/
noncomputable def simpleRoutesTo (arc : N → N → Prop) (v : N) :
    Finset {route : List N // route.Nodup} := by
  classical
  exact Finset.univ.filter fun route => route.val.IsChain arc ∧ route.val.getLast? = some v

theorem simpleRoutesTo_nonempty (arc : N → N → Prop) (v : N) :
    (simpleRoutesTo arc v).Nonempty := by
  classical
  exact ⟨⟨[v], by simp⟩, by simp [simpleRoutesTo]⟩

theorem exists_minimum_route (arc : N → N → Prop) (cost : N → N → ℝ) (v : N) :
    ∃ route ∈ simpleRoutesTo arc v,
      ∀ other ∈ simpleRoutesTo arc v, routeCost cost route.val ≤ routeCost cost other.val :=
  Finset.exists_min_image _ (fun route => routeCost cost route.val)
    (simpleRoutesTo_nonempty arc v)

noncomputable def minimumRoute (arc : N → N → Prop) (cost : N → N → ℝ) (v : N) :
    {route : List N // route.Nodup} := (exists_minimum_route arc cost v).choose

theorem minimumRoute_mem (arc : N → N → Prop) (cost : N → N → ℝ) (v : N) :
    minimumRoute arc cost v ∈ simpleRoutesTo arc v :=
  (exists_minimum_route arc cost v).choose_spec.1

theorem minimumRoute_minimal (arc : N → N → Prop) (cost : N → N → ℝ) (v : N)
    (other : {route : List N // route.Nodup}) (hother : other ∈ simpleRoutesTo arc v) :
    routeCost cost (minimumRoute arc cost v).val ≤ routeCost cost other.val :=
  (exists_minimum_route arc cost v).choose_spec.2 other hother

/-- Distances from a new zero-cost source adjacent to every node. -/
noncomputable def potential (arc : N → N → Prop) (cost : N → N → ℝ) (v : N) : ℝ :=
  routeCost cost (minimumRoute arc cost v).val

/-- The singleton route gives a finite upper bound at every node. -/
theorem potential_nonpos (arc : N → N → Prop) (cost : N → N → ℝ) (v : N) :
    potential arc cost v ≤ 0 := by
  have h := minimumRoute_minimal arc cost v ⟨[v], by simp⟩
    (by simp [simpleRoutesTo])
  simpa [potential] using h

/-- Every residual arc satisfies the shortest-path inequality used in the paper. -/
theorem potential_arc_le {arc : N → N → Prop} {cost : N → N → ℝ}
    (hcycles : NoNegativeSimpleCycles arc cost) {x y : N} (hxy : arc x y) :
    potential arc cost y ≤ potential arc cost x + cost x y := by
  classical
  let route := minimumRoute arc cost x
  have hn : route.val.Nodup := route.property
  have hmem := minimumRoute_mem arc cost x
  have hc : route.val.IsChain arc := (Finset.mem_filter.mp hmem).2.1
  have hl : route.val.getLast? = some x := (Finset.mem_filter.mp hmem).2.2
  have happ : (route.val ++ [y]).IsChain arc := hc.append (by simp) (by
    intro a ha b hb
    have hax : x = a := by simpa [hl] using ha
    have hby : y = b := by simpa using hb
    simpa [hax, hby] using hxy)
  have hcost := routeCost_append cost route.val x y hl
  by_cases hymem : y ∈ route.val
  · obtain ⟨before, after, heq⟩ := List.mem_iff_append.mp hymem
    have hnodup : (before ++ y :: after).Nodup := heq ▸ hn
    have hparts := List.nodup_append'.mp hnodup
    have hprefix : (before ++ [y]).Nodup := hparts.1.append (by simp) (by
      apply List.disjoint_singleton.mpr
      intro hy
      exact List.disjoint_left.mp hparts.2.2 hy (by simp))
    have hchain : (before ++ y :: after).IsChain arc := heq ▸ hc
    have hprefixChain := (List.isChain_split.mp hchain).1
    have hprefixMem : (⟨before ++ [y], hprefix⟩ : {r : List N // r.Nodup}) ∈
        simpleRoutesTo arc y := by
      simp [simpleRoutesTo, hprefixChain]
    have hmin := minimumRoute_minimal arc cost y ⟨before ++ [y], hprefix⟩ hprefixMem
    have hcycleChain : (y :: after ++ [y]).IsChain arc := by
      have h := (heq ▸ happ : ((before ++ y :: after) ++ [y]).IsChain arc)
      have h' : (before ++ y :: (after ++ [y])).IsChain arc := by simpa using h
      exact (List.isChain_split.mp h').2
    have hcycle := hcycles y after hparts.2.1 hcycleChain
    have hsplit := routeCost_split cost before (after ++ [y]) y
    have hsplit' : routeCost cost (route.val ++ [y]) =
        routeCost cost (before ++ [y]) + routeCost cost (y :: after ++ [y]) := by
      simpa [heq] using hsplit
    unfold potential
    change routeCost cost (minimumRoute arc cost y).val ≤ routeCost cost route.val + cost x y
    linarith
  · have hnodup : (route.val ++ [y]).Nodup := hn.append (by simp)
      (List.disjoint_singleton.mpr hymem)
    have hnew : (⟨route.val ++ [y], hnodup⟩ : {r : List N // r.Nodup}) ∈
        simpleRoutesTo arc y := by
      simp [simpleRoutesTo, happ]
    have hmin := minimumRoute_minimal arc cost y ⟨route.val ++ [y], hnodup⟩ hnew
    unfold potential
    change routeCost cost (minimumRoute arc cost y).val ≤ routeCost cost route.val + cost x y
    linarith

assert_no_sorry potential_arc_le
#print axioms potential_arc_le

end HadwigerConstant.Paths.MinCost
