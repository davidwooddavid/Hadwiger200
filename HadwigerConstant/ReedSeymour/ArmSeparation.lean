import HadwigerConstant.ReedSeymour.ShortestSetPath

/-!
# The actual arms are disjoint and have no cross edges except at their ends

These are the two separation arguments following the equal-parity choice
in Reed--Seymour Section2. A forbidden intersection or cross edge supplies
a literal walk avoiding the separating last vertex.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Paths
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {U A A' B : Set V}

def SeparatesSet (G : SimpleGraph V) (U A B : Set V) (v : V) : Prop :=
  ∀ {x y : V} (p : G.Walk x y), x ∈ A → y ∈ B →
    (∀ z ∈ p.support, z ∈ U) → v ∈ p.support

theorem shortest_arms_disjoint {p q : GraphPath G}
    (hp : IsShortestSetPath (U := U) (A := A) (B := B) p)
    (hq : IsShortestSetPath (U := U) (A := A') (B := B) q)
    (hsep : SeparatesSet G U A B p.finish) (hne : p.finish ≠ q.finish) :
    Disjoint p.vertices q.vertices := by
  have hvq : p.finish ∉ q.vertices := fun hv => hne (hq.finish_unique p.finish hv hp.2.1)
  apply Set.disjoint_left.mpr
  intro z hzp hzq
  have hnez : p.finish ≠ z := by intro he; apply hvq; simpa [he] using hzq
  have hvp := SimpleGraph.Walk.endpoint_notMem_support_takeUntil p.simple hzp hnez
  let w := (p.walk.takeUntil z hzp).append (q.walk.dropUntil z hzq)
  have hworld : ∀ x ∈ w.support, x ∈ U := by
    intro x hx
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with hx | hx
    · exact hp.2.2.1 (p.walk.support_takeUntil_subset_support hzp hx)
    · exact hq.2.2.1 (q.walk.support_dropUntil_subset_support hzq hx)
  have hv := hsep w hp.1 hq.2.1 hworld
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hv with hv | hv
  · exact hvp hv
  · exact hvq (q.walk.support_dropUntil_subset_support hzq hv)

theorem shortest_arms_cross_edge_at_finish {p q : GraphPath G}
    (hp : IsShortestSetPath (U := U) (A := A) (B := B) p)
    (hq : IsShortestSetPath (U := U) (A := A') (B := B) q)
    (hsep : SeparatesSet G U A B p.finish) (hne : p.finish ≠ q.finish)
    {x y : V} (hx : x ∈ p.vertices) (hy : y ∈ q.vertices) (hxy : G.Adj x y) :
    x = p.finish := by
  by_contra hxf
  have hvq : p.finish ∉ q.vertices := fun hv => hne (hq.finish_unique p.finish hv hp.2.1)
  have hvp := SimpleGraph.Walk.endpoint_notMem_support_takeUntil p.simple hx (Ne.symm hxf)
  let w := (p.walk.takeUntil x hx).append (.cons hxy (q.walk.dropUntil y hy))
  have hworld : ∀ z ∈ w.support, z ∈ U := by
    intro z hz
    simp only [w, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with hz | rfl | hz
    · exact hp.2.2.1 (p.walk.support_takeUntil_subset_support hx hz)
    · exact hp.2.2.1 hx
    · exact hq.2.2.1 (q.walk.support_dropUntil_subset_support hy hz)
  have hv := hsep w hp.1 hq.2.1 hworld
  simp only [w, SimpleGraph.Walk.mem_support_append_iff,
    SimpleGraph.Walk.support_cons, List.mem_cons] at hv
  rcases hv with hv | hv | hv
  · exact hvp hv
  · exact hxf hv.symm
  · exact hvq (q.walk.support_dropUntil_subset_support hy hv)

theorem shortest_other_arm_avoids_startset {p q : GraphPath G}
    (hp : IsShortestSetPath (U := U) (A := A) (B := B) p)
    (hq : IsShortestSetPath (U := U) (A := A') (B := B) q)
    (hsep : SeparatesSet G U A B p.finish) (hne : p.finish ≠ q.finish)
    {x : V} (hx : x ∈ q.vertices) : x ∉ A := by
  intro hxA
  have hvq : p.finish ∉ q.vertices := fun hv => hne (hq.finish_unique p.finish hv hp.2.1)
  have hv := hsep (q.walk.dropUntil x hx) hxA hq.2.1
    (fun z hz => hq.2.2.1 (q.walk.support_dropUntil_subset_support hx hz))
  exact hvq (q.walk.support_dropUntil_subset_support hx hv)

end HadwigerConstant.ReedSeymour
