import HadwigerConstant.Wollan.Targets
import HadwigerConstant.Knitting.InducedRestriction

/-!
# Rooted-target models contained in an actual side

Wollan's rigid transfer and minimum violating far side use nested induced
graphs. These adapters preserve actual branch sets and root names when
passing between a side-contained model and its induced vertex type.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [DecidableEq V]
  {G : SimpleGraph V} {F : SimpleGraph W} {X : Finset V} {A : Set V}

def TargetGoodWithin (G : SimpleGraph V) (A : Set V) (X : Finset V) (F : SimpleGraph W) : Prop :=
  ∀ pi : X ↪ W, ∃ M : MinorModel G (F.comap pi),
    M.RootedAt Subtype.val ∧ ∀ i, M.branch i ⊆ A

theorem TargetGoodWithin.good (h : TargetGoodWithin G A X F) : TargetGood G X F := by
  intro pi
  obtain ⟨M, hr, _⟩ := h pi
  exact ⟨M, hr⟩

theorem TargetGoodWithin.mono_allowed {B : Set V} (h : TargetGoodWithin G A X F) (hAB : A ⊆ B) :
    TargetGoodWithin G B X F := by
  intro pi
  obtain ⟨M, hr, hM⟩ := h pi
  exact ⟨M, hr, fun i => (hM i).trans hAB⟩

def restrictModel (M : MinorModel G F) (hM : ∀ i, M.branch i ⊆ A) : MinorModel (G.induce A) F where
  branch i := Subtype.val ⁻¹' M.branch i
  connected i := Knitting.connected_restrict (hM i) (M.connected i)
  disjoint := fun _ _ h => (M.disjoint h).preimage Subtype.val
  adjacent := by
    intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := M.adjacent i j hij
    exact ⟨⟨x, hM i hx⟩, hx, ⟨y, hM j hy⟩, hy, hxy⟩

noncomputable def inducedRootEquiv [DecidablePred (· ∈ A)]
    (hXA : (X : Set V) ⊆ A) : (X.subtype (fun v => v ∈ A)) ≃ X where
  toFun x := ⟨x.val.val, Finset.mem_subtype.mp x.property⟩
  invFun x := ⟨⟨x.val, hXA x.property⟩, Finset.mem_subtype.mpr x.property⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := rfl

theorem targetGoodWithin_of_induced [DecidablePred (· ∈ A)]
    (hXA : (X : Set V) ⊆ A)
    (h : TargetGood (G.induce A) (X.subtype (fun v => v ∈ A)) F) : TargetGoodWithin G A X F := by
  intro pi
  let e := inducedRootEquiv hXA
  let pi' := e.toEmbedding.trans pi
  obtain ⟨N, hN⟩ := h pi'
  let N' : MinorModel (G.induce A) (F.comap pi) :=
    { branch i := N.branch (e.symm i)
      connected i := N.connected (e.symm i)
      disjoint := fun _ _ hne => N.disjoint (fun he => hne (e.symm.injective he))
      adjacent := by
        intro i j hij
        apply N.adjacent (e.symm i) (e.symm j)
        change F.Adj (pi (e (e.symm i))) (pi (e (e.symm j)))
        simpa only [SimpleGraph.comap_adj, e.apply_symm_apply] using hij }
  let f : G.induce A →g G := { toFun := Subtype.val, map_rel' := fun h => h }
  refine ⟨N'.mapInjective f Subtype.val_injective, ?_, ?_⟩
  · intro i
    rw [MinorModel.branch_mapInjective]
    exact ⟨(e.symm i).val, hN (e.symm i), rfl⟩
  · intro i v hv
    rw [MinorModel.branch_mapInjective] at hv
    obtain ⟨x, _, rfl⟩ := hv
    exact x.property

theorem targetGood_induced_of_within [DecidablePred (· ∈ A)]
    (hXA : (X : Set V) ⊆ A) (h : TargetGoodWithin G A X F) :
    TargetGood (G.induce A) (X.subtype (fun v => v ∈ A)) F := by
  intro pi'
  let e := inducedRootEquiv hXA
  let pi := e.symm.toEmbedding.trans pi'
  obtain ⟨M, hr, hM⟩ := h pi
  let N := restrictModel M hM
  refine ⟨{
    branch i := N.branch (e i)
    connected i := N.connected (e i)
    disjoint := fun _ _ hne => N.disjoint (fun he => hne (e.injective he))
    adjacent := ?_ }, ?_⟩
  · intro i j hij
    apply N.adjacent (e i) (e j)
    change F.Adj (pi' (e.symm (e i))) (pi' (e.symm (e j)))
    simpa only [SimpleGraph.comap_adj, e.symm_apply_apply] using hij
  · intro i
    exact hr (e i)

theorem targetGoodWithin_iff_induced [DecidablePred (· ∈ A)] (hXA : (X : Set V) ⊆ A) :
    TargetGoodWithin G A X F ↔ TargetGood (G.induce A) (X.subtype (fun v => v ∈ A)) F :=
  ⟨targetGood_induced_of_within hXA, targetGoodWithin_of_induced hXA⟩

end HadwigerConstant.Wollan
