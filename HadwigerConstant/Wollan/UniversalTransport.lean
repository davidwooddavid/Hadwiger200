import HadwigerConstant.Wollan.PathTransport
import HadwigerConstant.Graph.TargetUniversal
import HadwigerConstant.Graph.MinorModelImage

/-!
# Actual partial targets and paths into a target-universal subgraph

Wollan's universal-subgraph obstruction first extends a partial root
assignment to every target vertex. The resulting full model is restricted
to the requested labels and transported along the given disjoint paths.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Paths
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [DecidableEq V] [Fintype W]
  {G : SimpleGraph V} {F : SimpleGraph W}

theorem targetGoodWithin_of_targetUniversal (K : Set V)
    (hK : TargetUniversal (G.induce K) F) (X : Finset V) (hX : (X : Set V) ⊆ K) :
    TargetGoodWithin G K X F := by
  intro pi
  let e : X ↪ K :=
    { toFun x := ⟨x.val, hX x.property⟩
      inj' := by
        intro x y he
        apply Subtype.ext
        exact congrArg (fun z : K => z.val) he }
  obtain ⟨r, hr⟩ := exists_embedding_extending_indexed hK.1 pi e
  obtain ⟨U, hU⟩ := hK.2 r r.injective
  let N : MinorModel (G.induce K) (F.comap pi) :=
    { branch x := U.branch (pi x)
      connected x := U.connected (pi x)
      disjoint := fun _ _ hne => U.disjoint (fun he => hne (pi.injective he))
      adjacent := fun x y hxy => U.adjacent (pi x) (pi y) hxy }
  let f : G.induce K →g G := { toFun := Subtype.val, map_rel' := fun h => h }
  refine ⟨N.mapInjective f Subtype.val_injective, ?_, ?_⟩
  · intro x
    rw [MinorModel.branch_mapInjective]
    have hx : e x ∈ N.branch x := hr x ▸ hU (pi x)
    exact ⟨e x, hx, rfl⟩
  · intro x a ha
    rw [MinorModel.branch_mapInjective] at ha
    obtain ⟨b, _, rfl⟩ := ha
    exact b.property

theorem targetGoodWithin_of_paths_to_universal (K L : Set V)
    (hK : TargetUniversal (G.induce K) F) (X : Finset V) (hsize : X.card ≤ Fintype.card W)
    (path : X → GraphPath G) (hstart : ∀ x, (path x).start = x.val)
    (hfinish : ∀ x, (path x).finish ∈ K)
    (hstrict : ∀ x v, v ∈ (path x).vertices → v ∈ K → v = (path x).finish)
    (hdisjoint : Pairwise (fun x y => Disjoint (path x).vertices (path y).vertices))
    (hKL : K ⊆ L) (hpaths : ∀ x, (path x).vertices ⊆ L) :
    TargetGoodWithin G L X F := by
  let Y := Finset.univ.image (fun x : X => (path x).finish)
  have hYcard : Y.card ≤ Fintype.card W := by
    have hc : Y.card ≤ X.card := (Finset.card_image_le).trans (by simp)
    exact hc.trans hsize
  have hYK : (Y : Set V) ⊆ K := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact hfinish x
  have hgood := targetGoodWithin_of_targetUniversal K hK Y hYK
  exact targetGoodWithin_of_paths hYcard hgood path hstart
    (fun x => Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩) hstrict hdisjoint hKL hpaths

end HadwigerConstant.Wollan
