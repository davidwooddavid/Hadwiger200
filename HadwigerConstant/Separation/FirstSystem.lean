import HadwigerConstant.Separation.RegionDistrict
import HadwigerConstant.Paths.ConnectedPacking

/-!
# Choosing the saved first system in the full round ambient graph

Menger supplies an initial packing inside the current region. The packing
is included in G-(F-W), and minimisation takes place in that entire
ambient graph. Thus the later history estimates concern the same paths
that the separation construction saves.
-/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph History Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a k : ℕ}

omit [Fintype V] in
theorem exists_first_batch (S : FootprintState V a) (H J : Finset V)
    (hInter : H ∩ S.footprint = S.tips)
    (hH : VertexConnected (G.induce (H : Set V)) k) (hak : a ≤ k)
    (hJH : J ⊆ H) (haJ : a ≤ J.card) (hJF : Disjoint J S.footprint)
    (hJsize : (J.card : ℝ) ≤ (t : ℝ) ^ (53 / 50 : ℝ)) :
    ∃ B : FirstBatch G t S, B.district = J := by
  have hWH : (S.tips : Set V) ⊆ (H : Set V) := by
    intro v hv
    rw [← hInter] at hv
    exact (Finset.mem_inter.mp hv).1
  have hHA : (H : Set V) ⊆ ambient S.footprint S.tips := region_inside_ambient S H hInter
  let W₀ := liftFinset (H : Set V) S.tips
  let J₀ := liftFinset (H : Set V) J
  have hWcard : W₀.card = a := (liftFinset_card _ _ hWH).trans S.tips_card
  have hJcard : J₀.card = J.card := liftFinset_card _ _ hJH
  obtain ⟨Q, _⟩ := hasABPaths_of_vertexConnected hH W₀ J₀ (by rwa [hWcard])
    (by rwa [hWcard, hJcard])
  let f : G.induce (H : Set V) →g G.induce (ambient S.footprint S.tips) :=
    { toFun := fun v => ⟨v.val, hHA v.property⟩
      map_rel' h := h }
  have hf : Function.Injective f := by intro x y h; exact Subtype.ext (congrArg (fun z : ambient S.footprint S.tips => z.val) h)
  have hcard : (liftFinset (ambient S.footprint S.tips) S.tips).card = W₀.card :=
    S.ambient_tip_count.trans hWcard.symm
  let index := Fin.cast hcard
  let P : PathSystem (G.induce (ambient S.footprint S.tips))
      (liftFinset (ambient S.footprint S.tips) S.tips : Set (ambient S.footprint S.tips))
      (liftFinset (ambient S.footprint S.tips) J : Set (ambient S.footprint S.tips))
      (liftFinset (ambient S.footprint S.tips) S.tips).card :=
    { path i := (Q.path (index i)).mapInjective f hf
      start_mem i := (mem_liftFinset _ _ _).mpr ((mem_liftFinset (H : Set V) S.tips (Q.path (index i)).start).mp (Q.start_mem (index i)))
      finish_mem i := (mem_liftFinset _ _ _).mpr ((mem_liftFinset (H : Set V) J (Q.path (index i)).finish).mp (Q.finish_mem (index i)))
      disjoint := by
        intro i j hij
        rw [GraphPath.vertices_mapInjective, GraphPath.vertices_mapInjective]
        apply Set.disjoint_left.mpr
        rintro v ⟨x, hx, hxv⟩ ⟨y, hy, hyv⟩
        have hxy := hf (hxv.trans hyv.symm)
        have hidx : index i ≠ index j := fun h => hij (Fin.ext (congrArg (fun x : Fin W₀.card => x.val) h))
        exact Set.disjoint_left.mp (Q.disjoint hidx) hx (hxy ▸ hy) }
  obtain ⟨P₀, hP₀⟩ := PathSystem.exists_minimum ⟨P⟩
  exact ⟨⟨J, hJF, hJsize, P₀, hP₀⟩, rfl⟩

assert_no_sorry exists_first_batch
#print axioms exists_first_batch
end HadwigerConstant.Separation
