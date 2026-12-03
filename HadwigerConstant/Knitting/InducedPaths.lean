import HadwigerConstant.Knitting.UniversalTransport
import HadwigerConstant.Paths.Maps

/-!
# Lifting induced paths with their original finite root names

The equal-order rigid-separation proof in Section4 finds paths inside
G[A]. Lifting changes only the vertex type. Reindexing by the actual
image of the start roots preserves their prescribed original names,
all support vertices, disjointness and the endpoint values.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting

open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The literal inclusion of an induced graph in its original graph. -/
def inducedPathHom (A : Set V) : G.induce A →g G where
  toFun := Subtype.val
  map_rel' h := h

/-- Lifting a path preserves exactly its support image. -/
def liftInducedPath {A : Set V} (p : GraphPath (G.induce A)) : GraphPath G :=
  p.mapInjective (inducedPathHom A) Subtype.val_injective

omit [Fintype V] [DecidableEq V] in
@[simp] theorem liftInducedPath_start {A : Set V} (p : GraphPath (G.induce A)) :
    (liftInducedPath p).start = p.start.val := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem liftInducedPath_finish {A : Set V} (p : GraphPath (G.induce A)) :
    (liftInducedPath p).finish = p.finish.val := rfl

omit [Fintype V] [DecidableEq V] in
/-- No vertex is added or lost when an induced path is lifted. -/
theorem liftInducedPath_vertices {A : Set V} (p : GraphPath (G.induce A)) :
    (liftInducedPath p).vertices = Subtype.val '' p.vertices :=
  p.vertices_mapInjective (inducedPathHom A) Subtype.val_injective

omit [Fintype V] in
/-- Finite original roots are recovered exactly from their induced subtype. -/
theorem image_roots_subtype {A : Set V} [DecidablePred (· ∈ A)]
    (S : Finset V) (hSA : (S : Set V) ⊆ A) :
    (S.subtype (fun v => v ∈ A)).image Subtype.val = S := by
  ext v
  simp only [Finset.mem_image, Finset.mem_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hv
    exact ⟨⟨v, hSA hv⟩, hv, rfl⟩

omit [Fintype V] in
/-- Induced roots retain their exact number. -/
theorem card_roots_subtype {A : Set V} [DecidablePred (· ∈ A)]
    (S : Finset V) (hSA : (S : Set V) ⊆ A) :
    (S.subtype (fun v => v ∈ A)).card = S.card := by
  rw [← Finset.card_image_of_injective _ Subtype.val_injective,
    image_roots_subtype S hSA]

omit [Fintype V] in
/-- A full system in G[A] can be indexed by the exact image of its
original start roots. The chosen index is injective and every lifted
path is literally the image of the corresponding original path. -/
theorem lift_induced_path_family {A : Set V} [DecidablePred (· ∈ A)]
    (S : Finset A) (B : Finset A) (Q : PathSystem (G.induce A) (S : Set A) (B : Set A) S.card) :
    ∃ index : (S.image Subtype.val) → Fin S.card,
      Function.Injective index ∧
      (∀ x : S.image Subtype.val, (liftInducedPath (Q.path (index x))).start = x.val) ∧
      Pairwise (fun x y : S.image Subtype.val =>
        Disjoint (liftInducedPath (Q.path (index x))).vertices
          (liftInducedPath (Q.path (index y))).vertices) := by
  have hpre (x : S.image Subtype.val) : ∃ y ∈ S, y.val = x.val := Finset.mem_image.mp x.property
  let origin (x : S.image Subtype.val) : S := ⟨(hpre x).choose, (hpre x).choose_spec.1⟩
  have horigin (x : S.image Subtype.val) : (origin x).val.val = x.val := (hpre x).choose_spec.2
  have hinj : Function.Injective origin := by
    intro x y heq
    apply Subtype.ext
    exact (horigin x).symm.trans ((congrArg (fun z : S => z.val.val) heq).trans (horigin y))
  let e := startEquiv Q
  let index (x : S.image Subtype.val) : Fin S.card := e.symm (origin x)
  have hindex : Function.Injective index := e.symm.injective.comp hinj
  refine ⟨index, hindex, ?_, ?_⟩
  · intro x
    change (Q.path (e.symm (origin x))).start.val = x.val
    calc
      _ = (e (e.symm (origin x))).val.val :=
        congrArg Subtype.val (startEquiv_apply Q _).symm
      _ = (origin x).val.val := congrArg (fun z : S => z.val.val) (e.apply_symm_apply _)
      _ = x.val := horigin x
  · intro x y hxy
    rw [liftInducedPath_vertices, liftInducedPath_vertices]
    apply Set.disjoint_left.mpr
    rintro v ⟨w, hw, hwv⟩ ⟨z, hz, hzv⟩
    have heq : w = z := Subtype.ext (hwv.trans hzv.symm)
    subst z
    exact Set.disjoint_left.mp (Q.disjoint (fun h => hxy (hindex h))) hw hz

end HadwigerConstant.Knitting
