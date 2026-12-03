import HadwigerConstant.Linkage.ProperStepSides

/-! # Actual protected-vertex flip sequences in Thomas--Wollan -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L K : Partial G ends bound} {i : Fin k}

/-- The protected vertices remain outside both actual linkages. When the
protected set lies in the old T-side, this says exactly that the flip
inserts none of those vertices. -/
def ModuloAdjacent (i : Fin k) (A : Finset V) (L K : Partial G ends bound) : Prop :=
  Adjacent i L K ∧ Disjoint A L.vertices ∧ Disjoint A K.vertices

def ModuloRelated (i : Fin k) (A : Finset V) (L K : Partial G ends bound) : Prop :=
  Relation.ReflTransGen (ModuloAdjacent i A) L K

lemma ModuloAdjacent.reverse {A : Finset V} (h : ModuloAdjacent i A L K) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    ModuloAdjacent i A K L :=
  ⟨h.1.reverse hbound hinj horder hdegree, h.2.2, h.2.1⟩

lemma ProperStep.preserve_protected_side {b : Bool} (h : ProperStep i b L K) {A : Finset V}
    (hA : A ⊆ L.side i true) (hAK : Disjoint A K.vertices) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    A ⊆ K.side i true := by
  cases h with
  | intro hL hi j p hp v hv a ha hl hm hr hvS hproper =>
    intro w hwA
    have hwSide := hA hwA
    have hwv : w ≠ v := by
      intro heq
      apply Finset.disjoint_left.mp hAK hwA
      rw [heq, flip_vertices]
      exact Finset.mem_insert_self _ _
    have hsame := (hL.flip_sides hbound hinj horder hdegree i hi j p hp v hv a ha hl hm hr true).1
    exact Finset.mem_of_mem_erase (hsame.symm ▸ Finset.mem_erase.mpr ⟨hwv, hwSide⟩)

lemma ModuloAdjacent.preserve_protected_side {A : Finset V} (h : ModuloAdjacent i A L K)
    (hA : A ⊆ L.side i true) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    A ⊆ K.side i true := by
  rcases h.1 with hstep | hstep
  · exact hstep.preserve_protected_side hA h.2.2 hbound hinj horder hdegree
  · exact hstep.preserve_protected_side hA h.2.2 hbound hinj horder hdegree

lemma ModuloRelated.forget {A : Finset V} (h : ModuloRelated i A L K) : Related i L K :=
  Relation.ReflTransGen.mono (fun _ _ h => h.1) L K h

lemma ModuloRelated.reverse {A : Finset V} (h : ModuloRelated i A L K) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    ModuloRelated i A K L := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact .head (hstep.reverse hbound hinj horder hdegree) ih

lemma ModuloRelated.trans {A : Finset V} {J : Partial G ends bound}
    (hLK : ModuloRelated i A L K) (hKJ : ModuloRelated i A K J) : ModuloRelated i A L J :=
  Relation.ReflTransGen.trans hLK hKJ

lemma ModuloRelated.preserve_protected_side {A : Finset V} (h : ModuloRelated i A L K)
    (hA : A ⊆ L.side i true) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    A ⊆ K.side i true := by
  induction h with
  | refl => exact hA
  | tail _ hstep ih => exact hstep.preserve_protected_side ih hbound hinj horder hdegree

lemma ModuloRelated.mono {A B : Finset V} (hBA : B ⊆ A) (h : ModuloRelated i A L K) :
    ModuloRelated i B L K := by
  apply Relation.ReflTransGen.mono (fun _ _ h => ?_) L K h
  exact ⟨h.1, h.2.1.mono_left hBA, h.2.2.mono_left hBA⟩

lemma moduloRelated_empty_iff : ModuloRelated i ∅ L K ↔ Related i L K := by
  constructor
  · exact ModuloRelated.forget
  · intro h
    exact Relation.ReflTransGen.mono (fun _ _ h => ⟨h, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩) L K h

end HadwigerConstant.Linkage.ThomasWollan.Partial
