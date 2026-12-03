import HadwigerConstant.CriticalConnectivity.CutClasses
import HadwigerConstant.CriticalConnectivity.Basics

/-! # The actual proper minor after connecting the cut colour classes

The connected class branches lie in the right shore. Every vertex in
the strict left shore is retained as its own singleton branch.
-/
set_option autoImplicit false
namespace HadwigerConstant.CriticalConnectivity.ClassContraction
open Graph RootedHosts Knitting
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable (S : Separation G) {n : ℕ}
variable (c : (G.induce (S.separator : Set V)).Coloring (Fin n))
variable (R : ContainedRealisation G (S.right : Set V) (colourPart S.separator c))

abbrev Vertex := Fin n ⊕ (S.left \ S.right : Finset V)

def branch : Vertex S (n := n) → Set V
  | .inl i => R.model.branch i
  | .inr x => {x.val}

def graph : SimpleGraph (Vertex S (n := n)) where
  Adj i j := i ≠ j ∧ AdjacentSets G (branch S c R i) (branch S c R j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The quotient is an actual branch model, not a graph obtained by
identifying disconnected cut vertices without their connecting trees. -/
def model : MinorModel G (graph S c R) where
  branch := branch S c R
  connected x := by
    cases x with
    | inl i => exact R.model.connected i
    | inr x => exact (singletonCliqueModel G x.val).connected 0
  disjoint := by
    intro x y hxy
    apply Set.disjoint_left.mpr
    intro v hx hy
    cases x with
    | inl i =>
      cases y with
      | inl j => exact Set.disjoint_left.mp (R.model.disjoint (fun he => hxy (congrArg Sum.inl he))) hx hy
      | inr y => exact (Finset.mem_sdiff.mp y.property).2 ((Set.mem_singleton_iff.mp hy) ▸ R.within i hx)
    | inr x =>
      cases y with
      | inl j => exact (Finset.mem_sdiff.mp x.property).2 ((Set.mem_singleton_iff.mp hx) ▸ R.within j hy)
      | inr y => exact hxy (congrArg Sum.inr (Subtype.ext
          ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy))))
  adjacent := fun _ _ h => h.2

/-- Actual original left-shore vertices map to their class branch or
their retained singleton. Each original cut vertex keeps its class label. -/
noncomputable def originalMap (x : (S.left : Set V)) : Vertex S (n := n) :=
  if hx : x.val ∈ S.right then .inl (c ⟨x.val, Finset.mem_inter.mpr ⟨x.property, hx⟩⟩)
  else .inr ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩

lemma originalMap_mem (x : (S.left : Set V)) : x.val ∈ branch S c R (originalMap S c x) := by
  unfold originalMap
  split_ifs with hx
  · exact R.contains _ (mem_own_colourPart S.separator c ⟨x.val, Finset.mem_inter.mpr ⟨x.property, hx⟩⟩)
  · exact Set.mem_singleton _

lemma originalMap_ne_of_adj {x y : (S.left : Set V)}
    (hxy : G.Adj x.val y.val) : originalMap S c x ≠ originalMap S c y := by
  intro he
  by_cases hx : x.val ∈ S.right <;> by_cases hy : y.val ∈ S.right
  · have hh : c ⟨x.val, Finset.mem_inter.mpr ⟨x.property, hx⟩⟩ =
        c ⟨y.val, Finset.mem_inter.mpr ⟨y.property, hy⟩⟩ := by
      simpa only [originalMap, dif_pos hx, dif_pos hy, Sum.inl.injEq] using he
    exact c.valid (show (G.induce (S.separator : Set V)).Adj
      ⟨x.val, Finset.mem_inter.mpr ⟨x.property, hx⟩⟩
      ⟨y.val, Finset.mem_inter.mpr ⟨y.property, hy⟩⟩ from hxy) hh
  · simp only [originalMap, dif_pos hx, dif_neg hy, Sum.inl_ne_inr] at he
  · simp only [originalMap, dif_neg hx, dif_pos hy, Sum.inr_ne_inl] at he
  · have hh : x.val = y.val := by
      have hsub := Sum.inr.inj (show (Sum.inr ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩ : Vertex S (n := n)) =
          .inr ⟨y.val, Finset.mem_sdiff.mpr ⟨y.property, hy⟩⟩ by
        simpa only [originalMap, dif_neg hx, dif_neg hy] using he)
      exact congrArg (fun z : (S.left \ S.right : Finset V) => z.val) hsub
    exact hxy.ne hh

noncomputable def originalHom : G.induce (S.left : Set V) →g graph S c R where
  toFun := originalMap S c
  map_rel' := fun {x y} hxy => ⟨originalMap_ne_of_adj S c hxy,
    x.val, originalMap_mem S c R x, y.val, originalMap_mem S c R y, hxy⟩

end HadwigerConstant.CriticalConnectivity.ClassContraction
