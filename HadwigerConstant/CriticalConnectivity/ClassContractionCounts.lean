import HadwigerConstant.CriticalConnectivity.ClassContraction
import HadwigerConstant.Graph.SeparationInduce

/-! # Properness and retained clique labels of the class-contraction minor -/
set_option autoImplicit false
namespace HadwigerConstant.CriticalConnectivity.ClassContraction
open Graph RootedHosts Knitting
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable (S : Separation G) {n : ℕ}
variable (c : (G.induce (S.separator : Set V)).Coloring (Fin n))
variable (R : ContainedRealisation G (S.right : Set V) (colourPart S.separator c))

noncomputable def representative (hc : Function.Surjective c) (i : Fin n) : V :=
  (colourPart_nonempty S.separator c hc i).choose

lemma representative_mem (hc : Function.Surjective c) (i : Fin n) :
    representative S c hc i ∈ colourPart S.separator c i :=
  (colourPart_nonempty S.separator c hc i).choose_spec

lemma representative_injective (hc : Function.Surjective c) :
    Function.Injective (representative S c hc) := by
  intro i j he
  by_contra hij
  exact Finset.disjoint_left.mp (colourPart_disjoint S.separator c hij)
    (representative_mem S c hc i) (he ▸ representative_mem S c hc j)

noncomputable def vertexIntoLeft (hc : Function.Surjective c) : Vertex S (n := n) → (S.left : Set V)
  | .inl i => ⟨representative S c hc i,
      (Finset.mem_inter.mp (colourPart_subset S.separator c i (representative_mem S c hc i))).1⟩
  | .inr x => ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩

lemma vertexIntoLeft_injective (hc : Function.Surjective c) : Function.Injective (vertexIntoLeft S c hc) := by
  intro x y he
  have hv := congrArg (fun z : (S.left : Set V) => z.val) he
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (representative_injective S c hc hv)
    | inr y =>
      have hiR := (Finset.mem_inter.mp (colourPart_subset S.separator c i (representative_mem S c hc i))).2
      exact ((Finset.mem_sdiff.mp y.property).2 (hv ▸ hiR)).elim
  | inr x =>
    cases y with
    | inl j =>
      have hjR := (Finset.mem_inter.mp (colourPart_subset S.separator c j (representative_mem S c hc j))).2
      exact ((Finset.mem_sdiff.mp x.property).2 (hv.symm ▸ hjR)).elim
    | inr y => exact congrArg Sum.inr (Subtype.ext hv)

lemma card_le_left (hc : Function.Surjective c) : Fintype.card (Vertex S (n := n)) ≤ S.left.card := by
  have hh := Fintype.card_le_of_injective _ (vertexIntoLeft_injective S c hc)
  have hleft : Fintype.card (S.left : Set V) = S.left.card := by
    apply Fintype.card_of_finset' S.left
    intro x
    rfl
  simpa only [hleft] using hh

noncomputable def minor : FiniteMinor G where
  Vertex := Vertex S (n := n)
  fintype := inferInstance
  decEq := inferInstance
  graph := graph S c R
  model := model S c R

lemma minor_order_lt (hc : Function.Surjective c) (hS : S.Nontrivial) :
    (minor S c R).order < Fintype.card V := by
  have hcard := card_le_left S c hc
  have hleft := S.flip.right_card_lt (show S.flip.Nontrivial from ⟨hS.2, hS.1⟩)
  change S.left.card < Fintype.card V at hleft
  exact hcard.trans_lt hleft

lemma root_adj
    (htouch : ∀ i j, i ≠ j → AdjacentSets G
      (colourPart S.separator c i : Set V) (colourPart S.separator c j : Set V))
    (i j : Fin n) (hij : i ≠ j) : (graph S c R).Adj (.inl i) (.inl j) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := htouch i j hij
  exact ⟨fun he => hij (Sum.inl.inj he), x, R.contains i hx, y, R.contains j hy, hxy⟩

lemma root_colours_injective {r : ℕ} (q : (graph S c R).Coloring (Fin r))
    (htouch : ∀ i j, i ≠ j → AdjacentSets G
      (colourPart S.separator c i : Set V) (colourPart S.separator c j : Set V)) :
    Function.Injective (fun i => q (.inl i)) := by
  intro i j he
  by_contra hij
  exact q.valid (root_adj S c R htouch i j hij) he

end HadwigerConstant.CriticalConnectivity.ClassContraction
