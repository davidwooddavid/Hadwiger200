import HadwigerConstant.Recursion.RootedSplit
import HadwigerConstant.Recursion.BinaryConstruction
import HadwigerConstant.Recursion.TreeIndices
import HadwigerConstant.Recursion.ChildExtraction
import HadwigerConstant.Recursion.EntryReady

/-!
# The actual seven disjoint induced pieces of recursive weaving

All six splits use the exact child extraction and entry bounds. A
local rooted model is transported to the original roots. Otherwise
all seven pieces are constructed with the manuscript's accumulated loss.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace HadwigerConstant.Recursion
open Graph Separation Arithmetic.Assembly Arithmetic.EntryMargins Arithmetic.RootedTargetParameters
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {a t : ℕ} {listCase : Bool} {θ reserve : ℝ}

noncomputable def pieceProperty (G : SimpleGraph V) (listCase : Bool) (a : ℕ) (θ reserve : ℝ)
    (w : List Bool) (F : Finset V) : Prop :=
  VertexConnected (G.induce (F : Set V)) (if w ∈ recursiveWords then 4*a else a) ∧
    (recursiveCoefficient listCase-initialHostLoss listCase-cost listCase θ w)*a+reserve ≤
      (colourKind listCase).value (G.induce (F : Set V))

theorem seven_piece_list (hHost : VertexConnected G (4*a)) (roots : Fin a → V)
    (hRoots : Function.Injective roots)
    (hNoRooted : ¬ ∃ N : MinorModel G (⊤ : SimpleGraph (Fin a)), N.RootedAt roots)
    (ha : 1 ≤ a) (hat : a ≤ t) (hta : t ≤ 2*a) (hθ : θ ≤ 2) (hScale : θ*a = t)
    (hReserve : 0 ≤ reserve)
    (hχ : (recursiveCoefficient listCase-initialHostLoss listCase)*a+reserve ≤ (colourKind listCase).value G)
    (hNP : Deletion.NorinPostleStatement.{u}) (hSmall : Deletion.SmallGraphChoosableStatement.{u})
    (hWood : WoodExtremalStatement.{u})
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hTarget : MassedRootedTargetStatement.{u} (cliqueMatchingTarget (smallCliqueSize t) t)
      (smallCliqueSize t+2*t) ((52/5 : ℝ)*t)) :
    ∃ leaves : List (List Bool × Finset V),
      leaves.map Prod.fst = recursiveWords ∧
      (∀ item ∈ leaves, pieceProperty G listCase a θ reserve item.1 item.2) ∧
      leaves.Pairwise (fun x y => Disjoint x.2 y.2) := by
  let P := pieceProperty G listCase a θ reserve
  have hHostA : VertexConnected G a := hHost.mono _ (by omega)
  have hRoot : P [] Finset.univ := by
    constructor
    · have h := hHostA.iso (univIso G).symm
      have hNil : ([] : List Bool) ∉ recursiveWords := by decide
      simpa only [hNil, if_false] using h
    · have hIso := (colourKind listCase).value_iso (univIso G)
      change (recursiveCoefficient listCase-initialHostLoss listCase-cost listCase θ [])*a+reserve ≤ _
      simpa only [cost, pathCost, List.foldl_nil, zero_mul, sub_zero, hIso] using hχ
  have hSplit : ∀ w ∈ BinaryShape.seven.internalWords [], ∀ F, P w F →
      ∃ F₀ F₁ : Finset V, F₀ ⊆ F ∧ F₁ ⊆ F ∧ Disjoint F₀ F₁ ∧
        P (w++[false]) F₀ ∧ P (w++[true]) F₁ := by
    intro w hw F hF
    obtain ⟨i, rfl⟩ := exists_internal_index hw
    have hConn : VertexConnected (G.induce (F : Set V)) a := by
      have h := hF.1
      simpa only [internal_not_leaf, if_false] using h
    let k (b : Bool) := requested (recursiveNode (childIndex i b))*a
    let E (b : Bool) : ℝ := a*charge listCase θ (recursiveNode (childIndex i b))
    let τ (b : Bool) : ℝ := a*threshold listCase (recursiveNode (childIndex i b))+1
    have hak : ∀ b, 2*a ≤ k b := fun b => Nat.mul_le_mul_right a (requested_node_bounds (childIndex i b)).1
    have hExtract : ∀ b, ExtractionBound (G.induce (F : Set V)) (colourKind listCase) (k b) (E b) (τ b) := by
      intro b
      exact child_extraction (G.induce (F : Set V)) listCase (childIndex i b) ha hat hta hScale ht
        (noCliqueMinor_induce G (F : Set V) hno)
    have hEntry : EntryCondition (G.induce (F : Set V)) (colourKind listCase) t a E τ := by
      intro b
      have hz : (recursiveCoefficient listCase-initialHostLoss listCase-
          cost listCase θ (recursiveNode (childIndex i b)).dropLast)*a+reserve ≤
          ((colourKind listCase).value (G.induce (F : Set V)) : ℝ) := by
        rw [child_parent_eq]
        exact hF.2
      have h := child_entry_ready listCase (childIndex i b) (by exact_mod_cast ha) hθ hScale hReserve hz
      refine ⟨h.1, ?_⟩
      dsimp [τ]
      linarith [h.2]
    obtain ⟨F₀, F₁, h₀F, h₁F, hd, h₀, h₁, hχ₀, hχ₁⟩ := rooted_split hHostA roots hRoots hNoRooted F
      hConn ha hat hak hExtract hEntry hNP hSmall hWood ht hno hTarget
    have hParent : ∀ b, (recursiveCoefficient listCase-initialHostLoss listCase-
        cost listCase θ (recursiveNode (childIndex i b)).dropLast)*a+reserve ≤
        ((colourKind listCase).value (G.induce (F : Set V)) : ℝ) := by
      intro b
      rw [child_parent_eq]
      exact hF.2
    have hP₀ : P (internalWord i++[false]) F₀ := by
      rw [← child_word_eq i false]
      constructor
      · have hConnect := child_connectivity (a := a) i false
        simp only [Bool.false_eq_true, if_false, Nat.sub_zero] at hConnect
        exact (h₀.mono _ hConnect).change_fintype
      · exact child_available listCase (childIndex i false) hScale (hParent false)
          (by simpa only [E, child_last_eq, Bool.false_eq_true, if_false, sub_zero] using hχ₀)
    have hP₁ : P (internalWord i++[true]) F₁ := by
      rw [← child_word_eq i true]
      constructor
      · have hConnect := child_connectivity (a := a) i true
        simp only [if_true] at hConnect
        exact (h₁.mono _ hConnect).change_fintype
      · exact child_available listCase (childIndex i true) hScale (hParent true)
          (by simpa only [E, child_last_eq, if_true] using hχ₁)
    exact ⟨F₀, F₁, h₀F, h₁F, hd, hP₀, hP₁⟩
  obtain ⟨L, hWords, hProps, hDisjoint⟩ := BinaryShape.seven.construct_leaves [] Finset.univ P hRoot hSplit
  exact ⟨L, by simpa only [BinaryShape.seven_words] using hWords,
    fun item hi => (hProps item hi).1, hDisjoint⟩

assert_no_sorry seven_piece_list
#print axioms seven_piece_list
end HadwigerConstant.Recursion
