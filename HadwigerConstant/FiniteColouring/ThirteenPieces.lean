import HadwigerConstant.FiniteColouring.AsymmetricSplit
import HadwigerConstant.FiniteColouring.ChildExtraction
import HadwigerConstant.FiniteColouring.EntryReady

/-! # Constructing the thirteen actual disjoint final pieces -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace HadwigerConstant.FiniteColouring
open Graph Separation Arithmetic.Assembly Arithmetic.EntryMargins Recursion
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
variable {t : ℕ} {listCase : Bool} {reserve : ℝ}

noncomputable def pieceProperty (G : SimpleGraph V) (listCase : Bool) (t : ℕ) (reserve : ℝ)
    (w : List Bool) (F : Finset V) : Prop :=
  VertexConnected (G.induce (F : Set V)) (if w ∈ finalWords then 4*t else t) ∧
    (historyCoefficient+finalCoefficient listCase-cost listCase w)*t+reserve ≤
      (colourKind listCase).value (G.induce (F : Set V))

theorem thirteen_piece_list (hHost : VertexConnected G (4*t)) (ht1 : 1 ≤ t)
    (hReserve : 0 ≤ reserve)
    (hχ : (historyCoefficient+finalCoefficient listCase)*t+reserve ≤ (colourKind listCase).value G)
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t) :
    ∃ leaves : List (List Bool × Finset V),
      leaves.map Prod.fst=finalWords ∧
      (∀ item ∈ leaves,pieceProperty G listCase t reserve item.1 item.2) ∧
      leaves.Pairwise (fun x y => Disjoint x.2 y.2) := by
  let P := pieceProperty G listCase t reserve
  have hRoot : P [] Finset.univ := by
    constructor
    · have h := (hHost.mono _ (show t≤4*t by omega)).iso (univIso G).symm
      have hNil : ([] : List Bool) ∉ finalWords := by decide
      simpa only [hNil,if_false] using h
    · have hIso := (colourKind listCase).value_iso (univIso G)
      change (historyCoefficient+finalCoefficient listCase-cost listCase [])*t+reserve ≤ _
      simpa only [cost,pathCost,List.foldl_nil,zero_mul,sub_zero,hIso] using hχ
  have hSplit : ∀ w ∈ tree.internalWords [],∀ F,P w F→
      ∃ F₀ F₁ : Finset V,F₀ ⊆ F ∧ F₁ ⊆ F ∧ Disjoint F₀ F₁ ∧ P (w++[false]) F₀ ∧ P (w++[true]) F₁ := by
    intro w hw F hF
    obtain ⟨i,rfl⟩ := (internal_words_enumerated w).mp hw
    let k (b : Bool) := requested (finalNode (childIndex i b))*t
    let E (b : Bool) : ℝ := t*charge listCase (finalNode (childIndex i b))
    let τ (b : Bool) : ℝ := t*threshold listCase (finalNode (childIndex i b))+1
    have hak : ∀ b,2*t ≤ k b := fun b => Nat.mul_le_mul_right t (requested_node_bounds (childIndex i b)).1
    have hExtract : ∀ b,ExtractionBound (G.induce (F : Set V)) (colourKind listCase) (k b) (E b) (τ b) := by
      intro b
      exact child_extraction (G.induce (F : Set V)) listCase (childIndex i b) ht1 ht
        (noCliqueMinor_induce G (F : Set V) hno)
    have hParent (b : Bool) :
        (historyCoefficient+finalCoefficient listCase-cost listCase (finalNode (childIndex i b)).dropLast)*t+reserve ≤
          ((colourKind listCase).value (G.induce (F : Set V)) : ℝ) := by
      rw [child_parent_eq]
      exact hF.2
    have hEntry : EntryCondition (G.induce (F : Set V)) (colourKind listCase) t t E τ := by
      intro b
      have h := child_entry_ready listCase (childIndex i b) (by exact_mod_cast ht1) hReserve (hParent b)
      exact ⟨h.1,by dsimp [τ];linarith [h.2]⟩
    obtain ⟨F₀,F₁,h₀F,h₁F,hd,h₀,h₁,hχ₀,hχ₁⟩ := asymmetric_split F hak hExtract hEntry ht hno
    have hP₀ : P (internalWord i++[false]) F₀ := by
      rw [←child_word_eq i false]
      constructor
      · have hc := child_connectivity t i false
        simp only [Bool.false_eq_true,if_false,Nat.sub_zero] at hc
        exact (h₀.mono _ hc).change_fintype
      · exact child_available listCase (childIndex i false) (hParent false)
          (by simpa only [E,child_last_eq,Bool.false_eq_true,if_false,sub_zero] using hχ₀)
    have hP₁ : P (internalWord i++[true]) F₁ := by
      rw [←child_word_eq i true]
      constructor
      · have hc := child_connectivity t i true
        simp only [if_true] at hc
        exact (h₁.mono _ hc).change_fintype
      · exact child_available listCase (childIndex i true) (hParent true)
          (by simpa only [E,child_last_eq,if_true] using hχ₁)
    exact ⟨F₀,F₁,h₀F,h₁F,hd,hP₀,hP₁⟩
  obtain ⟨L,hWords,hProps,hDisjoint⟩ := tree.construct_leaves [] Finset.univ P hRoot hSplit
  exact ⟨L,by simpa only [tree_words] using hWords,fun item hi => (hProps item hi).1,hDisjoint⟩

assert_no_sorry thirteen_piece_list
#print axioms thirteen_piece_list
end HadwigerConstant.FiniteColouring
