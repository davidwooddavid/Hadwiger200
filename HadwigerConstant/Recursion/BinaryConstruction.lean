import HadwigerConstant.Recursion.RootedSplit

/-!
# Constructing all disjoint leaf pieces of an actual finite binary tree

The split premise is a proved step function in graph applications.
The construction here performs every split and records the actual
leaf sets, their inherited properties and their pairwise disjointness.
-/

set_option autoImplicit false
namespace HadwigerConstant.Recursion
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V]

inductive BinaryShape
  | leaf
  | fork (left right : BinaryShape)
  deriving DecidableEq
namespace BinaryShape

def leafWords : BinaryShape → List Bool → List (List Bool)
  | .leaf, word => [word]
  | .fork left right, word => left.leafWords (word++[false]) ++ right.leafWords (word++[true])

def internalWords : BinaryShape → List Bool → List (List Bool)
  | .leaf, _word => []
  | .fork left right, word => word :: (left.internalWords (word++[false]) ++ right.internalWords (word++[true]))

/-- All child sets are constructed. The statement quantifies over a
step function and does not assert that arbitrary graphs admit such splits. -/
theorem construct_leaves (T : BinaryShape) (word : List Bool) (F : Finset V)
    (P : List Bool → Finset V → Prop) (hF : P word F)
    (hSplit : ∀ w ∈ T.internalWords word, ∀ A, P w A →
      ∃ A₀ A₁ : Finset V, A₀ ⊆ A ∧ A₁ ⊆ A ∧ Disjoint A₀ A₁ ∧
        P (w++[false]) A₀ ∧ P (w++[true]) A₁) :
    ∃ leaves : List (List Bool × Finset V),
      leaves.map Prod.fst = T.leafWords word ∧
      (∀ item ∈ leaves, P item.1 item.2 ∧ item.2 ⊆ F) ∧
      leaves.Pairwise (fun x y => Disjoint x.2 y.2) := by
  induction T generalizing word F with
  | leaf =>
    refine ⟨[(word,F)], rfl, ?_, by simp⟩
    intro item hi
    have he : item = (word,F) := by simpa only [List.mem_singleton] using hi
    subst item
    exact ⟨hF, Finset.Subset.refl _⟩
  | fork left right ihL ihR =>
    obtain ⟨A₀, A₁, h₀, h₁, hd, hP₀, hP₁⟩ := hSplit word (by simp [internalWords]) F hF
    have hLeft : ∀ w ∈ left.internalWords (word++[false]), ∀ A, P w A →
        ∃ A₀ A₁ : Finset V, A₀ ⊆ A ∧ A₁ ⊆ A ∧ Disjoint A₀ A₁ ∧
          P (w++[false]) A₀ ∧ P (w++[true]) A₁ := by
      intro w hw A hA
      exact hSplit w (by simp only [internalWords, List.mem_cons, List.mem_append]; exact Or.inr (Or.inl hw)) A hA
    have hRight : ∀ w ∈ right.internalWords (word++[true]), ∀ A, P w A →
        ∃ A₀ A₁ : Finset V, A₀ ⊆ A ∧ A₁ ⊆ A ∧ Disjoint A₀ A₁ ∧
          P (w++[false]) A₀ ∧ P (w++[true]) A₁ := by
      intro w hw A hA
      exact hSplit w (by simp only [internalWords, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr hw)) A hA
    obtain ⟨L, hLW, hLP, hLD⟩ := ihL (word++[false]) A₀ hP₀ hLeft
    obtain ⟨R, hRW, hRP, hRD⟩ := ihR (word++[true]) A₁ hP₁ hRight
    refine ⟨L++R, ?_, ?_, ?_⟩
    · simpa only [List.map_append, hLW, hRW, leafWords]
    · intro item hi
      rcases List.mem_append.mp hi with hiL | hiR
      · exact ⟨(hLP item hiL).1, (hLP item hiL).2.trans h₀⟩
      · exact ⟨(hRP item hiR).1, (hRP item hiR).2.trans h₁⟩
    · apply List.pairwise_append.mpr
      refine ⟨hLD, hRD, ?_⟩
      intro x hx y hy
      exact hd.mono (hLP x hx).2 (hRP y hy).2

/-- The paper's exact seven-leaf shape, including the depth-two leaf10. -/
def seven : BinaryShape :=
  .fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf))
    (.fork .leaf (.fork .leaf .leaf))

lemma seven_words : seven.leafWords [] = Arithmetic.Assembly.recursiveWords := by rfl
lemma seven_internal_words : seven.internalWords [] =
    [[],[false],[false,false],[false,true],[true],[true,true]] := by rfl

end BinaryShape
assert_no_sorry BinaryShape.construct_leaves
assert_no_sorry BinaryShape.seven_words
#print axioms BinaryShape.construct_leaves
end HadwigerConstant.Recursion
