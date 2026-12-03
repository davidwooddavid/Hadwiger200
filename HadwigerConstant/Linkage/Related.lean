import HadwigerConstant.Linkage.ProperSteps

/-! # Finite sequences of actual proper TW flips, source Claim4.7 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V}

/-- Source i-adjacency, using an actual proper flip on either side. -/
def Adjacent (i : Fin k) (L K : Partial G ends bound) : Prop :=
  ProperStep i false L K ∨ ProperStep i true L K

/-- Source i-relatedness is a genuine finite sequence of those actual flips. -/
def Related (i : Fin k) (L K : Partial G ends bound) : Prop := Relation.ReflTransGen (Adjacent i) L K

namespace Adjacent
variable {L K : Partial G ends bound} {i : Fin k}

lemma reverse (h : Adjacent i L K) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) : Adjacent i K L := by
  rcases h with h | h
  · exact Or.inl (h.reverse hbound hinj horder hdegree)
  · exact Or.inr (h.reverse hbound hinj horder hdegree)

lemma side_cards (h : Adjacent i L K) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) (b : Bool) :
    (K.side i b).card = (L.side i b).card := by
  rcases h with h | h
  · exact h.side_cards hbound hinj horder hdegree b
  · exact h.side_cards hbound hinj horder hdegree b

lemma target_minimum (h : Adjacent i L K) : K.IsMinimum := by
  rcases h with h | h
  · exact h.target_minimum
  · exact h.target_minimum

lemma target_unresolved (h : Adjacent i L K) : K.route i = none := by
  rcases h with h | h
  · exact h.target_unresolved
  · exact h.target_unresolved

end Adjacent

namespace Related
variable {L K : Partial G ends bound} {i : Fin k}

lemma refl : Related i L L := Relation.ReflTransGen.refl

lemma trans {J : Partial G ends bound} (hLK : Related i L K) (hKJ : Related i K J) : Related i L J :=
  Relation.ReflTransGen.trans hLK hKJ

lemma reverse (h : Related i L K) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) : Related i K L := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail S T hST hstep ih =>
    exact Relation.ReflTransGen.head (hstep.reverse hbound hinj horder hdegree) ih

lemma target_minimum (h : Related i L K) (hL : L.IsMinimum) : K.IsMinimum := by
  induction h with
  | refl => exact hL
  | tail _ hstep _ => exact hstep.target_minimum

lemma target_unresolved (h : Related i L K) (hi : L.route i = none) : K.route i = none := by
  induction h with
  | refl => exact hi
  | tail _ hstep _ => exact hstep.target_unresolved

/-- Full source Claim4.7 for every actual finite related sequence. -/
theorem side_cards (h : Related i L K) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) (b : Bool) :
    (K.side i b).card = (L.side i b).card := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (hstep.side_cards hbound hinj horder hdegree b).trans ih

end Related
end HadwigerConstant.Linkage.ThomasWollan.Partial
