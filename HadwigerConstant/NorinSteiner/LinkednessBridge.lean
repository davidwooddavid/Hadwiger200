import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.KKYProofs
import HadwigerConstant.Linkage.DegreeLinkedInput

/-! # Exact linkage transport from the checked primary-source proof

The upstream theorem proves the precise Kawarabayashi--Kostochka--Yu
minimum-degree thresholds used in Thomas--Wollan. This file changes only
the prescribed-pair representation. It introduces no graph-theoretic input.
-/
set_option autoImplicit false
namespace HadwigerConstant.NorinSteiner
open Graph Paths
universe u v
variable {V : Type u} {G : SimpleGraph V}

/-- The two entries of each pair are recorded by the same actual vertices. -/
def indexedPairs {I : Type v} (ends : I → Bool → V) : HadwigerLean.IndexedPairs I V where
  start i := ends i false
  finish i := ends i true

lemma indexedPairs_disjoint {I : Type v} (ends : I → Bool → V)
    (hinj : Function.Injective (Function.uncurry ends)) : (indexedPairs ends).DisjointTerminals := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hends : ∀ a b, ends i a ≠ ends j b := by
    intro a b he
    exact hij (congrArg Prod.fst (@hinj (i, a) (j, b) he))
  rcases hx with rfl | rfl <;> rcases hy with he | he
  · exact hends false false he
  · exact hends false true he
  · exact hends true false he
  · exact hends true true he

lemma indexedPairs_nontrivial {I : Type v} (ends : I → Bool → V)
    (hinj : Function.Injective (Function.uncurry ends)) :
    ∀ i, (indexedPairs ends).start i ≠ (indexedPairs ends).finish i := by
  intro i he
  have hb : false = true := congrArg Prod.snd (@hinj (i, false) (i, true) he)
  cases hb

/-- Mathlib's actual simple walks are retained, with the same endpoints
and pairwise disjoint vertex sets. -/
def linkage_of_indexed {I : Type v} {ends : I → Bool → V}
    (Q : HadwigerLean.IndexedLinkage G (indexedPairs ends)) : Linkage G ends where
  path i := ⟨ends i false, ends i true, (Q.path i).val, (Q.path i).property⟩
  start_eq _ := rfl
  finish_eq _ := rfl
  disjoint := Q.disjoint

/-- The upstream exact-`k` convention omits the order condition. This
adapter supplies that condition explicitly from its caller. -/
theorem linked_of_kLinked [Fintype V] {k : ℕ}
    (hcard : 2 * k ≤ Fintype.card V) (hG : HadwigerLean.Linkedness.KLinked G k) :
    Linked G k := by
  refine ⟨hcard, fun ends hinj => ?_⟩
  obtain ⟨Q⟩ := hG (indexedPairs ends) (indexedPairs_disjoint ends hinj)
    (indexedPairs_nontrivial ends hinj)
  exact ⟨linkage_of_indexed Q⟩

/-- The exact external degree input is now proved. The imported proof
follows KKY Section3's matching, assignments and four-degree count. -/
theorem degreeLinkedStatement : Linkage.ThomasWollan.DegreeLinkedStatement.{u} := by
  classical
  intro V _ _ G k hk h3k hlarge hsmall
  apply linked_of_kLinked (by omega)
  exact HadwigerConstant.KKY.egawaKKY V G k G.minDegree hk h3k
    G.minDegree_le_degree hlarge hsmall

end HadwigerConstant.NorinSteiner
