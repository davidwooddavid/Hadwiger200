import HadwigerConstant.Knitting.Isomorphism
import HadwigerConstant.Knitting.SingletonExtension

/-!
# Exact terminal witnesses when a graph is not universal

Section4 starts its forest argument with a failed partition of exactly
m terminals. The adapters here retain the null/full-set conventions and
distinguish a universal graph from its isomorphic full induced graph.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] in
/-- The universal property is independent of how the same finite vertex
set is enumerated. This also handles the specialised full-set instance. -/
theorem Universal.change_fintype {f₁ f₂ : Fintype V} {m a s : ℕ}
    (h : @Universal V f₁ inferInstance G m a s) :
    @Universal V f₂ inferInstance G m a s := by
  cases Subsingleton.elim f₁ f₂
  exact h

/-- A universal graph is universal when its vertices are written as the
literal subtype of the full vertex set. -/
theorem Universal.induce_univ {m a s : ℕ} (h : Universal G m a s) :
    Universal (G.induce Set.univ) m a s :=
  h.map_iso (G.induceUnivIso.symm)

/-- If no induced universal piece exists, the whole graph is not universal. -/
theorem not_universal_of_no_universal_piece {m a s : ℕ}
    (hnone : ∀ K : Set V, ¬ Universal (G.induce K) m a s) : ¬ Universal G m a s :=
  fun h => hnone Set.univ h.induce_univ.change_fintype

/-- Failure of universality supplies the exact-size failed partition used
by the paper. Singleton extension, including unused roots, is proved. -/
theorem exists_failed_exact_partition {m a s : ℕ} (hm : m ≤ Fintype.card V)
    (hs : 1 ≤ s) (hnot : ¬ Universal G m a s) :
    ∃ R : Finset V, R.card = m ∧ ∃ P : Finpartition R,
      Admissible P a s ∧ ¬ Realises G P := by
  by_contra hn
  apply hnot
  apply universal_of_exact_size hm hs
  intro R hR P hP
  by_contra hbad
  exact hn ⟨R, hR, P, hP, hbad⟩

end HadwigerConstant.Knitting
