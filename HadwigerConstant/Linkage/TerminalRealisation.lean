import HadwigerConstant.Graph.Linkedness
import HadwigerConstant.Paths.ConnectedSupport
import HadwigerConstant.Knitting.Families
import HadwigerConstant.Knitting.SingletonExtension

/-! # Actual paths extracted from disjoint connected pair realisations -/

set_option autoImplicit false
namespace HadwigerConstant.Knitting.TerminalRealisation
open Graph
universe u v
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {I : Type v}

/-- Disjoint connected realisations of pairs contain an actual prescribed linkage. -/
theorem exists_linkage (ends : I → Bool → V)
    (R : TerminalRealisation G (fun i => {ends i false, ends i true})) :
    Nonempty (Graph.Linkage G ends) := by
  have hpath (i : I) : ∃ p : Paths.GraphPath G,
      p.start = ends i false ∧ p.finish = ends i true ∧ p.vertices ⊆ R.model.branch i :=
    Paths.exists_path_within (R.model.connected i)
      (R.contains i (by simp)) (R.contains i (by simp))
  choose path hstart hfinish hwithin using hpath
  exact ⟨⟨path, hstart, hfinish, fun i j hij => (R.model.disjoint hij).mono (hwithin i) (hwithin j)⟩⟩

end HadwigerConstant.Knitting.TerminalRealisation

namespace HadwigerConstant.Knitting
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Unrestricted knitting of2k terminals supplies every prescribed
k-pair linkage, retaining the standard graph-order requirement. -/
theorem Knitted.linked {k : ℕ} (h : Knitted G (2 * k)) : Linked G k := by
  refine ⟨h.1, ?_⟩
  intro ends hinj
  let groups (i : Fin k) : Finset V := {ends i false, ends i true}
  have hnonempty : ∀ i, (groups i).Nonempty := fun i => Finset.insert_nonempty _ _
  have hdisjoint : Pairwise fun i j => Disjoint (groups i) (groups j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    have hi : v = ends i false ∨ v = ends i true := by simpa only [groups, Finset.mem_insert, Finset.mem_singleton] using hvi
    have hj : v = ends j false ∨ v = ends j true := by simpa only [groups, Finset.mem_insert, Finset.mem_singleton] using hvj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact hij (congrArg Prod.fst (@hinj (i, false) (j, false) (hi.symm.trans hj)))
    · exact hij (congrArg Prod.fst (@hinj (i, false) (j, true) (hi.symm.trans hj)))
    · exact hij (congrArg Prod.fst (@hinj (i, true) (j, false) (hi.symm.trans hj)))
    · exact hij (congrArg Prod.fst (@hinj (i, true) (j, true) (hi.symm.trans hj)))
  have hsize : ∀ i, (groups i).card ≤ 2 := by intro i; exact (Finset.card_insert_le _ _).trans (by simp)
  have hadmissible : AdmissibleFamily groups k 2 :=
    ⟨hsize, (Finset.card_filter_le _ _).trans (by simp)⟩
  have hcount : (∑ i, (groups i).card) ≤ 2 * k := by
    calc
      _ ≤ ∑ _i : Fin k, 2 := Finset.sum_le_sum (fun i _ => hsize i)
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨R⟩ := (h.universal (a := k) (by norm_num : 1 ≤ (2 : ℕ))).realises_family
    groups hnonempty hdisjoint hadmissible hcount
  exact R.exists_linkage ends

end HadwigerConstant.Knitting
