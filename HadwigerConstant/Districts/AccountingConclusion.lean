import HadwigerConstant.Districts.RestoredGraph
import HadwigerConstant.Districts.WeightedArithmetic
import HadwigerConstant.Graph.WoodExtremalInput

/-!
# The process retains an original vertex

The exact trace accounting and restored bipartite edge count give the
paper's retained-edge lower bound. If no original survived, the actual
final minor would violate the explicit extremal minor theorem.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted.Accounting
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {S : State G}

lemma retained_edge_bound (hNP : Deletion.NorinPostleStatement.{u})
    (a beta M eta : ℝ) (t : ℕ) (ht : 3 ≤ t) (ha : 0 < a) (hb : 0 ≤ beta) (hM : 0 < M)
    (heta : eta = beta * (1 - 2 / a) - a)
    (herror : a * (6400 * Real.sqrt (2 * beta / M) + 2 * beta / (M * Real.log t)) ≤ eta / 2)
    (C : Accounting a t (M * t * Real.log t) S)
    (hno : ¬ HasCliqueMinor G t)
    (hedges : (edgeCount G : ℝ) = beta * t * Fintype.card V) :
    eta * t * Fintype.card V / 2 ≤ (edgeCount S.graph : ℝ) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hm := C.block_mass
  rw [hedges] at hm
  have hY : (C.Y.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ C.Y
  have hi := incidence_upper hM hlog hb (Nat.cast_nonneg (Fintype.card V))
    (Nat.cast_nonneg S.blocks.card) (Nat.cast_nonneg C.Y.card) hY htR (by nlinarith [hm]) (C.incidence_bound hNP t ht hno)
  have hcrowd := C.crowded_bound.trans (mul_le_mul_of_nonneg_left hi ha.le)
  have hloss := C.loss_sum_upper ha
  rw [hedges] at hloss
  have hpartition : (Fintype.card V : ℝ) = (S.originals.card : ℝ) + C.Y.card + C.Z.card +
      ∑ A ∈ S.blocks, (A.card : ℝ) := by exact_mod_cast C.partition.card_identity
  have htelescope := C.telescopes
  rw [hedges] at htelescope
  exact retained_edges (blocks := (S.blocks.card : ℝ)) ha htR.le (Nat.cast_nonneg _)
    (Nat.cast_nonneg S.originals.card) (Nat.cast_nonneg S.blocks.card) heta hpartition
    (by convert hloss using 1; ring) C.low_bound hcrowd htelescope herror

/-- The nonempty original set is a consequence of the literal trace data
and the two stated external theorems, not an additional process invariant. -/
theorem originals_nonempty (hNP : Deletion.NorinPostleStatement.{u})
    (hWood : WoodExtremalStatement.{u})
    (a beta M eta : ℝ) (t : ℕ) (ht : 3 ≤ t) (ha : 0 < a) (hb : 0 ≤ beta) (hM : 0 < M)
    (heta : eta = beta * (1 - 2 / a) - a) (heta0 : 0 < eta)
    (herror : a * (6400 * Real.sqrt (2 * beta / M) + 2 * beta / (M * Real.log t)) ≤ eta / 2)
    (hempty : 60 * beta / (M * Real.sqrt (Real.log t)) < eta / 2)
    (C : Accounting a t (M * t * Real.log t) S)
    (hno : ¬ HasCliqueMinor G t) (hV : Nonempty V)
    (hedges : (edgeCount G : ℝ) = beta * t * Fintype.card V) : S.originals.Nonempty := by
  have htR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast (Fintype.card_pos_iff.mpr hV)
  have hlog : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hret := C.retained_edge_bound hNP a beta M eta t ht ha hb hM heta herror hno hedges
  have hepos : 0 < (edgeCount S.graph : ℝ) := (by positivity : 0 < eta * t * Fintype.card V / 2).trans_le hret
  have hSV : Nonempty S.Vertex := by
    by_contra h
    letI : IsEmpty S.Vertex := not_nonempty_iff.mp h
    have hbot : S.graph = ⊥ := Subsingleton.elim _ _
    have hezero : edgeCount S.graph = 0 := by simp [edgeCount, hbot]
    rw [hezero, Nat.cast_zero] at hepos
    exact (lt_irrefl (0 : ℝ) hepos)
  have hcardpos : (0 : ℝ) < Fintype.card S.Vertex := by exact_mod_cast (Fintype.card_pos_iff.mpr hSV)
  have hWoodD := hWood.density_lt S.graph t (by omega) hSV (S.noCliqueMinor hno)
  have hWoodE := (div_lt_iff₀ hcardpos).mp hWoodD
  by_contra hO
  have hOcard : S.originals.card = 0 := Finset.not_nonempty_iff_eq_empty.mp hO ▸ Finset.card_empty
  have hcard : Fintype.card S.Vertex = S.blocks.card := by simp [State.Vertex, hOcard]
  rw [hcard] at hWoodE
  have hm := C.block_mass
  rw [hedges] at hm
  exact empty_vertex_contradiction hM hlog hb hn htR (by nlinarith [hm]) hret hWoodE.le hempty

end HadwigerConstant.Districts.Weighted.Accounting
