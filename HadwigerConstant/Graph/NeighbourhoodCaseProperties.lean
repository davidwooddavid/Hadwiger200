import HadwigerConstant.Graph.VertexDeletionBounds
import HadwigerConstant.Graph.VertexDeletionConnectivity
import HadwigerConstant.Graph.IsoInvariants
import HadwigerConstant.NorinSteiner.ThomasWollanBridge

/-!
# The first neighbourhood case in Lemma8.8

Deleting h vertices from the dense closed neighbourhood gives (J1).
Deleting p vertices preserves enough connectivity and edges for the
exact Thomas--Wollan theorem, giving (J2).
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The quantitative edge deletion in the source's first case gives
quadratic density after every h-vertex deletion. -/
theorem neighbourhood_delete_quadratic (t h : ℕ) (ht : 0 < t)
    (hn : 0 < Fintype.card V)
    (horder : (Fintype.card V : ℝ) ≤ (2081 / 100 : ℝ) * t)
    (hroots : (h : ℝ) < (20001 / 10000 : ℝ) * t)
    (hdense : (5007 / 1000 : ℝ) * t * Fintype.card V < (edgeCount G : ℝ))
    (Y : Finset V) (hY : Y.card = h) :
    (1 / 100 : ℝ) * (Yᶜ.card : ℝ) ^ 2 ≤
      (edgeCount (G.induce ((Yᶜ : Finset V) : Set V)) : ℝ) := by
  have he := edgeCount_le_delete_add G Y
  rw [hY] at he
  have heR : (edgeCount G : ℝ) ≤
      edgeCount (G.induce ((Yᶜ : Finset V) : Set V)) + (h : ℝ) * Fintype.card V := by
    exact_mod_cast he
  have hn0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hn
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hrootprod := mul_lt_mul_of_pos_right hroots hn0
  have htprod : 0 < (t : ℝ) * Fintype.card V := mul_pos ht0 hn0
  have hlin : 3 * (t : ℝ) * Fintype.card V <
      edgeCount (G.induce ((Yᶜ : Finset V) : Set V)) := by
    nlinarith only [hdense, heR, hrootprod, htprod]
  have hcard : (Yᶜ.card : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Finset.card_le_univ Yᶜ
  have hsq := mul_self_le_mul_self (Nat.cast_nonneg (α := ℝ) Yᶜ.card) hcard
  have hupper := mul_le_mul_of_nonneg_right horder hn0.le
  nlinarith only [hlin, hsq, hupper, htprod]

/-- Connectivity and the original edge density suffice simultaneously
for every prescribed p-vertex deletion, with the exact TW coefficient5. -/
theorem linked_after_delete_of_density (m p : ℕ) (hm : 1 ≤ m)
    (hconn : VertexConnected G (2 * m + p))
    (hdense : (5 * m + p) * Fintype.card V ≤ edgeCount G)
    (S : Finset V) (hS : S.card = p) :
    Linked (G.induce ((Sᶜ : Finset V) : Set V)) m := by
  have hc := hconn.delete S (show S.card ≤ 2 * m + p by omega)
  let e : G.induce {v : V | v ∉ S} ≃g G.induce ((Sᶜ : Finset V) : Set V) := {
    toEquiv := {
      toFun := fun x => ⟨x.val, Finset.mem_compl.mpr x.property⟩
      invFun := fun x => ⟨x.val, Finset.mem_compl.mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    map_rel_iff' := by intro x y; rfl
  }
  have hconn' : VertexConnected (G.induce ((Sᶜ : Finset V) : Set V)) (2 * m) := by
    simpa only [hS, Nat.add_sub_cancel] using hc.iso e
  have hdelete := edgeCount_le_delete_add G S
  rw [hS] at hdelete
  have hbase : 5 * m * Fintype.card V ≤
      edgeCount (G.induce ((Sᶜ : Finset V) : Set V)) := by
    nlinarith only [hdense, hdelete]
  have hcard : Fintype.card ((Sᶜ : Finset V) : Set V) ≤ Fintype.card V := by
    rw [Districts.Mader.card_induced_finset]
    exact Finset.card_le_univ _
  apply NorinSteiner.thomasWollanStatement _ _ m hm hconn'
  exact (Nat.mul_le_mul_left (5 * m) hcard).trans hbase

end HadwigerConstant.Graph
