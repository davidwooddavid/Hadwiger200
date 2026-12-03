import HadwigerConstant.Knitting.Definitions
import HadwigerConstant.Graph.ContractionCounts

/-!
# Common-neighbour bounds from the exact contraction loss

Section4 first shows that the contracted pair satisfies the second mass
condition. Once its first condition consequently fails, integer strictness
forces at least lambda+1 lost incident edges. This file proves the entire
counting step, including the correction inside a root's own partition part.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Strict integral mass before contraction and failed first mass after
contraction force at least lambda+1 lost edges. -/
theorem contraction_loss_ge {u v : V} (huv : G.Adj u v) (roots : Finset V)
    (hv : v ∉ roots) (mass : ℕ)
    (hbefore : (mass : ℝ) * rootsᶜ.card < (rho G rootsᶜ : ℝ))
    (hafter : (rho (contractEdge G u v) (roots.subtype (fun w => w ≠ v))ᶜ : ℝ) ≤
      (mass : ℝ) * (roots.subtype (fun w => w ≠ v))ᶜ.card) :
    mass + 1 ≤ 1 + (commonNeighbours G u v).card + contractionRootCorrection G roots u v := by
  have hb : mass * rootsᶜ.card < rho G rootsᶜ := by exact_mod_cast hbefore
  have ha : rho (contractEdge G u v) (roots.subtype (fun w => w ≠ v))ᶜ ≤
      mass * (roots.subtype (fun w => w ≠ v))ᶜ.card := by exact_mod_cast hafter
  have hcard := contraction_nonroots_card roots hv
  have hloss := rho_contractEdge G huv roots hv
  rw [← hcard, Nat.mul_add, Nat.mul_one] at hb
  omega

/-- A missing root adjacency can only lie within the root's own part,
because every cross-part edge of the failed partition is present. -/
lemma new_root_neighbours_subset_part {roots : Finset V} (P : Finpartition roots)
    (hcross : ∀ p q : P.parts, p ≠ q → ∀ x ∈ p.val, ∀ y ∈ q.val, G.Adj x y)
    (p : P.parts) {u v : V} (hu : u ∈ p.val) :
    newContractionNeighbours G u v ∩ roots ⊆ p.val.erase u := by
  intro w hw
  obtain ⟨hwN, hwR⟩ := Finset.mem_inter.mp hw
  obtain ⟨hwu, hvw, hnot⟩ := (mem_newContractionNeighbours G u v w).mp hwN
  refine Finset.mem_erase.mpr ⟨hwu, ?_⟩
  by_contra hwp
  obtain ⟨q, hq, hwq⟩ := P.exists_mem hwR
  have hpq : p ≠ (⟨q, hq⟩ : P.parts) := by
    intro heq
    have hv := congrArg Subtype.val heq
    exact hwp (hv.symm ▸ hwq)
  exact hnot (hcross p ⟨q, hq⟩ hpq u hu w hwq)

/-- The root-edge correction is bounded by the other vertices of one
admissible part, rather than by the entire root set. -/
lemma contraction_correction_le_part {roots : Finset V} (P : Finpartition roots)
    (hcross : ∀ p q : P.parts, p ≠ q → ∀ x ∈ p.val, ∀ y ∈ q.val, G.Adj x y)
    (p : P.parts) {u v : V} (hu : u ∈ p.val) :
    contractionRootCorrection G roots u v ≤ p.val.card - 1 := by
  have huR : u ∈ roots := P.subset p.property hu
  rw [contractionRootCorrection, if_pos huR]
  have h := Finset.card_le_card (new_root_neighbours_subset_part P hcross p (v := v) hu)
  simpa only [Finset.card_erase_of_mem hu] using h

/-- The degree and common-neighbour inequalities from Section4's exact
contraction count. The hypothesis that the new first mass fails remains
explicit until its separate structural proof is supplied. -/
theorem common_neighbours_of_mass_drop {u v : V} (huv : G.Adj u v)
    (roots : Finset V) (hv : v ∉ roots) (mass : ℕ) {a s : ℕ}
    (P : Finpartition roots) (hP : Admissible P a s)
    (hcross : ∀ p q : P.parts, p ≠ q → ∀ x ∈ p.val, ∀ y ∈ q.val, G.Adj x y)
    (hbefore : (mass : ℝ) * rootsᶜ.card < (rho G rootsᶜ : ℝ))
    (hafter : (rho (contractEdge G u v) (roots.subtype (fun w => w ≠ v))ᶜ : ℝ) ≤
      (mass : ℝ) * (roots.subtype (fun w => w ≠ v))ᶜ.card) :
    mass + 1 ≤ G.degree v ∧
      (u ∉ roots → mass ≤ (commonNeighbours G u v).card) ∧
      (u ∈ roots → mass - s ≤ (commonNeighbours G u v).card) := by
  have hloss := contraction_loss_ge huv roots hv mass hbefore hafter
  refine ⟨hloss.trans (contraction_loss_le_degree G roots huv), ?_, ?_⟩
  · intro hu
    have hc : contractionRootCorrection G roots u v = 0 := by simp [contractionRootCorrection, hu]
    omega
  · intro hu
    obtain ⟨p, hp, hup⟩ := P.exists_mem hu
    have hcorr := contraction_correction_le_part P hcross ⟨p, hp⟩ (v := v) hup
    change contractionRootCorrection G roots u v ≤ p.card - 1 at hcorr
    have hsize := hP.1 p hp
    omega

end HadwigerConstant.Knitting
