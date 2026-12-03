import HadwigerConstant.Deletion.CoreBound
import HadwigerConstant.Deletion.ReservationSelection
import HadwigerConstant.Deletion.DeletedColoring
import HadwigerConstant.Deletion.Completion

/-!
# The complete additive list-colouring deletion construction

This proves paper Lemma `del:strong` (6.7) conditional on two explicitly
named pending inputs, the cited Norin--Postle bipartite theorem and the
paper's small-graph proposition5.1. Every core, exceptional set,
reservation, peeling colouring and residual completion is constructed.
Neither input is an axiom or claimed proved here.
-/

set_option autoImplicit false
namespace HadwigerConstant.Deletion
open Graph Extraction Arithmetic.SmallGraphCoefficient
open scoped Classical
universe u

/-- Precisely paper `sg:small`5.1, retained as an explicit pending input. -/
def SmallGraphChoosableStatement : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ),
    Real.exp 740 ≤ (t : ℝ) → ¬ HasCliqueMinor G t →
    (Fintype.card V : ℝ) ≤ (t : ℝ) ^ (6 / 5 : ℝ) → Choosable G ⌈smallGraphL * (t : ℝ)⌉₊

theorem strong_deletion (hNP : NorinPostleStatement.{u}) (hSmall : SmallGraphChoosableStatement.{u})
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ)
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (X Y : Finset V) (hXY : Disjoint X Y) (d dY lam : ℝ)
    (_hdY : 0 ≤ dY) (hd : 0 ≤ d) (hd7 : d ≤ 7)
    (hlam : smallGraphL ≤ lam) (hlam30 : lam ≤ 30)
    (hthreshold : 2 * dY + 1 + 1 / 1000 + 1 / 10000 ≤ lam) (hlamd : 1 + d ≤ lam)
    (hsize : (1 + incidenceCoefficient t (1 / 1000)) * X.card ≤ (t : ℝ) ^ (6 / 5 : ℝ))
    (hdensity : ∀ Q ⊆ Y, (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ dY * (t : ℝ) * Q.card)
    (hout : ∀ v ∉ X ∪ Y, ((Y.filter (fun w => G.Adj v w)).card : ℝ) ≤ d * t) :
    (listChromaticNumber G : ℝ) - (lam + 1 / 1000) * t ≤
      (listChromaticNumber (G.induce (((X ∪ Y)ᶜ : Finset V) : Set V)) : ℝ) := by
  classical
  have htpos : 0 < (t : ℝ) := (Real.exp_pos _).trans_le ht
  have ht3 : 3 ≤ t := by
    have hexp := Real.add_one_le_exp (740 : ℝ)
    exact_mod_cast (show (3 : ℝ) ≤ t by linarith)
  have hlam0 : 0 ≤ lam := by
    have hL0 : 0 ≤ smallGraphL := by norm_num [smallGraphL]
    linarith
  let Q := largestCore G X Y ((lam - 1 / 10000) * t)
  let Z := X ∪ Q
  let Y' := Y \ Q
  have hQ : IsCore G X Y ((lam - 1 / 10000) * t) Q := largestCore_isCore G X Y _
  have hZY : Disjoint Z Y' := by
    apply Finset.disjoint_left.mpr
    intro v hvZ hvY
    obtain ⟨hvY, hvQ⟩ := Finset.mem_sdiff.mp hvY
    rcases Finset.mem_union.mp hvZ with hvX | hvQ'
    · exact Finset.disjoint_left.mp hXY hvX hvY
    · exact hvQ hvQ'
  have hcover : Z ∪ Y' = X ∪ Y := by
    dsimp only [Z, Y']
    rw [Finset.union_assoc, Finset.union_sdiff_of_subset hQ.1]
  have hZ : (Z.card : ℝ) ≤ (t : ℝ) ^ (6 / 5 : ℝ) :=
    largestCore_enlarged_bound hNP G t ht3 hno X Y hXY dY lam _ hthreshold hdensity hsize
  have hout' : ∀ v ∉ Z ∪ Y', ((Y'.filter (fun w => G.Adj v w)).card : ℝ) ≤ d * t := by
    intro v hv
    have hsmall : (Y'.filter (fun w => G.Adj v w)).card ≤ (Y.filter (fun w => G.Adj v w)).card := by
      apply Finset.card_le_card
      intro w hw
      obtain ⟨hwY, hvw⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hwY).1, hvw⟩
    have hsmall' : ((Y'.filter (fun w => G.Adj v w)).card : ℝ) ≤
        (Y.filter (fun w => G.Adj v w)).card := by exact_mod_cast hsmall
    exact hsmall'.trans (hout v (by rwa [← hcover]))
  have hpeel : ∀ S ⊆ Y', S.Nonempty → ∃ x ∈ S,
      (((Z ∪ S).filter (fun y => G.Adj x y)).card : ℝ) < (lam - 1 / 10000) * t :=
    largestCore_peeling G X Y ((lam - 1 / 10000) * t)
  let s := listChromaticNumber (G.induce (((X ∪ Y)ᶜ : Finset V) : Set V))
  let z : ℝ := (s : ℝ) + lam * t + 2 * (t : ℝ) ^ (9 / 10 : ℝ)
  let U : ℕ := ⌈z⌉₊
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hu : z ≤ (U : ℝ) := Nat.le_ceil z
  have hceil : (U : ℝ) < z + 1 := Nat.ceil_lt_add_one hz
  have hchoosable : Choosable G U := by
    intro L hL
    have hex : ∀ x : V, ∃ M ⊆ L x, M.card = U := fun x => Finset.exists_subset_card_eq (hL x)
    choose M hML hMcard using hex
    let C : Finset ℕ := Finset.univ.biUnion M
    have hMC (x : V) : M x ⊆ C := fun c hc => Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hc⟩
    have hu' : lam * t + 2 * (t : ℝ) ^ (9 / 10 : ℝ) ≤ U := by
      dsimp [z] at hu
      linarith [show (0 : ℝ) ≤ s from Nat.cast_nonneg _]
    obtain ⟨R, hlow, hupp⟩ := exists_deletion_reservation t lam d U
      (Z ∪ reservedSparse G Z Y' t) (deletionTargets G Z Y' t) M C ht hlam0 hlam30 hd hd7 hu'
      hMcard hMC (deletion_constraint_count G Z Y' t (by omega) hno d hd hZ hout')
    have hsmall : Choosable (G.induce (Z : Set V)) ⌈smallGraphL * (t : ℝ)⌉₊ :=
      hSmall Z (G.induce (Z : Set V)) t ht (noCliqueMinor_induce G (Z : Set V) hno)
        (by simpa only [Fintype.card_coe] using hZ)
    obtain ⟨f, hf, _, hloss⟩ := colour_deleted_regions G Z Y' hZY t U lam d M R htpos hMcard hu'
      hlam hlamd hsmall hlow hupp hout' hpeel
    have hrest : Choosable (G.induce (((Z ∪ Y')ᶜ : Finset V) : Set V)) s := by
      rw [hcover]
      exact choosable_listChromaticNumber _
    have hremain : ∀ x ∉ Z ∪ Y', s + (lostColours G (Z ∪ Y') M (fun y => f y.val) x).card ≤
        (M x).card := by
      intro x hx
      rw [hMcard]
      have hl := hloss x hx
      exact_mod_cast (show (s : ℝ) + (lostColours G (Z ∪ Y') M (fun y => f y.val) x).card ≤ U by
        dsimp [z] at hu
        linarith)
    obtain ⟨g, hg, _⟩ := complete_from_complement G (Z ∪ Y') M f hf s hrest hremain
    exact ⟨SimpleGraph.Coloring.mk g (fun {x y} hxy =>
      hg.2 x (Finset.mem_univ x) y (Finset.mem_univ y) hxy),
      fun x => hML x (hg.1 x (Finset.mem_univ x))⟩
  have hchi : (listChromaticNumber G : ℝ) ≤ U := by
    exact_mod_cast listChromaticNumber_le_iff_choosable.mpr hchoosable
  have hround := deletion_rounding ht
  change (listChromaticNumber G : ℝ) - (lam + 1 / 1000) * t ≤ (s : ℝ)
  dsimp [z] at hceil
  linarith

assert_no_sorry strong_deletion
#print axioms strong_deletion
end HadwigerConstant.Deletion
