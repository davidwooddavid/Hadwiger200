import HadwigerConstant.Separation.Stage
import HadwigerConstant.Graph.DistrictWoven

/-!
# One actual round of asymmetric or rooted separation

The proof extracts its district and both path systems, invokes the
truncated saved-history bound before the next region is extracted,
uses the failure of disjoint outputs to justify augmentation, and
performs the verified branch-set extension. No round certificate or
model compatibility is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HadwigerConstant.Separation
open Graph History Arithmetic.RootedTargetParameters
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {kind : ColouringKind}
variable {t a n : ℕ} {k : Bool → ℕ} {E τ : Bool → ℝ} {S : Schedule a t} {roots : Fin a → V}

theorem stage_step (X : Stage G kind t a k E S roots n)
    (hn : n < S.rounds) (ha : 1 ≤ a) (hat : a ≤ t)
    (hak : ∀ i, 2 * a ≤ k i)
    (hExtract : ∀ i, ExtractionBound G kind (k i) (E i) (τ i))
    (hEntry : EntryCondition G kind t a E τ)
    (hNP : Deletion.NorinPostleStatement.{u}) (hSmall : Deletion.SmallGraphChoosableStatement.{u})
    (hWood : WoodExtremalStatement.{u})
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hTarget : MassedRootedTargetStatement.{u} (cliqueMatchingTarget (smallCliqueSize t) t)
      (smallCliqueSize t + 2 * t) ((52 / 5 : ℝ) * t))
    (hnot : ¬ OutputRegions kind G t a k E) :
    Nonempty (Stage G kind t a k E S roots (n + 1)) := by
  rcases X with ⟨current, hist, initial, hLast, N, hOrig, e, hTips, hNF, i, H, hH, hχH, hInter⟩
  subst current
  have htpos : (0 : ℝ) < t := (Real.exp_pos _).trans_le ht
  have hDistrict : 52 * (t : ℝ) + a < kind.value (G.induce (H : Set V)) := by
    have h := (hEntry i).1
    linarith
  obtain ⟨J, hJH, hJF, _hJne, hJconn, hJedges, hJsize⟩ :=
    district_in_region kind (hist.state (Fin.last n)) H hInter hNP hWood ht hno hDistrict
  have h2a : 2 * a ≤ ⌈(201 / 100 : ℝ) * t⌉₊ := by
    have hatR : (a : ℝ) ≤ t := by exact_mod_cast hat
    have hc := Nat.le_ceil ((201 / 100 : ℝ) * t)
    exact_mod_cast (show 2 * (a : ℝ) ≤ ⌈(201 / 100 : ℝ) * t⌉₊ by nlinarith)
  have hJcard : 2 * a ≤ J.card := by
    have hc := hJconn.1
    rw [Districts.Mader.card_induced_finset] at hc
    omega
  obtain ⟨B, hBJ⟩ := exists_first_batch (hist.state (Fin.last n)) H J hInter hH
    (by have h := hak i; omega) hJH (by omega) hJF hJsize.le
  subst J
  have hRounds : ((n + 1 : ℕ) : ℝ) ≤ Arithmetic.HistoryEstimates.historyRounds (Real.log t) :=
    (Nat.cast_le.mpr (show n + 1 ≤ S.rounds by omega)).trans S.bound
  have hτ : τ (!i) ≤ (kind.value G : ℝ) - (18628 / 1000 : ℝ) * t := by
    have h := (hEntry (!i)).2
    dsimp [Arithmetic.Assembly.historyCoefficient] at h
    linarith
  obtain ⟨C, hCF, hCconn, hCcolours⟩ := extract_next_region kind hist initial ha B
    hNP hSmall ht hno hat hRounds (hExtract (!i)) hτ
  have hCχ : (kind.value G : ℝ) - Arithmetic.Assembly.historyCoefficient * t - E (!i) ≤
      kind.value (G.induce (C : Set V)) := by
    dsimp [Arithmetic.Assembly.historyCoefficient]
    linarith
  have hCommon : a ≤ (C ∩ H).card := overlap_of_no_outputs kind t a k E
    (by have h := hak true; omega) hnot i H C hH hCconn hχH hCχ
  obtain ⟨mixed, hMC⟩ := exists_mixed_batch B H C hInter hH (hak i) hJH hJcard hCF hCommon
  have hW : Woven (G.induce (B.district : Set V)) (S.target n).card a := by
    apply district_woven_of_massed_target t ht hTarget _ hJconn
    · rw [Districts.Mader.card_induced_finset]
      norm_num at hJedges ⊢
      exact hJedges.le
    · exact Finset.card_pos.mpr (S.target_nonempty hn)
    · exact S.target_size hn
    · exact hat
  obtain ⟨N', hRetain, hNewTips, hNewWithin⟩ := extend_mixed_model mixed e N hNF hTips (S.target n) hW
  let hist' := hist.append B mixed
  have initial' : InitialBatch G (hist'.state 0) := by
    rw [Sequence.append_start]
    exact initial
  have hNewInter : mixed.region ∩ mixed.nextState.footprint = mixed.nextState.tips := by
    apply Finset.coe_injective
    rw [Finset.coe_inter]
    exact mixed.region_intersection
  exact ⟨
    { current := mixed.nextState
      history := hist'
      initial := initial'
      final := Sequence.append_final hist B mixed
      model := N'
      originalRoots := fun j => hRetain j (hOrig j)
      tips := newTipEquiv mixed e
      tipRoots := hNewTips
      within := hNewWithin
      regionType := !i
      region := mixed.region
      regionConnected := by rw [hMC]; exact hCconn
      regionColours := by rw [hMC]; exact hCχ
      regionIntersection := hNewInter }⟩

assert_no_sorry stage_step
#print axioms stage_step
end HadwigerConstant.Separation
