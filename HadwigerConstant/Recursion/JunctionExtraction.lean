import HadwigerConstant.Recursion.JunctionParameters
import HadwigerConstant.Districts.Junction
import HadwigerConstant.Graph.LinkedIso
import HadwigerConstant.Graph.GroupAttachmentPaths

/-! # Constructing the actual linked junction away from all terminals -/
set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Graph Arithmetic.Assembly Arithmetic.EntryMargins AttachmentPartition
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {I : Type} [Fintype I] [DecidableEq I]
variable {G : SimpleGraph V}

theorem extract_junction (hNP : Deletion.NorinPostleStatement.{u})
    (hWood : WoodExtremalStatement.{u}) (hTW : ThomasWollanStatement.{u})
    (listCase : Bool) {a m h : ℕ} (hD : Domain a m h)
    (ha : (10 : ℝ)^10 ≤ a) (hh : Real.exp 740 ≤ (h : ℝ))
    (hno : ¬ HasCliqueMinor G h)
    (hχ : psi listCase a h ≤ ((colourKind listCase).value G : ℝ))
    (T : TerminalGroups V I) (A : Finset I) (hA : A.card=a) (hM : T.terminalCount ≤ m) :
    ∃ J : Finset V,
      Disjoint J (terminals T) ∧
      Linked (G.induce (J : Set V)) (max h (junctionOrder T A)) ∧
      (627/100 : ℝ)*(max h (junctionOrder T A) : ℕ)<((G.induce (J : Set V)).minDegree : ℝ) ∧
      (6 : ℝ)*(max h (junctionOrder T A) : ℕ)<J.card ∧
      (J.card : ℝ)<(10 : ℝ)^16*(max h (junctionOrder T A) : ℕ)*Real.log (max h (junctionOrder T A) : ℕ) := by
  let Z := terminals T
  let j := max h (junctionOrder T A)
  have hZ : Z.card=T.terminalCount := T.card_union
  have hReserve : (0 : ℝ) ≤ 10000*(min a paperReserveThreshold : ℕ) := by positivity
  have hBase : historyCoefficient*h+recursiveCoefficient listCase*a ≤ ((colourKind listCase).value G : ℝ) := by
    dsimp [psi] at hχ
    linarith
  have hDelete := (colourKind listCase).delete_loss G Z
  rw [hZ] at hDelete
  have hk := (AttachmentPartition.junction_bounds T A).2
  rw [hA] at hk
  have hEntry := junction_entry listCase hD ha hM hk hBase hDelete
  have hnoJ : ¬ HasCliqueMinor (G.induce ((Zᶜ : Finset V) : Set V)) j := by
    intro hC
    exact (noCliqueMinor_induce G ((Zᶜ : Finset V) : Set V) hno)
      (hasCliqueMinor_mono _ (le_max_left _ _) hC)
  have hj : Real.exp 740 ≤ (j : ℝ) := hh.trans (by exact_mod_cast le_max_left h (junctionOrder T A))
  have hChiList : 30*j<listChromaticNumber (G.induce ((Zᶜ : Finset V) : Set V)) := by
    have hv := (colourKind listCase).value_le_list (G.induce ((Zᶜ : Finset V) : Set V))
    have hvR : ((colourKind listCase).value (G.induce ((Zᶜ : Finset V) : Set V)) : ℝ) ≤
      listChromaticNumber (G.induce ((Zᶜ : Finset V) : Set V)) := by exact_mod_cast hv
    have hEntryR : (30 : ℝ)*j < ((colourKind listCase).value (G.induce ((Zᶜ : Finset V) : Set V)) : ℝ) := by
      convert hEntry using 1 <;> simp [j,junctionOrder,hA]
      apply congrArg (fun F : Finset V => (colourKind listCase).value (G.induce (F : Set V)))
      ext v
      simp
    exact_mod_cast (hEntryR.trans_le hvR)
  obtain ⟨K,_hK,hLink,hMin,hOrder,hUpper,_hPower⟩ := Districts.junction hNP hWood hTW
    (G.induce ((Zᶜ : Finset V) : Set V)) j hj hnoJ hChiList
  let J := flatSet Zᶜ K
  have e := flattenIso G Zᶜ K
  have hJC : J.card=K.card := flatSet_card Zᶜ K
  have hJZ : Disjoint J Z := Finset.disjoint_left.mpr (fun v hv hz =>
    (Finset.mem_compl.mp (flatSet_subset Zᶜ K hv)) hz)
  refine ⟨J,hJZ,hLink.iso e,?_,?_,?_⟩
  · have hn : (627/100 : ℝ)*j <
        (((G.induce ((Zᶜ : Finset V) : Set V)).induce (K : Set ((Zᶜ : Finset V) : Set V))).minDegree : ℝ) := by
      convert hMin using 1
      congr 2
    rw [minDegree_iso e] at hn
    exact hn
  · simpa only [hJC] using hOrder
  · simpa only [hJC] using hUpper

end HadwigerConstant.Recursion
