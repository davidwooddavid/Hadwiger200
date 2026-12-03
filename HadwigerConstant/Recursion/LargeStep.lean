import HadwigerConstant.Recursion.JunctionExtraction
import HadwigerConstant.Recursion.JunctionDeletion
import HadwigerConstant.Recursion.FreshRootedComplete
import HadwigerConstant.Graph.GroupAttachment

/-!
# The full large-label inductive construction of recursive weaving

The terminal groups, junction, minimum paths, exceptional union, fresh
host and all rooted models are constructed. No intermediate host,
attachment system or root-realisation certificate is supplied as input.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace HadwigerConstant.Recursion
open Graph Paths RootedHosts Separation Arithmetic.Assembly Arithmetic.EntryMargins Arithmetic.RootedTargetParameters
open AttachmentPartition
open scoped Classical
universe u
variable {listCase : Bool} {a : ℕ}

theorem large_weaving_step
    (hNP : Deletion.NorinPostleStatement.{u}) (hSmall : Deletion.SmallGraphChoosableStatement.{u})
    (hWood : WoodExtremalStatement.{u}) (hRoot : RootCliqueStatement.{u})
    (hCritical : CriticalConnectivityStatement.{u}) (hTW : ThomasWollanStatement.{u})
    (hTarget : ∀ t : ℕ, Real.exp 740 ≤ (t : ℝ) →
      MassedRootedTargetStatement.{u} (cliqueMatchingTarget (smallCliqueSize t) t)
        (smallCliqueSize t+2*t) ((52/5 : ℝ)*t))
    (hIH : ∀ b<a, WeavingAt.{u} listCase b) (ha0 : paperReserveThreshold<a) :
    WeavingAt.{u} listCase a := by
  intro m h hD V instFV instEV
  -- Equality procedures are unique. Normalize them before forming any finite
  -- unions or complements, so every imported deletion/extraction expression agrees.
  cases Subsingleton.elim instEV (Classical.typeDecidableEq V)
  intro G hG hno hχ
  intro I instFI instEI
  cases Subsingleton.elim instEI (Classical.typeDecidableEq I)
  intro T A hA hM
  have ha1 : 1 ≤ a := hD.1
  have hah : a ≤ h := hD.2.1
  have haR : (10 : ℝ)^10 ≤ a := paper_reserve_threshold_large.le.trans (by exact_mod_cast ha0.le)
  have hh : Real.exp 740 ≤ (h : ℝ) :=
    (Nat.le_ceil (Real.exp (740 : ℝ))).trans ((by exact_mod_cast ha0.le : (paperReserveThreshold : ℝ) ≤ a).trans (by exact_mod_cast hah))
  obtain ⟨J,hJZ,hLink,hMin,hJorder,hJupper⟩ := extract_junction hNP hWood hTW listCase hD haR hh hno hχ T A hA hM
  let Z := terminals T
  let j := max h (junctionOrder T A)
  have hZcard : Z.card=T.terminalCount := T.card_union
  have hBounds := junction_order_bounds T A hA hM hD
  have hJsize : T.terminalCount+a ≤ J.card := by
    have hNat : 6*j<J.card := by exact_mod_cast hJorder
    have hLow : T.terminalCount+a ≤ 2* j := hBounds.1.trans (Nat.mul_le_mul_left 2 (le_max_right _ _))
    omega
  have hG' : VertexConnected G (T.terminalCount+a) := hG.mono _ (by omega)
  have hZpos : 1 ≤ Z.card := by
    have hParts := partCount_le_terminalCount (fun i => (T.terminals i).card)
      (fun i => Finset.card_pos.mpr (T.nonempty i))
    change Fintype.card I ≤ T.terminalCount at hParts
    have hACard : A.card ≤ Fintype.card I := Finset.card_le_univ A
    omega
  obtain ⟨P₀,_⟩ := hasABPaths_of_vertexConnected hG' Z J (by omega) (by omega)
  obtain ⟨P,hP⟩ := PathSystem.exists_minimum ⟨P₀⟩
  have hjpos : 1 ≤ j := ha1.trans (hah.trans (le_max_left _ _))
  have hSmallSet := deletion_small_set hNP P hJZ.symm h j hh hno
    (by rw [hZcard]; exact hM.trans hD.2.2.2.2.1) hBounds.2.2.2 hjpos hJupper
  have hLoss := junction_deletion hNP hSmall P hP hJZ.symm listCase hD hZpos
    (by omega) hh hno hSmallSet
  let D := deletionX P h ∪ deletionY P h
  have hRemaining : recursiveCoefficient listCase*a+10000*(paperReserveThreshold : ℝ) ≤
      (colourKind listCase).value (G.induce ((Dᶜ : Finset V) : Set V)) := by
    dsimp [psi] at hχ
    rw [Nat.min_eq_right ha0.le] at hχ
    dsimp [D]
    linarith
  obtain ⟨F,hFD,hFconn,hFχ⟩ := fresh_induced_host listCase ha1 D hRemaining
  have hFZ : Disjoint F Z := hFD.mono_right (by
    intro v hv
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))
  have hFJ : Disjoint F J := hFD.mono_right (by
    intro v hv
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv)))
  have hAvoid : ∀ v ∈ P.vertices, v ∉ F := by
    intro v hvP hvF
    have hvD : v ∈ D := by
      by_cases hx : v ∈ deletionX P h
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr hvP,hx⟩)
    exact Finset.disjoint_left.mp hFD hvF hvD
  have hOrder : 4*a<F.card := by
    simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_coe_finset] using
      fresh_order (G.induce (F : Set V)) listCase ha1 hFχ
  have hComplete : RootedComplete (G.induce (F : Set V)) (Fin a) :=
    fresh_rooted_complete hIH ha0 hah hFconn hFχ hNP hSmall hWood hRoot hCritical
      (noCliqueMinor_induce G (F : Set V) hno) hTarget
  let e : A ≃ Fin a := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe,Fintype.card_fin] using hA)
  have hDegree : 2*j ≤ (G.induce (J : Set V)).minDegree := by
    have hjR : (0 : ℝ) ≤ j := by positivity
    exact_mod_cast (show (2 : ℝ)*j ≤ (G.induce (J : Set V)).minDegree by linarith)
  have hG'' : VertexConnected G (T.terminalCount+A.card) := by simpa only [hA] using hG'
  exact group_attachment T A (by omega) F J hFZ hJZ hFJ hG'' P hAvoid j hLink hDegree
    (by omega) (by omega) (le_max_right _ _) (hComplete.relabel e)

assert_no_sorry large_weaving_step
#print axioms large_weaving_step
end HadwigerConstant.Recursion
