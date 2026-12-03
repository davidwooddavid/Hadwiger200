import HadwigerConstant.Recursion.SevenPieces
import HadwigerConstant.Recursion.IndexedLeaves
import HadwigerConstant.Recursion.LabelAllocation
import HadwigerConstant.Recursion.Capacity
import HadwigerConstant.Recursion.Statement
import HadwigerConstant.Graph.KnittingGroupAssembly

/-!
# The seven-piece rooted clique construction under the induction hypothesis

Every leaf is an actual induced child from separation. Its label order
is smaller, its full reserve is retained, and the induction hypothesis
supplies its group-wovenness. The proved four-terminal assembly then
constructs a clique model at the original roots.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace HadwigerConstant.Recursion
open Graph Separation Arithmetic.Assembly Arithmetic.EntryMargins Arithmetic.RootedTargetParameters
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {a t : ℕ} {listCase : Bool} {θ : ℝ}

theorem rooted_model_from_recursive_host
    (hIH : ∀ b < a, WeavingAt.{u} listCase b)
    (haLarge : (10 : ℝ)^10 ≤ a) (hat : a ≤ t) (hta : t ≤ 2*a)
    (hθ : θ ≤ 2) (hScale : θ*a = t)
    (hHost : VertexConnected G (4*a))
    (hχ : (recursiveCoefficient listCase-initialHostLoss listCase)*a+
      10000*(paperReserveThreshold : ℝ) ≤ (colourKind listCase).value G)
    (hNP : Deletion.NorinPostleStatement.{u}) (hSmall : Deletion.SmallGraphChoosableStatement.{u})
    (hWood : WoodExtremalStatement.{u})
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hTarget : MassedRootedTargetStatement.{u} (cliqueMatchingTarget (smallCliqueSize t) t)
      (smallCliqueSize t+2*t) ((52/5 : ℝ)*t))
    (roots : Fin a → V) (hRoots : Function.Injective roots) :
    ∃ N : MinorModel G (⊤ : SimpleGraph (Fin a)), N.RootedAt roots := by
  have haNat : (10 : ℕ)^10 ≤ a := by exact_mod_cast haLarge
  have ha2 : 2 ≤ a := by omega
  have ha1 : 1 ≤ a := by omega
  by_contra hNoRooted
  obtain ⟨L, hWords, hProps, hLD⟩ := seven_piece_list hHost roots hRoots hNoRooted ha1 hat hta hθ hScale
    (by positivity) hχ hNP hSmall hWood ht hno hTarget
  obtain ⟨F, hFP, hFD⟩ := index_seven_leaves L hWords (pieceProperty G listCase a θ
    (10000*(paperReserveThreshold : ℝ))) hProps hLD
  obtain ⟨A, hRound, _hTotal, hCount, hPair, hBounds⟩ := exists_recursive_labels listCase a haLarge
  have hDomain (i : Fin 7) : Domain (A i).card (4*a-(A i).card) t ∧ (A i).card < a := by
    obtain ⟨hp, hlt, hct, htc, hcm, hm, hRatio⟩ := child_domain ha1 hat hta (hBounds i).1 (hBounds i).2
    exact ⟨⟨hp, hct, htc, hcm, hm, hRatio⟩, hlt⟩
  have hLeaf (i : Fin 7) : recursiveWord i ∈ recursiveWords := by
    fin_cases i <;> norm_num [recursiveWord, recursiveWords]
  have hFC (i : Fin 7) : VertexConnected (G.induce (F i : Set V)) (4*a) := by
    have h := (hFP i).1
    simpa only [hLeaf i, if_true] using h
  have hW (i : Fin 7) : GroupWoven (G.induce (F i : Set V)) (A i).card (4*a-(A i).card) := by
    apply hIH (A i).card (hDomain i).2 (4*a-(A i).card) t (hDomain i).1
      (F i : Set V) (G.induce (F i : Set V))
    · have hcard : (A i).card ≤ 4*a := by have h := (hDomain i).2; omega
      rw [Nat.sub_add_cancel hcard]
      exact hFC i
    · exact noCliqueMinor_induce G (F i : Set V) hno
    · exact (recursive_child_threshold listCase i haLarge hθ hScale (hRound i)).trans (hFP i).2
  have hA (i : Fin 7) : (A i).Nonempty := Finset.card_pos.mp (by have h := (hDomain i).1.1; omega)
  have hCover (x : Fin a) : ∃ i, x ∈ A i := by obtain ⟨i, hx, _hy⟩ := hPair x x; exact ⟨i, hx⟩
  have hSize (i : Fin 7) : a+(A i).card < (F i).card := by
    have hOrder := (hFC i).1
    have hOrder' : 4*a < (F i).card := by
      simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] using hOrder
    have hChild := (hDomain i).2
    omega
  have hChiList : 112*a+176 ≤ listChromaticNumber G := by
    have hv := (colourKind listCase).value_le_list G
    have hvR : ((colourKind listCase).value G : ℝ) ≤ listChromaticNumber G := by exact_mod_cast hv
    have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha2
    have hReserve : (0 : ℝ) ≤ 10000*(paperReserveThreshold : ℝ) := by positivity
    have hC : (280 : ℝ) < recursiveCoefficient listCase-initialHostLoss listCase := by
      cases listCase <;> norm_num [recursiveCoefficient, ordinaryRecursiveCoefficient, listRecursiveCoefficient, initialHostLoss]
    have hMul := mul_le_mul_of_nonneg_right hC.le (show (0 : ℝ) ≤ a by positivity)
    exact_mod_cast (show (112 : ℝ)*a+176 ≤ listChromaticNumber G by nlinarith)
  have hOccurrence (x : Fin a) : (GroupGlue.occurrenceIndices A x).card ≤ 3 := by
    have h := hCount x
    convert h.le using 1 <;> congr 1 <;> ext i <;> simp only [GroupGlue.occurrenceIndices, Finset.mem_filter]
  obtain ⟨N, hN⟩ := rooted_group_assembly ha2 (by norm_num : 1 ≤ 7) hHost hChiList F
    (fun i j hij => by simpa only [Finset.disjoint_coe] using hFD hij) A hA hCover
    (fun x y _ => hPair x y) hW hSize hOccurrence roots hRoots
  exact hNoRooted ⟨N.toMinorModel, hN⟩

assert_no_sorry rooted_model_from_recursive_host
#print axioms rooted_model_from_recursive_host
end HadwigerConstant.Recursion
