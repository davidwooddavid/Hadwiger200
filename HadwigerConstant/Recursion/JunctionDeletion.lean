import HadwigerConstant.Recursion.JunctionSmallSet
import HadwigerConstant.Recursion.Statement

/-! # Deleting the actual attachment paths at the exact18.628h charge -/
set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Graph Paths History Deletion Arithmetic.Assembly Arithmetic.EntryMargins Arithmetic.SmallGraphCoefficient
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {Z J : Finset V}

theorem junction_deletion (hNP : NorinPostleStatement.{u}) (hSmall : SmallGraphChoosableStatement.{u})
    (P : PathSystem G (Z : Set V) (J : Set V) Z.card) (hP : P.IsMinimum)
    (hZJ : Disjoint Z J) (listCase : Bool) {a m h : ℕ}
    (hD : Domain a m h) (hZpos : 1 ≤ Z.card) (hZ : Z.card ≤ m)
    (hh : Real.exp 740 ≤ (h : ℝ)) (hno : ¬ HasCliqueMinor G h)
    (hSize : (1+incidenceCoefficient h (1/1000))*(deletionX P h).card ≤ (h : ℝ)^(6/5 : ℝ)) :
    ((colourKind listCase).value G : ℝ)-historyCoefficient*h ≤
      (colourKind listCase).value (G.induce ((((deletionX P h ∪ deletionY P h)ᶜ) : Finset V) : Set V)) := by
  let dY : ℝ := 3*m/(2*h)
  have hp : (0 : ℝ)<h := (Real.exp_pos _).trans_le hh
  have hdY : 0 ≤ dY := by dsimp [dY]; positivity
  have hmh : (m : ℝ) ≤ 4*h := by exact_mod_cast hD.2.2.2.2.1
  have hUpper : dY ≤ 6 := by dsimp [dY]; apply (div_le_iff₀ (by positivity : (0 : ℝ)<2*h)).2; linarith
  have hIdentity : dY*h=(3/2 : ℝ)*m := by dsimp [dY]; field_simp <;> ring
  have hDensity : ∀ Q ⊆ deletionY P h,
      (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ dY*h*Q.card := by
    intro Q hQ
    have hd := deletion_path_density P hP hZpos h Q hQ
    have hZR : (Z.card : ℝ) ≤ m := by exact_mod_cast hZ
    rw [hIdentity]
    exact hd.trans (by gcongr)
  cases listCase with
  | false =>
    have hd := (ordinary_deletion_standard_loss hNP hSmall G h hh hno
      (deletionX P h) (deletionY P h) (deletion_disjoint P h) dY hdY (by linarith) hSize hDensity).2
    norm_num only [colourKind,Bool.false_eq_true,if_false,Separation.ColouringKind.value,historyCoefficient]
    linarith

  | true =>
    have hd := strong_deletion hNP hSmall G h hh hno
      (deletionX P h) (deletionY P h) (deletion_disjoint P h) (3003/1000) dY smallGraphL
      hdY (by norm_num) (by norm_num) le_rfl (by norm_num [smallGraphL])
      (by norm_num only [smallGraphL]; linarith) (by norm_num [smallGraphL]) hSize hDensity
      (fun v hv => deletion_exterior P hP hZJ h v hv)
    norm_num only [colourKind,if_true,Separation.ColouringKind.value,historyCoefficient,smallGraphL] at hd ⊢
    exact hd

assert_no_sorry junction_deletion
#print axioms junction_deletion
end HadwigerConstant.Recursion
