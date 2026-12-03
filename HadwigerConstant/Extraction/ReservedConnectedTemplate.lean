import HadwigerConstant.Extraction.ReservedPrefix
import HadwigerConstant.Extraction.ReservedSortedPrefix
import HadwigerConstant.Extraction.NeighbourCompletion
import HadwigerConstant.Extraction.ConnectedTemplate

/-!
# The reserved-palette case of the connectivity template

This is the connected choosable-host argument in paper7.6. First remove
all precolours and choose equally sized retained lists. Apply the actual
sorted prefix and7.4, then colour the suffix from lists that remove only
the neighbour colours actually lost to that prefix. The final merge
respects the original precolouring and every original forbidden set.
-/

set_option autoImplicit false
namespace HadwigerConstant.Extraction
open Graph
open scoped Classical
universe u v
variable {V : Type u} {Color : Type v} [Fintype V] [DecidableEq V] [DecidableEq Color]

theorem reserved_extension_of_choosable_host (G : SimpleGraph V)
    (σ : ℝ) (h k m lam : ℕ) (L B : V → Finset Color) (A : Finset V) (f : V → Color)
    (hσ : 9 ≤ σ) (hh : Real.exp 740 ≤ (h : ℝ))
    (hk : 3 * (h : ℝ) / 2 ≤ k) (hk8 : (k : ℝ) ≤ 8 * h)
    (hu : (σ + 2) * k ≤ (m + lam : ℕ))
    (hlam : 2 * (k : ℝ) + prefixAverage σ h k +
      3 * (h : ℝ) ^ (9 / 10 : ℝ) ≤ lam)
    (hno : ¬ HasCliqueMinor G h) (hchoosable : Choosable G m)
    (hL : ∀ x, m + lam ≤ (L x).card) (hpre : IsPartialColoring G L A f)
    (hB : ∀ x ∈ Finset.univ \ A, (B x).card < k)
    (hbudget : k * A.card + (∑ x ∈ Finset.univ \ A, (B x).card) ≤ 2 * k ^ 2) :
    ∃ g : V → Color, IsPartialColoring G L Finset.univ g ∧
      (∀ x ∈ A, g x = f x) ∧ ∀ x ∈ Finset.univ \ A, g x ∉ B x := by
  classical
  have hhpos : 0 < (h : ℝ) := (Real.exp_pos _).trans_le hh
  have hkpos : 0 < (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by
    have hk0 : 0 < k := by exact_mod_cast hkpos
    omega
  obtain ⟨hA, hforbidden⟩ := template_budget_bounds k hk1 A.card
    (∑ x ∈ Finset.univ \ A, (B x).card) hbudget
  let ell : ℕ := 2 * k - A.card
  have hAell : A.card + ell = 2 * k := by dsimp [ell]; omega
  have hu9 : 11 * (k : ℝ) ≤ (m + lam : ℕ) := by nlinarith
  have hsu : A.card ≤ m + lam := by
    have ha : (A.card : ℝ) ≤ 2 * k := by exact_mod_cast hA
    exact_mod_cast (show (A.card : ℝ) ≤ (m + lam : ℕ) by linarith)
  let U₀ : ℕ := m + lam - A.card
  have hU₀ : σ * (k : ℝ) ≤ U₀ := by
    change σ * (k : ℝ) ≤ ((m + lam - A.card : ℕ) : ℝ)
    rw [Nat.cast_sub hsu]
    have ha : (A.card : ℝ) ≤ 2 * k := by exact_mod_cast hA
    nlinarith
  have hret : ∀ x : V, ∃ R ⊆ L x \ A.image f, R.card = U₀ := by
    intro x
    apply Finset.exists_subset_card_eq
    have hdiff := Finset.le_card_sdiff (A.image f) (L x)
    have himg : (A.image f).card ≤ A.card := Finset.card_image_le
    have hl := hL x
    dsimp [U₀]
    omega
  choose retained hsub hcard using hret
  have hbudget' : (∑ x ∈ Finset.univ \ A, ((B x).card : ℝ)) ≤ (k : ℝ) * ell := by
    exact_mod_cast hforbidden
  obtain ⟨P, hPS, hPbound, _, hremaining⟩ := exists_reserved_constrained_prefix
    (Finset.univ \ A) (fun x => (B x).card) σ h ell k hσ hhpos.le hk1 hk
    (Nat.cast_nonneg _) hB hbudget'
  have hBprefix : ∀ x ∈ P, (B x).card < k := fun x hx => hB x (hPS hx)
  obtain ⟨c, hc, hloss⟩ := reserved_prefix_coloring G σ h k U₀ P retained B hσ hh hk hk8
    hPbound.le hU₀ hno hcard hBprefix
  let f' : V → Color := fun x => if hx : x ∈ P then c ⟨x, hx⟩ else f x
  have hf' : IsPartialColoring G retained P f' := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simpa only [f', dif_pos hx] using (hc ⟨x, hx⟩).1
    · intro x hx y hy hxy
      have hvalid := c.valid (show (G.induce (P : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
      simpa only [f', dif_pos hx, dif_pos hy] using hvalid
  have hf'B : ∀ x ∈ P, f' x ∉ B x := by
    intro x hx
    simpa only [f', dif_pos hx] using (hc ⟨x, hx⟩).2
  have hsize : ∀ x ∈ (Finset.univ \ A) \ P,
      m + (B x).card + (lostColours G P retained (fun y => f' y.val) x).card ≤ (retained x).card := by
    intro x hx
    obtain ⟨hxS, hxP⟩ := Finset.mem_sdiff.mp hx
    have hr := hremaining x hx
    have hl := hloss x hxP
    have hfeq : (fun y : P => f' y.val) = c := by
      funext y
      simp only [f', dif_pos y.property]
      exact congrArg c (Subtype.ext rfl)
    rw [hfeq]
    have huCast : ((U₀ : ℕ) : ℝ) = (m : ℝ) + lam - A.card := by
      dsimp [U₀]
      rw [Nat.cast_sub hsu, Nat.cast_add]
    have he : (A.card : ℝ) + ell = 2 * k := by exact_mod_cast hAell
    rw [hcard]
    exact_mod_cast (show (m : ℝ) + (B x).card + (lostColours G P retained c x).card ≤ U₀ by linarith)
  have hchoose : Choosable (G.induce ((Finset.univ \ A : Finset V) : Set V)) m :=
    hchoosable.induce _
  obtain ⟨g₀, hg₀, hg₀f, hg₀B⟩ := complete_of_choosable_with_losses
    (Finset.univ \ A) P f' hf' B m hchoose hsize
  have hg₀B_all : ∀ x ∈ Finset.univ \ A, g₀ x ∉ B x := by
    intro x hx
    by_cases hxP : x ∈ P
    · rw [hg₀f x hxP]
      exact hf'B x hxP
    · exact hg₀B x (Finset.mem_sdiff.mpr ⟨hx, hxP⟩)
  let g : V → Color := fun x => if x ∈ A then f x else g₀ x
  have hxS (x : V) (hx : x ∉ A) : x ∈ Finset.univ \ A := by simp [hx]
  have hg₀avoid (x : V) (hx : x ∉ A) : g₀ x ∈ L x ∧ g₀ x ∉ A.image f :=
    Finset.mem_sdiff.mp (hsub x (hg₀.1 x (hxS x hx)))
  refine ⟨g, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x _
    by_cases hx : x ∈ A
    · simpa only [g, if_pos hx] using hpre.1 x hx
    · simpa only [g, if_neg hx] using (hg₀avoid x hx).1
  · intro x _ y _ hxy heq
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ A
      · exact hpre.2 x hx y hy hxy (by simpa only [g, if_pos hx, if_pos hy] using heq)
      · apply (hg₀avoid y hy).2
        exact Finset.mem_image.mpr ⟨x, hx, by simpa only [g, if_pos hx, if_neg hy] using heq⟩
    · by_cases hy : y ∈ A
      · apply (hg₀avoid x hx).2
        exact Finset.mem_image.mpr ⟨y, hy, by simpa only [g, if_neg hx, if_pos hy] using heq.symm⟩
      · exact hg₀.2 x (hxS x hx) y (hxS y hy) hxy
          (by simpa only [g, if_neg hx, if_neg hy] using heq)
  · intro x hx
    exact if_pos hx
  · intro x hx
    have hxA := (Finset.mem_sdiff.mp hx).2
    simpa only [g, if_neg hxA] using hg₀B_all x hx

assert_no_sorry reserved_extension_of_choosable_host
#print axioms reserved_extension_of_choosable_host
end HadwigerConstant.Extraction
