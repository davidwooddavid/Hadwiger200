import HadwigerConstant.Extraction.ReservedSetTemplate
import HadwigerConstant.Extraction.LowDegreeExtension
import HadwigerConstant.Extraction.SecondSide
import HadwigerConstant.Extraction.Merge

/-!
# The full reserved-palette connectivity template

This is the induction of paper7.6 with its degree-filtered host
hypothesis. The connected case either deletes an actual low-degree
vertex or uses the complete reserved-prefix argument. The separator
case is the paper's same cost, promotion, recursion and merge argument.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

open Graph

universe u v
variable {V : Type u} {Color : Type v} [DecidableEq V] [DecidableEq Color]
  {G : SimpleGraph V} {L : V → Finset Color}

/-- Paper7.6 with any integer loss satisfying its stated lower bound.
In particular the paper's ceiling is admissible. -/
theorem reserved_extension_template (σ : ℝ) (h k m lam : ℕ)
    (hσ : 9 ≤ σ) (hh : Real.exp 740 ≤ (h : ℝ))
    (hkh : 3 * (h : ℝ) / 2 ≤ k) (hk8 : (k : ℝ) ≤ 8 * h)
    (hu : (σ + 2) * k ≤ (m + lam : ℕ))
    (hlam : 2 * (k : ℝ) + prefixAverage σ h k +
      3 * (h : ℝ) ^ (9 / 10 : ℝ) ≤ lam)
    (hno : ¬ HasCliqueMinor G h)
    (hhosts : ∀ K : Finset V, VertexConnected (G.induce (K : Set V)) k →
      (lowDegreeVertices G K (m + lam - k)).card ≤ 2 * k →
      Choosable (G.induce (K : Set V)) m) :
    ∀ (U A : Finset V), A ⊆ U → ∀ (f : V → Color), IsPartialColoring G L A f →
      ∀ B : V → Finset Color,
      (∀ x ∈ U, m + lam ≤ (L x).card) →
      (∀ x ∈ U \ A, (B x).card < k) → cost k A B U ≤ 2 * k ^ 2 →
      ∃ g : V → Color, IsPartialColoring G L U g ∧
        (∀ x ∈ A, g x = f x) ∧ ∀ x ∈ U \ A, g x ∉ B x := by
  classical
  have hhpos : 0 < (h : ℝ) := (Real.exp_pos _).trans_le hh
  have hkpos : 0 < (k : ℝ) := by linarith
  have hk : 1 ≤ k := by
    have hkn : 0 < k := by exact_mod_cast hkpos
    omega
  have hu9 : 11 * k ≤ m + lam := by
    exact_mod_cast (show 11 * (k : ℝ) ≤ (m + lam : ℕ) by nlinarith)
  have hslack := prefixSlack_lt k hk
  have hlosssmall : templateLoss k < 3 * k := by dsimp [templateLoss]; omega
  let m₀ := m + lam - templateLoss k
  have hbase : m₀ + templateLoss k = m + lam := by dsimp [m₀]; omega
  have hm₀ : 2 * k - 1 - prefixSlack k ≤ m₀ := by dsimp [m₀, templateLoss]; omega
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro A hAU f hf B hL hB hbudget
    have hthreshold : 4 * k - 1 ≤ m + lam := by omega
    by_cases hsmall : U.card ≤ 2 * k
    · have hAP : Disjoint A (U \ A) := Finset.disjoint_sdiff
      have hcover : A ∪ (U \ A) = U := Finset.union_sdiff_of_subset hAU
      have hcard : A.card + (U \ A).card = U.card := by
        rw [← Finset.card_union_of_disjoint hAP, hcover]
      have hsize : ∀ x ∈ U \ A, (B x).card + A.card + (U \ A).card ≤ (L x).card := by
        intro x hx
        have hb := hB x hx
        have hl := hL x (Finset.mem_sdiff.mp hx).1
        omega
      obtain ⟨g, hg, hgf, hgB⟩ := greedy_extension A (U \ A) hAP f hf B hsize
      exact ⟨g, by simpa only [hcover] using hg, hgf, hgB⟩
    · by_cases hconn : VertexConnected (G.induce (U : Set V)) k
      · by_cases hfew : (lowDegreeVertices G U (m + lam - k)).card ≤ 2 * k
        · exact reserved_extension_on_set U A hAU f hf B σ h k m lam hσ hh hkh hk8
            hu hlam hno (hhosts U hconn hfew) hL hB hbudget
        · have hAn : A.card ≤ 2 * k := (template_budget_bounds k hk A.card
            (∑ x ∈ U \ A, (B x).card) (by rwa [← cost_eq k U A hAU B])).1
          have hcard : A.card < (lowDegreeVertices G U (m + lam - k)).card := by omega
          obtain ⟨x, hxLow, hxA⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
          have hx := Finset.mem_filter.mp hxLow
          have hxU : x ∈ U := hx.1
          have hAU' : A ⊆ U.erase x := by
            intro y hy
            exact Finset.mem_erase.mpr ⟨fun he => hxA (he ▸ hy), hAU hy⟩
          have hlt : U.erase x ⊂ U := Finset.erase_ssubset hxU
          have hL' : ∀ y ∈ U.erase x, m + lam ≤ (L y).card :=
            fun y hy => hL y (Finset.mem_of_mem_erase hy)
          have hB' : ∀ y ∈ U.erase x \ A, (B y).card < k := fun y hy =>
            hB y (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hy).1,
              (Finset.mem_sdiff.mp hy).2⟩)
          have hbudget' : cost k A B (U.erase x) ≤ 2 * k ^ 2 :=
            (cost_mono k A B (Finset.erase_subset x U)).trans hbudget
          obtain ⟨g, hg, hgf, hgB⟩ := ih (U.erase x) hlt A hAU' f hf B hL' hB' hbudget'
          exact extend_low_degree G U A L B x hxU hxA f g k (m + lam) hg hgf hgB
            (hL x hxU) (hB x (Finset.mem_sdiff.mpr ⟨hxU, hxA⟩)) hx.2
      · obtain ⟨S₀, hcut₀⟩ := exists_vertexSplit U k (by omega) hconn
        obtain ⟨S, hcutEq, hlight⟩ := S₀.choose_light_right k A B hbudget
        have hcut : S.cut.card < k := by simpa only [hcutEq] using hcut₀
        let F := S.left ∪ S.cut
        let T := S.right ∪ S.cut
        let A₁ := A ∩ F
        let B₁ := firstForbidden G A S.right S.cut f B
        have hFU : F ⊆ U := Finset.union_subset S.left_subset S.cut_subset
        have hTU : T ⊆ U := Finset.union_subset S.right_subset S.cut_subset
        have hFlt : F ⊂ U := Finset.ssubset_iff_subset_ne.mpr
          ⟨hFU, fun he => (ne_of_lt S.side_card_lt.1) (congrArg Finset.card he)⟩
        have hTlt : T ⊂ U := Finset.ssubset_iff_subset_ne.mpr
          ⟨hTU, fun he => (ne_of_lt S.side_card_lt.2) (congrArg Finset.card he)⟩
        have hA₁F : A₁ ⊆ F := Finset.inter_subset_right
        have hf₁ : IsPartialColoring G L A₁ f := hf.restrict Finset.inter_subset_left
        have hL₁ : ∀ x ∈ F, m + lam ≤ (L x).card := fun x hx => hL x (hFU hx)
        have hbudget₁ : cost k A₁ B₁ F ≤ 2 * k ^ 2 :=
          (first_cost_le S A f B k hcut).trans hbudget
        obtain ⟨P, hP, f', hf', hff', hf'B, hbudget', hsmall'⟩ :=
          promote_heavy F A₁ hA₁F f hf₁ B₁ k m₀ hk hm₀ (by simpa only [hbase] using hL₁)
            (first_forbidden_bound S A f B k hk hB hlight) hbudget₁
        have hA'F : A₁ ∪ P ⊆ F := Finset.union_subset hA₁F
          (fun _ hx => (Finset.mem_sdiff.mp (hP hx)).1)
        obtain ⟨g₁, hg₁, hg₁f', hg₁B'⟩ :=
          ih F hFlt (A₁ ∪ P) hA'F f' hf' B₁ hL₁ hsmall' hbudget'
        have hg₁f : ∀ x ∈ A₁, g₁ x = f x := by
          intro x hx
          exact (hg₁f' x (Finset.mem_union_left _ hx)).trans (hff' x hx)
        have hg₁B : ∀ x ∈ F \ A₁, g₁ x ∉ B₁ x := by
          intro x hx
          by_cases hxP : x ∈ P
          · rw [hg₁f' x (Finset.mem_union_right _ hxP)]
            exact hf'B x hxP
          · exact hg₁B' x (Finset.mem_sdiff.mpr
              ⟨(Finset.mem_sdiff.mp hx).1, by simp [(Finset.mem_sdiff.mp hx).2, hxP]⟩)
        let A₂ := S.cut ∪ (A ∩ S.right)
        let f₂ := secondPrecolor S.cut g₁ f
        have hA₂T : A₂ ⊆ T := Finset.union_subset Finset.subset_union_right
          (fun _ hx => Finset.mem_union_left _ (Finset.mem_inter.mp hx).2)
        have hf₂ : IsPartialColoring G L A₂ f₂ :=
          second_precoloring S A f g₁ B hf hg₁ hg₁f hg₁B
        have hL₂ : ∀ x ∈ T, m + lam ≤ (L x).card := fun x hx => hL x (hTU hx)
        have hB₂ : ∀ x ∈ T \ A₂, (B x).card < k := by
          intro x hx
          obtain ⟨hxT, hxA₂⟩ := Finset.mem_sdiff.mp hx
          have hxZ : x ∉ S.cut := fun hz => hxA₂ (Finset.mem_union_left _ hz)
          have hxR : x ∈ S.right := (Finset.mem_union.mp hxT).resolve_right hxZ
          have hxA : x ∉ A := fun ha => hxA₂
            (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ha, hxR⟩))
          exact hB x (Finset.mem_sdiff.mpr ⟨S.right_subset hxR, hxA⟩)
        have hbudget₂ : cost k A₂ B T ≤ 2 * k ^ 2 := second_cost_le S A B k hcut hlight
        obtain ⟨g₂, hg₂, hg₂f, hg₂B⟩ :=
          ih T hTlt A₂ hA₂T f₂ hf₂ B hL₂ hB₂ hbudget₂
        have hagree : ∀ x ∈ S.cut, g₁ x = g₂ x := by
          intro x hx
          have h := hg₂f x (Finset.mem_union_left _ hx)
          simpa only [f₂, secondPrecolor, if_pos hx] using h.symm
        obtain ⟨g, hg, hgF, hgT⟩ := merge_split S g₁ g₂ hg₁ hg₂ hagree
        have hTmem : ∀ x ∈ U, x ∉ F → x ∈ S.right := by
          intro x hx hxF
          rcases (S.mem_iff x).mp hx with hxL | hxR | hxZ
          · exact (hxF (Finset.mem_union_left _ hxL)).elim
          · exact hxR
          · exact (hxF (Finset.mem_union_right _ hxZ)).elim
        refine ⟨g, hg, ?_, ?_⟩
        · intro x hxA
          by_cases hxF : x ∈ F
          · exact (hgF x hxF).trans (hg₁f x (Finset.mem_inter.mpr ⟨hxA, hxF⟩))
          · have hxR := hTmem x (hAU hxA) hxF
            have hxZ : x ∉ S.cut := fun hz => hxF (Finset.mem_union_right _ hz)
            have hxA₂ : x ∈ A₂ := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxA, hxR⟩)
            calc
              g x = g₂ x := hgT x (Finset.mem_union_left _ hxR)
              _ = f₂ x := hg₂f x hxA₂
              _ = f x := if_neg hxZ
        · intro x hx
          obtain ⟨hxU, hxA⟩ := Finset.mem_sdiff.mp hx
          by_cases hxF : x ∈ F
          · rw [hgF x hxF]
            intro hcolor
            apply hg₁B x (Finset.mem_sdiff.mpr ⟨hxF, by simp [A₁, hxA]⟩)
            exact subset_firstForbidden A S.right S.cut f B x hcolor
          · have hxR := hTmem x hxU hxF
            have hxZ : x ∉ S.cut := fun hz => hxF (Finset.mem_union_right _ hz)
            rw [hgT x (Finset.mem_union_left _ hxR)]
            apply hg₂B x (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hxR, ?_⟩)
            simp [A₂, hxZ, hxA]

assert_no_sorry reserved_extension_template
#print axioms reserved_extension_template

end HadwigerConstant.Extraction
