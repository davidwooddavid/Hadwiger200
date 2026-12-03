import HadwigerConstant.WoodExtremal.Vendor.CoreDefs

/-!
# Lemma 7 (the core lemma)

Section 3 of the paper.  The branch sets `X₁, …, X_m` are built one at a time.  After `j` steps,
`Used X j = X₁ ∪ ⋯ ∪ X_j`, `Rest X j = V(G₀) ∖ Used X j = V(G')`, and for `a ≤ j`,
`Uset X a = V(G^{(a)}) ∖ N_{G^{(a)}}[X_a]` with `V(G^{(a)}) = Rest X (a-1)`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

open Finset

universe u

section Core

variable {W : Type u} [Fintype W] [DecidableEq W] (G₀ : SimpleGraph W) [DecidableRel G₀.Adj]

/-- `X₁ ∪ ⋯ ∪ X_j`. -/
def Used (X : ℕ → Finset W) : ℕ → Finset W
  | 0 => ∅
  | j + 1 => Used X j ∪ X (j + 1)

/-- `V(G₀) ∖ (X₁ ∪ ⋯ ∪ X_j)`. -/
def Rest (X : ℕ → Finset W) (j : ℕ) : Finset W := univ \ Used X j

/-- `U_a = V(G^{(a)}) ∖ N_{G^{(a)}}[X_a]`. -/
def Uset (X : ℕ → Finset W) (a : ℕ) : Finset W :=
  (Rest X (a - 1)).filter (fun v => v ∉ X a ∧ ∀ x ∈ X a, ¬ G₀.Adj x v)

variable {G₀}

lemma mem_Used {X : ℕ → Finset W} {j : ℕ} {v : W} :
    v ∈ Used X j ↔ ∃ a, 1 ≤ a ∧ a ≤ j ∧ v ∈ X a := by
  induction j with
  | zero => simp [Used]
  | succ j ih =>
    rw [Used, mem_union, ih]
    constructor
    · rintro (⟨a, h1, h2, h3⟩ | h)
      · exact ⟨a, h1, by omega, h3⟩
      · exact ⟨j + 1, by omega, le_rfl, h⟩
    · rintro ⟨a, h1, h2, h3⟩
      rcases Nat.lt_or_ge a (j + 1) with h | h
      · exact Or.inl ⟨a, h1, by omega, h3⟩
      · rw [show a = j + 1 by omega] at h3; exact Or.inr h3

lemma subset_Used {X : ℕ → Finset W} {a j : ℕ} (ha : 1 ≤ a) (haj : a ≤ j) : X a ⊆ Used X j :=
  fun v hv => mem_Used.mpr ⟨a, ha, haj, hv⟩

lemma Used_congr {X X' : ℕ → Finset W} {j : ℕ} (h : ∀ a, 1 ≤ a → a ≤ j → X a = X' a) :
    Used X j = Used X' j := by
  ext v; rw [mem_Used, mem_Used]
  constructor
  · rintro ⟨a, h1, h2, h3⟩; exact ⟨a, h1, h2, h a h1 h2 ▸ h3⟩
  · rintro ⟨a, h1, h2, h3⟩; exact ⟨a, h1, h2, (h a h1 h2).symm ▸ h3⟩

lemma Rest_anti {X : ℕ → Finset W} {i j : ℕ} (h : i ≤ j) : Rest X j ⊆ Rest X i := by
  intro v hv
  simp only [Rest, mem_sdiff, mem_univ, true_and, mem_Used] at hv ⊢
  rintro ⟨a, h1, h2, h3⟩
  exact hv ⟨a, h1, by omega, h3⟩

lemma card_Rest (X : ℕ → Finset W) (j : ℕ) :
    (Rest X j).card + (Used X j).card = Fintype.card W := by
  rw [Rest, card_sdiff_add_card_eq_card (subset_univ _), card_univ]

lemma card_Used_le (L : ℕ → ℕ) (X : ℕ → Finset W) (j : ℕ)
    (h : ∀ a, 1 ≤ a → a ≤ j → (X a).card ≤ L a) : (Used X j).card ≤ S L j := by
  induction j with
  | zero => simp [Used, S]
  | succ j ih =>
    rw [Used, S]
    have h1 := card_union_le (Used X j) (X (j + 1))
    have h2 := ih (fun a h1 h2 => h a h1 (by omega))
    have h3 := h (j + 1) (by omega) le_rfl
    omega

/-- A vertex of `V(G')` not in `U_a` is adjacent to a vertex of `X_a` (for `a ≤ j`). -/
lemma adj_of_notMem_Uset {X : ℕ → Finset W} {a j : ℕ} (ha : 1 ≤ a) (haj : a ≤ j) {v : W}
    (hv : v ∈ Rest X j) (hvU : v ∉ Uset G₀ X a) : ∃ x ∈ X a, G₀.Adj x v := by
  have hvR : v ∈ Rest X (a - 1) := Rest_anti (by omega) hv
  have hvX : v ∉ X a := by
    intro h
    simp only [Rest, mem_sdiff] at hv
    exact hv.2 (subset_Used ha haj h)
  by_contra hno
  push Not at hno
  exact hvU (mem_filter.mpr ⟨hvR, hvX, hno⟩)

/-- The data of Lemma 7 after the preliminary reductions of its proof: `q` bounds the numbers of
non-neighbours and `2q + 1 ≤ n - R`. -/
structure CoreData (G₀ : SimpleGraph W) [DecidableRel G₀.Adj] (k L : ℕ → ℕ) (m R V q : ℕ) :
    Prop where
  hm : 2 ≤ m
  hRV : R < V
  hcost : S L (m - 1) ≤ R
  hnV : Fintype.card W ≤ V
  hq : ∀ x, (nonNbrs G₀ x).card ≤ q
  h2q : 2 * q + 1 + R ≤ Fintype.card W
  hk : ∀ i, 1 ≤ i → i ≤ m - 1 → 1 ≤ k i
  hL : ∀ i, 1 ≤ i → i ≤ m - 1 → ellR (k i) (pi V R L i) ≤ L i

/-- The state after `j` steps: the properties of `X₁, …, X_j`, including the invariant (4)
`|U_a| ≤ (1 + 1/k_a) q^{k_a} (n^{(a)})^{1 - k_a}`. -/
structure Good (G₀ : SimpleGraph W) [DecidableRel G₀.Adj] (k L : ℕ → ℕ) (q : ℕ)
    (X : ℕ → Finset W) (j : ℕ) : Prop where
  ne : ∀ a, 1 ≤ a → a ≤ j → (X a).Nonempty
  conn : ∀ a, 1 ≤ a → a ≤ j → ConnIn G₀ (X a : Set W)
  card : ∀ a, 1 ≤ a → a ≤ j → (X a).card ≤ L a
  disj : ∀ a b, 1 ≤ a → a < b → b ≤ j → Disjoint (X a) (X b)
  adj : ∀ a b, 1 ≤ a → a < b → b ≤ j → ∃ x ∈ X a, ∃ y ∈ X b, G₀.Adj x y
  inv : ∀ a, 1 ≤ a → a ≤ j → ((Uset G₀ X a).card : ℝ) ≤
    (1 + 1 / (k a : ℝ)) * (q : ℝ) ^ (k a) * ((Rest X (a - 1)).card : ℝ) ^ ((1 : ℤ) - k a)

lemma zpow_one_sub_eq {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    x ^ ((1 : ℤ) - k) = 1 / x ^ (k - 1) := by
  rw [one_div, ← zpow_natCast, ← zpow_neg]
  congr 1
  push_cast [Nat.cast_sub hk]
  ring

variable {k L : ℕ → ℕ} {m R V q : ℕ}

/-- `n' ≥ n - S_j ≥ n - R ≥ 2q + 1` and **inequality (3)**:
`q/n' ≤ (n - R - 1)/(2(n - S_j)) ≤ (V - R - 1)/(2(V - S_j)) = π_{j+1} < 1/2`. -/
lemma eq3_half (hD : CoreData G₀ k L m R V q) {X : ℕ → Finset W} {j : ℕ} (hj : j ≤ m - 1)
    (hX : ∀ a, 1 ≤ a → a ≤ j → (X a).card ≤ L a) :
    2 * q + 1 ≤ (Rest X j).card ∧
    (q : ℝ) / (Rest X j).card ≤ ((Fintype.card W : ℝ) - R - 1) / (2 * ((Fintype.card W : ℝ) - S L j)) ∧
    ((Fintype.card W : ℝ) - R - 1) / (2 * ((Fintype.card W : ℝ) - S L j)) ≤ pi V R L (j + 1) ∧
    pi V R L (j + 1) < 1 / 2 := by
  have hU := card_Used_le L X j hX
  have hSj : S L j ≤ R := le_trans (S_mono L hj) hD.hcost
  have h2q := hD.h2q
  have hnV := hD.hnV
  have hrest := card_Rest X j
  have hn' : 2 * q + 1 ≤ (Rest X j).card := by omega
  refine ⟨hn', ?_, ?_, ?_⟩
  · -- `q/n' ≤ q/(n - S_j) ≤ (n-R-1)/(2(n-S_j))`
    have h1 : (Fintype.card W : ℝ) - S L j ≤ (Rest X j).card := by
      have : Fintype.card W - S L j ≤ (Rest X j).card := by omega
      have h' : ((Fintype.card W - S L j : ℕ) : ℝ) = (Fintype.card W : ℝ) - S L j := by
        rw [Nat.cast_sub (by omega)]
      rw [← h']; exact_mod_cast this
    have hpos : (0 : ℝ) < (Fintype.card W : ℝ) - S L j := by
      have : S L j < Fintype.card W := by omega
      have : (S L j : ℝ) < Fintype.card W := by exact_mod_cast this
      linarith
    have h2 : 2 * (q : ℝ) ≤ (Fintype.card W : ℝ) - R - 1 := by
      have : (2 * q + 1 + R : ℝ) ≤ Fintype.card W := by exact_mod_cast h2q
      linarith
    calc (q : ℝ) / (Rest X j).card ≤ q / ((Fintype.card W : ℝ) - S L j) :=
          div_le_div_of_nonneg_left (by positivity) hpos h1
      _ ≤ _ := by
          rw [div_le_div_iff₀ hpos (by linarith)]
          nlinarith
  · -- `y ↦ (y - R - 1)/(y - S_j)` is increasing on `(S_j, ∞)`, and `n ≤ V`
    unfold pi
    simp only [Nat.add_sub_cancel, Int.cast_natCast]
    have hS : (S L j : ℝ) ≤ R := by exact_mod_cast hSj
    have hn : (Fintype.card W : ℝ) ≤ V := by exact_mod_cast hnV
    have hnR : (R : ℝ) + 1 ≤ Fintype.card W := by
      have : (2 * q + 1 + R : ℝ) ≤ Fintype.card W := by exact_mod_cast h2q
      have : (0 : ℝ) ≤ q := by positivity
      linarith
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · have := (pi_bounds (V : ℤ) (R : ℤ) L m (by exact_mod_cast hD.hRV)
      (by exact_mod_cast hD.hcost) (j + 1) (by have := hD.hm; omega)).2
    exact this

/-- **Inequality (5)**: `|U_a ∩ V(G')| ≤ w_a π_{j+1} n'` and `w_a π_{j+1} < ψ(k_a)`. -/
lemma eq5_Ua (hD : CoreData G₀ k L m R V q) {X : ℕ → Finset W} {j : ℕ} (hj : j ≤ m - 1)
    (hX : Good G₀ k L q X j) (a : ℕ) (ha : 1 ≤ a) (haj : a ≤ j) :
    ((Uset G₀ X a ∩ Rest X j).card : ℝ) ≤ w V R k L a * pi V R L (j + 1) * (Rest X j).card ∧
    w V R k L a * pi V R L (j + 1) < psi (k a) := by
  have hka := hD.hk a ha (by omega)
  obtain ⟨hn', h4a, h4b, h4c⟩ := eq3_half hD hj hX.card
  -- (3) at the step at which `X_a` was chosen: `q/n^{(a)} ≤ π_a`
  obtain ⟨hna, h4a', h4b', h4c'⟩ := eq3_half (j := a - 1) hD (by omega)
    (fun b h1 h2 => hX.card b h1 (by omega))
  rw [show a - 1 + 1 = a by omega] at h4b' h4c'
  have hpia0 := (pi_bounds (V : ℤ) (R : ℤ) L m (by exact_mod_cast hD.hRV)
    (by exact_mod_cast hD.hcost) a (by omega)).1
  have hpij0 := (pi_bounds (V : ℤ) (R : ℤ) L m (by exact_mod_cast hD.hRV)
    (by exact_mod_cast hD.hcost) (j + 1) (by have := hD.hm; omega)).1
  have hna0 : (0 : ℝ) < ((Rest X (a - 1)).card : ℝ) := by
    have : 0 < (Rest X (a - 1)).card := by omega
    exact_mod_cast this
  have hn'0 : (0 : ℝ) < ((Rest X j).card : ℝ) := by
    have : 0 < (Rest X j).card := by omega
    exact_mod_cast this
  set na : ℝ := ((Rest X (a - 1)).card : ℝ)
  set n' : ℝ := ((Rest X j).card : ℝ)
  have hqa : (q : ℝ) / na ≤ pi V R L a := le_trans h4a' h4b'
  have hqj : (q : ℝ) ≤ pi V R L (j + 1) * n' := by
    have := le_trans h4a h4b
    rwa [div_le_iff₀ hn'0] at this
  have hinv := hX.inv a ha haj
  rw [zpow_one_sub_eq hna0 hka] at hinv
  have hsub : ((Uset G₀ X a ∩ Rest X j).card : ℝ) ≤ (Uset G₀ X a).card := by
    exact_mod_cast card_le_card inter_subset_left
  have hkq : (1 + 1 / (k a : ℝ)) * (q : ℝ) ^ (k a) * (1 / na ^ (k a - 1)) =
      (1 + 1 / (k a : ℝ)) * ((q : ℝ) / na) ^ (k a - 1) * q := by
    have hpow : (q : ℝ) ^ (k a) = (q : ℝ) ^ (k a - 1) * q := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow, div_pow]; field_simp
  have hc : 0 ≤ 1 + 1 / (k a : ℝ) := by positivity
  have hpowle : ((q : ℝ) / na) ^ (k a - 1) ≤ pi V R L a ^ (k a - 1) :=
    pow_le_pow_left₀ (by positivity) hqa _
  constructor
  · calc ((Uset G₀ X a ∩ Rest X j).card : ℝ) ≤ (Uset G₀ X a).card := hsub
      _ ≤ (1 + 1 / (k a : ℝ)) * ((q : ℝ) / na) ^ (k a - 1) * q := by rw [← hkq]; exact hinv
      _ ≤ (1 + 1 / (k a : ℝ)) * pi V R L a ^ (k a - 1) * (pi V R L (j + 1) * n') := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hpowle hc) hqj (by positivity)
            (by positivity)
      _ = w V R k L a * pi V R L (j + 1) * n' := by unfold w; ring
  · -- `π_a ≤ 1/2` and `π_{j+1} < 1/2`
    unfold w psi
    have hpa : pi V R L a ^ (k a - 1) ≤ (1 / 2 : ℝ) ^ (k a - 1) :=
      pow_le_pow_left₀ hpia0 (by linarith) _
    have h2 : (2 : ℝ) ^ (-(k a : ℤ)) = (1 / 2) ^ (k a - 1) * (1 / 2) := by
      rw [← pow_succ, show k a - 1 + 1 = k a by omega, zpow_neg, zpow_natCast, one_div,
        inv_pow]
    rw [h2]
    have hpos : 0 < (1 + 1 / (k a : ℝ)) * (1 / 2 : ℝ) ^ (k a - 1) := by positivity
    calc (1 + 1 / (k a : ℝ)) * pi V R L a ^ (k a - 1) * pi V R L (j + 1)
        ≤ (1 + 1 / (k a : ℝ)) * (1 / 2) ^ (k a - 1) * pi V R L (j + 1) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpa hc) hpij0
      _ < (1 + 1 / (k a : ℝ)) * (1 / 2) ^ (k a - 1) * (1 / 2) :=
          mul_lt_mul_of_pos_left h4c hpos
      _ = (1 + 1 / (k a : ℝ)) * ((1 / 2) ^ (k a - 1) * (1 / 2)) := by ring

/-! ## Transfer lemmas between `G'` and `G₀` -/

lemma nonNbrs_induce_le (Rs : Finset W) (x : ↥(Rs : Set W)) [DecidableEq ↥(Rs : Set W)] :
    (nonNbrs (G₀.induce (Rs : Set W)) x).card ≤ (nonNbrs G₀ x.1).card := by
  classical
  rw [← card_map (Function.Embedding.subtype _)]
  apply card_le_card
  intro v hv
  simp only [mem_map, nonNbrs, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype] at hv ⊢
  obtain ⟨y, ⟨hyx, hadj⟩, rfl⟩ := hv
  exact ⟨fun h => hyx (Subtype.ext h), hadj⟩

lemma card_coe_finset (Rs : Finset W) : Fintype.card ↥(Rs : Set W) = Rs.card := by simp

/-- Connectivity in `G' = G₀[S]` transfers to `G₀`. -/
lemma connIn_val_image (Ss : Set W) (X' : Set ↥Ss) (h : ConnIn (G₀.induce Ss) X') :
    ConnIn G₀ (Subtype.val '' X') := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have key : ∀ b, Relation.ReflTransGen (inAdj (G₀.induce Ss) X') x b →
      Relation.ReflTransGen (inAdj G₀ (Subtype.val '' X')) x.1 b.1 := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail ⟨⟨_, hbc.1, rfl⟩, ⟨_, hbc.2.1, rfl⟩, hbc.2.2⟩
  exact key y (h x hx y hy)

/-- Pairwise disjoint non-empty connected sets `X 1, …, X m`, pairwise joined by edges, form a
model of `K_m`. -/
lemma model_of_family (X : ℕ → Finset W) (m : ℕ)
    (h1 : ∀ a, 1 ≤ a → a ≤ m → (X a).Nonempty ∧ ConnIn G₀ (X a : Set W))
    (h2 : ∀ a b, 1 ≤ a → a < b → b ≤ m →
      Disjoint (X a) (X b) ∧ ∃ x ∈ X a, ∃ y ∈ X b, G₀.Adj x y) :
    HasKMinor G₀ m := by
  refine ⟨fun i => (X (i.val + 1) : Set W), ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i
    exact Finset.coe_nonempty.mpr (h1 _ (by omega) (by omega)).1
  · intro i j hij
    have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rw [Finset.disjoint_coe]
    rcases Nat.lt_or_gt_of_ne hv with h | h
    · exact (h2 (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega)).1
    · exact (h2 (j.val + 1) (i.val + 1) (by omega) (by omega) (by omega)).1.symm
  · intro i
    rw [connected_induce_iff]
    obtain ⟨hne, hc⟩ := h1 (i.val + 1) (by omega) (by omega)
    exact ⟨Finset.coe_nonempty.mpr hne, hc⟩
  · intro i j hij
    have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hv with h | h
    · obtain ⟨x, hx, y, hy, hxy⟩ := (h2 (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega)).2
      exact ⟨x, hx, y, hy, hxy⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := (h2 (j.val + 1) (i.val + 1) (by omega) (by omega) (by omega)).2
      exact ⟨y, hy, x, hx, hxy.symm⟩

variable {k L : ℕ → ℕ} {m R V q : ℕ}

lemma w_nonneg (hD : CoreData G₀ k L m R V q) {a : ℕ} (ha : a ≤ m) : 0 ≤ w V R k L a := by
  unfold w
  have := (pi_bounds (V : ℤ) (R : ℤ) L m (by exact_mod_cast hD.hRV)
    (by exact_mod_cast hD.hcost) a ha).1
  positivity

/-! ## Choosing one branch set -/

/-- One step of the construction (`j ≤ m - 2`, `i = j + 1`). -/
lemma core_step (hD : CoreData G₀ k L m R V q) (hq1 : 1 ≤ q) (h3 : Cond2 V R k L m)
    {X : ℕ → Finset W} {j : ℕ} (hj : j + 1 ≤ m - 1) (hX : Good G₀ k L q X j) :
    ∃ X' : ℕ → Finset W, Good G₀ k L q X' (j + 1) := by
  classical
  have hm := hD.hm
  have hki : 1 ≤ k (j + 1) := hD.hk (j + 1) (by omega) hj
  obtain ⟨hn', h4a, h4b, -⟩ := eq3_half hD (j := j) (by omega) hX.card
  set Rj := Rest X j with hRj
  set G' := G₀.induce (Rj : Set W) with hG'
  have hcardT : Fintype.card ↥(Rj : Set W) = Rj.card := card_coe_finset Rj
  have hqG' : ∀ x, (nonNbrs G' x).card ≤ q :=
    fun x => (nonNbrs_induce_le Rj x).trans (hD.hq x.1)
  -- the adjacency events: `B a = U_a ∩ V(G')`
  let B : ℕ → Finset ↥(Rj : Set W) := fun a => univ.filter (fun t => t.1 ∈ Uset G₀ X a)
  have hBcard : ∀ a, (B a).card = (Uset G₀ X a ∩ Rj).card := by
    intro a
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext v
    simp only [B, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
      mem_inter]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨ht, t.2⟩
    · rintro ⟨hv, hvR⟩; exact ⟨⟨v, hvR⟩, hv, rfl⟩
  have hp : ∀ a ∈ Ico 1 (j + 1), 0 ≤ w V R k L a * pi V R L (j + 1) := by
    intro a ha
    rw [mem_Ico] at ha
    exact mul_nonneg (w_nonneg hD (by omega)) (pi_bounds (V : ℤ) (R : ℤ) L m
      (by exact_mod_cast hD.hRV) (by exact_mod_cast hD.hcost) (j + 1) (by omega)).1
  have hB : ∀ a ∈ Ico 1 (j + 1), ((B a).card : ℝ) ≤
      w V R k L a * pi V R L (j + 1) * Fintype.card ↥(Rj : Set W) := by
    intro a ha
    rw [mem_Ico] at ha
    rw [hBcard, hcardT]
    exact (eq5_Ua hD (j := j) (by omega) hX a ha.1 (by omega)).1
  -- by (2), Markov and the union bound, some sample avoids every bad event
  obtain ⟨ω, hdom, hadjω⟩ := exists_good_sample G' q (k (j + 1)) hki hq1 hqG'
    (by rw [hcardT]; omega) (Ico 1 (j + 1)) B (fun a => w V R k L a * pi V R L (j + 1)) hp hB
    (h3 (j + 1) (by omega) hj)
  -- `Y_i = {ω 1, …, ω k}` and the connector `X_i ⊇ Y_i` of Lemma 6
  set Y' : Finset ↥(Rj : Set W) := univ.image ω with hY'
  have hY'ne : Y'.Nonempty := ⟨ω ⟨0, hki⟩, mem_image_of_mem _ (mem_univ _)⟩
  have hY'card : Y'.card ≤ k (j + 1) := by
    calc Y'.card ≤ (univ : Finset (Fin (k (j + 1)))).card := card_image_le
      _ = k (j + 1) := by simp
  obtain ⟨X', hYX', hconn', hcard'⟩ := lemma_connect G' q (by rw [hcardT]; omega) hqG'
    (pi V R L (j + 1)) (by rw [hcardT]; exact le_trans h4a h4b) (k (j + 1)) hki Y' hY'ne hY'card
  have hcardL : X'.card ≤ L (j + 1) := by
    have := hcard'.trans (hD.hL (j + 1) (by omega) hj)
    exact_mod_cast this
  set Xi : Finset W := X'.map (Function.Embedding.subtype _) with hXi
  have hXiR : Xi ⊆ Rj := by
    intro v hv
    simp only [hXi, mem_map, Function.Embedding.coe_subtype] at hv
    obtain ⟨t, -, rfl⟩ := hv
    exact t.2
  have hωXi : ∀ j0, (ω j0).1 ∈ Xi := by
    intro j0
    have : ω j0 ∈ X' := hYX' (mem_image_of_mem _ (mem_univ _))
    exact mem_map_of_mem _ this
  let Xn : ℕ → Finset W := fun a => if a = j + 1 then Xi else X a
  have hsame : ∀ a, a ≤ j → Xn a = X a := by
    intro a ha; simp only [Xn]; rw [if_neg (by omega)]
  have hnew : Xn (j + 1) = Xi := by simp [Xn]
  have hRest : ∀ a, a ≤ j → Rest Xn a = Rest X a := by
    intro a ha
    unfold Rest
    rw [Used_congr (fun b h1 h2 => hsame b (by omega))]
  have hUset : ∀ a, 1 ≤ a → a ≤ j → Uset G₀ Xn a = Uset G₀ X a := by
    intro a h1 h2
    unfold Uset
    rw [hRest (a - 1) (by omega), hsame a h2]
  -- disjointness from the earlier branch sets
  have hdisjXi : ∀ a, 1 ≤ a → a ≤ j → Disjoint (X a) Xi := by
    intro a h1 h2
    rw [disjoint_left]
    intro v hva hvXi
    have := hXiR hvXi
    simp only [hRj, Rest, mem_sdiff] at this
    exact this.2 (subset_Used h1 h2 hva)
  refine ⟨Xn, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a h1 h2
    rcases Nat.lt_or_ge a (j + 1) with h | h
    · rw [hsame a (by omega)]; exact hX.ne a h1 (by omega)
    · rw [show a = j + 1 by omega, hnew]
      obtain ⟨t, ht⟩ := hY'ne
      exact ⟨t.1, mem_map_of_mem _ (hYX' ht)⟩
  · intro a h1 h2
    rcases Nat.lt_or_ge a (j + 1) with h | h
    · rw [hsame a (by omega)]; exact hX.conn a h1 (by omega)
    · rw [show a = j + 1 by omega, hnew, hXi, coe_map]
      exact connIn_val_image _ _ ((connected_induce_iff _).mp hconn').2
  · intro a h1 h2
    rcases Nat.lt_or_ge a (j + 1) with h | h
    · rw [hsame a (by omega)]; exact hX.card a h1 (by omega)
    · rw [show a = j + 1 by omega, hnew, hXi, card_map]; exact hcardL
  · intro a b h1 h2 h3'
    rw [hsame a (by omega)]
    rcases Nat.lt_or_ge b (j + 1) with h | h
    · rw [hsame b (by omega)]; exact hX.disj a b h1 h2 (by omega)
    · rw [show b = j + 1 by omega, hnew]; exact hdisjXi a h1 (by omega)
  · intro a b h1 h2 h3'
    rw [hsame a (by omega)]
    rcases Nat.lt_or_ge b (j + 1) with h | h
    · rw [hsame b (by omega)]; exact hX.adj a b h1 h2 (by omega)
    · rw [show b = j + 1 by omega, hnew]
      -- the adjacency event for `a` does not occur
      obtain ⟨j0, hj0⟩ := hadjω a (mem_Ico.mpr ⟨h1, by omega⟩)
      have hnotU : (ω j0).1 ∉ Uset G₀ X a := by
        intro h'; exact hj0 (mem_filter.mpr ⟨mem_univ _, h'⟩)
      obtain ⟨x, hx, hxy⟩ := adj_of_notMem_Uset h1 (by omega : a ≤ j) (ω j0).2 hnotU
      exact ⟨x, hx, (ω j0).1, hωXi j0, hxy⟩
  · intro a h1 h2
    rcases Nat.lt_or_ge a (j + 1) with h | h
    · rw [hUset a h1 (by omega), hRest (a - 1) (by omega)]
      exact hX.inv a h1 (by omega)
    · rw [show a = j + 1 by omega]
      -- `U_i ⊆ V(G') ∖ N_{G'}[Y_i]`, so the domination event gives (4) for `a = i`
      have hsub : Uset G₀ Xn (j + 1) ⊆
          (univ.filter (fun t : ↥(Rj : Set W) => ∀ j0, ω j0 ∉ cNbhd G' t)).map
            (Function.Embedding.subtype _) := by
        intro v hv
        simp only [Uset, Nat.add_sub_cancel, hnew, mem_filter] at hv
        obtain ⟨hvR, hvXi, hvadj⟩ := hv
        rw [hRest j le_rfl] at hvR
        simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
        refine ⟨⟨v, hvR⟩, ?_, rfl⟩
        intro j0 hmem
        rw [mem_cNbhd] at hmem
        rcases hmem with h' | h'
        · have := hωXi j0
          rw [h'] at this
          exact hvXi this
        · exact hvadj _ (hωXi j0) h'.symm
      have hc := card_le_card hsub
      rw [card_map] at hc
      have hc' : ((Uset G₀ Xn (j + 1)).card : ℝ) ≤ undom G' ω := by exact_mod_cast hc
      rw [Nat.add_sub_cancel, hRest j le_rfl]
      have hpos : (0 : ℝ) < (Rest X j).card := by
        have : 0 < Rj.card := by omega
        exact_mod_cast this
      rw [zpow_one_sub_eq hpos hki]
      rw [hcardT] at hdom
      calc ((Uset G₀ Xn (j + 1)).card : ℝ) ≤ undom G' ω := hc'
        _ ≤ _ := hdom
        _ = _ := by rw [mul_one_div]

/-! ## The last branch set -/

lemma core_last (hD : CoreData G₀ k L m R V q) {X : ℕ → Finset W} (hX : Good G₀ k L q X (m - 1)) :
    HasKMinor G₀ m := by
  classical
  have hm := hD.hm
  obtain ⟨hn', -, -, -⟩ := eq3_half hD (j := m - 1) le_rfl hX.card
  set Rm := Rest X (m - 1) with hRm
  have hcardT : Fintype.card ↥(Rm : Set W) = Rm.card := card_coe_finset Rm
  have hqG' : ∀ x, (nonNbrs (G₀.induce (Rm : Set W)) x).card ≤ q :=
    fun x => (nonNbrs_induce_le Rm x).trans (hD.hq x.1)
  -- `G'[X_m] = G'` is connected by Lemma 5
  have hconn := (lemma_dense_a (G₀.induce (Rm : Set W)) q (by rw [hcardT]; omega) hqG').2
  have hconnIn : ConnIn G₀ (Rm : Set W) := ((connected_induce_iff _).mp hconn).2
  let Xn : ℕ → Finset W := fun a => if a = m then Rm else X a
  have hsame : ∀ a, a < m → Xn a = X a := by
    intro a ha; simp only [Xn]; rw [if_neg (by omega)]
  have hnew : Xn m = Rm := by simp [Xn]
  apply model_of_family Xn m
  · intro a h1 h2
    rcases Nat.lt_or_ge a m with h | h
    · rw [hsame a h]; exact ⟨hX.ne a h1 (by omega), hX.conn a h1 (by omega)⟩
    · rw [show a = m by omega, hnew]
      refine ⟨card_pos.mp (by omega), hconnIn⟩
  · intro a b h1 h2 h3'
    rw [hsame a (by omega)]
    rcases Nat.lt_or_ge b m with h | h
    · rw [hsame b h]; exact ⟨hX.disj a b h1 h2 (by omega), hX.adj a b h1 h2 (by omega)⟩
    · rw [show b = m by omega, hnew]
      refine ⟨?_, ?_⟩
      · rw [disjoint_left]
        intro v hva hvR
        simp only [hRm, Rest, mem_sdiff] at hvR
        exact hvR.2 (subset_Used h1 (by omega) hva)
      · -- by (5) and `ψ(k_a) ≤ 1`, `|U_a ∩ V(G')| < n'`
        obtain ⟨h6, h6'⟩ := eq5_Ua hD (j := m - 1) le_rfl hX a h1 (by omega)
        have hka := hD.hk a h1 (by omega)
        have hψ := psi_le_one (k a) hka
        have hpos : (0 : ℝ) < Rm.card := by
          have : 0 < Rm.card := by omega
          exact_mod_cast this
        have hlt : ((Uset G₀ X a ∩ Rm).card : ℝ) < Rm.card := by
          rw [show m - 1 + 1 = m by omega] at h6 h6'
          have : w V R k L a * pi V R L m * Rm.card < 1 * Rm.card :=
            mul_lt_mul_of_pos_right (by linarith) hpos
          linarith
        have hlt' : (Uset G₀ X a ∩ Rm).card < Rm.card := by exact_mod_cast hlt
        obtain ⟨v, hvR, hvU⟩ := exists_mem_notMem_of_card_lt_card hlt'
        have hvU' : v ∉ Uset G₀ X a := fun h' => hvU (mem_inter.mpr ⟨h', hvR⟩)
        obtain ⟨x, hx, hxv⟩ := adj_of_notMem_Uset h1 (by omega : a ≤ m - 1) hvR hvU'
        exact ⟨x, hx, v, hvR, hxv⟩

end Core

/-- `S_j ≥ j` when `k₁, …, k_j ≥ 1`, since `ℓ_k ≥ 1`. -/
lemma S_ge (L : ℕ → ℕ) (j : ℕ) (hL : ∀ a, 1 ≤ a → a ≤ j → 1 ≤ L a) : j ≤ S L j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [S]
    have h1 := ih (fun a h1 h2 => hL a h1 (by omega))
    have h2 := hL (j + 1) (by omega) le_rfl
    omega

/-- **Lemma 7 (core lemma).** For all integers `m ≥ 2` and `R < V`, and all positive integers
`k₁, …, k_{m-1}` and `L₁, …, L_{m-1}` with `∑ L_i ≤ R` such that `L_i ≥ ℓ_{k_i}(π_i)` for
`1 ≤ i ≤ m-1` and such that condition (2) holds, every non-null graph `G₀` with `v(G₀) ≤ V` and
`2δ(G₀) - v(G₀) ≥ R - 1` has a `K_m` minor. -/
theorem lemma_core (m : ℕ) (hm : 2 ≤ m) (R V : ℤ) (hRV : R < V) (k L : ℕ → ℕ)
    (hk : ∀ i, 1 ≤ i → i ≤ m - 1 → 1 ≤ k i) (hL1 : ∀ i, 1 ≤ i → i ≤ m - 1 → 1 ≤ L i)
    (hcost : (S L (m - 1) : ℤ) ≤ R)
    (hLl : ∀ i, 1 ≤ i → i ≤ m - 1 → ellR (k i) (pi V R L i) ≤ L i)
    (h3 : Cond2 V R k L m)
    {W : Type u} [Fintype W] [DecidableEq W] (G₀ : SimpleGraph W) [DecidableRel G₀.Adj]
    (hne : 0 < Fintype.card W) (hV : (Fintype.card W : ℤ) ≤ V)
    (hδ : ∀ x, R - 1 ≤ 2 * (G₀.degree x : ℤ) - Fintype.card W) :
    HasKMinor G₀ m := by
  classical
  -- `n = v(G₀)`, `q = n - 1 - δ(G₀)`
  set n := Fintype.card W with hn
  haveI : Nonempty W := Fintype.card_pos_iff.mp hne
  obtain ⟨x0, -, hx0⟩ := exists_min_image univ (fun x => G₀.degree x) univ_nonempty
  set δ := G₀.degree x0
  have hδn : δ < n := G₀.degree_lt_card_verts x0
  set q := n - 1 - δ with hq
  have hqx : ∀ x, (nonNbrs G₀ x).card ≤ q := by
    intro x
    have h1 := card_eq_degree_add G₀ x
    have h2 := hx0 x (mem_univ x)
    omega
  -- `2δ - n ≥ R - 1` says `2q + 1 ≤ n - R`
  have h2q : (2 * q + 1 : ℤ) ≤ n - R := by
    have := hδ x0
    have hq' : (q : ℤ) = n - 1 - δ := by omega
    omega
  -- `R ≥ m - 1` and `n ≥ R + 1 ≥ m`
  have hSm := S_ge L (m - 1) hL1
  have hR0 : (0 : ℤ) ≤ R := le_trans (by positivity) hcost
  obtain ⟨Rn, rfl⟩ := Int.eq_ofNat_of_zero_le hR0
  obtain ⟨Vn, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans hR0 hRV.le)
  have hD : CoreData G₀ k L m Rn Vn q :=
    { hm := hm, hRV := by exact_mod_cast hRV, hcost := by exact_mod_cast hcost,
      hnV := by exact_mod_cast hV, hq := hqx, h2q := by omega, hk := hk,
      hL := by intro i h1 h2; exact hLl i h1 h2 }
  by_cases hq0 : q = 0
  · -- `q = 0`: `G₀` is complete with at least `m` vertices
    have hmn : m ≤ n := by
      have := hD.h2q; have : m - 1 ≤ Rn := by have := hD.hcost; omega
      omega
    obtain ⟨f⟩ : Nonempty (Fin m ↪ W) := Function.Embedding.nonempty_of_card_le (by simpa using hmn)
    refine ⟨fun i => {f i}, ⟨fun i => Set.singleton_nonempty _, ?_, ?_, ?_⟩⟩
    · intro i j hij
      exact Set.disjoint_singleton.mpr (fun h => hij (f.injective h))
    · intro i
      rw [connected_induce_iff]
      exact ⟨Set.singleton_nonempty _, connIn_singleton _⟩
    · intro i j hij
      refine ⟨f i, rfl, f j, rfl, ?_⟩
      by_contra hadj
      have hmem : f j ∈ nonNbrs G₀ (f i) := by
        simp only [nonNbrs, mem_filter, mem_univ, true_and]
        exact ⟨fun h => hij (f.injective h).symm, hadj⟩
      have := hqx (f i)
      rw [hq0] at this
      exact absurd (card_pos.mpr ⟨_, hmem⟩) (by omega)
  · -- `q ≥ 1`: construct `X₁, …, X_{m-1}` one at a time, then `X_m`
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    have hcond : Cond2 (Vn : ℤ) (Rn : ℤ) k L m := h3
    have hall : ∀ j, j ≤ m - 1 → ∃ X : ℕ → Finset W, Good G₀ k L q X j := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨fun _ => ∅, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> intros <;> omega
      | succ j ih =>
        intro hj
        obtain ⟨X, hX⟩ := ih (by omega)
        exact core_step hD hq1 hcond hj hX
    obtain ⟨X, hX⟩ := hall (m - 1) le_rfl
    exact core_last hD hX

end KtMinor45
