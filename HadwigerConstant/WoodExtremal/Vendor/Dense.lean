import HadwigerConstant.WoodExtremal.Vendor.Basic

/-!
# Lemma 5, the numbers `ℓ_k(π)`, and Lemma 6

Section 3 of the paper (Lemmas 5 and 6).  A
non-neighbour of a vertex `u` is a vertex `w ≠ u` not adjacent to `u`; `N[z]` is the closed
neighbourhood.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

open Finset

universe u

section Dense

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The non-neighbours of `x`. -/
def nonNbrs (x : V) : Finset V := univ.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)

/-- The closed neighbourhood `N[x]`. -/
def cNbhd (x : V) : Finset V := insert x (G.neighborFinset x)

lemma mem_cNbhd {x y : V} : y ∈ cNbhd G x ↔ y = x ∨ G.Adj x y := by
  simp [cNbhd]

/-- `n = 1 + deg x + #(non-neighbours of x)`. -/
lemma card_eq_degree_add (x : V) :
    Fintype.card V = G.degree x + 1 + (nonNbrs G x).card := by
  have hsplit : (univ : Finset V) = cNbhd G x ∪ nonNbrs G x := by
    ext y; simp only [mem_univ, mem_union, mem_cNbhd, nonNbrs, mem_filter, true_iff]; tauto
  have hdisj : Disjoint (cNbhd G x) (nonNbrs G x) := by
    rw [disjoint_left]; intro y h1 h2
    simp only [mem_cNbhd, nonNbrs, mem_filter] at h1 h2; tauto
  rw [← card_univ, hsplit, card_union_of_disjoint hdisj, cNbhd,
    card_insert_of_notMem (G.notMem_neighborFinset_self x), G.card_neighborFinset_eq_degree]

/-- **Lemma 5.** If `n' ≥ 2q + 1` and every vertex has at most `q` non-neighbours, then any
two distinct non-adjacent vertices have a common neighbour, and `G'` is connected. -/
theorem lemma_dense_a (q : ℕ) (hn : 2 * q + 1 ≤ Fintype.card V)
    (hq : ∀ x, (nonNbrs G x).card ≤ q) :
    (∀ w w', w ≠ w' → ¬ G.Adj w w' → ∃ z, G.Adj w z ∧ G.Adj w' z) ∧ G.Connected := by
  have hcommon : ∀ w w', w ≠ w' → ¬ G.Adj w w' → ∃ z, G.Adj w z ∧ G.Adj w' z := by
    intro w w' hww' hnadj
    -- `N(w), N(w') ⊆ V ∖ {w, w'}`, each of size at least `n' - 1 - q`
    have hsub : G.neighborFinset w ∪ G.neighborFinset w' ⊆ univ \ {w, w'} := by
      intro z hz
      simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, mem_union,
        SimpleGraph.mem_neighborFinset] at hz ⊢
      rintro (rfl | rfl)
      · rcases hz with h | h
        · exact G.loopless.irrefl _ h
        · exact hnadj h.symm
      · rcases hz with h | h
        · exact hnadj h
        · exact G.loopless.irrefl _ h
    have h1 := card_le_card hsub
    have h2 := card_union_add_card_inter (G.neighborFinset w) (G.neighborFinset w')
    rw [card_sdiff_of_subset (subset_univ _), card_pair hww'] at h1
    rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at h2
    have hw := card_eq_degree_add G w
    have hw' := card_eq_degree_add G w'
    have hqw := hq w
    have hqw' := hq w'
    -- `|N(w) ∩ N(w')| ≥ 2(n' - 1 - q) - (n' - 2) = n' - 2q ≥ 1`
    have hpos : 0 < (G.neighborFinset w ∩ G.neighborFinset w').card := by
      have hu : (univ : Finset V).card = Fintype.card V := card_univ
      rw [hu] at h1
      have h2le : 2 ≤ Fintype.card V := by
        have := card_le_univ ({w, w'} : Finset V); rwa [card_pair hww'] at this
      omega
    obtain ⟨z, hz⟩ := card_pos.mp hpos
    rw [mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hz
    exact ⟨z, hz⟩
  refine ⟨hcommon, ?_⟩
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine (SimpleGraph.connected_iff _).mpr ⟨fun w w' => ?_, hne⟩
  by_cases h : w = w'
  · rw [h]
  by_cases hadj : G.Adj w w'
  · exact hadj.reachable
  obtain ⟨z, hz, hz'⟩ := hcommon w w' h hadj
  exact hz.reachable.trans hz'.symm.reachable

end Dense

/-! ## The numbers `ℓ_k(π)` -/

/-- `ℓ_1(π) = 1` and `ℓ_k(π) = k + 1 + ⌊kπ⌋` for `k ≥ 2`. -/
noncomputable def ellR (k : ℕ) (π : ℝ) : ℤ := if k = 1 then 1 else k + 1 + ⌊(k : ℝ) * π⌋

lemma one_le_ellR {k : ℕ} {π : ℝ} (hπ : 0 ≤ π) : 1 ≤ ellR k π := by
  unfold ellR
  split_ifs
  · exact le_rfl
  · have : 0 ≤ ⌊(k : ℝ) * π⌋ := Int.floor_nonneg.mpr (by positivity)
    omega

/-- `ℓ_k(π)` is non-decreasing in `π`. -/
lemma ellR_mono (k : ℕ) {π π' : ℝ} (h : π ≤ π') : ellR k π ≤ ellR k π' := by
  unfold ellR
  split_ifs
  · exact le_rfl
  · have : ⌊(k : ℝ) * π⌋ ≤ ⌊(k : ℝ) * π'⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k))
    omega

/-! ## Lemma 6 -/

section Connect

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A set in which every vertex is linked to a fixed vertex `z` of the set is connected. -/
lemma connIn_of_star {X : Set V} {z : V} (hz : z ∈ X)
    (h : ∀ x ∈ X, Relation.ReflTransGen (inAdj G X) x z) : ConnIn G X := by
  intro a ha b hb
  exact (h a ha).trans (rtg_symm (h b hb))

/-- Double counting: `∑_z |N[z] ∩ Q| = ∑_{w ∈ Q} (deg(w) + 1)`. -/
lemma sum_cNbhd_inter (Q : Finset V) :
    ∑ z, (cNbhd G z ∩ Q).card = ∑ w ∈ Q, (G.degree w + 1) := by
  have : ∀ z, (cNbhd G z ∩ Q).card = ∑ w ∈ Q, if w ∈ cNbhd G z then 1 else 0 := by
    intro z
    rw [sum_boole, Nat.cast_id]
    congr 1; ext w; simp [and_comm]
  simp_rw [this]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_boole, Nat.cast_id]
  have : univ.filter (fun z => w ∈ cNbhd G z) = cNbhd G w := by
    ext z; simp only [mem_filter, mem_univ, true_and, mem_cNbhd]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  rw [this, cNbhd, card_insert_of_notMem (G.notMem_neighborFinset_self w),
    G.card_neighborFinset_eq_degree]

/-- **Lemma 6.** For all `q`, `G'` and `n'` as in Lemma 5, every real `π ≥ q/n'`, every integer
`k ≥ 1` and every non-empty set `Y ⊆ V(G')` with `|Y| ≤ k`, there is a set `X` with
`Y ⊆ X ⊆ V(G')` such that `G'[X]` is connected and `|X| ≤ ℓ_k(π)`. -/
theorem lemma_connect (q : ℕ) (hn : 2 * q + 1 ≤ Fintype.card V)
    (hq : ∀ x, (nonNbrs G x).card ≤ q) (π : ℝ) (hπ : (q : ℝ) / Fintype.card V ≤ π)
    (k : ℕ) (hk : 1 ≤ k) (Y : Finset V) (hY : Y.Nonempty) (hYk : Y.card ≤ k) :
    ∃ X : Finset V, Y ⊆ X ∧ (G.induce (X : Set V)).Connected ∧ (X.card : ℤ) ≤ ellR k π := by
  set n' := Fintype.card V with hn'
  have hn'0 : (0 : ℝ) < n' := by exact_mod_cast (show 0 < n' by omega)
  have hπ0 : 0 ≤ π := le_trans (by positivity) hπ
  by_cases hj : Y.card = 1
  · refine ⟨Y, subset_rfl, ?_, ?_⟩
    · obtain ⟨y, hy⟩ := card_eq_one.mp hj
      rw [hy, coe_singleton, connected_induce_iff]
      exact ⟨⟨y, rfl⟩, connIn_singleton y⟩
    · rw [hj]; exact_mod_cast one_le_ellR hπ0
  have hj2 : 2 ≤ Y.card := by
    have := card_pos.mpr hY; omega
  have hk2 : k ≠ 1 := by omega
  -- some vertex `z` satisfies `n' |N[z] ∩ Y| ≥ |Y| (n' - q)`
  have hlow : Y.card * (n' - q) ≤ ∑ w ∈ Y, (G.degree w + 1) := by
    calc Y.card * (n' - q) = ∑ _w ∈ Y, (n' - q) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum (fun w _ => by
          have := card_eq_degree_add G w; have := hq w; omega)
  obtain ⟨z, -, hz⟩ : ∃ z ∈ (univ : Finset V), Y.card * (n' - q) ≤ n' * (cNbhd G z ∩ Y).card := by
    have hne : (univ : Finset V).Nonempty := by
      rw [univ_nonempty_iff]; exact ⟨hY.choose⟩
    apply exists_le_of_sum_le hne
    have h1 : ∑ i : V, n' * (cNbhd G i ∩ Y).card = n' * ∑ i : V, (cNbhd G i ∩ Y).card :=
      (mul_sum _ _ _).symm
    rw [h1, sum_cNbhd_inter, sum_const, card_univ, smul_eq_mul, ← hn']
    exact Nat.mul_le_mul_left _ hlow
  obtain ⟨hcommon, -⟩ := lemma_dense_a G q hn hq
  -- `Q := Y ∖ N[z]` has `|Q| ≤ |Y| q / n' ≤ kπ`, so `|Q| ≤ ⌊kπ⌋`
  set Q := Y \ cNbhd G z with hQdef
  have hQcard : Q.card + (cNbhd G z ∩ Y).card = Y.card := by
    rw [hQdef, inter_comm]; exact card_sdiff_add_card_inter Y (cNbhd G z)
  have hQn : n' * Q.card ≤ Y.card * q := by
    have h1 : n' * Q.card + n' * (cNbhd G z ∩ Y).card = n' * Y.card := by rw [← mul_add, hQcard]
    have h2 : Y.card * (n' - q) + Y.card * q = n' * Y.card := by
      rw [← mul_add, Nat.sub_add_cancel (by omega), mul_comm]
    omega
  have hQfl : (Q.card : ℤ) ≤ ⌊(k : ℝ) * π⌋ := by
    rw [Int.le_floor]
    have h1 : (n' : ℝ) * Q.card ≤ Y.card * q := by exact_mod_cast hQn
    have h2 : (Q.card : ℝ) ≤ Y.card * (q / n') := by
      rw [mul_div_assoc', le_div_iff₀ hn'0]; linarith
    have h3 : (Y.card : ℝ) ≤ k := by exact_mod_cast hYk
    have h4 : 0 ≤ (q : ℝ) / n' := by positivity
    push_cast
    calc (Q.card : ℝ) ≤ Y.card * (q / n') := h2
      _ ≤ k * π := mul_le_mul h3 hπ h4 (by positivity)
  -- a common neighbour of `y` and `z` for each `y ∈ Q` (Lemma 5)
  have hcn : ∀ y ∈ Q, ∃ c, G.Adj y c ∧ G.Adj z c := by
    intro y hy
    rw [hQdef, mem_sdiff, mem_cNbhd, not_or] at hy
    exact hcommon y z hy.2.1 (fun h => hy.2.2 h.symm)
  choose! cn hcn using hcn
  let X : Finset V := Y ∪ insert z (Q.image cn)
  refine ⟨X, subset_union_left, ?_, ?_⟩
  · rw [connected_induce_iff]
    have hzX : z ∈ (X : Set V) := by simp [X]
    refine ⟨⟨z, hzX⟩, connIn_of_star G hzX ?_⟩
    have hstep : ∀ x ∈ (X : Set V), G.Adj x z → Relation.ReflTransGen (inAdj G X) x z :=
      fun x hx h => Relation.ReflTransGen.single ⟨hx, hzX, h⟩
    intro x hx
    have hx' : x ∈ X := hx
    simp only [X, mem_union, mem_insert, mem_image] at hx'
    rcases hx' with hxY | rfl | ⟨y, hyQ, rfl⟩
    · by_cases hxQ : x ∈ Q
      · -- `x – cn x – z`
        have hcX : cn x ∈ (X : Set V) := by
          simp only [X, coe_union, coe_insert, coe_image, Set.mem_union, Set.mem_insert_iff,
            Set.mem_image, mem_coe]
          exact Or.inr (Or.inr ⟨x, hxQ, rfl⟩)
        exact (Relation.ReflTransGen.single ⟨hx, hcX, (hcn x hxQ).1⟩).trans
          (hstep _ hcX (hcn x hxQ).2.symm)
      · have : x ∈ cNbhd G z := by
          by_contra h; exact hxQ (by rw [hQdef, mem_sdiff]; exact ⟨hxY, h⟩)
        rcases (mem_cNbhd G).mp this with rfl | h
        · exact Relation.ReflTransGen.refl
        · exact hstep x hx h.symm
    · exact Relation.ReflTransGen.refl
    · exact hstep _ hx (hcn y hyQ).2.symm
  · -- `|X| ≤ |Y| + 1 + |Q| ≤ k + 1 + ⌊kπ⌋`
    have hc : X.card ≤ Y.card + (Q.card + 1) :=
      calc X.card ≤ Y.card + (insert z (Q.image cn)).card := card_union_le _ _
        _ ≤ Y.card + ((Q.image cn).card + 1) := by gcongr; exact card_insert_le _ _
        _ ≤ Y.card + (Q.card + 1) := by have := card_image_le (s := Q) (f := cn); omega
    unfold ellR
    rw [if_neg hk2]
    have : (X.card : ℤ) ≤ Y.card + (Q.card + 1) := by exact_mod_cast hc
    have : (Y.card : ℤ) ≤ k := by exact_mod_cast hYk
    omega

end Connect

end KtMinor45
