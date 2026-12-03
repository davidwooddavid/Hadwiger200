import HadwigerConstant.WoodExtremal.Vendor.Ops

/-!
# Lemma 3 (the first reduction)

Section 2 of the paper.  The density `d(G) = e(G)/v(G)` if `v(G) ≥ 1` and `d(G) = 0` otherwise.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

universe u

/-- `e/n` if `n ≥ 1`, and `0` if `n = 0`. -/
noncomputable def densOf (n e : ℕ) : ℝ := if n = 0 then 0 else (e : ℝ) / n

/-- The density `d(G)`. -/
noncomputable def density {V : Type u} [Fintype V] (G : SimpleGraph V) : ℝ :=
  densOf (Fintype.card V) (eC G)

lemma le_densOf_iff {c : ℝ} (hc : 0 < c) {n e : ℕ} :
    c ≤ densOf n e ↔ 1 ≤ n ∧ c * n ≤ e := by
  unfold densOf
  by_cases hn : n = 0
  · simp only [hn, if_true]; constructor
    · intro h; linarith
    · rintro ⟨h, -⟩; omega
  · simp only [hn, if_false]
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [le_div_iff₀ hn']
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

/-- **Lemma 3.** For every real `c > 0`, every graph `G` with `d(G) ≥ c` has a minor `G₁` with a
vertex `z` such that `H₂ := G₁[N(z)]` satisfies `c < v(H₂) < 2c + 1` and `δ(H₂) ≥ ⌊c⌋`, and such
that for every integer `s ≥ 1`, if `H₂` has a `K_s` minor then `G` has a `K_{s+1}` minor. -/
theorem lemma_red1 {V : Type u} [Fintype V] (G : SimpleGraph V) (c : ℝ) (hc : 0 < c)
    (hd : c ≤ density G) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (G₁ : SimpleGraph W)
      (_ : DecidableRel G₁.Adj) (z : W),
      IsMinor G₁ G ∧
      c < (Fintype.card (G₁.neighborSet z) : ℝ) ∧
      (Fintype.card (G₁.neighborSet z) : ℝ) < 2 * c + 1 ∧
      (∀ w, ⌊c⌋₊ ≤ (G₁.induce (G₁.neighborSet z)).degree w) ∧
      ∀ s, 1 ≤ s → HasKMinor (G₁.induce (G₁.neighborSet z)) s → HasKMinor G (s + 1) := by
  classical
  -- `G₁`: a minor of `G` with `d(G₁) ≥ c` and `v(G₁) + e(G₁)` minimum
  obtain ⟨W, instW, G₁, hG₁G, hd₁, hmin⟩ :=
    exists_minimal_minor G (fun n e => c ≤ densOf n e) hd
  obtain ⟨hn1, hce⟩ := (le_densOf_iff hc).mp hd₁
  set n := Fintype.card W with hn
  set e := eC G₁ with he
  -- a smaller non-null minor of `G₁` has density less than `c`
  have hnot : ∀ {X : Type u} [Fintype X] (J : SimpleGraph X), IsMinor J G₁ →
      1 ≤ Fintype.card X → Fintype.card X + eC J < n + e → (eC J : ℝ) < c * Fintype.card X := by
    intro X _ J hJ hX hlt
    by_contra hge
    push Not at hge
    have := hmin J (hJ.trans hG₁G) ((le_densOf_iff hc).mpr ⟨hX, hge⟩)
    omega
  -- `G₁` has an edge, so `n ≥ 2`
  have hepos : 0 < e := by
    have : (0 : ℝ) < e := lt_of_lt_of_le (by positivity) hce
    exact_mod_cast this
  obtain ⟨ed, hed⟩ : G₁.edgeFinset.Nonempty := by
    rw [← Finset.card_pos, ← eC_eq_card]; exact hepos
  induction ed using Sym2.ind with
  | h a b =>
  have hab : G₁.Adj a b := by simpa using hed
  have hn2 : 2 ≤ n := by
    have := Finset.card_le_univ ({a, b} : Finset W)
    rw [Finset.card_pair (G₁.ne_of_adj hab)] at this
    exact this
  have hn1' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  -- contracting an edge `uw`: `tr(uw) ≥ ⌊c⌋`
  have htr : ∀ u w, G₁.Adj u w → ⌊c⌋₊ ≤ tr G₁ u w := by
    intro u w huw
    have hC := hnot (contract G₁ u w) (isMinor_contract G₁ huw)
      (by rw [card_compl_singleton]; omega)
      (by
        have := (isMinor_contract G₁ huw).eC_le
        rw [card_compl_singleton]; omega)
    rw [card_compl_singleton, hn1'] at hC
    have hle := eC_contract_ge G₁ huw
    have hle' : (e : ℝ) ≤ eC (contract G₁ u w) + 1 + tr G₁ u w := by exact_mod_cast hle
    have : c < (tr G₁ u w : ℝ) + 1 := by nlinarith
    have := (Nat.floor_lt hc.le).mpr (by exact_mod_cast this : c < ((tr G₁ u w + 1 : ℕ) : ℝ))
    omega
  -- deleting an edge: `e - 1 < c n`
  have hdel : (e : ℝ) - 1 < c * n := by
    have h1 := eC_delete_edge G₁ hab
    have hD := hnot (G₁.deleteEdges {s(a, b)}) (isMinor_of_le (G₁.deleteEdges_le _))
      hn1 (by omega)
    have : (eC (G₁.deleteEdges {s(a, b)}) : ℝ) + 1 = e := by exact_mod_cast h1
    linarith
  -- a vertex `z` of minimum degree
  obtain ⟨z, -, hz⟩ := Finset.exists_min_image Finset.univ (fun x => G₁.degree x)
    ⟨a, Finset.mem_univ a⟩
  have hdegn : G₁.degree z * n ≤ 2 * e := min_degree_mul_le G₁ _ (fun x => hz x (Finset.mem_univ x))
  have hdegn' : (G₁.degree z : ℝ) * n ≤ 2 * e := by exact_mod_cast hdegn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hup : (G₁.degree z : ℝ) < 2 * c + 1 := by
    by_contra hge
    push Not at hge
    nlinarith
  -- deleting `z`: `deg z > c`
  have hlow : c < (G₁.degree z : ℝ) := by
    have h1 := eC_delete_vertex G₁ z
    have hZ := hnot (G₁.induce (({z} : Set W)ᶜ)) (isMinor_induce G₁ _)
      (by rw [card_compl_singleton]; omega) (by rw [card_compl_singleton]; omega)
    rw [card_compl_singleton, hn1'] at hZ
    have : (eC (G₁.induce (({z} : Set W)ᶜ)) : ℝ) + G₁.degree z = e := by exact_mod_cast h1
    nlinarith
  refine ⟨W, instW, inferInstance, G₁, inferInstance, z, hG₁G, ?_, ?_, ?_, ?_⟩
  · rw [card_neighborSet]; exact hlow
  · rw [card_neighborSet]; exact hup
  · intro w
    rw [degree_induce_neighborSet]
    exact htr z w w.2
  · intro s hs hK
    exact (lemma_apex G₁ s hs z hK).of_isMinor hG₁G

end KtMinor45
