import HadwigerConstant.Graph.FractionalLipschitz

/-!
# Deterministic survivor sensitivities

Paper `sg:concentration` changes one independent-set sample while holding all
other samples fixed. Only vertices of the old or new sampled set can change
survival in any copy. This file proves that literal pointwise statement for
all sample values, and derives the size and fractional-chromatic sensitivities
for a fixed copy and for the union of copies.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical symmDiff

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The surviving set defined before paper `sg:concentration`. -/
def survivingSet {N : ℕ} (E I : Fin N → Finset V) : Finset V :=
  (Finset.univ.biUnion (fun k => I k ∩ E k))ᶜ

/-- Literal vertex survival in the sampling experiment of `sg:concentration`. -/
theorem mem_survivingSet {N : ℕ} (E I : Fin N → Finset V) (v : V) :
    v ∈ survivingSet E I ↔ ∀ k, v ∈ E k → v ∉ I k := by
  rw [survivingSet, Finset.mem_compl]
  constructor
  · intro h k hE hI
    exact h (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hI, hE⟩⟩)
  · intro h hv
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hv
    exact h k (Finset.mem_inter.mp hk).2 (Finset.mem_inter.mp hk).1

/-- The copies use disjoint coordinate blocks in paper `sg:concentration`. -/
def copiedSurvivors {q N : ℕ} (E : Fin N → Finset V)
    (I : Fin q × Fin N → Finset V) (i : Fin q) : Finset V :=
  survivingSet E (fun k => I (i, k))

/-- The union of surviving copies used in paper `sg:concentration`. -/
def unionCopiedSurvivors {q N : ℕ} (E : Fin N → Finset V)
    (I : Fin q × Fin N → Finset V) : Finset V :=
  Finset.univ.biUnion (copiedSurvivors E I)

/-- Every copy has identical survival outside the changed sample's old and new
sets, for every fixed value of the other samples in `sg:concentration`. -/
theorem copiedSurvivors_mem_iff_off_changed {q N : ℕ} (E : Fin N → Finset V)
    (I J : Fin q × Fin N → Finset V) (s : Fin q × Fin N)
    (hag : ∀ k, k ≠ s → I k = J k) (v : V) (hv : v ∉ I s ∪ J s) (i : Fin q) :
    v ∈ copiedSurvivors E I i ↔ v ∈ copiedSurvivors E J i := by
  have hvI : v ∉ I s := fun h => hv (Finset.mem_union_left _ h)
  have hvJ : v ∉ J s := fun h => hv (Finset.mem_union_right _ h)
  have hpoint (k : Fin N) : v ∈ I (i, k) ↔ v ∈ J (i, k) := by
    by_cases h : (i, k) = s
    · rw [h]
      simp [hvI, hvJ]
    · rw [hag (i, k) h]
  simp only [copiedSurvivors, mem_survivingSet, hpoint]

/-- The union of copies is unchanged outside the old and new changed sample
sets in paper `sg:concentration`. -/
theorem unionCopiedSurvivors_mem_iff_off_changed {q N : ℕ} (E : Fin N → Finset V)
    (I J : Fin q × Fin N → Finset V) (s : Fin q × Fin N)
    (hag : ∀ k, k ≠ s → I k = J k) (v : V) (hv : v ∉ I s ∪ J s) :
    v ∈ unionCopiedSurvivors E I ↔ v ∈ unionCopiedSurvivors E J := by
  simp only [unionCopiedSurvivors, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (copiedSurvivors_mem_iff_off_changed E I J s hag v hv i).mp hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (copiedSurvivors_mem_iff_off_changed E I J s hag v hv i).mpr hi⟩

omit [Fintype V] in
/-- A deterministic change set contains the whole symmetric difference,
as used to count affected vertices in paper `sg:concentration`. -/
theorem symmDiff_subset_of_mem_iff_off (A B U : Finset V)
    (h : ∀ v, v ∉ U → (v ∈ A ↔ v ∈ B)) : A ∆ B ⊆ U := by
  intro v hv
  by_contra hvU
  have hiff := h v hvU
  rcases Finset.mem_symmDiff.mp hv with ⟨hA, hB⟩ | ⟨hB, hA⟩
  · exact hB (hiff.mp hA)
  · exact hA (hiff.mpr hB)

omit [Fintype V] in
/-- Intersecting with the fixed set `A'` of `sg:concentration` introduces no
additional affected vertex. -/
theorem inter_symmDiff_subset_of_subset (P A B U : Finset V) (h : A ∆ B ⊆ U) :
    (P ∩ A) ∆ (P ∩ B) ⊆ U := by
  intro v hv
  apply h
  rcases Finset.mem_symmDiff.mp hv with ⟨hPA, hnPB⟩ | ⟨hPB, hnPA⟩
  · obtain ⟨hvP, hvA⟩ := Finset.mem_inter.mp hPA
    exact Finset.mem_symmDiff.mpr (Or.inl ⟨hvA, fun hvB => hnPB (Finset.mem_inter.mpr ⟨hvP, hvB⟩)⟩)
  · obtain ⟨hvP, hvB⟩ := Finset.mem_inter.mp hPB
    exact Finset.mem_symmDiff.mpr (Or.inr ⟨hvB, fun hvA => hnPA (Finset.mem_inter.mpr ⟨hvP, hvA⟩)⟩)

omit [Fintype V] in
/-- Set cardinality has sensitivity at most the number of affected vertices
in paper `sg:concentration`. -/
theorem abs_card_sub_le_of_symmDiff_subset (A B U : Finset V) (h : A ∆ B ⊆ U) :
    |(A.card : ℝ) - (B.card : ℝ)| ≤ U.card := by
  have hAB : A ⊆ B ∪ U := by
    intro v hvA
    by_cases hvB : v ∈ B
    · exact Finset.mem_union_left _ hvB
    · exact Finset.mem_union_right _ (h (Finset.mem_symmDiff.mpr (Or.inl ⟨hvA, hvB⟩)))
  have hBA : B ⊆ A ∪ U := by
    intro v hvB
    by_cases hvA : v ∈ A
    · exact Finset.mem_union_left _ hvA
    · exact Finset.mem_union_right _ (h (Finset.mem_symmDiff.mpr (Or.inr ⟨hvB, hvA⟩)))
  have hleft : (A.card : ℝ) ≤ (B.card : ℝ) + U.card := by
    exact_mod_cast (Finset.card_le_card hAB).trans (Finset.card_union_le B U)
  have hright : (B.card : ℝ) ≤ (A.card : ℝ) + U.card := by
    exact_mod_cast (Finset.card_le_card hBA).trans (Finset.card_union_le A U)
  rw [abs_le]
  constructor <;> linarith

/-- At most `2σ` vertices change in a specified copy in paper `sg:concentration`. -/
theorem copiedSurvivors_inter_symmDiff_card_le {q N : ℕ} (E : Fin N → Finset V)
    (I J : Fin q × Fin N → Finset V) (s : Fin q × Fin N)
    (hag : ∀ k, k ≠ s → I k = J k) (σ : ℕ) (hI : (I s).card ≤ σ) (hJ : (J s).card ≤ σ)
    (P : Finset V) (i : Fin q) :
    ((P ∩ copiedSurvivors E I i) ∆ (P ∩ copiedSurvivors E J i)).card ≤ 2 * σ := by
  have hbase := symmDiff_subset_of_mem_iff_off (copiedSurvivors E I i)
    (copiedSurvivors E J i) (I s ∪ J s) (fun v hv =>
      copiedSurvivors_mem_iff_off_changed E I J s hag v hv i)
  have hcard := Finset.card_le_card (inter_symmDiff_subset_of_subset P _ _ _ hbase)
  have hunion := Finset.card_union_le (I s) (J s)
  omega

/-- At most `2σ` vertices change in the union of copies in paper `sg:concentration`. -/
theorem unionCopiedSurvivors_inter_symmDiff_card_le {q N : ℕ} (E : Fin N → Finset V)
    (I J : Fin q × Fin N → Finset V) (s : Fin q × Fin N)
    (hag : ∀ k, k ≠ s → I k = J k) (σ : ℕ) (hI : (I s).card ≤ σ) (hJ : (J s).card ≤ σ)
    (P : Finset V) :
    ((P ∩ unionCopiedSurvivors E I) ∆ (P ∩ unionCopiedSurvivors E J)).card ≤ 2 * σ := by
  have hbase := symmDiff_subset_of_mem_iff_off (unionCopiedSurvivors E I)
    (unionCopiedSurvivors E J) (I s ∪ J s) (fun v hv =>
      unionCopiedSurvivors_mem_iff_off_changed E I J s hag v hv)
  have hcard := Finset.card_le_card (inter_symmDiff_subset_of_subset P _ _ _ hbase)
  have hunion := Finset.card_union_le (I s) (J s)
  omega

end

end HadwigerConstant.Graph
