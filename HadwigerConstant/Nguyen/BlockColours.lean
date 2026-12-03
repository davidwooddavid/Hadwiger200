import HadwigerConstant.Nguyen.LandmarkBlocks
import HadwigerConstant.Nguyen.ForbiddenPalette

/-!
# Actual colours on one current landmark block

This applies the proved palette-overlap construction to the literal current
parts. The resulting assignment is extended to the original index type,
while its colour count is proved on exactly the non-omitted block indices.
-/

namespace HadwigerConstant.Nguyen

open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {P : Finset V} {k : ℕ}

/-- Nguyen Claim4.7's actual block colour choice, on the original indices.
The number of new colours is exactly bounded by q_next−q_current. -/
theorem choose_landmark_block_colours (F : V → Finset ℕ)
    (Q : CriticalFitSequence P (fun v => (F v).card) k) (hk : 1 ≤ k)
    (L : Finset ℕ) (hL : k ≤ L.card) (p : Equiv.Perm (Fin Q.n))
    (r t : Fin Q.landmarkCount) (hrt : t.val = r.val + 1)
    (htail : ∀ i, (Q.landmark r).val < i.val → p i = i) :
    ∃ omitted : Fin Q.n, Q.landmark r ≤ omitted ∧ omitted ≤ Q.landmark t ∧
      ∃ f : Fin Q.n → ℕ,
        (∀ i ∈ Finset.Icc (Q.landmark r) (Q.landmark t),
          f i ∈ L ∧ ∀ x ∈ Q.part (p i), f i ∉ F x) ∧
        (((Finset.Icc (Q.landmark r) (Q.landmark t)).erase omitted).image f).card ≤
          Q.landmarkQ t - Q.landmarkQ r := by
  let a := Q.landmark r
  let b := Q.landmark t
  let Parts := IndexBlock a b
  let R : Parts → Finset V := fun i => Q.part (p i.val)
  have hI : 3 ≤ Fintype.card Parts := Q.landmarkBlock_card_ge_three hk r t hrt
  have hparts (i : Parts) : forbiddenWeight F (R i) < k := Q.fit (p i.val)
  have hweight : (∑ i : Parts, forbiddenWeight F (R i)) < (Fintype.card Parts - 1) * k :=
    Q.current_landmark_block_weight hk p r t hrt htail
  obtain ⟨omitted, f₀, hf₀, hcolours⟩ := colour_weighted_block_except_one L F R k hI hL hparts hweight
  let f : Fin Q.n → ℕ := fun i => if h : i ∈ Finset.Icc a b then f₀ ⟨i, h⟩ else 0
  have hf (i : Parts) : f i.val = f₀ i := by
    simp only [f, dif_pos i.property]
    congr 1
  have hsafe : ∀ i ∈ Finset.Icc a b, f i ∈ L ∧ ∀ x ∈ Q.part (p i), f i ∉ F x := by
    intro i hi
    simpa only [hf ⟨i, hi⟩] using hf₀ ⟨i, hi⟩
  have himage : (((Finset.Icc a b).erase omitted.val).image f) =
      ((Finset.univ.erase omitted).image f₀) := by
    ext c
    constructor
    · intro hc
      obtain ⟨i, hi, hic⟩ := Finset.mem_image.mp hc
      obtain ⟨hio, hiBlock⟩ := Finset.mem_erase.mp hi
      let i' : Parts := ⟨i, hiBlock⟩
      have hne : i' ≠ omitted := fun h => hio (congrArg Subtype.val h)
      exact Finset.mem_image.mpr ⟨i', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
        (hf i').symm.trans hic⟩
    · intro hc
      obtain ⟨i, hi, hic⟩ := Finset.mem_image.mp hc
      have hne : i.val ≠ omitted.val := fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h)
      exact Finset.mem_image.mpr ⟨i.val, Finset.mem_erase.mpr ⟨hne, i.property⟩, (hf i).trans hic⟩
  have hrt' : r < t := by change r.val < t.val; omega
  have hab := (Q.landmark_strictMono hrt').le
  have hcard := indexBlock_card a b hab
  have hgap := Q.adjacent_landmark_gap hk r t hrt
  have hbound : (((Finset.Icc a b).erase omitted.val).image f).card ≤ Q.landmarkQ t - Q.landmarkQ r := by
    rw [himage]
    have hcount : Fintype.card Parts - 2 = Q.landmarkQ t - Q.landmarkQ r := by
      change Fintype.card (IndexBlock a b) - 2 = _
      rw [hcard]
      change (Q.landmark t).val - (Q.landmark r).val + 1 - 2 = _
      omega
    simpa only [hcount] using hcolours
  exact ⟨omitted.val, (Finset.mem_Icc.mp omitted.property).1, (Finset.mem_Icc.mp omitted.property).2,
    f, hsafe, hbound⟩

end

end HadwigerConstant.Nguyen
