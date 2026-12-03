import HadwigerConstant.Combinatorics.StarCounts

/-!
# Pairing the singleton terminals

This is the first step of the proof of Lemma `root:junctionstars`
(10.4). Singleton terminals are paired arbitrarily. Exactly one extra
vertex is used if and only if their number is odd.
-/

set_option autoImplicit false

namespace HadwigerConstant.JunctionSingletons

universe u
variable {V : Type u} [DecidableEq V]

/-- The actual pairing of singleton terminals in Lemma10.4. Its
endpoint image consists of the terminals and the odd-case extra vertex. -/
structure Pairing (U : Finset V) (extra : V) where
  ends : Fin ((U.card + 1) / 2) → Bool → V
  injective : Function.Injective (Function.uncurry ends)
  endpoint_image : Finset.univ.image (Function.uncurry ends) =
    U ∪ if U.card % 2 = 0 then ∅ else {extra}

/-- Construct the singleton pairing specified in Lemma10.4, using a
bijection with the finite endpoint positions. The extra vertex is
excluded from the terminal set and is used only in the odd case. -/
theorem exists_pairing (U : Finset V) (extra : V) (hextra : extra ∉ U) :
    Nonempty (Pairing U extra) := by
  classical
  let c := (U.card + 1) / 2
  have hparity : U.card + U.card % 2 = 2 * c := JunctionStarCounts.singleton_padding U.card
  let enum : Fin U.card ≃ U := U.equivFin.symm
  let flat (i : Fin (2 * c)) : V :=
    if hi : i.val < U.card then (enum ⟨i.val, hi⟩).val else extra
  have hflat : Function.Injective flat := by
    intro a b heq
    by_cases ha : a.val < U.card
    · by_cases hb : b.val < U.card
      · have heq' : enum ⟨a.val, ha⟩ = enum ⟨b.val, hb⟩ :=
          Subtype.ext (by simpa only [flat, dif_pos ha, dif_pos hb] using heq)
        exact Fin.ext (congrArg (fun z : Fin U.card => z.val) (enum.injective heq'))
      · have heq' : (enum ⟨a.val, ha⟩).val = extra := by
          simpa only [flat, dif_pos ha, dif_neg hb] using heq
        exact (hextra (heq' ▸ (enum ⟨a.val, ha⟩).property)).elim
    · by_cases hb : b.val < U.card
      · have heq' : (enum ⟨b.val, hb⟩).val = extra := by
          simpa only [flat, dif_neg ha, dif_pos hb] using heq.symm
        exact (hextra (heq' ▸ (enum ⟨b.val, hb⟩).property)).elim
      · apply Fin.ext
        have hal := a.isLt
        have hbl := b.isLt
        have hmod := Nat.mod_lt U.card (by omega : 0 < 2)
        omega
  have himage : Finset.univ.image flat = U ∪ if U.card % 2 = 0 then ∅ else {extra} := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      by_cases hi : i.val < U.card
      · apply Finset.mem_union_left
        simpa only [flat, dif_pos hi] using (enum ⟨i.val, hi⟩).property
      · have hodd : U.card % 2 ≠ 0 := by have h := i.isLt; omega
        apply Finset.mem_union_right
        simp [flat, hi, hodd]
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · let a : Fin U.card := enum.symm ⟨x, hx⟩
        have hal : a.val < 2 * c := by have h := a.isLt; omega
        apply Finset.mem_image.mpr
        refine ⟨⟨a.val, hal⟩, Finset.mem_univ _, ?_⟩
        have hval : (enum a).val = x := congrArg Subtype.val (enum.apply_symm_apply ⟨x, hx⟩)
        simpa only [flat, dif_pos a.isLt] using hval
      · by_cases heven : U.card % 2 = 0
        · simp [heven] at hx
        · have hxextra : x = extra := by simpa [heven] using hx
          subst x
          have hlast : U.card < 2 * c := by
            have hmod := Nat.mod_lt U.card (by omega : 0 < 2)
            omega
          exact Finset.mem_image.mpr ⟨⟨U.card, hlast⟩, Finset.mem_univ _, by simp [flat]⟩
  let pairEquiv : (Fin c × Bool) ≃ Fin (2 * c) :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let ends (i : Fin c) (b : Bool) : V := flat (pairEquiv (i, b))
  have hends : Function.Injective (Function.uncurry ends) := hflat.comp pairEquiv.injective
  have himends : Finset.univ.image (Function.uncurry ends) = Finset.univ.image flat := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨pairEquiv i, hi⟩
    · rintro ⟨i, hi⟩
      refine ⟨pairEquiv.symm i, ?_⟩
      change flat (pairEquiv (pairEquiv.symm i)) = x
      simpa only [Equiv.apply_symm_apply] using hi
  exact ⟨{ ends := ends, injective := hends, endpoint_image := himends.trans himage }⟩

end HadwigerConstant.JunctionSingletons
