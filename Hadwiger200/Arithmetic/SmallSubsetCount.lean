import Mathlib

/-! # The exact small-subset count used for the cut tests -/

namespace HadwigerConstant.Arithmetic.SmallSubsetCount
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Padding an enumeration by none uses exactly s positions. -/
def encode (s : ℕ) (R : Finset V) : Fin s → Option V := fun i => R.toList[i.val]?

def decode {s : ℕ} (f : Fin s → Option V) : Finset V :=
  Finset.univ.biUnion (fun i => (f i).toFinset)

omit [Fintype V] in
lemma decode_encode (s : ℕ) (R : Finset V) (hR : R.card ≤ s) :
    decode (encode s R) = R := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    have hi : R.toList[i.val]? = some v := by
      simpa only [encode, Option.mem_toFinset, Option.mem_def] using hvi
    obtain ⟨hidx, he⟩ := List.getElem?_eq_some_iff.mp hi
    exact Finset.mem_toList.mp (he ▸ List.getElem_mem hidx)
  · intro hv
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hv)
    have his : i < s := lt_of_lt_of_le hi (by simpa only [Finset.length_toList] using hR)
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨i, his⟩, Finset.mem_univ _, ?_⟩
    have hentry := List.getElem?_eq_some_iff.mpr ⟨hi, he⟩
    simpa only [encode, Option.mem_toFinset, Option.mem_def] using hentry

/-- The manuscript's (n+1)^s bound counts all subsets of size at most s.
The encoding uses option-valued sequences, so no order on vertices is needed. -/
theorem small_subsets_card_le (s : ℕ) :
    ((Finset.univ : Finset (Finset V)).filter (fun R => R.card ≤ s)).card ≤
      (Fintype.card V + 1) ^ s := by
  have hs := Finset.card_le_card_of_surjOn (s := (Finset.univ : Finset (Fin s → Option V)))
    (t := (Finset.univ : Finset (Finset V)).filter (fun R => R.card ≤ s)) decode (by
      intro R hR
      refine ⟨encode s R, Finset.mem_univ _, ?_⟩
      exact decode_encode s R (Finset.mem_filter.mp hR).2)
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin] using hs

end
end HadwigerConstant.Arithmetic.SmallSubsetCount
