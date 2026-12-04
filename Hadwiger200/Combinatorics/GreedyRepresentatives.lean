import Mathlib

/-! # Literal greedy representatives in arbitrary finite lists -/

namespace HadwigerConstant.Combinatorics
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V]

theorem distinct_representatives_by_rank (n : ℕ) (L : Fin n → Finset V)
    (hcard : ∀ j, j.val + 1 ≤ (L j).card) :
    ∃ f : Fin n → V, Function.Injective f ∧ ∀ j, f j ∈ L j := by
  induction n with
  | zero => exact ⟨Fin.elim0, by intro i; exact Fin.elim0 i, by intro i; exact Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f, hf, hmem⟩ := ih (fun j => L j.castSucc) (fun j => hcard j.castSucc)
    let C : Finset V := Finset.univ.image f
    have hC : C.card = n := by rw [Finset.card_image_of_injective _ hf]; simp
    obtain ⟨c, hc, hcC⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show C.card < (L (Fin.last n)).card by have h := hcard (Fin.last n); simp only [Fin.val_last] at h; omega)
    have hnot : c ∉ Set.range f := by
      rintro ⟨j, hj⟩
      exact hcC (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    refine ⟨Fin.snoc f c, Fin.snoc_injective_of_injective hf hnot, ?_⟩
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa only [Fin.snoc_last] using hc
    · intro i
      simpa only [Fin.snoc_castSucc] using hmem i

/-- The neighbour choices in thinning avoid every previously chosen
vertex, following the manuscript's greedy construction exactly. -/
theorem greedy_distinct_representatives {I : Type v} [Fintype I]
    (L : I → Finset V) (hcard : ∀ i, Fintype.card I ≤ (L i).card) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  let e := Fintype.equivFin I
  obtain ⟨g, hg, hmem⟩ := distinct_representatives_by_rank (Fintype.card I)
    (fun i => L (e.symm i)) (fun i => (by omega : i.val + 1 ≤ Fintype.card I).trans (hcard (e.symm i)))
  refine ⟨g ∘ e, hg.comp e.injective, ?_⟩
  intro i
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hmem (e i)

end
end HadwigerConstant.Combinatorics
