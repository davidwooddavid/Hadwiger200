import HadwigerConstant.Nguyen.FinalColouring
import HadwigerConstant.Nguyen.Promotion

/-! # Nguyen Lemma4.1 as an actual chromatic bound -/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ} {U : Finset V}

/-- Inextensibility forces the sharp chromatic lower bound. The
minimum ordinary colouring is instantiated on the actual induced graph,
then all reduction, maximality and ranked-palette steps are applied. -/
theorem chromatic_bound_of_inextensible (k : ℕ) (hk : 1 ≤ k)
    (hC : 3 * k ≤ C.card) (hkd : k ≤ 16 * (C.card - 3 * k + 1))
    (hInextensible : Inextensible G C k U) :
    C.card - 2 * k + 3 ≤ chromaticNumberNat (G.induce (U : Set V)) := by
  obtain ⟨T, hT, hGood⟩ := exists_good_template k hk (by omega) hInextensible
  obtain ⟨c⟩ := colorable_chromaticNumberNat (G.induce (U : Set V))
  obtain ⟨R⟩ := reduce_good_template T k hk (by omega) hT hGood c
  let D : ChromaticContext G C U k (chromaticNumberNat (G.induce (U : Set V))) :=
    ⟨hk, hC, T, hT, hGood, c, R⟩
  by_contra hn
  have hm : chromaticNumberNat (G.induce (U : Set V)) ≤ C.card - 2 * k + 2 := by omega
  exact chromatic_context_impossible D hm hkd

end
end HadwigerConstant.Nguyen
