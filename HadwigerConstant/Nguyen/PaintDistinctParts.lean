import HadwigerConstant.Nguyen.PaintParts

/-! # Literal extension by distinct colours on independent parts -/

namespace HadwigerConstant.Nguyen
open Graph Extraction
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]

/-- Different parts may have edges between them. Distinct actual colours
handle those edges while independence handles edges within a part. -/
theorem paintParts_distinct_partial (G : SimpleGraph V) (C : Finset ℕ) (A : Finset V)
    (S : Finset I) (Q : I → Finset V) (f : I → ℕ) (old : V → ℕ)
    (hQ : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hdisjoint : Disjoint A (S.biUnion Q))
    (hIndependent : ∀ i ∈ S, G.IsIndepSet ((Q i : Finset V) : Set V))
    (hInjective : Set.InjOn f (S : Set I))
    (hOld : IsPartialColoring G (fun _ => C) A old)
    (hPalette : ∀ i ∈ S, f i ∈ C)
    (hSafe : ∀ i ∈ S, ∀ x ∈ Q i, ∀ y ∈ A, G.Adj x y → f i ≠ old y) :
    IsPartialColoring G (fun _ => C) (A ∪ S.biUnion Q) (paintParts S Q f old) ∧
      ∀ x ∈ A, paintParts S Q f old x = old x := by
  have hold (x : V) (hx : x ∈ A) : paintParts S Q f old x = old x :=
    paintParts_of_not_mem S Q f old x (Finset.disjoint_left.mp hdisjoint hx)
  have hnew (x : V) (hx : x ∈ S.biUnion Q) :
      ∃ i ∈ S, x ∈ Q i ∧ paintParts S Q f old x = f i := by
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact ⟨i, hi, hxi, paintParts_on_part S Q f old hQ i hi x hxi⟩
  refine ⟨⟨?_, ?_⟩, hold⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxN
    · rw [hold x hxA]
      exact hOld.1 x hxA
    · obtain ⟨i, hi, _, heq⟩ := hnew x hxN
      rw [heq]
      exact hPalette i hi
  · intro x hx y hy hxy heq
    by_cases hxN : x ∈ S.biUnion Q
    · by_cases hyN : y ∈ S.biUnion Q
      · obtain ⟨i, hi, hxi, hcx⟩ := hnew x hxN
        obtain ⟨j, hj, hyj, hcy⟩ := hnew y hyN
        have hij : i = j := hInjective hi hj (by simpa only [hcx, hcy] using heq)
        subst j
        exact (G.isIndepSet_iff.mp (hIndependent i hi)) hxi hyj hxy.ne hxy
      · have hyA : y ∈ A := (Finset.mem_union.mp hy).resolve_right hyN
        obtain ⟨i, hi, hxi, hcolour⟩ := hnew x hxN
        apply hSafe i hi x hxi y hyA hxy
        simpa only [hcolour, hold y hyA] using heq
    · have hxA : x ∈ A := (Finset.mem_union.mp hx).resolve_right hxN
      by_cases hyN : y ∈ S.biUnion Q
      · obtain ⟨i, hi, hyi, hcolour⟩ := hnew y hyN
        apply hSafe i hi y hyi x hxA hxy.symm
        simpa only [hcolour, hold x hxA] using heq.symm
      · have hyA : y ∈ A := (Finset.mem_union.mp hy).resolve_right hyN
        apply hOld.2 x hxA y hyA hxy
        simpa only [hold x hxA, hold y hyA] using heq


end
end HadwigerConstant.Nguyen
