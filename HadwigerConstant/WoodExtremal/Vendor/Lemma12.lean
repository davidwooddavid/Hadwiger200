import HadwigerConstant.WoodExtremal.Vendor.Middle12
import HadwigerConstant.WoodExtremal.Vendor.Data12.All

/-!
# Lemma 12 (the range `401 ≤ t ≤ 10^35`)

The 728 cells of `tail_cells_45.txt` are in `Data12/*.lean`; each is verified (`cellOK`) by the
kernel, and they cover `401 ≤ t ≤ 10^35` (`chainT`, `spans`).
-/

set_option linter.unusedVariables false

namespace KtMinor45

universe u

/-- Consecutive groups of cells starting at `s`; returns the last `t_b`. -/
def spans : List (List Cell × ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | [g], s => if g.2.1 = s ∧ s ≤ g.2.2 then some g.2.2 else none
  | g :: gs, s => if g.2.1 = s ∧ s ≤ g.2.2 then spans gs (g.2.2 + 1) else none

lemma spans_cover : ∀ (gs : List (List Cell × ℕ × ℕ)) (s e : ℕ), spans gs s = some e →
    ∀ t, s ≤ t → t ≤ e → ∃ g ∈ gs, g.2.1 ≤ t ∧ t ≤ g.2.2
  | [], s, e, h, _, _, _ => by simp [spans] at h
  | [g], s, e, h, t, h1, h2 => by
    simp only [spans] at h
    split_ifs at h with hc
    · simp only [Option.some.injEq] at h
      exact ⟨g, by simp, by omega, by omega⟩
  | g :: g' :: gs, s, e, h, t, h1, h2 => by
    simp only [spans] at h
    split_ifs at h with hc
    by_cases ht : t ≤ g.2.2
    · exact ⟨g, by simp, by omega, ht⟩
    · obtain ⟨g'', hg, h3⟩ := spans_cover (g' :: gs) _ e h t (by omega) h2
      exact ⟨g'', List.mem_cons_of_mem _ hg, h3⟩

lemma chainT_cover : ∀ (cs : List Cell) (s e : ℕ), chainT cs s = some e →
    ∀ t, s ≤ t → t ≤ e → ∃ c ∈ cs, c.ta ≤ t ∧ t ≤ c.tb
  | [], s, e, h, _, _, _ => by simp [chainT] at h
  | [c], s, e, h, t, h1, h2 => by
    simp only [chainT] at h
    split_ifs at h with hc
    · simp only [Option.some.injEq] at h
      exact ⟨c, by simp, by omega, by omega⟩
  | c :: c' :: cs, s, e, h, t, h1, h2 => by
    simp only [chainT] at h
    split_ifs at h with hc
    by_cases ht : t ≤ c.tb
    · exact ⟨c, by simp, by omega, ht⟩
    · obtain ⟨c'', hc'', h3⟩ := chainT_cover (c' :: cs) _ e h t (by omega) h2
      exact ⟨c'', List.mem_cons_of_mem _ hc'', h3⟩

theorem spans_ok : spans cellGroups 401 = some (10 ^ 35) := by decide +kernel

/-- **Lemma 12.** For every integer `t` with `401 ≤ t ≤ 10^35`, every graph `G` with
`d(G) ≥ 4.5 t √(log t)` has a `K_t` minor. -/
theorem lemma_middle (t : ℕ) (h1 : 401 ≤ t) (h2 : t ≤ 10 ^ 35) {X : Type u} [Fintype X]
    (G : SimpleGraph X) (hd : 4.5 * t * √(Real.log t) ≤ density G) : HasKMinor G t := by
  obtain ⟨g, hg, hg1, hg2⟩ := spans_cover cellGroups 401 _ spans_ok t h1 h2
  obtain ⟨hch, hok⟩ := cellGroups_chain g hg
  obtain ⟨c, hc, hc1, hc2⟩ := chainT_cover g.1 _ _ hch t hg1 hg2
  exact cell_sound c (hok c hc) t hc1 hc2 G hd

end KtMinor45
