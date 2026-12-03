import HadwigerConstant.Separation.ExtractionBound
import HadwigerConstant.Separation.Deletion
import HadwigerConstant.Nguyen.ExtractionTheorem

/-!
# The ordinary extraction bound from the proved Nguyen theorem

An arbitrary extracted subgraph is replaced by the graph induced on its
actual vertices. Adding edges preserves connectivity and cannot lower
the chromatic number. Both changes are proved explicitly.
-/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

theorem vertexConnected_mono_edges {G H : SimpleGraph V} {k : ℕ}
    (hG : VertexConnected G k) (hGH : G ≤ H) : VertexConnected H k := by
  refine ⟨hG.1, ?_⟩
  intro Z hZ
  let f : G.induce {v | v ∉ Z} →g H.induce {v | v ∉ Z} :=
    { toFun := id, map_rel' := fun h => hGH h }
  exact (hG.2 Z hZ).map f Function.surjective_id

theorem chromatic_mono_edges {G H : SimpleGraph V} (hGH : G ≤ H) :
    chromaticNumberNat G ≤ chromaticNumberNat H := by
  apply chromaticNumberNat_le_iff_colorable.mpr
  obtain ⟨c⟩ := colorable_chromaticNumberNat H
  exact ⟨SimpleGraph.Coloring.mk c (fun h => c.valid (hGH h))⟩

/-- The exact ordinary bound used at the start of Section9, now with
Nguyen's theorem discharged rather than passed as an extra premise. -/
theorem ordinary_bound (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) :
    ExtractionBound G .ordinary k (2 * k) (4 * k + 1) := by
  intro Q hχ
  have hThreshold : (49 / 16 : ℝ) * k ≤ chromaticNumberNat (G.induce (Q : Set V)) := by
    change 4 * (k : ℝ) + 1 ≤ chromaticNumberNat (G.induce (Q : Set V)) at hχ
    nlinarith
  obtain ⟨J, hJconn, hJχ⟩ := Nguyen.nguyen_extraction _ (G.induce (Q : Set V)) k hk hThreshold
  let K : Finset (Q : Set V) := J.verts.toFinset
  have hEdges : J.coe ≤ (G.induce (Q : Set V)).induce J.verts := by
    intro x y h
    exact J.adj_sub h
  have hConn := vertexConnected_mono_edges hJconn hEdges
  have hχJ := chromatic_mono_edges hEdges
  have hSet : (K : Set (Q : Set V)) = J.verts := Set.coe_toFinset _
  let e := inducedCongrIso (G := G.induce (Q : Set V)) J.verts (K : Set (Q : Set V))
    (by intro v; rw [hSet])
  have hConnK : VertexConnected ((G.induce (Q : Set V)).induce (K : Set (Q : Set V))) k :=
    (hConn.mono _ (Nat.le_succ k)).iso e
  have hVal := ColouringKind.ordinary.value_iso (flattenIso G Q K)
  have hχK : (chromaticNumberNat (G.induce (Q : Set V)) : ℝ) - 2 * k ≤
      chromaticNumberNat ((G.induce (Q : Set V)).induce (K : Set (Q : Set V))) := by
    rw [hSet]
    have hχJR : (chromaticNumberNat J.coe : ℝ) ≤
        chromaticNumberNat ((G.induce (Q : Set V)).induce J.verts) := by exact_mod_cast hχJ
    linarith
  refine ⟨flatSet Q K, flatSet_subset Q K, hConnK.iso (flattenIso G Q K), ?_⟩
  change chromaticNumberNat ((G.induce (Q : Set V)).induce (K : Set (Q : Set V))) =
    chromaticNumberNat (G.induce (flatSet Q K : Set V)) at hVal
  rw [hVal] at hχK
  exact hχK

assert_no_sorry vertexConnected_mono_edges
assert_no_sorry chromatic_mono_edges
assert_no_sorry ordinary_bound
#print axioms ordinary_bound
end HadwigerConstant.Separation
