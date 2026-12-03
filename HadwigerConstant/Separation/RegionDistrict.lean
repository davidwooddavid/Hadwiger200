import HadwigerConstant.Separation.Deletion
import HadwigerConstant.History.FirstBatch
import HadwigerConstant.Districts.District
import HadwigerConstant.Graph.DistrictWoven

/-!
# The actual district inside a region away from its current tips

The entry hypothesis leaves more than52t colours after the tips are
removed. District extraction is applied to that actual induced graph.
The output is flattened into the original host. Its disjointness from
the footprint follows from the exact region/footprint intersection.
-/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph History
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a : ℕ}

omit [Fintype V] in
theorem region_inside_ambient (S : FootprintState V a) (H : Finset V)
    (hInter : H ∩ S.footprint = S.tips) :
    (H : Set V) ⊆ ambient S.footprint S.tips := by
  intro v hvH hvBad
  have hvF := (Finset.mem_sdiff.mp hvBad).1
  have hvW : v ∈ S.tips := by rw [← hInter]; exact Finset.mem_inter.mpr ⟨hvH, hvF⟩
  exact (Finset.mem_sdiff.mp hvBad).2 hvW

theorem district_in_region (kind : ColouringKind) (S : FootprintState V a) (H : Finset V)
    (hInter : H ∩ S.footprint = S.tips)
    (hNP : Deletion.NorinPostleStatement.{u}) (hWood : WoodExtremalStatement.{u})
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hχ : 52 * (t : ℝ) + a < kind.value (G.induce (H : Set V))) :
    ∃ J : Finset V, J ⊆ H ∧ Disjoint J S.footprint ∧ J.Nonempty ∧
      VertexConnected (G.induce (J : Set V)) ⌈(201 / 100 : ℝ) * t⌉₊ ∧
      (104 / 10 : ℝ) * t * J.card < (edgeCount (G.induce (J : Set V)) : ℝ) ∧
      (J.card : ℝ) < (t : ℝ) ^ (53 / 50 : ℝ) := by
  let Q := H \ S.tips
  let e := inducedCongrIso (G := G) {v | v ∈ (H : Set V) ∧ v ∉ S.tips} (Q : Set V)
    (by intro v; change (v ∈ H ∧ v ∉ S.tips) ↔ v ∈ Q; simp only [Q, Finset.mem_sdiff])
  have hLoss := induced_delete_loss (G := G) kind (H : Set V) S.tips
  rw [kind.value_iso e, S.tips_card] at hLoss
  have hList := kind.value_le_list (G.induce (Q : Set V))
  have hχQ : 52 * t < listChromaticNumber (G.induce (Q : Set V)) := by
    have hListR : (kind.value (G.induce (Q : Set V)) : ℝ) ≤
        listChromaticNumber (G.induce (Q : Set V)) := by exact_mod_cast hList
    exact_mod_cast (show 52 * (t : ℝ) < listChromaticNumber (G.induce (Q : Set V)) by linarith)
  obtain ⟨J₀, hJ₀, hc, he, hn, htOrder⟩ := Districts.district hNP hWood
    (G.induce (Q : Set V)) t ht (noCliqueMinor_induce G _ hno) hχQ
  let J := flatSet Q J₀
  have hJQ : J ⊆ Q := flatSet_subset Q J₀
  have hJH : J ⊆ H := hJQ.trans Finset.sdiff_subset
  have hJF : Disjoint J S.footprint := by
    apply Finset.disjoint_left.mpr
    intro v hvJ hvF
    have hvH := hJH hvJ
    have hvW : v ∈ S.tips := by rw [← hInter]; exact Finset.mem_inter.mpr ⟨hvH, hvF⟩
    exact (Finset.mem_sdiff.mp (hJQ hvJ)).2 hvW
  have eJ := flattenIso G Q J₀
  have hcJ : VertexConnected (G.induce (J : Set V)) ⌈(201 / 100 : ℝ) * t⌉₊ := hc.iso eJ
  have heJ : (104 / 10 : ℝ) * t * J.card < (edgeCount (G.induce (J : Set V)) : ℝ) := by
    simpa only [J, flatSet_card, edgeCount_iso eJ] using he
  have hnJ : (J.card : ℝ) < (t : ℝ) ^ (53 / 50 : ℝ) := by
    change ((flatSet Q J₀).card : ℝ) < _
    rw [flatSet_card]
    exact hn.trans htOrder
  exact ⟨J, hJH, hJF, flatSet_nonempty Q J₀ hJ₀, hcJ, heJ, hnJ⟩

assert_no_sorry region_inside_ambient
assert_no_sorry district_in_region
#print axioms district_in_region
end HadwigerConstant.Separation
