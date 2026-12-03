import HadwigerConstant.ReedSeymour.Eggs

/-!
# A connected bipartite piece is an actual weighted egg

This is the heavier-bipartition step near the end of Reed--Seymour
Section2. The two colour classes are lifted back to the original graph,
with all containment and stability statements explicit.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical BigOperators
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem isEgg_of_colorable_two (w : V → ℝ) (X : Finset V)
    (hX : (G.induce (X : Set V)).Connected)
    (hB : (G.induce (X : Set V)).Colorable 2) : IsEgg G w X := by
  obtain ⟨c⟩ := hB
  let A := X.attach.filter (fun v => c ⟨v.val, v.property⟩ = 0)
  let A0 := A.image (fun v => v.val)
  let A1 := X \ A0
  have hA0 : A0 ⊆ X := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact x.property
  have hA1 : A1 ⊆ X := Finset.sdiff_subset
  have hzero (v : V) (hv : v ∈ X) : v ∈ A0 ↔ c ⟨v, hv⟩ = 0 := by
    constructor
    · intro h
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
      have hc := (Finset.mem_filter.mp hx).2
      simpa only [he] using hc
    · intro h
      exact Finset.mem_image.mpr ⟨⟨v, hv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, rfl⟩
  have hstable0 : G.IsIndepSet (A0 : Set V) := by
    intro x hx y hy _ hxy
    exact c.valid (show (G.induce (X : Set V)).Adj ⟨x, hA0 hx⟩ ⟨y, hA0 hy⟩ from hxy)
      ((hzero x (hA0 hx)).mp hx |>.trans ((hzero y (hA0 hy)).mp hy).symm)
  have hone (v : V) (hv : v ∈ A1) : c ⟨v, hA1 hv⟩ = 1 := by
    have hz := mt (hzero v (hA1 hv)).mpr (Finset.mem_sdiff.mp hv).2
    apply Fin.ext
    have hb := (c ⟨v, hA1 hv⟩).isLt
    have hne : (c ⟨v, hA1 hv⟩).val ≠ 0 := by
      intro he
      apply hz
      exact Fin.ext he
    change (c ⟨v, hA1 hv⟩).val = 1
    omega
  have hstable1 : G.IsIndepSet (A1 : Set V) := by
    intro x hx y hy _ hxy
    exact c.valid (show (G.induce (X : Set V)).Adj ⟨x, hA1 hx⟩ ⟨y, hA1 hy⟩ from hxy)
      ((hone x hx).trans (hone y hy).symm)
  have hsum : vertexWeight w A0 + vertexWeight w A1 = vertexWeight w X := by
    have h := Finset.sum_sdiff hA0 (f := w)
    change (∑ v ∈ A0, w v) + (∑ v ∈ X \ A0, w v) = ∑ v ∈ X, w v
    linarith
  refine ⟨hX, ?_⟩
  by_cases hle : vertexWeight w A0 ≤ vertexWeight w A1
  · exact ⟨A1, hA1, hstable1, by linarith⟩
  · exact ⟨A0, hA0, hstable0, by linarith⟩

end HadwigerConstant.ReedSeymour
