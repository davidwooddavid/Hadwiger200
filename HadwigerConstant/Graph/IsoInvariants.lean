import HadwigerConstant.Graph.SetContractionSingleton
import HadwigerConstant.Graph.VertexConnectivity

/-! # Isomorphism transport of the numerical and connectivity invariants -/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

lemma density_iso (e : G ≃g H) : density G = density H := by
  unfold density
  rw [edgeCount_iso e, Fintype.card_congr e.toEquiv]

lemma degree_iso [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (x : V) : G.degree x = H.degree (e x) := by
  have hc := Fintype.card_congr (e.mapNeighborSet x)
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using hc

lemma minDegree_iso [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) : G.minDegree = H.minDegree := by
  cases isEmpty_or_nonempty V
  · letI : IsEmpty W := Function.isEmpty e.symm
    simp
  · letI : Nonempty W := Nonempty.map e inferInstance
    apply le_antisymm
    · obtain ⟨w, hw⟩ := H.exists_minimal_degree_vertex
      have hd := G.minDegree_le_degree (e.symm w)
      rw [degree_iso e, e.apply_symm_apply, ← hw] at hd
      exact hd
    · obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
      have hd := H.minDegree_le_degree (e x)
      rw [← degree_iso e, ← hx] at hd
      exact hd

lemma VertexConnected.iso {k : ℕ} (hG : VertexConnected G k) (e : G ≃g H) :
    VertexConnected H k := by
  refine ⟨by rw [← Fintype.card_congr e.toEquiv]; exact hG.1, ?_⟩
  intro Z hZ
  let D := Z.preimage e e.injective.injOn
  have hD : D.card = Z.card := by
    have himage : D.image e = Z := by
      ext y
      simp only [Finset.mem_image, D, Finset.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy; exact ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩
    have hc := Finset.card_image_of_injective D e.injective
    rw [himage] at hc
    exact hc.symm
  have hc := hG.2 D (by omega)
  have hb : Set.BijOn e {x : V | x ∉ D} {y : W | y ∉ Z} := by
    refine ⟨?_, e.injective.injOn, ?_⟩
    · intro x hx
      simpa only [D, Finset.mem_preimage, Set.mem_setOf_eq] using hx
    · intro y hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simpa only [D, Finset.mem_preimage, e.apply_symm_apply, Set.mem_setOf_eq] using hy
  exact (e.induce hb).connected_iff.mp hc

end HadwigerConstant.Graph
