import HadwigerConstant.Linkage.SideClosures

/-! # Literal side-closure invariance along actual related linkages -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L K : Partial G ends bound} {i : Fin k}

lemma Related.side_closure_eq (h : Related i L K) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) (b : Bool) :
    K.sideClosure i b = L.sideClosure i b := by
  ext v
  constructor
  · intro hv
    obtain ⟨J, hKJ, hvJ⟩ := mem_sideClosure.mp hv
    exact mem_sideClosure.mpr ⟨J, h.trans hKJ, hvJ⟩
  · intro hv
    obtain ⟨J, hLJ, hvJ⟩ := mem_sideClosure.mp hv
    exact mem_sideClosure.mpr ⟨J, (h.reverse hbound hinj horder hdegree).trans hLJ, hvJ⟩

lemma side_closure_avoids_end (L : Partial G ends bound) (i j : Fin k) (b c : Bool) :
    ends j c ∉ L.sideClosure i b := by
  intro h
  obtain ⟨K, _, hK⟩ := mem_sideClosure.mp h
  exact K.side_outside i b hK (K.endpoint_mem j c)

lemma side_closure_nonempty_iff (L : Partial G ends bound) (i : Fin k)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) (b : Bool) :
    (L.sideClosure i b).Nonempty ↔ (L.side i b).Nonempty := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨K, hLK, hvK⟩ := mem_sideClosure.mp hv
    have hcard := hLK.side_cards hbound hinj horder hdegree b
    exact Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr ⟨v, hvK⟩)
  · rintro ⟨v, hv⟩
    exact ⟨v, L.side_subset_closure i b hv⟩

end HadwigerConstant.Linkage.ThomasWollan.Partial
