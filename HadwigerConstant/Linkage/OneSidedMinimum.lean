import HadwigerConstant.Linkage.ProperStepSides

/-! # The no-two-nonempty-sides case of TW Claim4.10 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

/-- The negation of the first conclusion sought in source Claim4.10. -/
def NoBothSides (G : SimpleGraph V) (ends : Fin k → Bool → V) (bound : ℕ) : Prop :=
  ¬ ∃ (K : Partial G ends bound) (i : Fin k), K.IsMinimum ∧ K.route i = none ∧
    (K.side i false).Nonempty ∧ (K.side i true).Nonempty

/-- In the global no-both-sides case, every actual T-side flip is proper.
An improper flip would create an S-side while leaving the T-side nonempty. -/
theorem NoBothSides.T_flip_proper (hNoBoth : NoBothSides G ends bound)
    (hL : L.IsMinimum) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none)
    (j : Fin k) (p : GraphPath G) (hp : L.route j = some p)
    (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hl : G.Adj v (p.walk.getVert a)) (hm : G.Adj v (p.walk.getVert (a + 1)))
    (hr : G.Adj v (p.walk.getVert (a + 2))) (hvT : v ∈ L.side i true) :
    ∃ y ∈ (L.side i true).erase v, G.Adj (p.walk.getVert (a + 1)) y := by
  by_contra hnot
  let K := flip hL j p hp v hv a ha hl hr
  let u := p.walk.getVert (a + 1)
  have hK : K.IsMinimum := flip_minimum hL j p hp v hv a ha hl hr
  have hiK : K.route i = none := flip_unresolved hL j p hp v hv a ha hl hr i hi
  have hflip := hL.flip_sides hbound hinj horder hdegree i hi j p hp v hv a ha hl hm hr true
  have huNot : u ∉ K.side i true := fun h => hnot (hflip.2.mp h)
  have hsame : K.side i true = (L.side i true).erase v := by
    have hh := hflip.1
    rw [Finset.erase_eq_of_notMem huNot] at hh
    exact hh
  have hlow : 2 * k + 3 ≤ (L.side i true).card :=
    hL.side_card_lower hbound hinj horder hdegree i hi true ⟨v, hvT⟩
  have hcard : (K.side i true).card + 1 = (L.side i true).card := by
    rw [hsame]
    exact Finset.card_erase_add_one hvT
  have hTNon : (K.side i true).Nonempty := Finset.card_pos.mp (by omega)
  have huOut : u ∉ K.vertices := by
    rw [flip_vertices]
    intro h
    rcases Finset.mem_insert.mp h with huv | huErase
    · exact hm.ne huv.symm
    · exact Finset.notMem_erase u L.vertices huErase
  have huUnion : u ∈ K.side i false ∪ K.side i true := by
    rw [hK.sides_cover hbound hinj horder hdegree i hiK]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huOut⟩
  have huS : u ∈ K.side i false := (Finset.mem_union.mp huUnion).resolve_right huNot
  exact hNoBoth ⟨K, i, hK, hiK, ⟨u, huS⟩, hTNon⟩

end HadwigerConstant.Linkage.ThomasWollan.Partial
