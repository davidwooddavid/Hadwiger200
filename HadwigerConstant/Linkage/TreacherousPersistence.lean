import HadwigerConstant.Linkage.FlipBlockTransport
import HadwigerConstant.Linkage.ModuloRelated

/-! # Treacherous vertices survive actual flips avoiding their owner -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound} {i : Fin k}

/-- The one-flip assertion in TW Claim4.16, including the actual retained
three-vertex path block and uniqueness of its T-side neighbour. -/
theorem Treacherous.after_flip (hL : L.IsOptimal i)
    (hsmall : (L.side i false).card ≤ (L.side i true).card)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    {u v : V} (htr : L.Treacherous i u v)
    (l : Fin k) (q : GraphPath G) (hq : L.route l = some q)
    (w : V) (hw : w ∉ L.vertices) (hwv : w ≠ v)
    (d : ℕ) (hd : d + 2 ≤ q.length) (hql : G.Adj w (q.walk.getVert d))
    (hqm : G.Adj w (q.walk.getVert (d + 1))) (hqr : G.Adj w (q.walk.getVert (d + 2))) :
    (flip hL.minimum l q hq w hw d hd hql hqr).Treacherous i u v := by
  have hwSide : w ∈ L.side i false ∪ L.side i true := by
    rw [hL.minimum.sides_cover hbound hinj horder hdegree i hL.unresolved]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩
  have havoid := hL.treacherous_not_in_other_base hsmall hbound hinj horder hdegree htr w hw hwSide hwv l q hq d hd hql hqm hqr
  obtain ⟨j, p, hp, a, ha, hu, hvT, hvu, hvl, hvr, huniq⟩ := htr
  let K := flip hL.minimum l q hq w hw d hd hql hqr
  have hK : K.IsMinimum := flip_minimum hL.minimum l q hq w hw d hd hql hqr
  have hiK : K.route i = none := flip_unresolved hL.minimum l q hq w hw d hd hql hqr i hL.unresolved
  obtain ⟨r, hrK, hlen, hblock⟩ := block_after_flip hL.minimum j p hp a l q hq w hw d hd hql hqr (hu ▸ havoid)
  have hrl : r.walk.getVert a = p.walk.getVert a := hblock a (by omega) (by omega)
  have hrm : r.walk.getVert (a + 1) = p.walk.getVert (a + 1) := hblock (a + 1) (by omega) (by omega)
  have hrr : r.walk.getVert (a + 2) = p.walk.getVert (a + 2) := hblock (a + 2) (by omega) (by omega)
  have har : a + 2 ≤ r.length := by omega
  have hur : u = r.walk.getVert (a + 1) := hu.trans hrm.symm
  have hvlr : G.Adj v (r.walk.getVert a) := hrl.symm ▸ hvl
  have hvrr : G.Adj v (r.walk.getVert (a + 2)) := hrr.symm ▸ hvr
  have hvmr : G.Adj v (r.walk.getVert (a + 1)) := hur ▸ hvu
  have hsame := (hL.minimum.flip_sides hbound hinj horder hdegree i hL.unresolved l q hq w hw d hd hql hqm hqr true).1
  have hvTK : v ∈ K.side i true := Finset.mem_of_mem_erase
    (hsame.symm ▸ Finset.mem_erase.mpr ⟨fun he => hwv he.symm, hvT⟩)
  have hvOut : v ∉ K.vertices := K.side_outside i true hvTK
  refine ⟨j, r, hrK, a, har, hur, hvTK, hvu, hvlr, hvrr, ?_⟩
  intro z hzT huz
  by_contra hzv
  have hproper : ∃ y ∈ (K.side i true).erase v, G.Adj (r.walk.getVert (a + 1)) y :=
    ⟨z, Finset.mem_erase.mpr ⟨hzv, hzT⟩, hur ▸ huz⟩
  let M := flip hK j r hrK v hvOut a har hvlr hvrr
  have hM : M.IsMinimum := flip_minimum hK j r hrK v hvOut a har hvlr hvrr
  have hiM : M.route i = none := flip_unresolved hK j r hrK v hvOut a har hvlr hvrr i hiK
  have huTM : u ∈ M.side i true := hur.symm ▸
    (hK.flip_sides hbound hinj horder hdegree i hiK j r hrK v hvOut a har hvlr hvmr hvrr true).2.mpr hproper
  have hmany := hM.own_first_neighbors_many hbound hinj horder hdegree i hiM true u huTM
  have hsetsK : K.vertices = insert w (L.vertices.erase (q.walk.getVert (d + 1))) :=
    flip_vertices hL.minimum l q hq w hw d hd hql hqr
  have hsetsM : M.vertices = insert v (K.vertices.erase u) := by
    have hh := flip_vertices hK j r hrK v hvOut a har hvlr hvrr
    rw [← hur] at hh
    exact hh
  have hsub : G.neighborFinset u ∩ M.firstNeighbors i true ⊆
      ({v, q.walk.getVert (d + 1), u} : Finset V) := by
    intro x hx
    obtain ⟨hxN, hxF⟩ := Finset.mem_inter.mp hx
    obtain ⟨hxEnd, hxOutM⟩ := Finset.mem_sdiff.mp hxF
    have hux : G.Adj u x := (G.mem_neighborFinset _ _).mp hxN
    by_cases hxL : x ∈ L.vertices
    · by_cases hxu : x = u
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Or.inr hxu)
      · by_cases hxD : x = q.walk.getVert (d + 1)
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inl hxD)
        · exfalso
          apply hxOutM
          rw [hsetsM]
          apply Finset.mem_insert_of_mem
          refine Finset.mem_erase.mpr ⟨hxu, ?_⟩
          rw [hsetsK]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxD, hxL⟩)
    · have hxOldF : x ∈ L.firstNeighbors i true := Finset.mem_sdiff.mpr ⟨hxEnd, hxL⟩
      have hxOldT : x ∈ L.side i true := L.firstNeighbors_subset_side i true hxOldF
      have hxv : x = v := huniq x hxOldT hux
      exact Finset.mem_insert.mpr (Or.inl hxv)
  have hcard := Finset.card_le_card hsub
  have hthree : ({v, q.walk.getVert (d + 1), u} : Finset V).card ≤ 3 := by
    have h1 := Finset.card_insert_le v ({q.walk.getVert (d + 1), u} : Finset V)
    have h2 := Finset.card_insert_le (q.walk.getVert (d + 1)) ({u} : Finset V)
    simp only [Finset.card_singleton] at h2
    omega
  omega

end HadwigerConstant.Linkage.ThomasWollan.Partial
