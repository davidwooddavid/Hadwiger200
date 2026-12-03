import HadwigerConstant.Linkage.Sides

/-! # The exact nonempty-side order bound in TW Claim4.5 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

lemma IsMinimum.side_closed (hL : L.IsMinimum) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none) (b : Bool) (v w : V)
    (hv : v ∈ L.side i b) (hw : w ∉ L.vertices) (hadj : G.Adj v w) : w ∈ L.side i b := by
  have hcover := hL.sides_cover hbound hinj horder hdegree i hi
  have hwunion : w ∈ L.side i false ∪ L.side i true := hcover.symm ▸
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩
  have hanti := (hL.sides_disjoint_anticomplete hbound i hi).2
  cases b
  · rcases Finset.mem_union.mp hwunion with hwS | hwT
    · exact hwS
    · exact (hanti v hv w hwT hadj).elim
  · rcases Finset.mem_union.mp hwunion with hwS | hwT
    · exact (hanti w hwS v hv hadj.symm).elim
    · exact hwT

lemma IsMinimum.exterior_degree_lower (hL : L.IsMinimum) (hbound : 2 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends)) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none) (v : V) (hv : v ∉ L.vertices) :
    2 * k + 2 ≤ (G.neighborFinset v \ L.vertices).card := by
  have hinside := hL.refined_exterior_neighbor_bound hbound hinj i hi v hv
  have hsplit := L.degree_split v
  have hd := hdegree v
  omega

/-- Every residual neighbour remains in the same side, so the source's
actual side-induced minimum degree is at least2k+2. -/
theorem IsMinimum.side_degree_lower (hL : L.IsMinimum) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none) (b : Bool) (v : V) (hv : v ∈ L.side i b) :
    2 * k + 2 ≤ (G.neighborFinset v ∩ L.side i b).card := by
  have hvout := L.side_outside i b hv
  have hd := hL.exterior_degree_lower (by omega) hinj hdegree i hi v hvout
  apply hd.trans (Finset.card_le_card ?_)
  intro w hw
  obtain ⟨hwN, hwout⟩ := Finset.mem_sdiff.mp hw
  have hadj := (G.mem_neighborFinset v w).mp hwN
  exact Finset.mem_inter.mpr ⟨hwN, hL.side_closed hbound hinj horder hdegree i hi b v w hv hwout hadj⟩

/-- Full source Claim4.5, for either side under the same exact hypotheses. -/
theorem IsMinimum.side_card_lower (hL : L.IsMinimum) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none) (b : Bool) (hne : (L.side i b).Nonempty) :
    2 * k + 3 ≤ (L.side i b).card := by
  obtain ⟨v, hv⟩ := hne
  have hd := hL.side_degree_lower hbound hinj horder hdegree i hi b v hv
  have hsub : G.neighborFinset v ∩ L.side i b ⊆ (L.side i b).erase v := by
    intro w hw
    obtain ⟨hwN, hwS⟩ := Finset.mem_inter.mp hw
    have hne : w ≠ v := ((G.mem_neighborFinset v w).mp hwN).ne.symm
    exact Finset.mem_erase.mpr ⟨hne, hwS⟩
  have hcard := Finset.card_le_card hsub
  have herase := Finset.card_erase_add_one hv
  omega

end HadwigerConstant.Linkage.ThomasWollan.Partial
