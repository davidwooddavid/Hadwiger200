import HadwigerConstant.Linkage.FlipSides

/-! # Side-cardinality preservation by actual proper TW flips -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

lemma IsMinimum.side_disjoint_of_ne (hL : L.IsMinimum) (hbound : 5 ≤ bound)
    (i : Fin k) (hi : L.route i = none) {b c : Bool} (hbc : b ≠ c) :
    Disjoint (L.side i b) (L.side i c) := by
  have h := (hL.sides_disjoint_anticomplete hbound i hi).1
  cases b <;> cases c
  · exact (hbc rfl).elim
  · exact h
  · exact h.symm
  · exact (hbc rfl).elim

/-- A proper flip preserves both side orders. The new exterior vertex
joins the old exterior vertex's side by the proved Claim4.6 criterion. -/
theorem IsMinimum.proper_flip_side_cards (hL : L.IsMinimum) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none)
    (j : Fin k) (p : GraphPath G) (hp : L.route j = some p)
    (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft : G.Adj v (p.walk.getVert a)) (hmid : G.Adj v (p.walk.getVert (a + 1)))
    (hright : G.Adj v (p.walk.getVert (a + 2))) (b : Bool) (hvSide : v ∈ L.side i b)
    (hproper : ∃ y ∈ (L.side i b).erase v, G.Adj (p.walk.getVert (a + 1)) y) (c : Bool) :
    let K := flip hL j p hp v hv a ha hleft hright
    (K.side i c).card = (L.side i c).card := by
  let K := flip hL j p hp v hv a ha hleft hright
  let u := p.walk.getVert (a + 1)
  have hK : K.IsMinimum := flip_minimum hL j p hp v hv a ha hleft hright
  have hiK : K.route i = none := flip_unresolved hL j p hp v hv a ha hleft hright i hi
  have huSide : u ∈ K.side i b :=
    (hL.flip_sides hbound hinj horder hdegree i hi j p hp v hv a ha hleft hmid hright b).2.mpr hproper
  have hsame : (K.side i c).erase u = (L.side i c).erase v :=
    (hL.flip_sides hbound hinj horder hdegree i hi j p hp v hv a ha hleft hmid hright c).1
  by_cases hcb : c = b
  · subst c
    have hKe := Finset.card_erase_add_one huSide
    have hLe := Finset.card_erase_add_one hvSide
    have hc := congrArg Finset.card hsame
    change (K.side i b).card = (L.side i b).card
    omega
  · have huNot : u ∉ K.side i c := fun h =>
      Finset.disjoint_left.mp (hK.side_disjoint_of_ne hbound i hiK (fun h => hcb h.symm)) huSide h
    have hvNot : v ∉ L.side i c := fun h =>
      Finset.disjoint_left.mp (hL.side_disjoint_of_ne hbound i hi (fun h => hcb h.symm)) hvSide h
    rw [Finset.erase_eq_of_notMem huNot, Finset.erase_eq_of_notMem hvNot] at hsame
    exact congrArg Finset.card hsame

end HadwigerConstant.Linkage.ThomasWollan.Partial
