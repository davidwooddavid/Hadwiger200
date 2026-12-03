import HadwigerConstant.Linkage.ProperFlip
import HadwigerConstant.Linkage.FlipInverse

/-! # Actual proper flips and their symmetric source adjacency -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V}

/-- A directional witness of the source's proper side flip. Every field
specifies actual paths/vertices. The target is the proved literal flip. -/
inductive ProperStep (i : Fin k) (b : Bool) : Partial G ends bound → Partial G ends bound → Prop
  | intro (L : Partial G ends bound) (hL : L.IsMinimum) (hi : L.route i = none)
      (j : Fin k) (p : GraphPath G) (hp : L.route j = some p)
      (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
      (hleft : G.Adj v (p.walk.getVert a)) (hmid : G.Adj v (p.walk.getVert (a + 1)))
      (hright : G.Adj v (p.walk.getVert (a + 2))) (hvSide : v ∈ L.side i b)
      (hproper : ∃ y ∈ (L.side i b).erase v, G.Adj (p.walk.getVert (a + 1)) y) :
      ProperStep i b L (flip hL j p hp v hv a ha hleft hright)

namespace ProperStep
variable {L K : Partial G ends bound} {i : Fin k} {b : Bool}

lemma source_minimum (h : ProperStep i b L K) : L.IsMinimum := by
  cases h with
  | intro hL _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hL

lemma target_minimum (h : ProperStep i b L K) : K.IsMinimum := by
  cases h with
  | intro hL hi j p hp v hv a ha hl hm hr hvS hproper => exact flip_minimum hL j p hp v hv a ha hl hr

lemma source_unresolved (h : ProperStep i b L K) : L.route i = none := by
  cases h with
  | intro hL hi _ _ _ _ _ _ _ _ _ _ _ _ => exact hi

lemma target_unresolved (h : ProperStep i b L K) : K.route i = none := by
  cases h with
  | intro hL hi j p hp v hv a ha hl hm hr hvS hproper => exact flip_unresolved hL j p hp v hv a ha hl hr i hi

lemma side_cards (h : ProperStep i b L K) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) (c : Bool) :
    (K.side i c).card = (L.side i c).card := by
  cases h with
  | intro hL hi j p hp v hv a ha hl hm hr hvS hproper =>
    exact hL.proper_flip_side_cards hbound hinj horder hdegree i hi j p hp v hv a ha hl hm hr b hvS hproper c

/-- Proper adjacency is actually symmetric, using the literal reverse
walk and the side witness preserved by Claim4.6. -/
theorem reverse (h : ProperStep i b L K) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) : ProperStep i b K L := by
  cases h with
  | intro hL hi j p hp v hv a ha hl hm hr hvS hproper =>
    let K := flip hL j p hp v hv a ha hl hr
    let q := flippedPath hL j p hp v hv a ha hl hr
    let u := p.walk.getVert (a + 1)
    have hK : K.IsMinimum := flip_minimum hL j p hp v hv a ha hl hr
    have hiK : K.route i = none := flip_unresolved hL j p hp v hv a ha hl hr i hi
    obtain ⟨hu, hq, haq, hlback, hmback, hrback, hundo⟩ := inverse_flip_exists hL j p hp v hv a ha hl hm hr
    have huS : u ∈ K.side i b := (hL.flip_sides hbound hinj horder hdegree i hi j p hp v hv a ha hl hm hr b).2.mpr hproper
    have hsame : (K.side i b).erase u = (L.side i b).erase v :=
      (hL.flip_sides hbound hinj horder hdegree i hi j p hp v hv a ha hl hm hr b).1
    have hbackproper : ∃ y ∈ (K.side i b).erase u, G.Adj (q.walk.getVert (a + 1)) y := by
      obtain ⟨y, hyF, hvy, hyv⟩ := hL.own_first_neighbor_avoiding hbound hinj horder hdegree i hi b v hvS v
      have hyS : y ∈ L.side i b := L.firstNeighbors_subset_side i b hyF
      refine ⟨y, ?_, ?_⟩
      · rw [hsame]
        exact Finset.mem_erase.mpr ⟨hyv, hyS⟩
      · rw [flippedPath_getVert, if_pos rfl]
        exact hvy
    have hstep := ProperStep.intro K hK hiK j q hq u hu a haq hlback hmback hrback huS hbackproper
    rw [hundo] at hstep
    exact hstep

end ProperStep
end HadwigerConstant.Linkage.ThomasWollan.Partial
