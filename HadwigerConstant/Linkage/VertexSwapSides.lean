import HadwigerConstant.Linkage.SideRobustness

/-! # The exact side identities under an actual one-vertex linkage swap -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L K : Partial G ends bound}

lemma IsMinimum.side_survives_swap (hL : L.IsMinimum) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none) (u v : V) (hu : u ∈ L.vertices) (_hv : v ∉ L.vertices)
    (hsets : K.vertices = insert v (L.vertices.erase u)) (b : Bool) :
    (L.side i b).erase v ⊆ (K.side i b).erase u := by
  intro x hx
  obtain ⟨hxv, hxS⟩ := Finset.mem_erase.mp hx
  have hxout := L.side_outside i b hxS
  have hxu : x ≠ u := fun h => hxout (h ▸ hu)
  have hxK : x ∉ K.vertices := by
    rw [hsets]
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hxv h
    · exact hxout (Finset.mem_of_mem_erase h)
  obtain ⟨y, hyF, hxy, hyv⟩ := hL.own_first_neighbor_avoiding hbound hinj horder hdegree i hi b x hxS v
  have hyout := (Finset.mem_sdiff.mp hyF).2
  have hyK : y ∉ K.vertices := by
    rw [hsets]
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hyv h
    · exact hyout (Finset.mem_of_mem_erase h)
  have hyF' : y ∈ K.firstNeighbors i b := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hyF).1, hyK⟩
  have hxS' : x ∈ K.side i b := (K.mem_side i b x).mpr ⟨hxK, Or.inr ⟨y, hyF', hxy.symm⟩⟩
  exact Finset.mem_erase.mpr ⟨hxu, hxS'⟩

/-- The first two equalities of TW Claim4.6. Both sides retain every
vertex except the literal removed/inserted vertices. -/
theorem sides_swap_identity (hL : L.IsMinimum) (hK : K.IsMinimum) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none) (hiK : K.route i = none)
    (u v : V) (hu : u ∈ L.vertices) (hv : v ∉ L.vertices)
    (hsets : K.vertices = insert v (L.vertices.erase u)) (b : Bool) :
    (K.side i b).erase u = (L.side i b).erase v := by
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  have hvK : v ∈ K.vertices := by rw [hsets]; exact Finset.mem_insert_self _ _
  have huK : u ∉ K.vertices := by
    rw [hsets]
    simp [huv]
  have hinverse : L.vertices = insert u (K.vertices.erase v) := by
    rw [hsets]
    have hvE : v ∉ L.vertices.erase u := fun h => hv (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert hvE, Finset.insert_erase hu]
  exact Finset.Subset.antisymm
    (hK.side_survives_swap hbound hinj horder hdegree i hiK v u hvK huK hinverse b)
    (hL.side_survives_swap hbound hinj horder hdegree i hi u v hu hv hsets b)

/-- The final membership assertions of TW Claim4.6. The new exterior
vertex belongs to a side exactly when it has an actual neighbour in the
old side after deleting the old exterior vertex. -/
theorem side_swap_membership (hL : L.IsMinimum) (hK : K.IsMinimum) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none) (hiK : K.route i = none)
    (u v : V) (hu : u ∈ L.vertices) (hv : v ∉ L.vertices)
    (hsets : K.vertices = insert v (L.vertices.erase u)) (b : Bool) :
    u ∈ K.side i b ↔ ∃ y ∈ (L.side i b).erase v, G.Adj u y := by
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  have huK : u ∉ K.vertices := by
    rw [hsets]
    simp [huv]
  have hside := sides_swap_identity hL hK hbound hinj horder hdegree i hi hiK u v hu hv hsets b
  constructor
  · intro huS
    obtain ⟨y, hyF, huy, hyu⟩ := hK.own_first_neighbor_avoiding hbound hinj horder hdegree i hiK b u huS u
    have hyS : y ∈ K.side i b := K.firstNeighbors_subset_side i b hyF
    refine ⟨y, ?_, huy⟩
    rw [← hside]
    exact Finset.mem_erase.mpr ⟨hyu, hyS⟩
  · rintro ⟨y, hy, huy⟩
    have hyS : y ∈ K.side i b := Finset.mem_of_mem_erase (hside.symm ▸ hy)
    exact hK.side_closed hbound hinj horder hdegree i hiK b y u hyS huK huy.symm

end HadwigerConstant.Linkage.ThomasWollan.Partial
