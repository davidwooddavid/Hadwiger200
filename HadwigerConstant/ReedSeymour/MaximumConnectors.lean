import HadwigerConstant.ReedSeymour.AbsorptionEggs
import HadwigerConstant.ReedSeymour.OddPathEgg

/-! # Even connectors in an actual maximum-support decomposition -/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

abbrev NeighbourPart (P : VertexPartition V) (X : Finset V) :=
  {Y : P.parts // Y.val ≠ X ∧ PartsTouch G X Y.val}

noncomputable def neighbourContacts (P : VertexPartition V) (X : Finset V)
    (Y : NeighbourPart (G := G) P X) : Finset V := neighbourContact G X Y.val.val

/-- Source Section2 Claim(1), with the actual maximal-support choice.
An odd connector gives the literal larger egg decomposition by absorption. -/
theorem maximum_egg_even_connectors (w : V → ℝ) (P : VertexPartition V)
    (hP : EggDecomposition G w P)
    (hmax : ∀ Q : VertexPartition V, EggDecomposition G w Q →
      (eggSupport G w Q).card ≤ (eggSupport G w P).card)
    {X : Finset V} (hX : X ∈ P.parts) (hXegg : ¬ IsEgg G w X) :
    EvenConnectors G X (neighbourContacts (G := G) P X) := by
  intro i j _ p hp
  by_contra hEven
  have hOdd := Nat.not_even_iff_odd.mp hEven
  have hAi := (nonEgg_neighbours w P hP hX hXegg).1 i.val.val i.val.property
    i.property.1 i.property.2
  have hAj := (nonEgg_neighbours w P hP hX hXegg).1 j.val.val j.val.property
    j.property.1 j.property.2
  have hXAi : Disjoint X i.val.val := P.disjoint hX i.val.property i.property.1.symm
  have hXAj : Disjoint X j.val.val := P.disjoint hX j.val.property j.property.1.symm
  have hWithin : pathVertexSet p ⊆ X := by
    intro v hv
    exact hp.within (List.mem_toFinset.mp hv)
  have hNonempty : (pathVertexSet p).Nonempty :=
    ⟨p.start, List.mem_toFinset.mpr p.walk.start_mem_support⟩
  have h := odd_induced_path_absorption w hAi hAj hXAi hXAj p hp hOdd
  rcases h with hi | hj
  · exact maximum_egg_no_absorption w P hP hmax hX hXegg i.val.property
      i.property.1 i.property.2 hWithin hNonempty hi
  · exact maximum_egg_no_absorption w P hP hmax hX hXegg j.val.property
      j.property.1 j.property.2 hWithin hNonempty hj

end HadwigerConstant.ReedSeymour
