import HadwigerConstant.Linkage.OppositeFlip
import HadwigerConstant.Combinatorics.RelationSorting

/-! # The disjoint anticomplete side closures in TW Claim4.9 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L K : Partial G ends bound} {i : Fin k}

lemma proper_chain_opposite_side_eq {b c : Bool}
    (h : Relation.ReflTransGen (ProperStep i b) L K) (hcb : c ≠ b)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    K.side i c = L.side i c := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    exact (hstep.opposite_side_eq hbound hinj horder hdegree c hcb).trans ih

/-- The source closure is a literal union over all actual related partial
linkages. The finite ambient vertex set makes this a finite set. -/
noncomputable def sideClosure (L : Partial G ends bound) (i : Fin k) (b : Bool) : Finset V :=
  Finset.univ.filter (fun v => ∃ K : Partial G ends bound, Related i L K ∧ v ∈ K.side i b)

lemma mem_sideClosure {v : V} {b : Bool} : v ∈ L.sideClosure i b ↔
    ∃ K : Partial G ends bound, Related i L K ∧ v ∈ K.side i b := by
  simp only [sideClosure, Finset.mem_filter, Finset.mem_univ, true_and]

lemma side_subset_closure (L : Partial G ends bound) (i : Fin k) (b : Bool) :
    L.side i b ⊆ L.sideClosure i b := by
  intro v hv
  exact mem_sideClosure.mpr ⟨L, Related.refl, hv⟩

/-- Reordering the two kinds of actual flips puts any two opposite-side
closure witnesses into one common minimal partial linkage. -/
theorem IsMinimum.opposite_closure_joint_witness (hL : L.IsMinimum) (hi : L.route i = none)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    {u v : V} (hu : u ∈ L.sideClosure i false) (hv : v ∈ L.sideClosure i true) :
    ∃ M : Partial G ends bound, M.IsMinimum ∧ M.route i = none ∧
      u ∈ M.side i false ∧ v ∈ M.side i true := by
  obtain ⟨A, hLA, huA⟩ := mem_sideClosure.mp hu
  obtain ⟨B, hLB, hvB⟩ := mem_sideClosure.mp hv
  have hAB : Related i A B := (hLA.reverse hbound hinj horder hdegree).trans hLB
  have hcomm {X Y Z : Partial G ends bound}
      (hXY : ProperStep i false X Y) (hYZ : ProperStep i true Y Z) :
      ∃ W, ProperStep i true X W ∧ ProperStep i false W Z :=
    hXY.opposite_diamond hYZ (by decide : true ≠ false) hbound hinj horder hdegree
  obtain ⟨M, hAM, hMB⟩ := Combinatorics.sort_two_relations hcomm hAB
  have hMfalse : M.side i false = A.side i false :=
    proper_chain_opposite_side_eq hAM Bool.false_ne_true hbound hinj horder hdegree
  have hBtrue : B.side i true = M.side i true :=
    proper_chain_opposite_side_eq hMB (by decide : true ≠ false) hbound hinj horder hdegree
  have hAMrelated : Related i A M := Relation.ReflTransGen.mono (fun _ _ h => Or.inr h) A M hAM
  refine ⟨M, hAMrelated.target_minimum (hLA.target_minimum hL),
    hAMrelated.target_unresolved (hLA.target_unresolved hi), ?_, ?_⟩
  · exact hMfalse.symm ▸ huA
  · exact hBtrue ▸ hvB

/-- Full TW Claim4.9, including literal disjointness of the closures. -/
theorem IsMinimum.side_closures_disjoint_anticomplete (hL : L.IsMinimum) (hi : L.route i = none)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    Disjoint (L.sideClosure i false) (L.sideClosure i true) ∧
      ∀ u ∈ L.sideClosure i false, ∀ v ∈ L.sideClosure i true, ¬ G.Adj u v := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro v hvS hvT
    obtain ⟨M, hM, hiM, hvS, hvT⟩ :=
      hL.opposite_closure_joint_witness hi hbound hinj horder hdegree hvS hvT
    exact Finset.disjoint_left.mp (hM.sides_disjoint_anticomplete hbound i hiM).1 hvS hvT
  · intro u hu v hv
    obtain ⟨M, hM, hiM, hu, hv⟩ :=
      hL.opposite_closure_joint_witness hi hbound hinj horder hdegree hu hv
    exact (hM.sides_disjoint_anticomplete hbound i hiM).2 u hu v hv

end HadwigerConstant.Linkage.ThomasWollan.Partial
