import HadwigerConstant.Linkage.OneSidedClosure
import HadwigerConstant.Linkage.ReverseOptimal
import HadwigerConstant.Linkage.InitialPartial

/-! # Full source Claim4.10 with actual initial sides and orientation -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

/-- In the global no-two-sides case, the source's actual closure
construction gives a linked induced subgraph. Every setup and reversal
step is proved. The exact cited external degree criterion is explicit. -/
theorem NoBothSides.exists_linked_induced (hNoBoth : NoBothSides G ends bound)
    (hL : L.IsMinimum) (hcriterion : DegreeLinkedStatement.{u}) (hk : 2 ≤ k)
    (hupper : bound ≤ 5) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (hbad : ¬ Nonempty (Graph.Linkage G ends)) :
    ∃ A : Finset V, Linked (G.induce (A : Set V)) k := by
  obtain ⟨i, hi⟩ := L.exists_unresolved hbad
  obtain ⟨v, hv⟩ := L.exterior_exists hupper hinj hdegree i hi hbad
  have hvSides : v ∈ L.side i false ∪ L.side i true := by
    rw [hL.sides_cover hbound hinj horder hdegree i hi]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
  rcases Finset.mem_union.mp hvSides with hvS | hvT
  · have hT : L.side i true = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun w hw =>
      hNoBoth ⟨L, i, hL, hi, ⟨v, hvS⟩, ⟨w, hw⟩⟩)
    let ends' : Fin k → Bool → V := fun j b => ends j (!b)
    let K := L.reverseWith ends' (fun _ => rfl) (fun _ => rfl)
    have hK : K.IsMinimum := hL.reverseWith ends' (fun _ => rfl) (fun _ => rfl)
    have hiK : K.route i = none := reverseWith_unresolved L ends' _ _ i hi
    have hNoBothK : NoBothSides G ends' bound := hNoBoth.reverseWith ends' (fun _ => rfl) (fun _ => rfl)
    have hKS : K.side i false = ∅ := by rw [reverseWith_side]; exact hT
    have hKT : (K.side i true).Nonempty := by rw [reverseWith_side]; exact ⟨v, hvS⟩
    exact ⟨K.sideClosure i true, hNoBothK.linked_T_closure hK hiK hcriterion hk hupper hbound
      (reversed_ends_injective hinj) horder hdegree hKS hKT⟩
  · have hS : L.side i false = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun w hw =>
      hNoBoth ⟨L, i, hL, hi, ⟨w, hw⟩, ⟨v, hvT⟩⟩)
    exact ⟨L.sideClosure i true, hNoBoth.linked_T_closure hL hi hcriterion hk hupper hbound
      hinj horder hdegree hS ⟨v, hvT⟩⟩

end HadwigerConstant.Linkage.ThomasWollan.Partial
