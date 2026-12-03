import HadwigerConstant.RootedHosts.CriticalDegree
import HadwigerConstant.RootedHosts.CriticalCriterion
import HadwigerConstant.Graph.InducedEmbeddingRestriction

/-! # The actual labelled chromatic minor supplied to protected spares -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

structure ChromaticMinorData (G : SimpleGraph V) (R : ℕ) where
  n : ℕ
  graph : SimpleGraph (Fin n)
  model : MinorModel G graph
  chromatic : chromaticNumberNat graph = R
  degree : R-1 ≤ graph.minDegree
  connectivity : VertexConnected graph ((2*R+26)/27)

/-- Every field is constructed from the actual minimal minor. The only
pending external input is the cited critical-connectivity theorem. -/
theorem exists_chromatic_minor_data (hCritical : CriticalConnectivityStatement.{u})
    (R : ℕ) (hR : 2 ≤ R) (hRG : R ≤ chromaticNumberNat G) :
    Nonempty (ChromaticMinorData G R) := by
  obtain ⟨Q, hQ⟩ := exists_chromatic_minimal_minor G R hRG
  let e := Q.graph.overFinIso (rfl : Fintype.card Q.Vertex = Fintype.card Q.Vertex)
  refine ⟨
    { n := Fintype.card Q.Vertex
      graph := Q.graph.overFin rfl
      model := Q.model.comp (MinorModel.ofInjectiveHom e.symm.toHom e.symm.injective)
      chromatic := (chromaticNumberNat_iso e).symm.trans hQ.1
      degree := ?_
      connectivity := (hCritical Q.Vertex Q.graph R hR hQ.contractionCritical).iso e }⟩
  rw [← minDegree_iso e]
  exact hQ.le_minDegree (by omega)

assert_no_sorry exists_chromatic_minor_data
#print axioms exists_chromatic_minor_data
end HadwigerConstant.RootedHosts
