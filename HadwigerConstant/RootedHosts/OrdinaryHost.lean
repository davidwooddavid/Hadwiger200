import HadwigerConstant.RootedHosts.ChromaticMinorData
import HadwigerConstant.RootedHosts.OrdinaryHostQuotient
import HadwigerConstant.RootedHosts.OrdinaryHostParameters
import HadwigerConstant.RootedHosts.CoreExtension

/-!
# The actual rooted ordinary host of paper10.2

The output graph contracts the actual protected branches and keeps all
interbranch edges. The retained original input indices give a spanning
subgraph of its spare core, with exact deletion loss floor(3a/2).
The only pending external input is the named critical-connectivity theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : ℕ}

/-- Finite labels keep the original roots as the first a branches.
`rooted` records their actual original vertices, so subsequent models
rooted at the first a vertices lift with exactly those root names. -/
structure LabelledOrdinaryHost (G : SimpleGraph V) (roots : Fin a → V) (R : ℕ) where
  spareCount : ℕ
  graph : SimpleGraph (Fin a ⊕ Fin spareCount)
  model : MinorModel G graph
  rooted : ∀ i, roots i ∈ model.branch (.inl i)
  connectivity : VertexConnected graph (4*a)
  chromatic : R-3*a/2 ≤ chromaticNumberNat graph

/-- Paper Lemma `root:ordinary-host` (10.2), represented by its actual
rooted model and a graph with finite root/spare labels. -/
theorem ordinary_host (hCritical : CriticalConnectivityStatement.{u}) (ha : 2 ≤ a)
    (hG : VertexConnected G a) (hR : 75*a ≤ chromaticNumberNat G)
    (roots : Fin a → V) (hRoots : Function.Injective roots) :
    Nonempty (LabelledOrdinaryHost G roots (chromaticNumberNat G)) := by
  let R := chromaticNumberNat G
  have hR2 : 2 ≤ R := by omega
  obtain ⟨Q⟩ := exists_chromatic_minor_data hCritical R hR2 (Nat.le_refl _)
  have hn : 0 < Q.n := by have h := Q.connectivity.1; simpa only [Fintype.card_fin] using (Nat.zero_le _).trans_lt h
  letI : Nonempty (Fin Q.n) := ⟨⟨0, hn⟩⟩
  have hδn : Q.graph.minDegree < Q.n := by simpa only [Fintype.card_fin] using Q.graph.minDegree_lt_card
  obtain ⟨hΔ, hEntry, hPq, hCoreMargin, hRootMargin, _hCoreOrder⟩ :=
    ordinary_host_margins ha hR Q.degree hδn
  obtain ⟨D⟩ := protected_spares (modelInputs Q.model roots) hRoots ha hΔ hEntry
    (modelInputs_hypotheses Q.model hG hRoots)
  have hLoss : Q.n-(Q.n-3*a/2) = 3*a/2 := by omega
  have hLossBound : Fintype.card (Fin Q.n)-Fintype.card (Fin (Q.n-3*a/2)) ≤ (2*R+26)/27 := by
    simpa only [Fintype.card_fin, hLoss] using hPq
  have hRetained := Q.connectivity.comap_embedding D.source hLossBound
  have hRetained' : VertexConnected (Q.graph.comap D.source) ((2*R+26)/27-3*a/2) := by
    simpa only [Fintype.card_fin, hLoss] using hRetained
  have hSpanning := spare_core_contains_original_edges Q.model D
  have hCore : VertexConnected (D.hostGraph.comap Sum.inr) (4*a) :=
    (hRetained'.mono _ hCoreMargin).mono_edges hSpanning
  have hRoot : ∀ i : Fin a, 4*a ≤ (Finset.univ.filter fun h : Fin (Q.n-3*a/2) =>
      D.hostGraph.Adj (.inl i) (.inr h)).card :=
    fun i => hRootMargin.trans (D.root_degree_in_core i)
  have hColourRetained := chromatic_comap_embedding_lower Q.graph D.source
  have hColourRetained' : R-3*a/2 ≤ chromaticNumberNat (Q.graph.comap D.source) := by
    simpa only [Fintype.card_fin, hLoss, Q.chromatic] using hColourRetained
  have hColourCore : R-3*a/2 ≤ chromaticNumberNat (D.hostGraph.comap Sum.inr) :=
    hColourRetained'.trans (chromaticNumberNat_mono_edges hSpanning)
  exact ⟨
    { spareCount := Q.n-3*a/2
      graph := D.hostGraph
      model := D.hostModel
      rooted := D.hostModel_rooted
      connectivity := connected_of_spare_core hCore hRoot
      chromatic := hColourCore.trans chromatic_spare_core_le }⟩

assert_no_sorry ordinary_host
#print axioms ordinary_host
end HadwigerConstant.RootedHosts
