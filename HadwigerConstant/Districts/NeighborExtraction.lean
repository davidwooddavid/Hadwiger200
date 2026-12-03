import HadwigerConstant.Districts.LightBoundary
import HadwigerConstant.Districts.OriginalSetOperations
import HadwigerConstant.Graph.ContractionNeighborhood

/-!
# The actual small dense original-neighbour graph at a terminal state

The maximum light connected set has an original boundary. Every such
boundary extension fails its exact contraction-loss inequality. The
proved graph contraction count forces degree greater than at-1 in the
original-neighbour set. Its order is below Q by the degree-weight bound.
Recovering original names gives an actual induced subgraph of the
original graph, not an assumed dense graph or a surrogate model.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace HadwigerConstant.Districts.Weighted.LightSet

open Graph
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {S : State G} {a t Q : ℝ}

private lemma insert_classical {W : Type*} [DecidableEq W] (v : W) (A : Finset W) :
    insert v A = @insert W (Finset W) (@Finset.instInsert W (Classical.decEq W)) v A := by
  ext x
  simp

private lemma inter_classical {W : Type*} [DecidableEq W] (A B : Finset W) :
    A ∩ B = @Inter.inter (Finset W) (@Finset.instInter W (Classical.decEq W)) A B := by
  ext x
  simp

private lemma sdiff_classical {W : Type*} [DecidableEq W] (A B : Finset W) :
    A \ B = @SDiff.sdiff (Finset W) (@Finset.instSDiff W (Classical.decEq W)) A B := by
  ext x
  simp

/-- The full last-paragraph extraction from a genuinely terminal nonempty
original set, including the actual minimum degree and original graph. -/
theorem extracted_neighbor_graph (U : LightSet S a t Q) (hmax : U.IsMaximum)
    (hS : Terminal a t Q S) (ha : 1 < a) (ht : 0 < t) (hQ : Q < a * (a - 1) * t ^ 2) :
    ∃ F : Finset V, F.Nonempty ∧ (F.card : ℝ) < Q ∧
      a * t - 1 < ((G.induce (F : Set V)).minDegree : ℝ) := by
  let B := S.originalSet U.vertices
  let X := S.contractedSet
  let R := externalNeighborhood S.graph B \ X
  have ha0 : 0 < a := by linarith
  have hRnonempty : R.Nonempty := by
    obtain ⟨z, hzO, hzU, u, hu, huz⟩ := U.has_original_extension hS ha ht hQ
    let zO : S.originals := ⟨z, hzO⟩
    let uO : S.originals := ⟨u, U.subset hu⟩
    have hzB : Sum.inr zO ∉ B := fun h => hzU ((S.inr_mem_originalSet U.vertices zO).mp h)
    have huB : Sum.inr uO ∈ B := (S.inr_mem_originalSet U.vertices uO).mpr hu
    have hzExt : Sum.inr zO ∈ externalNeighborhood S.graph B :=
      (mem_externalNeighborhood B _).mpr ⟨hzB, Sum.inr uO, huB, (S.original_adj uO zO).mpr huz⟩
    exact ⟨Sum.inr zO, Finset.mem_sdiff.mpr ⟨hzExt, S.inr_not_mem_contractedSet zO⟩⟩
  have hRcard : (R.card : ℝ) < Q := by
    have hs : R.card ≤ (externalNeighborhood S.graph B).card := Finset.card_le_card Finset.sdiff_subset
    have hs' : (R.card : ℝ) ≤ (externalNeighborhood S.graph B).card := by exact_mod_cast hs
    exact (hs'.trans (externalNeighborhood_weight B)).trans_lt U.light
  have hUbound : setContractionLoss S.graph B ≤ a * t * ((B.card : ℝ) - 1) + degreeWeight S.graph B / a := by
    dsimp only [B]
    rw [← S.contractionCost_eq_loss U.vertices U.nonempty U.subset U.connected,
      S.originalSet_card U.vertices U.subset]
    exact U.loss
  have hRdegree (q : S.Vertex) (hq : q ∈ R) :
      a * t - 1 < ((S.graph.neighborFinset q ∩ R).card : ℝ) := by
    cases q with
    | inl A => exact ((Finset.mem_sdiff.mp hq).2 (S.inl_mem_contractedSet A)).elim
    | inr z =>
      have hExt := (mem_externalNeighborhood B (Sum.inr z)).mp (Finset.mem_sdiff.mp hq).1
      have hzU : z.val ∉ U.vertices := fun h => hExt.1 ((S.inr_mem_originalSet U.vertices z).mpr h)
      have hadj : ∃ u ∈ U.vertices, G.Adj u z.val := by
        obtain ⟨u, huB, huz⟩ := hExt.2
        cases u with
        | inl A => exact (S.inl_not_mem_originalSet U.vertices A huB).elim
        | inr u => exact ⟨u.val, (S.inr_mem_originalSet U.vertices u).mp huB, (S.original_adj u z).mp huz⟩
      have hsub : insert z.val U.vertices ⊆ S.originals :=
        Finset.insert_subset_iff.mpr ⟨z.property, U.subset⟩
      have hconn := U.insert_connected z.val hadj
      have hfail := U.extension_loss_fails hmax hS z.val hzU hsub hconn
      rw [S.contractionCost_eq_loss _ (Finset.insert_nonempty _ _) hsub hconn,
        S.originalSet_insert U.vertices z] at hfail
      have hcard : (insert (Sum.inr z) B).card = (insert z.val U.vertices).card := by
        have hc := S.originalSet_card (insert z.val U.vertices) hsub
        rwa [S.originalSet_insert U.vertices z] at hc
      rw [← hcard] at hfail
      let zB : {q : S.Vertex // q ∉ B} := ⟨Sum.inr z, hExt.1⟩
      have haz : (contractSet S.graph B).Adj none (some zB) := hExt.2
      have hX : ((S.graph.neighborFinset (Sum.inr z) ∩ X).card : ℝ) <
          (S.graph.degree (Sum.inr z) : ℝ) / a := by
        dsimp only [X]
        rw [S.contracted_neighbor_card z]
        exact hS.contracted_neighbors ha0 z
      have hfail' : a * t * (((insert zB.val B).card : ℝ) - 1) +
          degreeWeight S.graph (insert zB.val B) / a <
            setContractionLoss S.graph (insert zB.val B) := hfail
      have hdense := dense_neighborhood_of_failed_extension (G := S.graph) a t B X zB haz hUbound
      simp only [insert_classical] at hfail'
      have hX' := hX
      simp only [inter_classical] at hX'
      have hout := hdense hfail' hX'
      simpa only [zB, R, inter_classical, sdiff_classical] using hout
  let F := S.originalNames R
  have hFO : F ⊆ S.originals := S.originalNames_subset R
  have hFR : S.originalSet F = R := S.originalSet_originalNames R Finset.sdiff_disjoint
  have hFcard : F.card = R.card := by
    have hc := S.originalSet_card F hFO
    rw [hFR] at hc
    exact hc.symm
  have hFnonempty : F.Nonempty := Finset.card_pos.mp (by rw [hFcard]; exact Finset.card_pos.mpr hRnonempty)
  have hFdegree (v : (F : Set V)) : a * t - 1 < ((G.induce (F : Set V)).degree v : ℝ) := by
    let e := S.originalSetIso F hFO
    let q := e.symm v
    have hqR : q.val ∈ R := hFR ▸ q.property
    have hd : a * t - 1 < ((S.graph.induce (S.originalSet F : Set S.Vertex)).degree q : ℝ) := by
      rw [degree_induce_finset]
      have hc := congrArg (fun T : Finset S.Vertex => (S.graph.neighborFinset q.val ∩ T).card) hFR
      rw [hc]
      exact hRdegree q.val hqR
    have hdeq : (S.graph.induce (S.originalSet F : Set S.Vertex)).degree q =
        (G.induce (F : Set V)).degree (e q) := by
      have hc := Fintype.card_congr (e.mapNeighborSet q)
      simpa only [SimpleGraph.card_neighborSet_eq_degree] using hc
    rw [hdeq] at hd
    change a * t - 1 < ((G.induce (F : Set V)).degree (e (e.symm v)) : ℝ) at hd
    rw [show e (e.symm v) = v from e.apply_symm_apply v] at hd
    exact hd
  letI : Nonempty (F : Set V) := hFnonempty.to_subtype
  obtain ⟨v, hv⟩ := (G.induce (F : Set V)).exists_minimal_degree_vertex
  refine ⟨F, hFnonempty, by rwa [hFcard], ?_⟩
  rw [hv]
  exact hFdegree v

end HadwigerConstant.Districts.Weighted.LightSet
