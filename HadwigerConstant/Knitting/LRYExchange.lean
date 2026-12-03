import HadwigerConstant.Knitting.LRYBase
import HadwigerConstant.Knitting.LRYPruning

/-!
# The selected common-neighbour vertex exchange in Liu--Rolek--Yu

The eligible set may be a neighbourhood or an intersection of two
neighbourhoods. The selected-neighbour construction omits an eligible
nonterminal. Minimum order then makes its support exactly the old
component with that vertex replaced by the outside vertex. All other
component trees are retained, so all original forest minima survive.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting.PartialForest

open scoped Classical
universe u v
variable {V : Type u} [Fintype V] {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}

noncomputable def replacementPiece (A : ForestPiece G groups) (T : TerminalTree G A.roots) :
    ForestPiece G groups := { A with tree := T }

/-- Retain every tree except the indicated component, whose terminal set is unchanged. -/
noncomputable def replaceTree (F : PartialForest G groups) (A : ForestPiece G groups)
    (_hA : A ∈ F.components) (T : TerminalTree G A.roots)
    (havoid : ∀ B ∈ F.components, B ≠ A → Disjoint T.vertices B.tree.vertices) :
    PartialForest G groups where
  components := insert (replacementPiece A T) (F.components.erase A)
  disjoint := by
    intro B hB D hD hne
    rcases Finset.mem_insert.mp hB with rfl | hB
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · exact (hne rfl).elim
      · exact havoid D (Finset.mem_erase.mp hD).2 (Finset.mem_erase.mp hD).1
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · exact (havoid B (Finset.mem_erase.mp hB).2 (Finset.mem_erase.mp hB).1).symm
      · exact F.disjoint B (Finset.mem_erase.mp hB).2 D (Finset.mem_erase.mp hD).2 hne
  covers := by
    intro i r hr
    obtain ⟨B, hB, hBi, hrB⟩ := F.covers i r hr
    by_cases hBA : B = A
    · subst B
      exact ⟨replacementPiece A T, Finset.mem_insert_self _ _, hBi, hrB⟩
    · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hBA, hB⟩), hBi, hrB⟩

omit [Fintype V] in
lemma replacementPiece_not_mem (F : PartialForest G groups) (A : ForestPiece G groups)
    (T : TerminalTree G A.roots)
    (havoid : ∀ B ∈ F.components, B ≠ A → Disjoint T.vertices B.tree.vertices) :
    replacementPiece A T ∉ F.components.erase A := by
  intro h
  obtain ⟨r, hr⟩ := T.terminal_nonempty
  have hd := havoid _ (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1
  exact Finset.disjoint_left.mp hd (T.contains hr) (T.contains hr)

omit [Fintype V] in
lemma replaceTree_component_count (F : PartialForest G groups) (A : ForestPiece G groups)
    (hA : A ∈ F.components) (T : TerminalTree G A.roots)
    (havoid : ∀ B ∈ F.components, B ≠ A → Disjoint T.vertices B.tree.vertices) :
    (F.replaceTree A hA T havoid).components.card = F.components.card := by
  rw [replaceTree, Finset.card_insert_of_notMem (F.replacementPiece_not_mem A T havoid)]
  have h := Finset.card_erase_add_one hA
  omega

omit [Fintype V] in
lemma replaceTree_order (F : PartialForest G groups) (A : ForestPiece G groups)
    (hA : A ∈ F.components) (T : TerminalTree G A.roots)
    (havoid : ∀ B ∈ F.components, B ≠ A → Disjoint T.vertices B.tree.vertices) :
    (F.replaceTree A hA T havoid).order + A.tree.vertices.card = F.order + T.vertices.card := by
  rw [order_eq_sum, order_eq_sum, replaceTree,
    Finset.sum_insert (F.replacementPiece_not_mem A T havoid)]
  have h := Finset.sum_erase_add _ (fun B : ForestPiece G groups => B.tree.vertices.card) hA
  change T.vertices.card + (∑ B ∈ F.components.erase A, B.tree.vertices.card) +
    A.tree.vertices.card = (∑ B ∈ F.components, B.tree.vertices.card) + T.vertices.card
  omega

omit [Fintype V] in
lemma replaceTree_vertices (F : PartialForest G groups) (A : ForestPiece G groups)
    (hA : A ∈ F.components) (T : TerminalTree G A.roots)
    (havoid : ∀ B ∈ F.components, B ≠ A → Disjoint T.vertices B.tree.vertices) :
    (F.replaceTree A hA T havoid).vertices = (F.vertices \ A.tree.vertices) ∪ T.vertices := by
  ext r
  simp only [vertices, replaceTree, Finset.biUnion_insert, replacementPiece, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_erase, Finset.mem_sdiff]
  constructor
  · rintro (hrT | ⟨B, ⟨hBA, hB⟩, hrB⟩)
    · exact Or.inr hrT
    · refine Or.inl ⟨⟨B, hB, hrB⟩, ?_⟩
      exact fun hrA => Finset.disjoint_left.mp (F.disjoint B hB A hA hBA) hrB hrA
  · rintro (⟨⟨B, hB, hrB⟩, hrA⟩ | hrT)
    · exact Or.inr ⟨B, ⟨fun h => hrA (h ▸ hrB), hB⟩, hrB⟩
    · exact Or.inl hrT

/-- The exact vertex exchange, with an arbitrary eligible-neighbour set.
The exchanged old vertex is itself eligible and is not a terminal. -/
theorem IsMinimum.eligible_component_exchange (F : PartialForest G groups) {bound : ℕ}
    (hF : F.IsMinimum bound) (A : ForestPiece G groups) (hA : A ∈ F.components)
    (u : V) (hu : u ∉ F.vertices) (N : Finset V)
    (hN : N ⊆ G.neighborFinset u ∩ A.tree.vertices) (hmany : A.roots.card + 1 ≤ N.card) :
    ∃ v ∈ N, v ∉ A.roots ∧ ∃ T : TerminalTree G A.roots,
      T.vertices = (insert u A.tree.vertices).erase v ∧
      ((eligibleGraph G u N).induce (T.vertices : Set V)).Connected ∧
      ∃ F' : PartialForest G groups, F'.IsMinimum bound ∧
        F'.components.card = F.components.card ∧
        F'.vertices = (insert u F.vertices).erase v ∧
        ∀ B ∈ F.components, B ≠ A → B ∈ F'.components := by
  have hNA : N ⊆ A.tree.vertices := fun _ h => (Finset.mem_inter.mp (hN h)).2
  have hNG : N ⊆ G.neighborFinset u := fun _ h => (Finset.mem_inter.mp (hN h)).1
  have huA : u ∉ A.tree.vertices := fun h => hu (F.component_subset A hA h)
  have hNpos : N.Nonempty := Finset.card_pos.mp (by omega)
  have hinter : N ∩ A.tree.vertices = N := Finset.inter_eq_left.mpr hNA
  obtain ⟨T₀, hT₀sub, hT₀card, hT₀neigh⟩ :=
    LRY.exists_restricted_pruned_tree A.tree.vertices A.roots N u
      A.tree.terminal_nonempty A.tree.contains huA A.tree.connected hNG (by rwa [hinter])
  have hconn : (G.induce (T₀.vertices : Set V)).Connected :=
    T₀.connected.mono (fun _ _ h => (eligibleGraph_le (G := G) u N) h)
  obtain ⟨T, hTT₀⟩ := exists_terminalTree A.roots T₀.vertices A.tree.terminal_nonempty T₀.contains hconn
  have hTsub := hTT₀.trans hT₀sub
  rw [hinter] at hT₀card
  have hTcard : T.vertices.card + N.card ≤ A.tree.vertices.card + 1 + A.roots.card := by
    have hle := Finset.card_le_card hTT₀
    omega
  have hTneigh := (Finset.card_le_card (Finset.inter_subset_inter_left hTT₀)).trans hT₀neigh
  have havoid : ∀ B ∈ F.components, B ≠ A → Disjoint T.vertices B.tree.vertices := by
    intro B hB hBA
    apply Finset.disjoint_left.mpr
    intro r hrT hrB
    rcases Finset.mem_insert.mp (hTsub hrT) with rfl | hrA
    · exact hu (F.component_subset B hB hrB)
    · exact Finset.disjoint_left.mp (F.disjoint A hA B hB hBA.symm) hrA hrB
  let F' := F.replaceTree A hA T havoid
  have hcount : F'.components.card = F.components.card := F.replaceTree_component_count A hA T havoid
  have horder := F.replaceTree_order A hA T havoid
  change F'.order + A.tree.vertices.card = F.order + T.vertices.card at horder
  have hle : F'.order ≤ F.order := by omega
  have hsmall : F'.order ≤ bound := hle.trans hF.1
  have hge := (hF.2 F' hsmall).2 hcount.symm
  have heq : F'.order = F.order := by omega
  have hTsize : T.vertices.card = A.tree.vertices.card := by omega
  have hsupport : T.vertices = T₀.vertices := Finset.eq_of_subset_of_card_le hTT₀ (by omega)
  have hrestricted : ((eligibleGraph G u N).induce (T.vertices : Set V)).Connected := by
    rw [hsupport]
    exact T₀.connected
  have hex : ∃ v ∈ N, v ∉ T.vertices := by
    by_contra hn
    have hsub : N ⊆ T.vertices := by
      intro v hv
      by_contra hnv
      exact hn ⟨v, hv, hnv⟩
    have he : N ∩ T.vertices = N := Finset.inter_eq_left.mpr hsub
    rw [he] at hTneigh
    omega
  obtain ⟨v, hvN, hvT⟩ := hex
  have hvA := hNA hvN
  have hvR : v ∉ A.roots := fun h => hvT (T.contains h)
  have hveq : T.vertices = (insert u A.tree.vertices).erase v := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun r hr => Finset.mem_erase.mpr ⟨fun h => hvT (h ▸ hr), hTsub hr⟩
    · have hc := Finset.card_erase_add_one (Finset.mem_insert_of_mem hvA : v ∈ insert u A.tree.vertices)
      rw [Finset.card_insert_of_notMem huA] at hc
      omega
  refine ⟨v, hvN, hvR, T, hveq, hrestricted, F', ?_, hcount, ?_, ?_⟩
  · refine ⟨hsmall, fun H hH => ?_⟩
    have hmin := hF.2 H hH
    exact ⟨by omega, fun hcomp => by simpa only [heq] using hmin.2 (by omega)⟩
  · rw [F.replaceTree_vertices A hA T havoid, hveq]
    ext r
    have hAF : A.tree.vertices ⊆ F.vertices := F.component_subset A hA
    have hvF := hAF hvA
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro (⟨hrF, hrA⟩ | ⟨hrv, hru | hrA⟩)
      · exact ⟨fun h => hrA (h ▸ hvA), Or.inr hrF⟩
      · exact ⟨hrv, Or.inl hru⟩
      · exact ⟨hrv, Or.inr (hAF hrA)⟩
    · rintro ⟨hrv, hru | hrF⟩
      · exact Or.inr ⟨hrv, Or.inl hru⟩
      · by_cases hrA : r ∈ A.tree.vertices
        · exact Or.inr ⟨hrv, Or.inr hrA⟩
        · exact Or.inl ⟨hrF, hrA⟩
  · intro B hB hBA
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hBA, hB⟩)

end HadwigerConstant.Knitting.PartialForest
