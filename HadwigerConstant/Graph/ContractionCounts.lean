import HadwigerConstant.Graph.EdgeContraction
import HadwigerConstant.Graph.IncidentEdges

/-!
# Exact edge counts under one edge contraction

Section4 counts the edges lost when uv is contracted onto u. Original
edges avoiding v survive. An edge uw is added precisely when vw exists
and uw did not exist. The neighbour partition gives the exact loss
1+|N(u) intersection N(v)|, before the root-edge correction is applied.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable def commonNeighbours (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

noncomputable def newContractionNeighbours (u v : V) : Finset V :=
  (G.neighborFinset v \ G.neighborFinset u).erase u

@[simp] lemma mem_commonNeighbours (u v w : V) :
    w ∈ commonNeighbours G u v ↔ G.Adj u w ∧ G.Adj v w := by
  simp [commonNeighbours]

@[simp] lemma mem_newContractionNeighbours (u v w : V) :
    w ∈ newContractionNeighbours G u v ↔ w ≠ u ∧ G.Adj v w ∧ ¬ G.Adj u w := by
  simp [newContractionNeighbours]

/-- The neighbours of v consist of u, common neighbours, and genuinely new
neighbours to be attached to u. The three sets are disjoint. -/
lemma contraction_neighbour_count {u v : V} (huv : G.Adj u v) :
    G.degree v = 1 + (commonNeighbours G u v).card + (newContractionNeighbours G u v).card := by
  have hpart : G.neighborFinset v = ({u} ∪ commonNeighbours G u v) ∪
      newContractionNeighbours G u v := by
    ext w
    by_cases hwu : w = u
    · subst w
      simp [huv.symm]
    · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_singleton,
        mem_commonNeighbours, mem_newContractionNeighbours]
      tauto
  have hdc : Disjoint ({u} : Finset V) (commonNeighbours G u v) := by
    apply Finset.disjoint_left.mpr
    intro w hw hc
    have heq : w = u := Finset.mem_singleton.mp hw
    subst w
    exact G.loopless.irrefl u ((mem_commonNeighbours G u v u).mp hc).1
  have hdn : Disjoint ({u} ∪ commonNeighbours G u v) (newContractionNeighbours G u v) := by
    apply Finset.disjoint_left.mpr
    intro w hw hn
    obtain ⟨hwu, hvw, hnuw⟩ := (mem_newContractionNeighbours G u v w).mp hn
    rcases Finset.mem_union.mp hw with h | h
    · exact hwu (Finset.mem_singleton.mp h)
    · exact hnuw ((mem_commonNeighbours G u v w).mp h).1
  rw [← G.card_neighborFinset_eq_degree, hpart,
    Finset.card_union_of_disjoint hdn, Finset.card_union_of_disjoint hdc, Finset.card_singleton]

noncomputable def survivingEdges (v : V) : Finset (Sym2 V) := insideEdges G {v}ᶜ
noncomputable def rewiredEdges (u v : V) : Finset (Sym2 V) :=
  (newContractionNeighbours G u v).image (fun w => s(u, w))

@[simp] lemma mem_survivingEdges_pair (v x y : V) :
    s(x, y) ∈ survivingEdges G v ↔ G.Adj x y ∧ x ≠ v ∧ y ≠ v := by
  simp [survivingEdges]

lemma rewiredEdges_card (u v : V) : (rewiredEdges G u v).card = (newContractionNeighbours G u v).card :=
  Finset.card_image_of_injective _ (Sym2.mkEmbedding u).injective

lemma survivingEdges_disjoint_rewired (u v : V) :
    Disjoint (survivingEdges G v) (rewiredEdges G u v) := by
  apply Finset.disjoint_left.mpr
  intro e heold henew
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp henew
  exact ((mem_newContractionNeighbours G u v w).mp hw).2.2
    ((mem_survivingEdges_pair G v u w).mp heold).1

/-- The actual edge-level correspondence for the represented contraction. -/
lemma map_edgeFinset_contractEdge {u v : V} (huv : G.Adj u v) :
    (contractEdge G u v).edgeFinset.map (Function.Embedding.subtype (fun w => w ≠ v)).sym2Map =
      survivingEdges G v ∪ rewiredEdges G u v := by
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    rcases e' with ⟨⟨x, y⟩⟩
    have hxy := (contractEdge G u v).mem_edgeFinset.mp he'
    rcases hxy.2 with h | ⟨hxu, h⟩ | ⟨hyu, h⟩
    · exact Finset.mem_union_left _ ((mem_survivingEdges_pair G v _ _).mpr ⟨h, x.property, y.property⟩)
    · by_cases hold : G.Adj x.val y.val
      · exact Finset.mem_union_left _ ((mem_survivingEdges_pair G v _ _).mpr ⟨hold, x.property, y.property⟩)
      · apply Finset.mem_union_right
        have hynu : y.val ≠ u := by
          intro hyu
          exact hxy.1 (Subtype.ext (hxu.trans hyu.symm))
        have hynew : y.val ∈ newContractionNeighbours G u v :=
          (mem_newContractionNeighbours G u v y.val).mpr ⟨hynu, h, by simpa [← hxu] using hold⟩
        exact Finset.mem_image.mpr ⟨y.val, hynew, by change s(u, y.val) = s(x.val, y.val); rw [hxu]⟩
    · by_cases hold : G.Adj x.val y.val
      · exact Finset.mem_union_left _ ((mem_survivingEdges_pair G v _ _).mpr ⟨hold, x.property, y.property⟩)
      · apply Finset.mem_union_right
        have hxnu : x.val ≠ u := by
          intro hxu
          exact hxy.1 (Subtype.ext (hxu.trans hyu.symm))
        have hxnew : x.val ∈ newContractionNeighbours G u v :=
          (mem_newContractionNeighbours G u v x.val).mpr ⟨hxnu, h.symm, by
            intro hux
            apply hold
            rw [hyu]
            exact hux.symm⟩
        exact Finset.mem_image.mpr ⟨x.val, hxnew, by change s(u, x.val) = s(x.val, y.val); rw [hyu]; exact Sym2.eq_swap⟩
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · rcases e with ⟨⟨x, y⟩⟩
      obtain ⟨hxy, hx, hy⟩ := (mem_survivingEdges_pair G v x y).mp he
      let x' : {w : V // w ≠ v} := ⟨x, hx⟩
      let y' : {w : V // w ≠ v} := ⟨y, hy⟩
      have hne : x' ≠ y' := fun h => G.ne_of_adj hxy (congrArg Subtype.val h)
      exact Finset.mem_map.mpr ⟨s(x', y'), (contractEdge G u v).mem_edgeFinset.mpr ⟨hne, Or.inl hxy⟩, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hwu, hvw, hnuw⟩ := (mem_newContractionNeighbours G u v w).mp hw
      have hwv : w ≠ v := fun h => G.loopless.irrefl v (h ▸ hvw)
      let u' : {x : V // x ≠ v} := ⟨u, G.ne_of_adj huv⟩
      let w' : {x : V // x ≠ v} := ⟨w, hwv⟩
      have hne : u' ≠ w' := fun h => hwu (congrArg Subtype.val h).symm
      exact Finset.mem_map.mpr ⟨s(u', w'), (contractEdge G u v).mem_edgeFinset.mpr
        ⟨hne, Or.inr (Or.inl ⟨rfl, hvw⟩)⟩, rfl⟩

/-- The exact ordinary edge loss asserted in Section4 for a non-root edge. -/
theorem edgeCount_contractEdge {u v : V} (huv : G.Adj u v) :
    edgeCount G = edgeCount (contractEdge G u v) + 1 + (commonNeighbours G u v).card := by
  have hsurvive : G.degree v + (survivingEdges G v).card = edgeCount G := by
    have h := rho_add_induced_compl G {v}
    rw [rho_singleton, ← insideEdges_card] at h
    exact h
  have hcontract : edgeCount (contractEdge G u v) =
      (survivingEdges G v).card + (newContractionNeighbours G u v).card := by
    have h := congrArg Finset.card (map_edgeFinset_contractEdge G huv)
    rw [Finset.card_map, Finset.card_union_of_disjoint (survivingEdges_disjoint_rewired G u v),
      rewiredEdges_card] at h
    exact h
  have hdegree := contraction_neighbour_count G huv
  omega

/-- The correction for rewired edges that become edges between roots. -/
noncomputable def contractionRootCorrection (roots : Finset V) (u v : V) : ℕ :=
  if u ∈ roots then (newContractionNeighbours G u v ∩ roots).card else 0

lemma rewiredEdges_restrict_roots (roots : Finset V) (u v : V) :
    rewiredEdges G u v ∩ roots.sym2 =
      if u ∈ roots then (newContractionNeighbours G u v ∩ roots).image (fun w => s(u, w)) else ∅ := by
  by_cases hu : u ∈ roots
  · rw [if_pos hu]
    ext e
    constructor
    · intro he
      obtain ⟨heN, heR⟩ := Finset.mem_inter.mp he
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp heN
      have hwR := (Finset.mk_mem_sym2_iff.mp heR).2
      exact Finset.mem_image.mpr ⟨w, Finset.mem_inter.mpr ⟨hw, hwR⟩, rfl⟩
    · intro he
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hwN, hwR⟩ := Finset.mem_inter.mp hw
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨w, hwN, rfl⟩,
        Finset.mk_mem_sym2_iff.mpr ⟨hu, hwR⟩⟩
  · rw [if_neg hu]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heN, heR⟩ := Finset.mem_inter.mp he
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp heN
    exact hu (Finset.mk_mem_sym2_iff.mp heR).1

/-- The edge correspondence remains exact on the retained original roots. -/
lemma map_root_edges_contractEdge {u v : V} (huv : G.Adj u v) (roots : Finset V)
    (hv : v ∉ roots) :
    (insideEdges (contractEdge G u v) (roots.subtype (fun w => w ≠ v))).map
      (Function.Embedding.subtype (fun w => w ≠ v)).sym2Map =
      insideEdges G roots ∪
        (if u ∈ roots then (newContractionNeighbours G u v ∩ roots).image (fun w => s(u, w)) else ∅) := by
  have hroots : (roots.subtype (fun w => w ≠ v)).map
      (Function.Embedding.subtype (fun w => w ≠ v)) = roots :=
    Finset.subtype_map_of_mem (fun w hw heq => hv (heq ▸ hw))
  have hold : survivingEdges G v ∩ roots.sym2 = insideEdges G roots := by
    ext ⟨⟨x, y⟩⟩
    simp only [Finset.mem_inter, mem_survivingEdges_pair, Finset.mk_mem_sym2_iff,
      mem_insideEdges_pair]
    have hx : x ∈ roots → x ≠ v := fun h heq => hv (heq ▸ h)
    have hy : y ∈ roots → y ≠ v := fun h heq => hv (heq ▸ h)
    tauto
  rw [insideEdges, Finset.map_inter, ← Finset.sym2_map, hroots,
    map_edgeFinset_contractEdge G huv, Finset.union_inter_distrib_right,
    hold, rewiredEdges_restrict_roots]

/-- Exact root-edge increase, before subtracting root edges from total edges. -/
theorem root_edges_contractEdge {u v : V} (huv : G.Adj u v) (roots : Finset V)
    (hv : v ∉ roots) :
    (insideEdges (contractEdge G u v) (roots.subtype (fun w => w ≠ v))).card =
      (insideEdges G roots).card + contractionRootCorrection G roots u v := by
  have h := congrArg Finset.card (map_root_edges_contractEdge G huv roots hv)
  rw [Finset.card_map] at h
  by_cases hu : u ∈ roots
  · rw [if_pos hu] at h
    have hd : Disjoint (insideEdges G roots)
        ((newContractionNeighbours G u v ∩ roots).image (fun w => s(u, w))) := by
      apply Finset.disjoint_left.mpr
      intro e heG heN
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp heN
      have hnot := ((mem_newContractionNeighbours G u v w).mp (Finset.mem_inter.mp hw).1).2.2
      exact hnot ((mem_insideEdges_pair G roots u w).mp heG).1
    rw [Finset.card_union_of_disjoint hd] at h
    have hc : ((newContractionNeighbours G u v ∩ roots).image (fun w => s(u, w))).card =
        (newContractionNeighbours G u v ∩ roots).card :=
      Finset.card_image_of_injective _ (Sym2.mkEmbedding u).injective
    rw [hc] at h
    simpa only [contractionRootCorrection, if_pos hu] using h
  · simpa only [if_neg hu, Finset.union_empty, contractionRootCorrection, if_neg hu, add_zero] using h

/-- The full incident non-root loss, including edges rewired into the root
set when the retained end u is itself a root. -/
theorem rho_contractEdge {u v : V} (huv : G.Adj u v) (roots : Finset V)
    (hv : v ∉ roots) :
    rho G rootsᶜ = rho (contractEdge G u v) (roots.subtype (fun w => w ≠ v))ᶜ +
      1 + (commonNeighbours G u v).card + contractionRootCorrection G roots u v := by
  have hG := rho_add_induced_compl G rootsᶜ
  rw [compl_compl, ← insideEdges_card] at hG
  have hH := rho_add_induced_compl (contractEdge G u v) (roots.subtype (fun w => w ≠ v))ᶜ
  rw [compl_compl, ← insideEdges_card] at hH
  have hedge := edgeCount_contractEdge G huv
  have hroots := root_edges_contractEdge G huv roots hv
  omega

/-- Every edge lost from the non-root incident count is charged to a
neighbour of the deleted vertex, as required for its minimum-degree bound. -/
lemma contraction_loss_le_degree (roots : Finset V) {u v : V} (huv : G.Adj u v) :
    1 + (commonNeighbours G u v).card + contractionRootCorrection G roots u v ≤ G.degree v := by
  have hdegree := contraction_neighbour_count G huv
  have hcorrection : contractionRootCorrection G roots u v ≤ (newContractionNeighbours G u v).card := by
    unfold contractionRootCorrection
    split_ifs
    · exact Finset.card_le_card (Finset.inter_subset_left)
    · omega
  omega

end HadwigerConstant.Graph
