import HadwigerConstant.Graph.MinorModelImage

/-! # Retaining the two actual apex branches in the dense-minor reduction -/

namespace HadwigerConstant.BollobasThomason
open Graph
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {W : Type v}

/-- Adjoin one new vertex adjacent to every original vertex. -/
def apexGraph (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some v, some w => G.Adj v w
  symm := ⟨by intro x y h; cases x <;> cases y <;> first | trivial | exact h.symm⟩
  loopless := ⟨by intro x h; cases x with
    | none => exact h
    | some x => exact G.irrefl h⟩

@[simp] lemma apexGraph_adj_some (G : SimpleGraph V) (v w : V) :
    (apexGraph G).Adj (some v) (some w) ↔ G.Adj v w := Iff.rfl

@[simp] lemma apexGraph_adj_none_some (G : SimpleGraph V) (v : V) :
    (apexGraph G).Adj none (some v) := trivial

@[simp] lemma apexGraph_adj_some_none (G : SimpleGraph V) (v : V) :
    (apexGraph G).Adj (some v) none := trivial

lemma apexGraph_degree_none [Fintype V] (G : SimpleGraph V) :
    (apexGraph G).degree none = Fintype.card V := by
  have hneigh : (apexGraph G).neighborFinset none = Finset.univ.image some := by
    ext x
    cases x <;> simp [apexGraph, SimpleGraph.mem_neighborFinset]
  rw [← (apexGraph G).card_neighborFinset_eq_degree, hneigh,
    Finset.card_image_of_injective _ (Option.some_injective V)]
  simp

lemma apexGraph_degree_some [Fintype V] (G : SimpleGraph V) (v : V) :
    (apexGraph G).degree (some v) = G.degree v+1 := by
  have hneigh : (apexGraph G).neighborFinset (some v) = insert none ((G.neighborFinset v).image some) := by
    ext x
    cases x <;> simp [apexGraph, SimpleGraph.mem_neighborFinset]
  rw [← (apexGraph G).card_neighborFinset_eq_degree, hneigh,
    Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective V), G.card_neighborFinset_eq_degree]

/-- A vertex outside every old branch and adjacent to every old branch
extends the actual model by one universal branch. -/
def apexModel {G : SimpleGraph V} {H : SimpleGraph W} (M : MinorModel G H)
    (z : V) (hz : ∀ w, z ∉ M.branch w)
    (hadj : ∀ w, ∃ x ∈ M.branch w, G.Adj z x) : MinorModel G (apexGraph H) where
  branch i := match i with | none => {z} | some w => M.branch w
  connected i := by
    cases i with
    | none => exact (singletonCliqueModel G z).connected 0
    | some w => exact M.connected w
  disjoint := by
    intro i j hij
    cases i with
    | none =>
        cases j with
        | none => exact (hij rfl).elim
        | some w => exact Set.disjoint_singleton_left.mpr (hz w)
    | some w =>
        cases j with
        | none => exact Set.disjoint_singleton_right.mpr (hz w)
        | some w' => exact M.disjoint (fun he => hij (congrArg some he))
  adjacent i j hij := by
    cases i with
    | none =>
        cases j with
        | none => exact False.elim hij
        | some w =>
            obtain ⟨x, hx, hzx⟩ := hadj w
            exact ⟨z, Set.mem_singleton _, x, hx, hzx⟩
    | some w =>
        cases j with
        | none =>
            obtain ⟨x, hx, hzx⟩ := hadj w
            exact ⟨x, hx, z, Set.mem_singleton _, hzx.symm⟩
        | some w' => exact M.adjacent w w' hij

/-- The neighbourhood together with its centre is an actual minor with
the centre retained as the new universal vertex. -/
def neighbourhoodApexModel (G : SimpleGraph V) (u : V) :
    MinorModel G (apexGraph (G.induce (G.neighborSet u))) :=
  apexModel (inducedMinorModel G (G.neighborSet u)) u
    (by
      intro w hw
      have he : u = w.val := Set.mem_singleton_iff.mp hw
      exact (G.ne_of_adj w.property) he)
    (by intro w; exact ⟨w.val, Set.mem_singleton _, w.property⟩)

/-- A model inside a neighbourhood is lifted to the original vertices,
with the centre as a separate new universal branch. -/
def liftNeighbourhoodApex {G : SimpleGraph V} {H : SimpleGraph W} (z : V)
    (M : MinorModel (G.induce (G.neighborSet z)) H) : MinorModel G (apexGraph H) := by
  let inc : G.induce (G.neighborSet z) →g G :=
    (SimpleGraph.Embedding.induce (G := G) (G.neighborSet z)).toHom
  let N := M.mapInjective inc Subtype.val_injective
  apply apexModel N z
  · intro w hz
    rw [MinorModel.branch_mapInjective] at hz
    obtain ⟨x, _, hx⟩ := hz
    exact (G.ne_of_adj x.property) hx.symm
  · intro w
    obtain ⟨x⟩ := (M.connected w).nonempty
    refine ⟨x.val.val, ?_, x.val.property⟩
    rw [MinorModel.branch_mapInjective]
    exact ⟨x.val, x.property, rfl⟩

/-- Adding the two retained apex vertices converts the source neighbourhood
margin into the desired minimum-degree margin on the actual output graph. -/
lemma two_apex_degree_margin [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (hV : Nonempty V) (hmargin : ∀ v, Fintype.card V+m ≤ 2*G.degree v+3)
    (w : Option (Option V)) :
    Fintype.card (Option (Option V))+m ≤ 2*(apexGraph (apexGraph G)).degree w+1 := by
  obtain ⟨v⟩ := hV
  have hm := hmargin v
  have hd := G.degree_lt_card_verts v
  have hmorder : m ≤ Fintype.card V+1 := by omega
  cases w with
  | none =>
      simp only [Fintype.card_option, apexGraph_degree_none]
      omega
  | some w =>
      cases w with
      | none =>
          simp only [Fintype.card_option, apexGraph_degree_some, apexGraph_degree_none]
          omega
      | some w =>
          have hw := hmargin w
          simp only [Fintype.card_option, apexGraph_degree_some]
          omega

end
end HadwigerConstant.BollobasThomason
