import HadwigerConstant.Extraction.Cost

/-!
# Ordinary finite-palette templates in Nguyen's proof

These are the exact templates, strict2k² cost and forbidden-size conventions
of arXiv2206.00561v2 Section2. Existing partial-colouring and finite cost
machinery is reused. No list-chromatic extraction bound is substituted for
Nguyen's ordinary-colouring argument.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ} {U : Finset V}

/-- A finite-palette template on the actual induced vertex domain U. -/
structure Template (G : SimpleGraph V) (C : Finset ℕ) (U : Finset V) where
  precoloured : Finset V
  precoloured_subset : precoloured ⊆ U
  colour : V → ℕ
  proper : IsPartialColoring G (fun _ => C) precoloured colour
  forbidden : V → Finset ℕ
  forbidden_subset : ∀ v ∈ U \ precoloured, forbidden v ⊆ C

namespace Template

/-- The exact k-cost in Nguyen Section2. -/
def cost (T : Template G C U) (k : ℕ) : ℕ := Extraction.cost k T.precoloured T.forbidden U

/-- A full palette colouring respecting the template's actual precolours
and avoiding every actual forbidden colour. -/
def Respects (T : Template G C U) (g : V → ℕ) : Prop :=
  IsPartialColoring G (fun _ => C) U g ∧
  (∀ v ∈ T.precoloured, g v = T.colour v) ∧
  ∀ v ∈ U \ T.precoloured, g v ∉ T.forbidden v

/-- The strict inextensibility witness of Nguyen Section2. -/
def Witness (T : Template G C U) (k : ℕ) : Prop :=
  T.cost k < 2 * k ^ 2 ∧
  (∀ v ∈ U \ T.precoloured, (T.forbidden v).card ≤ k) ∧
  ¬ ∃ g : V → ℕ, T.Respects g

/-- A good template has fewer than k forbidden colours at each uncoloured vertex. -/
def Good (T : Template G C U) (k : ℕ) : Prop :=
  ∀ v ∈ U \ T.precoloured, (T.forbidden v).card < k

/-- Restrict the actual template to a smaller induced vertex domain. -/
def restrict (T : Template G C U) (W : Finset V) (hWU : W ⊆ U) : Template G C W where
  precoloured := T.precoloured ∩ W
  precoloured_subset := Finset.inter_subset_right
  colour := T.colour
  proper := T.proper.restrict Finset.inter_subset_left
  forbidden := T.forbidden
  forbidden_subset := by
    intro v hv
    obtain ⟨hvW, hvA⟩ := Finset.mem_sdiff.mp hv
    exact T.forbidden_subset v (Finset.mem_sdiff.mpr ⟨hWU hvW,
      fun hv => hvA (Finset.mem_inter.mpr ⟨hv, hvW⟩)⟩)

/-- Restricting the template charges the original per-vertex cost on that domain. -/
theorem cost_restrict (T : Template G C U) (W : Finset V) (hWU : W ⊆ U) (k : ℕ) :
    (T.restrict W hWU).cost k = Extraction.cost k T.precoloured T.forbidden W := by
  unfold cost Extraction.cost
  apply Finset.sum_congr rfl
  intro v hv
  simp only [restrict, Extraction.vertexCost, Finset.mem_inter, hv, and_true]

/-- Restricting the domain cannot increase the template's cost. -/
theorem cost_restrict_le (T : Template G C U) (W : Finset V) (hWU : W ⊆ U) (k : ℕ) :
    (T.restrict W hWU).cost k ≤ T.cost k := by
  rw [T.cost_restrict]
  exact Extraction.cost_mono k T.precoloured T.forbidden hWU

/-- The full colouring restriction respects the exact restricted template. -/
theorem Respects.restrict {T : Template G C U} {g : V → ℕ} (h : T.Respects g)
    (W : Finset V) (hWU : W ⊆ U) : (T.restrict W hWU).Respects g := by
  refine ⟨h.1.restrict hWU, ?_, ?_⟩
  · intro v hv
    exact h.2.1 v (Finset.mem_inter.mp hv).1
  · intro v hv
    obtain ⟨hvW, hvA⟩ := Finset.mem_sdiff.mp hv
    exact h.2.2 v (Finset.mem_sdiff.mpr ⟨hWU hvW,
      fun hv => hvA (Finset.mem_inter.mpr ⟨hv, hvW⟩)⟩)

/-- The empty template has no precolours or forbidden colours. -/
def empty (G : SimpleGraph V) (C : Finset ℕ) (U : Finset V) : Template G C U where
  precoloured := ∅
  precoloured_subset := Finset.empty_subset _
  colour := fun _ => 0
  proper := by simp [IsPartialColoring]
  forbidden := fun _ => ∅
  forbidden_subset := fun _ _ => Finset.empty_subset _

/-- A graph with no palette colouring has the empty inextensibility witness. -/
theorem empty_witness (G : SimpleGraph V) (C : Finset ℕ) (U : Finset V)
    (k : ℕ) (hk : 1 ≤ k)
    (hnocolour : ¬ ∃ g : V → ℕ, IsPartialColoring G (fun _ => C) U g) :
    (empty G C U).Witness k := by
  refine ⟨?_, ?_, ?_⟩
  · have hpos : 0 < 2 * k ^ 2 := by positivity
    simpa [cost, empty, Extraction.cost, Extraction.vertexCost] using hpos
  · intro v _
    simp [empty]
  · rintro ⟨g, hg⟩
    exact hnocolour ⟨g, hg.1⟩

end Template

/-- The exact induced-domain inextensibility predicate of Nguyen Section2. -/
def Inextensible (G : SimpleGraph V) (C : Finset ℕ) (k : ℕ) (U : Finset V) : Prop :=
  ∃ T : Template G C U, T.Witness k

/-- Minimality is over all proper induced vertex subsets of the actual domain. -/
def MinimallyInextensible (G : SimpleGraph V) (C : Finset ℕ) (k : ℕ) (U : Finset V) : Prop :=
  Inextensible G C k U ∧ ∀ W ⊂ U, ¬ Inextensible G C k W

/-- Every inextensible induced domain contains an actual minimally
inextensible induced domain, chosen before any later template argument. -/
theorem exists_minimallyInextensible (G : SimpleGraph V) (C : Finset ℕ) (k : ℕ)
    (U : Finset V) (hU : Inextensible G C k U) :
    ∃ W ⊆ U, MinimallyInextensible G C k W := by
  let P (n : ℕ) := ∃ W ⊆ U, W.card = n ∧ Inextensible G C k W
  have hP : ∃ n, P n := ⟨U.card, U, Finset.Subset.refl _, rfl, hU⟩
  obtain ⟨W, hWU, hcard, hW⟩ := Nat.find_spec hP
  refine ⟨W, hWU, hW, ?_⟩
  intro X hX hbad
  have hlt := Finset.card_lt_card hX
  have hmin := Nat.find_min' hP (show P X.card from ⟨X, hX.subset.trans hWU, rfl, hbad⟩)
  omega

end

end HadwigerConstant.Nguyen
