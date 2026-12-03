import HadwigerConstant.ReedSeymour.Components
import HadwigerConstant.ReedSeymour.EggDualBound

/-!
# Actual egg decompositions and maximum support

Reed--Seymour Section2 maximises the support of an egg decomposition.
This is a finite maximisation over actual partitions of the original
vertex set. Non-egg parts are simplicial and adjacent only to eggs.
The initial component partition works also for disconnected/null graphs.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical BigOperators
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Source Section2, with the elimination property explicitly retained. -/
def EggDecomposition (G : SimpleGraph V) (w : V → ℝ) (P : VertexPartition V) : Prop :=
  ConnectedParts G P ∧ HasSimplicialElimination (touchingGraph (G := G) P) ∧
  ∀ i : P.parts, ¬ IsEgg G w i.val →
    SimplicialOn (touchingGraph (G := G) P) Finset.univ i ∧
    ∀ j : P.parts, (touchingGraph (G := G) P).Adj i j → IsEgg G w j.val

/-- The source support is the union of exactly the egg parts. -/
noncomputable def eggSupport (G : SimpleGraph V) (w : V → ℝ)
    (P : VertexPartition V) : Finset V :=
  (P.parts.filter (IsEgg G w)).biUnion id

theorem mem_eggSupport (w : V → ℝ) (P : VertexPartition V) (v : V) :
    v ∈ eggSupport G w P ↔ ∃ i : P.parts, IsEgg G w i.val ∧ v ∈ i.val := by
  simp only [eggSupport, Finset.mem_biUnion, Finset.mem_filter, id_eq]
  constructor
  · rintro ⟨X, ⟨hX, hegg⟩, hv⟩
    exact ⟨⟨X, hX⟩, hegg, hv⟩
  · rintro ⟨i, hegg, hv⟩
    exact ⟨i.val, ⟨i.property, hegg⟩, hv⟩

theorem component_egg_decomposition (w : V → ℝ) :
    EggDecomposition G w (componentPartition G) := by
  refine ⟨componentPartition_connected G, componentPartition_elimination G, ?_⟩
  intro i _
  rw [component_touching_eq_bot]
  exact ⟨fun _ _ _ _ _ h => h.elim, fun _ h => h.elim⟩

/-- The source maximal-support choice exists by a literal finite maximum. -/
theorem exists_maximum_egg_decomposition (w : V → ℝ) :
    ∃ P : VertexPartition V, EggDecomposition G w P ∧
      ∀ Q : VertexPartition V, EggDecomposition G w Q →
        (eggSupport G w Q).card ≤ (eggSupport G w P).card := by
  let S := Finset.univ.filter (EggDecomposition G w)
  have hS : S.Nonempty := ⟨componentPartition G,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, component_egg_decomposition w⟩⟩
  obtain ⟨P, hP, hmax⟩ := S.exists_max_image (fun Q => (eggSupport G w Q).card) hS
  refine ⟨P, (Finset.mem_filter.mp hP).2, ?_⟩
  intro Q hQ
  exact hmax Q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩)

/-- The exact pending structural content of source(1.5).
This is a named proposition, not an assumption or an asserted theorem. -/
def AllEggDecompositionStatement (G : SimpleGraph V) : Prop :=
  ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
    ∃ P : VertexPartition V, HasSimplicialElimination (touchingGraph (G := G) P) ∧
      ∀ i : P.parts, IsEgg G w i.val

/-- The verified final LP/colouring argument from source(1.5).
The all-egg construction remains an explicit premise until proved. -/
theorem fractional_bound_of_all_egg_decompositions (h : AllEggDecompositionStatement G) :
    fractionalChromaticNumber G ≤ 2 * (hadwigerNumber G : ℝ) := by
  apply (fractionalChromaticNumber_le_iff_dual_totals G _).mpr
  intro d
  obtain ⟨P, hE, hEgg⟩ := h d.weight d.nonneg
  obtain ⟨c⟩ := touching_colorable P (fun i => (hEgg i).connected) hE
  exact dual_total_le_of_egg_partition P d hEgg c

end HadwigerConstant.ReedSeymour
