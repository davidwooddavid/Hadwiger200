import HadwigerConstant.Separation.Parameter
import HadwigerConstant.Graph.InducedFlatten
import HadwigerConstant.Extraction.Basic
import HadwigerConstant.Extraction.Improved

/-!
# Actual extraction bounds with all subgraphs in one ambient graph

The two separation outputs may use different losses and thresholds.
The bound below quantifies over every actual induced vertex set. Local
extraction results are flattened back into the original graph, retaining
both the connectivity and the chosen colouring parameter.
-/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

def ExtractionBound (kind : ColouringKind) (k : ℕ) (E τ : ℝ) : Prop :=
  ∀ Q : Finset V, τ ≤ (kind.value (G.induce (Q : Set V)) : ℝ) →
    ∃ H : Finset V, H ⊆ Q ∧ VertexConnected (G.induce (H : Set V)) k ∧
      (kind.value (G.induce (Q : Set V)) : ℝ) - E ≤ kind.value (G.induce (H : Set V))

noncomputable def univIso : (G.induce ((Finset.univ : Finset V) : Set V)) ≃g G where
  toEquiv :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, Finset.mem_univ _⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

namespace ExtractionBound
variable {G}

theorem whole {kind : ColouringKind} {k : ℕ} {E τ : ℝ}
    (h : ExtractionBound G kind k E τ) (hχ : τ ≤ (kind.value G : ℝ)) :
    ∃ H : Finset V, VertexConnected (G.induce (H : Set V)) k ∧
      (kind.value G : ℝ) - E ≤ kind.value (G.induce (H : Set V)) := by
  have hval := kind.value_iso (univIso G)
  obtain ⟨H, _, hH, hχH⟩ := h Finset.univ (by rwa [hval])
  exact ⟨H, hH, by rwa [hval] at hχH⟩

theorem after_deletion {kind : ColouringKind} {k : ℕ} {E τ : ℝ}
    (h : ExtractionBound G kind k E τ) (F : Finset V)
    (hχ : τ ≤ (kind.value (G.induce ((Fᶜ : Finset V) : Set V)) : ℝ)) :
    ∃ H : Finset V, Disjoint H F ∧ VertexConnected (G.induce (H : Set V)) k ∧
      (kind.value (G.induce ((Fᶜ : Finset V) : Set V)) : ℝ) - E ≤ kind.value (G.induce (H : Set V)) := by
  obtain ⟨H, hHF, hH, hχH⟩ := h Fᶜ hχ
  refine ⟨H, ?_, hH, hχH⟩
  exact Finset.disjoint_left.mpr (fun v hvH hvF => (Finset.mem_compl.mp (hHF hvH)) hvF)

end ExtractionBound

theorem basic_list_bound (k : ℕ) (hk : 1 ≤ k) :
    ExtractionBound G .list k (5 * (k : ℝ) / 2) (4 * k + 1) := by
  intro Q hχ
  have hχNat : 4 * k ≤ listChromaticNumber (G.induce (Q : Set V)) := by
    exact_mod_cast (show 4 * (k : ℝ) ≤ listChromaticNumber (G.induce (Q : Set V)) by
      change 4 * (k : ℝ) + 1 ≤ listChromaticNumber (G.induce (Q : Set V)) at hχ
      linarith)
  obtain ⟨K, hK, _, hχK⟩ := Extraction.basic_extraction (G.induce (Q : Set V)) k hk hχNat
  have hval := ColouringKind.list.value_iso (flattenIso G Q K)
  refine ⟨flatSet Q K, flatSet_subset Q K, hK.iso (flattenIso G Q K), ?_⟩
  change (listChromaticNumber (G.induce (Q : Set V)) : ℝ) - 5 * (k : ℝ) / 2 ≤
    listChromaticNumber (G.induce (flatSet Q K : Set V))
  change listChromaticNumber ((G.induce (Q : Set V)).induce (K : Set (Q : Set V))) =
    listChromaticNumber (G.induce (flatSet Q K : Set V)) at hval
  rw [hval] at hχK
  exact hχK.le

theorem improved_list_bound (σ : ℝ) (t k : ℕ) (hσ : 9 ≤ σ)
    (ht : Real.exp 740 ≤ (t : ℝ)) (hk : 3 * (t : ℝ) / 2 ≤ k) (hk8 : (k : ℝ) ≤ 8 * t)
    (hno : ¬ HasCliqueMinor G t) :
    ExtractionBound G .list k (Arithmetic.Assembly.normalizedLoss k t σ) ((σ + 2) * k + 1) := by
  intro Q hχ
  obtain ⟨K, hK, hχK⟩ := Extraction.improved_extraction (G.induce (Q : Set V)) σ t k
    hσ ht hk hk8 (noCliqueMinor_induce G (Q : Set V) hno) hχ
  have hval := ColouringKind.list.value_iso (flattenIso G Q K)
  refine ⟨flatSet Q K, flatSet_subset Q K, hK.iso (flattenIso G Q K), ?_⟩
  change listChromaticNumber ((G.induce (Q : Set V)).induce (K : Set (Q : Set V))) =
    listChromaticNumber (G.induce (flatSet Q K : Set V)) at hval
  rw [hval] at hχK
  exact hχK.le

assert_no_sorry univIso
assert_no_sorry ExtractionBound.whole
assert_no_sorry ExtractionBound.after_deletion
assert_no_sorry basic_list_bound
assert_no_sorry improved_list_bound
#print axioms improved_list_bound
end HadwigerConstant.Separation
