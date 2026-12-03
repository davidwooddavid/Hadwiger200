import HadwigerConstant.Knitting.SingletonExtension
import HadwigerConstant.Knitting.Families

/-!
# Realisations contained in a side of a separation

The completion observation in Section4 needs destination branches inside
B, and source branches inside A. The containment is recorded explicitly
rather than inferred from the ambient graph. Singleton padding and finite
family conversion preserve that containment.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open scoped Classical
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {G : SimpleGraph V}

/-- A terminal realisation with a specified allowed vertex set. -/
structure ContainedRealisation (G : SimpleGraph V) (allowed : Set V) (groups : I → Finset V)
    extends TerminalRealisation G groups where
  within : ∀ i, model.branch i ⊆ allowed

namespace ContainedRealisation

/-- Restricting group labels preserves the allowed vertex set. -/
def reindex {J : Type*} {allowed : Set V} {groups : I → Finset V}
    (R : ContainedRealisation G allowed groups) (f : J ↪ I) :
    ContainedRealisation G allowed (groups ∘ f) where
  toTerminalRealisation := R.toTerminalRealisation.reindex f
  within j := R.within (f j)

end ContainedRealisation

/-- Goodness in an allowed side, expressed on the original terminal labels. -/
def GoodWithin (G : SimpleGraph V) (allowed : Set V) (roots : Finset V) (a s : ℕ) : Prop :=
  ∀ P : Finpartition roots, Admissible P a s →
    Nonempty (ContainedRealisation G allowed (fun p : P.parts => p.val))

lemma GoodWithin.good {allowed : Set V} {roots : Finset V} {a s : ℕ}
    (h : GoodWithin G allowed roots a s) : Good G roots a s := by
  intro P hP
  obtain ⟨R⟩ := h P hP
  exact ⟨R.toTerminalRealisation⟩

/-- Enlarging the allowed side keeps the same actual branches. -/
lemma GoodWithin.mono_allowed {A B : Set V} {roots : Finset V} {a s : ℕ}
    (h : GoodWithin G A roots a s) (hAB : A ⊆ B) : GoodWithin G B roots a s := by
  intro P hP
  obtain ⟨R⟩ := h P hP
  exact ⟨
    { toTerminalRealisation := R.toTerminalRealisation
      within := fun i => (R.within i).trans hAB }⟩

/-- Extra singleton branches can be discarded inside the same side. -/
lemma GoodWithin.subset {allowed : Set V} {S T : Finset V} {a s : ℕ}
    (h : GoodWithin G allowed T a s) (hST : S ⊆ T) (hs : 1 ≤ s) :
    GoodWithin G allowed S a s := by
  intro P hP
  obtain ⟨R⟩ := h (singletonExtension P hST) (admissible_singletonExtension P hST hP hs)
  let f : P.parts ↪ (singletonExtension P hST).parts :=
    { toFun := fun p => ⟨p.val, by rw [parts_singletonExtension]; exact Finset.mem_union_left _ p.property⟩
      inj' := by
        intro p q hpq
        exact Subtype.ext (congrArg (fun x : (singletonExtension P hST).parts => x.val) hpq) }
  exact ⟨R.reindex f⟩

/-- Goodness for the full separator realises any admissible nonempty disjoint
family of ports contained in that separator, retaining the side bound. -/
theorem GoodWithin.realises_family [Fintype I] {allowed : Set V} {roots : Finset V} {a s : ℕ}
    (h : GoodWithin G allowed roots a s) (hs : 1 ≤ s) (groups : I → Finset V)
    (hnonempty : ∀ i, (groups i).Nonempty)
    (hdisjoint : Pairwise fun i j => Disjoint (groups i) (groups j))
    (hsubset : ∀ i, groups i ⊆ roots) (hadmissible : AdmissibleFamily groups a s) :
    Nonempty (ContainedRealisation G allowed groups) := by
  have hsub : Finset.univ.biUnion groups ⊆ roots := by
    intro v hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    exact hsubset i hvi
  let P := familyPartition groups hnonempty hdisjoint
  obtain ⟨R⟩ := h.subset hsub hs P (familyPartition_admissible groups hnonempty hdisjoint hadmissible)
  let f : I ↪ P.parts :=
    { toFun := fun i => ⟨groups i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      inj' := by
        intro i j heq
        apply groups_injective groups hnonempty hdisjoint
        exact congrArg (fun p : P.parts => p.val) heq }
  exact ⟨R.reindex f⟩

end HadwigerConstant.Knitting
