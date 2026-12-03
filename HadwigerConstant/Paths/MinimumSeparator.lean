import HadwigerConstant.Paths.MengerExtraction

/-!
# Minimum separators and the paths saturating their vertices

Section4 replaces a failed full-size path packing by a minimum separator Z
and |Z| disjoint paths. Every separator vertex lies on exactly one of those
paths, and every path meets the separator exactly once. These statements
justify the final-segment transport in the rigid-separation argument.
-/

set_option autoImplicit false
namespace HadwigerConstant.Paths.Menger

open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A B : Set V}

/-- Minimum cardinality among all separators meeting strict A--B paths. -/
def IsMinimumSeparator (G : SimpleGraph V) (A B : Set V) (Z : Finset V) : Prop :=
  Separates G A B Z ∧ ∀ Y : Finset V, Separates G A B Y → Z.card ≤ Y.card

/-- Finite endpoint sets themselves give a separator, so a minimum exists. -/
theorem exists_minimum_separator : ∃ Z : Finset V, IsMinimumSeparator G A B Z := by
  have hex : ∃ n, ∃ Z : Finset V, Separates G A B Z ∧ Z.card = n := by
    refine ⟨A.toFinset.card, A.toFinset, ?_, rfl⟩
    intro p hp
    exact ⟨p.start, p.start_mem, by simpa using hp.1⟩
  obtain ⟨Z, hZ, hcard⟩ := Nat.find_spec hex
  refine ⟨Z, hZ, ?_⟩
  intro Y hY
  rw [hcard]
  exact Nat.find_min' hex ⟨Y, hY, rfl⟩

/-- Menger gives as many disjoint paths as vertices of a minimum separator.
The zero-separator case is included. -/
theorem IsMinimumSeparator.has_paths {Z : Finset V}
    (hZ : IsMinimumSeparator G A B Z) : HasABPaths G A B Z.card := by
  apply Extraction.vertex_menger
  intro Y hY
  apply (survives_iff_not_separates Y).mpr
  intro hsep
  exact not_lt_of_ge (hZ.2 Y hsep) hY

/-- The exact equality case of the packing/separator inequality. All
separator vertices are used, and a path contains only its assigned one. -/
theorem tight_packing_separator (Z : Finset V) (Q : PathSystem G A B Z.card)
    (hQ : IsABSystem Q) (hZ : Separates G A B Z) :
    ∃ f : Fin Z.card ≃ Z,
      (∀ i, (f i).val ∈ (Q.path i).vertices) ∧
      ∀ i v, v ∈ (Q.path i).vertices → v ∈ Z → v = (f i).val := by
  choose z hzpath hzZ using fun i => hZ (Q.path i) (hQ i)
  let f : Fin Z.card → Z := fun i => ⟨z i, hzZ i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hsame : z i = z j := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (Q.disjoint hne) (hzpath i) (hsame ▸ hzpath j)
  let e : Z ≃ Fin Z.card := Fintype.equivOfCardEq (by simp)
  have hsurj : Function.Surjective f := by
    have hself := Finite.surjective_of_injective (hinj.comp e.injective)
    intro x
    obtain ⟨y, hy⟩ := hself x
    exact ⟨e y, hy⟩
  let F := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨F, hzpath, ?_⟩
  intro i v hv hvZ
  obtain ⟨j, hj⟩ := hsurj ⟨v, hvZ⟩
  have hval : z j = v := congrArg Subtype.val hj
  by_cases hij : i = j
  · subst j
    exact hval.symm
  · exact (Set.disjoint_left.mp (Q.disjoint hij) hv (hval ▸ hzpath j)).elim

/-- The paper's tails from Z to B are disjoint and have no other Z vertex. -/
theorem IsMinimumSeparator.has_tails {Z : Finset V}
    (hZ : IsMinimumSeparator G A B Z) :
    ∃ Q : PathSystem G (Z : Set V) B Z.card,
      (∀ i v, v ∈ (Q.path i).vertices → v ∈ Z → v = (Q.path i).start) ∧
      (∀ i v, v ∈ (Q.path i).vertices → v ∈ B → v = (Q.path i).finish) := by
  obtain ⟨P, hP⟩ := hZ.has_paths
  obtain ⟨f, hf, huniq⟩ := tight_packing_separator Z P hP hZ.1
  let tail (i : Fin Z.card) := (P.path i).dropUntil (f i).val (hf i)
  have hsub (i : Fin Z.card) : (tail i).vertices ⊆ (P.path i).vertices :=
    (P.path i).vertices_dropUntil_subset (f i).val (hf i)
  refine ⟨⟨tail, fun i => (f i).property, P.finish_mem, ?_⟩, ?_, ?_⟩
  · intro i j hij
    exact (P.disjoint hij).mono (hsub i) (hsub j)
  · intro i v hv hvZ
    exact huniq i v (hsub i hv) hvZ
  · intro i v hv hvB
    exact (hP i).2.2.2 v (hsub i hv) hvB

end HadwigerConstant.Paths.Menger
