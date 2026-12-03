import HadwigerConstant.Knitting.Contained

/-!
# Lifting contained goodness through a minor with unchanged root names

The contraction proof in Section4 lifts realisations from the contracted
far side. The injective map of named roots selects one original vertex
in every corresponding branch. All realising sets are expanded in full,
so their allowed side is exactly the branch expansion of the old side.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u v w
variable {V : Type u} {W : Type v} {I : Type w}
  [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Expand every connected realising branch through the specified minor
model and keep the exact expanded allowed vertex set. -/
def ContainedRealisation.lift_model {K : Set W} {groups : I → Finset W}
    (R : ContainedRealisation H K groups) (M : MinorModel G H)
    (f : W → V) (hf : ∀ x, f x ∈ M.branch x) :
    ContainedRealisation G (M.expand K) (fun i => (groups i).image f) where
  toTerminalRealisation := R.toTerminalRealisation.lift M (fun i => (groups i).image f) (by
    intro i v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨x, hx, hf x⟩)
  within := by
    intro i v hv
    obtain ⟨x, hx, hvx⟩ := hv
    exact ⟨x, R.within i hx, hvx⟩

/-- Every admissible partition of the injectively retained root names
is pulled back with exactly the same sizes, then lifted through the
actual model. No root is identified or added. -/
theorem GoodWithin.lift_model {K : Set W} {roots : Finset W} {a s : ℕ}
    (h : GoodWithin H K roots a s) (hs : 1 ≤ s) (M : MinorModel G H)
    (f : W ↪ V) (hf : ∀ x, f x ∈ M.branch x) :
    GoodWithin G (M.expand K) (roots.image f) a s := by
  intro P hP
  let groups (p : P.parts) := roots.filter (fun x => f x ∈ p.val)
  have himage (p : P.parts) : (groups p).image f = p.val := by
    ext v
    constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hx).2
    · intro hv
      obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp (P.subset p.property hv)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxv ▸ hv⟩, hxv⟩
  have hcard (p : P.parts) : (groups p).card = p.val.card := by
    rw [← Finset.card_image_of_injective _ f.injective, himage p]
  have hnonempty (p : P.parts) : (groups p).Nonempty := by
    apply Finset.card_pos.mp
    rw [hcard]
    exact Finset.card_pos.mpr (P.nonempty_of_mem_parts p.property)
  have hdisjoint : Pairwise fun p q => Disjoint (groups p) (groups q) := by
    intro p q hpq
    apply Finset.disjoint_left.mpr
    intro x hxp hxq
    exact Finset.disjoint_left.mp
      (P.disjoint p.property q.property (fun he => hpq (Subtype.ext he)))
      (Finset.mem_filter.mp hxp).2 (Finset.mem_filter.mp hxq).2
  have hsub (p : P.parts) : groups p ⊆ roots := Finset.filter_subset _ _
  have hadmissible : AdmissibleFamily groups a s := by
    constructor
    · intro p
      rw [hcard]
      exact hP.1 p.val p.property
    · simp_rw [hcard]
      rw [Finset.univ_eq_attach]
      rw [Finset.filter_attach (fun p : Finset V => 2 ≤ p.card) P.parts]
      simpa using hP.2
  obtain ⟨R⟩ := h.realises_family hs groups hnonempty hdisjoint hsub hadmissible
  have hresult : Nonempty (ContainedRealisation G (M.expand K) (fun p : P.parts => (groups p).image f)) :=
    ⟨R.lift_model M f hf⟩
  simpa only [himage] using hresult

end HadwigerConstant.Knitting
