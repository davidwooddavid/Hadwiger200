import HadwigerConstant.Knitting.InducedRestriction

/-!
# Lifting side-contained goodness through nested induced graphs

Section4 extracts a massed far side inside a completed near-side graph.
The resulting rooted realisation must be returned to the original vertex
labels before the completion observation applies. All allowed sets and
finite root images are retained by the adapters below.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {G : SimpleGraph V}

/-- Return every nested induced branch to its original vertices, retaining
the exact image of its allowed side and of each terminal group. -/
def ContainedRealisation.lift_induced {A : Set V} {B : Set A} {groups : I → Finset A}
    (R : ContainedRealisation (G.induce A) B groups) :
    ContainedRealisation G (Subtype.val '' B) (fun i => (groups i).image Subtype.val) where
  model :=
    { branch := fun i => Subtype.val '' R.model.branch i
      connected := fun i => connected_induce_subtype_image (R.model.connected i)
      disjoint := by
        intro i j hij
        apply Set.disjoint_left.mpr
        rintro v ⟨x, hx, hxv⟩ ⟨y, hy, hyv⟩
        have heq : x = y := Subtype.ext (hxv.trans hyv.symm)
        subst y
        exact Set.disjoint_left.mp (R.model.disjoint hij) hx hy
      adjacent := by intro i j h; exact h.elim }
  contains := by
    intro i v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨x, R.contains i hx, rfl⟩
  within := by
    intro i v hv
    obtain ⟨x, hx, rfl⟩ := hv
    exact ⟨x, R.within i hx, rfl⟩

/-- Goodness survives the same induced-subtype lifting. The finite family
adapter adds all unused roots as singleton parts before lifting. -/
theorem goodWithin_lift_induced {A : Set V} [DecidablePred (· ∈ A)]
    {B : Set A} {roots : Finset A} {a s : ℕ} (hs : 1 ≤ s)
    (h : GoodWithin (G.induce A) B roots a s) :
    GoodWithin G (Subtype.val '' B) (roots.image Subtype.val) a s := by
  intro P hP
  let groups (p : P.parts) : Finset A := p.val.subtype (fun v => v ∈ A)
  have hA (p : P.parts) : (p.val : Set V) ⊆ A := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (P.subset p.property hv)
    exact x.property
  have hcard (p : P.parts) : (groups p).card = p.val.card := by
    change (p.val.subtype (fun v => v ∈ A)).card = p.val.card
    rw [Finset.card_subtype]
    apply congrArg Finset.card
    exact Finset.filter_eq_self.mpr (hA p)
  have hne (p : P.parts) : (groups p).Nonempty := by
    apply Finset.card_pos.mp
    rw [hcard]
    exact Finset.card_pos.mpr (P.nonempty_of_mem_parts p.property)
  have hd : Pairwise fun p q => Disjoint (groups p) (groups q) := by
    intro p q hpq
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp
      (P.disjoint p.property q.property (fun heq => hpq (Subtype.ext heq)))
      (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy)
  have hsub (p : P.parts) : groups p ⊆ roots := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp
      (P.subset p.property (Finset.mem_subtype.mp hx))
    exact (Subtype.ext heq : y = x) ▸ hy
  have ha : AdmissibleFamily groups a s := by
    constructor
    · intro p
      rw [hcard]
      exact hP.1 p.val p.property
    · simp_rw [hcard]
      rw [Finset.univ_eq_attach]
      rw [Finset.filter_attach (fun p : Finset V => 2 ≤ p.card) P.parts]
      simpa using hP.2
  obtain ⟨R⟩ := h.realises_family hs groups hne hd hsub ha
  have himage (p : P.parts) : (groups p).image Subtype.val = p.val := by
    ext v
    simp only [groups, Finset.mem_image, Finset.mem_subtype]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hv
      exact ⟨⟨v, hA p hv⟩, hv, rfl⟩
  have hresult : Nonempty (ContainedRealisation G (Subtype.val '' B)
      (fun p : P.parts => (groups p).image Subtype.val)) := ⟨R.lift_induced⟩
  simpa only [himage] using hresult

end HadwigerConstant.Knitting
