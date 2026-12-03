import HadwigerConstant.Knitting.Contained
import HadwigerConstant.Graph.GroupPorts

/-!
# Induced-subgraph goodness and contained branches

The completion observation is stated using G[A] and G[B]. This adapter
passes between the subtype vertex convention of mathlib induced graphs
and the original terminal labels, while explicitly retaining containment.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

/-- Every realisation is trivially contained in the full vertex set. -/
lemma Good.within_univ {roots : Finset V} {a s : ℕ} (h : Good G roots a s) :
    GoodWithin G Set.univ roots a s := by
  intro P hP
  obtain ⟨R⟩ := h P hP
  exact ⟨{ toTerminalRealisation := R, within := fun _ _ _ => Set.mem_univ _ }⟩

/-- Goodness of an induced graph gives branches contained in its actual vertex set.
The source roots are the same vertices expressed in the subtype. -/
theorem goodWithin_of_induced {B : Set V} [DecidablePred (· ∈ B)] (roots : Finset V)
    (hroots : (roots : Set V) ⊆ B) {a s : ℕ} (hs : 1 ≤ s)
    (hgood : Good (G.induce B) (roots.subtype (fun v => v ∈ B)) a s) :
    GoodWithin G B roots a s := by
  intro P hP
  let groups (p : P.parts) : Finset B := p.val.subtype (fun v => v ∈ B)
  have hcard (p : P.parts) : (groups p).card = p.val.card := by
    change (p.val.subtype (fun v => v ∈ B)).card = p.val.card
    rw [Finset.card_subtype]
    apply congrArg Finset.card
    apply Finset.filter_eq_self.mpr
    intro v hv
    exact hroots (P.subset p.property hv)
  have hnonempty (p : P.parts) : (groups p).Nonempty := by
    apply Finset.card_pos.mp
    rw [hcard]
    exact Finset.card_pos.mpr (P.nonempty_of_mem_parts p.property)
  have hdisjoint : Pairwise fun p q => Disjoint (groups p) (groups q) := by
    intro p q hpq
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxp : x.val ∈ p.val := Finset.mem_subtype.mp hx
    have hxq : x.val ∈ q.val := Finset.mem_subtype.mp hy
    exact Finset.disjoint_left.mp
      (P.disjoint p.property q.property (fun h => hpq (Subtype.ext h))) hxp hxq
  have hsubset (p : P.parts) : groups p ⊆ roots.subtype (fun v => v ∈ B) := by
    intro x hx
    apply Finset.mem_subtype.mpr
    exact P.subset p.property (Finset.mem_subtype.mp hx)
  have hadmissible : AdmissibleFamily groups a s := by
    constructor
    · intro p
      rw [hcard]
      exact hP.1 p.val p.property
    · simp_rw [hcard]
      rw [Finset.univ_eq_attach]
      rw [Finset.filter_attach (fun p : Finset V => 2 ≤ p.card) P.parts]
      simpa using hP.2
  obtain ⟨R⟩ := hgood.within_univ.realises_family hs groups hnonempty hdisjoint hsubset hadmissible
  refine ⟨
    { model :=
        { branch := fun p => Subtype.val '' R.model.branch p
          connected := fun p => connected_induce_subtype_image (R.model.connected p)
          disjoint := ?_
          adjacent := by intro i j h; exact h.elim }
      contains := ?_
      within := ?_ }⟩
  · intro p q hpq
    apply Set.disjoint_left.mpr
    rintro v ⟨x, hx, hxv⟩ ⟨y, hy, hyv⟩
    have heq : x = y := Subtype.ext (hxv.trans hyv.symm)
    subst y
    exact Set.disjoint_left.mp (R.model.disjoint hpq) hx hy
  · intro p v hv
    let x : B := ⟨v, hroots (P.subset p.property hv)⟩
    exact ⟨x, R.contains p (Finset.mem_subtype.mpr hv), rfl⟩
  · intro p v hv
    obtain ⟨x, _, rfl⟩ := hv
    exact x.property

end HadwigerConstant.Knitting
