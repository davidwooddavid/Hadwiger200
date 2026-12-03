import HadwigerConstant.Graph.EdgeContraction
import HadwigerConstant.Knitting.InducedGood

/-!
# Lifting terminal realisations through a non-root edge contraction

Section4 retains the original root names when uv is contracted with v a
non-root. Every admissible partition transfers unchanged in size and
lifts by expanding the contracted branch to the adjacent pair u,v.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

/-- Every realisation after contraction lifts through its explicit minor
model, preserving all original terminal groups. -/
theorem good_of_contraction {u v : V} (huv : G.Adj u v) (roots : Finset V)
    (hvroot : v ∉ roots) {a s : ℕ} (hs : 1 ≤ s)
    (hgood : Good (contractEdge G u v) (roots.subtype (fun w => w ≠ v)) a s) :
    Good G roots a s := by
  intro P hP
  let groups (p : P.parts) : Finset {w : V | w ≠ v} := p.val.subtype (fun w => w ≠ v)
  have hcard (p : P.parts) : (groups p).card = p.val.card := by
    change (p.val.subtype (fun w => w ≠ v)).card = p.val.card
    rw [Finset.card_subtype]
    apply congrArg Finset.card
    apply Finset.filter_eq_self.mpr
    intro w hw
    exact (fun heq => hvroot (heq ▸ P.subset p.property hw))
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
  have hsubset (p : P.parts) : groups p ⊆ roots.subtype (fun w => w ≠ v) := by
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
  exact ⟨R.toTerminalRealisation.lift (contractionModel G huv) (fun p : P.parts => p.val)
    (by
      intro p w hw
      have hne : w ≠ v := fun heq => hvroot (heq ▸ P.subset p.property hw)
      exact ⟨⟨w, hne⟩, Finset.mem_subtype.mpr hw, Or.inl rfl⟩)⟩

/-- A failed admissible partition cannot be repaired by contracting an
edge whose deleted endpoint is not a root. -/
theorem not_good_contraction {u v : V} (huv : G.Adj u v) (roots : Finset V)
    (hvroot : v ∉ roots) {a s : ℕ} (hs : 1 ≤ s) (hbad : ¬ Good G roots a s) :
    ¬ Good (contractEdge G u v) (roots.subtype (fun w => w ≠ v)) a s :=
  fun h => hbad (good_of_contraction huv roots hvroot hs h)

end HadwigerConstant.Knitting
