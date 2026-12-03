import HadwigerConstant.Knitting.Families
import HadwigerConstant.Knitting.GoodTransport

/-!
# Renaming the vertices of a knitted or universal piece

The induced subgraphs in Sections4 and10 use nested subtype vertices.
These adapters return a universal piece to the original graph's labels.
They transport the actual connected branches through graph isomorphisms.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open scoped Classical
universe u v w
variable {V : Type u} {W : Type v} {I : Type w}
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableEq W]

/-- Renaming every branch and terminal gives the same terminal realisation
on isomorphic graph vertices. -/
noncomputable def TerminalRealisation.map_iso {groups : I → Finset V}
    (R : TerminalRealisation G groups) (e : G ≃g H) :
    TerminalRealisation H (fun i => (groups i).image e) where
  model :=
    { branch := fun i => e '' R.model.branch i
      connected := by
        intro i
        let f : G.induce (R.model.branch i) →g H.induce (e '' R.model.branch i) :=
          { toFun := fun x => ⟨e x.val, ⟨x.val, x.property, rfl⟩⟩
            map_rel' := fun h => e.map_rel_iff.mpr h }
        apply (R.model.connected i).map f
        rintro ⟨y, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      disjoint := by
        intro i j hij
        apply Set.disjoint_left.mpr
        rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
        have heq := e.injective (hxy.trans hzy.symm)
        subst z
        exact Set.disjoint_left.mp (R.model.disjoint hij) hx hz
      adjacent := by intro i j h; exact h.elim }
  contains := by
    intro i y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x, R.contains i hx, rfl⟩

variable [Fintype V] [Fintype W] [DecidableEq V]

/-- Universality is invariant under the exact renaming of all vertices. -/
theorem Universal.map_iso {m a s : ℕ} (hG : Universal G m a s) (e : G ≃g H) :
    Universal H m a s := by
  refine ⟨?_, ?_⟩
  · simpa only [Fintype.card_congr e.toEquiv] using hG.1
  · intro S hS P hP
    let groups (p : P.parts) : Finset V := p.val.image e.symm
    have hcard (p : P.parts) : (groups p).card = p.val.card :=
      Finset.card_image_of_injective _ e.symm.injective
    have hne (p : P.parts) : (groups p).Nonempty :=
      (P.nonempty_of_mem_parts p.property).image _
    have hd : Pairwise fun p q => Disjoint (groups p) (groups q) := by
      intro p q hpq
      apply Finset.disjoint_left.mpr
      intro x hx hxq
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hxq
      have heq := e.symm.injective (hyx.trans hzx.symm)
      subst z
      exact Finset.disjoint_left.mp
        (P.disjoint p.property q.property (fun h => hpq (Subtype.ext h))) hy hz
    have had : AdmissibleFamily groups a s := by
      constructor
      · intro p
        rw [hcard]
        exact hP.1 p.val p.property
      · simp_rw [hcard]
        rw [Finset.univ_eq_attach]
        rw [Finset.filter_attach (fun p : Finset W => 2 ≤ p.card) P.parts]
        simpa using hP.2
    have hcount : ∑ p : P.parts, (groups p).card ≤ m := by
      simp_rw [hcard]
      have hc : (∑ p : P.parts, p.val.card) = S.card := by
        simpa only [Finset.sum_coe_sort] using P.sum_card_parts
      exact hc.trans_le hS
    obtain ⟨R⟩ := hG.realises_family groups hne hd had hcount
    have himage (p : P.parts) : (groups p).image e = p.val := by
      ext y
      simp [groups]
    have hresult := R.map_iso e
    change Nonempty (TerminalRealisation H (fun p : P.parts => p.val))
    simpa only [himage] using (show Nonempty (TerminalRealisation H
      (fun p : P.parts => (groups p).image e)) from ⟨hresult⟩)

end HadwigerConstant.Knitting

namespace HadwigerConstant.Knitting

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Flatten two actual induced-subtype levels without changing any edge. -/
noncomputable def flattenInducedIso (A : Set V) (B : Set A) :
    (G.induce A).induce B ≃g G.induce (Subtype.val '' B) := by
  let f : B → (Subtype.val '' B) := fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
  have hi : Function.Injective f := by
    intro x y h
    have hv : x.val.val = y.val.val := congrArg (fun z : (Subtype.val '' B) => z.val) h
    exact Subtype.ext (Subtype.ext hv)
  have hs : Function.Surjective f := by
    rintro ⟨v, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact { toEquiv := Equiv.ofBijective f ⟨hi, hs⟩
          map_rel_iff' := by intro x y; rfl }

/-- A nested universal piece is universal on its original vertex names. -/
theorem Universal.lift_induced {A : Set V} {B : Set A} {m a s : ℕ}
    (h : Universal ((G.induce A).induce B) m a s) :
    Universal (G.induce (Subtype.val '' B)) m a s :=
  h.map_iso (flattenInducedIso A B)

end HadwigerConstant.Knitting
