import HadwigerConstant.Linkage.TreacherousModulo
import HadwigerConstant.Linkage.ClosureInvariance

/-! # Protected-side closures and the exclusions in TW Claims4.17--4.18 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L K : Partial G ends bound} {i : Fin k}

lemma Treacherous.unique {u v : V} (h : L.Treacherous i u v) {w : V}
    (hw : w ∈ L.side i true) (hadj : G.Adj u w) : w = v := by
  obtain ⟨j, p, hp, a, ha, hu, hv, hadjV, hl, hr, huniq⟩ := h
  exact huniq w hw hadj

/-- The actual union of T-sides of linkages related while the named set
is protected, omitting the protected vertices themselves. -/
noncomputable def restrictedClosure (L : Partial G ends bound) (i : Fin k) (A : Finset V) : Finset V :=
  Finset.univ.filter (fun v => ∃ K : Partial G ends bound,
    ModuloRelated i A L K ∧ v ∈ K.side i true \ A)

lemma mem_restrictedClosure {A : Finset V} {v : V} : v ∈ L.restrictedClosure i A ↔
    ∃ K : Partial G ends bound, ModuloRelated i A L K ∧ v ∈ K.side i true \ A := by
  simp only [restrictedClosure, Finset.mem_filter, Finset.mem_univ, true_and]

lemma restrictedClosure_subset (L : Partial G ends bound) (i : Fin k) (A : Finset V) :
    L.restrictedClosure i A ⊆ L.sideClosure i true := by
  intro v hv
  obtain ⟨K, hLK, hvK⟩ := mem_restrictedClosure.mp hv
  exact mem_sideClosure.mpr ⟨K, hLK.forget, (Finset.mem_sdiff.mp hvK).1⟩

lemma restrictedClosure_disjoint_protected (L : Partial G ends bound) (i : Fin k) (A : Finset V) :
    Disjoint (L.restrictedClosure i A) A := by
  apply Finset.disjoint_left.mpr
  intro v hv hvA
  obtain ⟨K, hLK, hvK⟩ := mem_restrictedClosure.mp hv
  exact (Finset.mem_sdiff.mp hvK).2 hvA

lemma side_sdiff_subset_restrictedClosure (L : Partial G ends bound) (i : Fin k) (A : Finset V) :
    L.side i true \ A ⊆ L.restrictedClosure i A := by
  intro v hv
  exact mem_restrictedClosure.mpr ⟨L, Relation.ReflTransGen.refl, hv⟩

/-- The S-closure exclusion in source Claim4.17 follows directly from
the already proved closure anticompleteness and the actual owner edge. -/
theorem Treacherous.not_in_S_closure (hL : L.IsMinimum) (hi : L.route i = none)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    {u v : V} (htr : L.Treacherous i u v) : u ∉ L.sideClosure i false := by
  intro hu
  have hv : v ∈ L.sideClosure i true := L.side_subset_closure i true htr.side
  exact (hL.side_closures_disjoint_anticomplete hi hbound hinj horder hdegree).2 u hu v hv htr.adjacent.symm

/-- The nonadjacency assertion in source Claim4.17, for any actually
protected owner and any different final T-side vertex. -/
theorem ModuloRelated.treacherous_nonadjacent {v u z : V} (h : ModuloRelated i {v} L K)
    (hL : L.IsOptimal i) (hsmall : (L.side i false).card ≤ (L.side i true).card)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (htr : L.Treacherous i u v) (hz : z ∈ K.side i true) (hzv : z ≠ v) : ¬ G.Adj u z := by
  intro hadj
  exact hzv ((h.treacherous hL hsmall hbound hinj horder hdegree htr).unique hz hadj)

/-- Source Claim4.18. Protecting a treacherous vertex's owner preserves
its actual membership in the linkage, so it cannot enter this closure. -/
theorem Treacherous.not_in_restricted_closure {A : Finset V}
    (hL : L.IsOptimal i) (hsmall : (L.side i false).card ≤ (L.side i true).card)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    {u v : V} (htr : L.Treacherous i u v) (hvA : v ∈ A) : u ∉ L.restrictedClosure i A := by
  intro hu
  obtain ⟨K, hLK, huK⟩ := mem_restrictedClosure.mp hu
  have hsingle : ModuloRelated i {v} L K := hLK.mono (by simpa using hvA)
  have htrK := hsingle.treacherous hL hsmall hbound hinj horder hdegree htr
  exact K.side_outside i true (Finset.mem_sdiff.mp huK).1 htrK.internal

end HadwigerConstant.Linkage.ThomasWollan.Partial
