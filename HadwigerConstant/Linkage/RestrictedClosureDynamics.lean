import HadwigerConstant.Linkage.RestrictedClosure

/-! # Actual protected flips and the dynamics of restricted closures -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L K : Partial G ends bound} {i : Fin k}

lemma protected_disjoint_vertices {A : Finset V} (hA : A ⊆ L.side i true) : Disjoint A L.vertices := by
  apply Finset.disjoint_left.mpr
  intro v hvA hvL
  exact L.side_outside i true (hA hvA) hvL

omit [Fintype V] in
lemma flip_disjoint_protected (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ)
    (ha : a + 2 ≤ p.length) (hl hr) {A : Finset V}
    (hA : Disjoint A L.vertices) (hvA : v ∉ A) :
    Disjoint A (flip hL j p hp v hv a ha hl hr).vertices := by
  apply Finset.disjoint_left.mpr
  intro w hwA hwK
  rw [flip_vertices] at hwK
  rcases Finset.mem_insert.mp hwK with hwv | hwL
  · exact hvA (hwv ▸ hwA)
  · exact Finset.disjoint_left.mp hA hwA (Finset.mem_of_mem_erase hwL)

lemma ModuloRelated.restricted_closure_eq {A : Finset V} (h : ModuloRelated i A L K)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    K.restrictedClosure i A = L.restrictedClosure i A := by
  ext v
  constructor
  · intro hv
    obtain ⟨J, hKJ, hvJ⟩ := mem_restrictedClosure.mp hv
    exact mem_restrictedClosure.mpr ⟨J, h.trans hKJ, hvJ⟩
  · intro hv
    obtain ⟨J, hLJ, hvJ⟩ := mem_restrictedClosure.mp hv
    exact mem_restrictedClosure.mpr ⟨J, (h.reverse hbound hinj horder hdegree).trans hLJ, hvJ⟩

lemma IsMinimum.restricted_exterior_in_T (hL : L.IsMinimum) (hi : L.route i = none)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    {A : Finset V} {v : V} (hvR : v ∈ L.restrictedClosure i A) (hv : v ∉ L.vertices) :
    v ∈ L.side i true := by
  have hvTclosure := L.restrictedClosure_subset i A hvR
  have hvunion : v ∈ L.side i false ∪ L.side i true := by
    rw [hL.sides_cover hbound hinj horder hdegree i hi]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
  rcases Finset.mem_union.mp hvunion with hvS | hvT
  · exact (Finset.disjoint_left.mp
      (hL.side_closures_disjoint_anticomplete hi hbound hinj horder hdegree).1
      (L.side_subset_closure i false hvS) hvTclosure).elim
  · exact hvT

/-- A three-neighbour middle that cannot enter the protected closure
must have this exterior vertex as its unique T-side neighbour. -/
theorem IsMinimum.missing_middle_treacherous (hL : L.IsMinimum) (hi : L.route i = none)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    {A : Finset V} (hA : A ⊆ L.side i true)
    (v : V) (hvR : v ∈ L.restrictedClosure i A) (hv : v ∉ L.vertices)
    (j : Fin k) (p : GraphPath G) (hp : L.route j = some p)
    (a : ℕ) (ha : a + 2 ≤ p.length) (hl : G.Adj v (p.walk.getVert a))
    (hm : G.Adj v (p.walk.getVert (a + 1))) (hr : G.Adj v (p.walk.getVert (a + 2)))
    (huR : p.walk.getVert (a + 1) ∉ L.restrictedClosure i A) :
    L.Treacherous i (p.walk.getVert (a + 1)) v := by
  have hvT := hL.restricted_exterior_in_T hi hbound hinj horder hdegree hvR hv
  have hvA : v ∉ A := fun h => Finset.disjoint_left.mp (L.restrictedClosure_disjoint_protected i A) hvR h
  refine ⟨j, p, hp, a, ha, rfl, hvT, hm, hl, hr, ?_⟩
  intro z hzT huz
  by_contra hzv
  have hproper : ∃ y ∈ (L.side i true).erase v, G.Adj (p.walk.getVert (a + 1)) y :=
    ⟨z, Finset.mem_erase.mpr ⟨hzv, hzT⟩, huz⟩
  let K := flip hL j p hp v hv a ha hl hr
  have hstep : ProperStep i true L K := ProperStep.intro L hL hi j p hp v hv a ha hl hm hr hvT hproper
  have hdisjL : Disjoint A L.vertices := protected_disjoint_vertices hA
  have hdisjK : Disjoint A K.vertices := flip_disjoint_protected hL j p hp v hv a ha hl hr hdisjL hvA
  have hmod : ModuloRelated i A L K := Relation.ReflTransGen.single ⟨Or.inr hstep, hdisjL, hdisjK⟩
  have huK : p.walk.getVert (a + 1) ∈ K.side i true :=
    (hL.flip_sides hbound hinj horder hdegree i hi j p hp v hv a ha hl hm hr true).2.mpr hproper
  have huL : p.walk.getVert (a + 1) ∈ L.vertices := by
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [branch_some j p hp]
    exact List.mem_toFinset.mpr (p.walk.getVert_mem_support _)
  have huA : p.walk.getVert (a + 1) ∉ A := fun h => Finset.disjoint_left.mp hdisjL h huL
  exact huR (mem_restrictedClosure.mpr ⟨K, hmod, Finset.mem_sdiff.mpr ⟨huK, huA⟩⟩)

end HadwigerConstant.Linkage.ThomasWollan.Partial
