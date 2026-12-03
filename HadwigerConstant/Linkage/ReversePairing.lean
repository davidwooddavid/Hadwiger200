import HadwigerConstant.Linkage.OneSidedMinimum

/-! # Actual reversal of prescribed pairs and partial linkage paths -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V}

def reverseRoutePath (p : GraphPath G) : GraphPath G :=
  ⟨p.finish, p.start, p.walk.reverse, p.simple.reverse⟩

omit [DecidableEq V] in
lemma reverseRoutePath_length (p : GraphPath G) : (reverseRoutePath p).length = p.length := by
  exact p.walk.length_reverse

lemma routeSupport_reverseWith (ends' : Fin k → Bool → V)
    (h0 : ∀ j, ends' j false = ends j true) (h1 : ∀ j, ends' j true = ends j false)
    (j : Fin k) (r : Option (GraphPath G)) :
    routeSupport ends' j (r.map reverseRoutePath) = routeSupport ends j r := by
  cases r with
  | none =>
    simp only [Option.map_none, routeSupport, h0, h1]
    exact Finset.pair_comm _ _
  | some p =>
    ext v
    simp only [Option.map_some, routeSupport, reverseRoutePath, SimpleGraph.Walk.support_reverse,
      List.mem_toFinset, List.mem_reverse]

noncomputable def reverseWith (L : Partial G ends bound) (ends' : Fin k → Bool → V)
    (h0 : ∀ j, ends' j false = ends j true) (h1 : ∀ j, ends' j true = ends j false) :
    Partial G ends' bound where
  route j := (L.route j).map reverseRoutePath
  start := by
    intro j q hq
    cases hp : L.route j with
    | none => simp only [hp, Option.map_none, reduceCtorEq] at hq
    | some p =>
      have heq : reverseRoutePath p = q := Option.some.inj (by simpa only [hp, Option.map_some] using hq)
      subst q
      exact (L.finish j p hp).trans (h0 j).symm
  finish := by
    intro j q hq
    cases hp : L.route j with
    | none => simp only [hp, Option.map_none, reduceCtorEq] at hq
    | some p =>
      have heq : reverseRoutePath p = q := Option.some.inj (by simpa only [hp, Option.map_some] using hq)
      subst q
      exact (L.start j p hp).trans (h1 j).symm
  length := by
    intro j q hq
    cases hp : L.route j with
    | none => simp only [hp, Option.map_none, reduceCtorEq] at hq
    | some p =>
      have heq : reverseRoutePath p = q := Option.some.inj (by simpa only [hp, Option.map_some] using hq)
      subst q
      exact (reverseRoutePath_length p).trans_le (L.length j p hp)
  disjoint := by
    intro j l hjl
    simpa only [routeSupport_reverseWith ends' h0 h1] using L.disjoint hjl

lemma reverseWith_branch (L : Partial G ends bound) (ends' : Fin k → Bool → V)
    (h0 : ∀ j, ends' j false = ends j true) (h1 : ∀ j, ends' j true = ends j false) (j : Fin k) :
    (L.reverseWith ends' h0 h1).branch j = L.branch j :=
  routeSupport_reverseWith ends' h0 h1 j (L.route j)

lemma reverseWith_vertices (L : Partial G ends bound) (ends' : Fin k → Bool → V)
    (h0 : ∀ j, ends' j false = ends j true) (h1 : ∀ j, ends' j true = ends j false) :
    (L.reverseWith ends' h0 h1).vertices = L.vertices := by
  unfold vertices
  apply Finset.biUnion_congr rfl
  intro j _
  exact reverseWith_branch L ends' h0 h1 j

lemma reverseWith_order (L : Partial G ends bound) (ends' : Fin k → Bool → V)
    (h0 : ∀ j, ends' j false = ends j true) (h1 : ∀ j, ends' j true = ends j false) :
    (L.reverseWith ends' h0 h1).order = L.order := congrArg Finset.card (reverseWith_vertices L ends' h0 h1)

lemma reverseWith_resolvedCount (L : Partial G ends bound) (ends' : Fin k → Bool → V)
    (h0 : ∀ j, ends' j false = ends j true) (h1 : ∀ j, ends' j true = ends j false) :
    (L.reverseWith ends' h0 h1).resolvedCount = L.resolvedCount := by
  have heq : (L.reverseWith ends' h0 h1).resolved = L.resolved := by
    ext j
    simp only [resolved, reverseWith, Option.isSome_map]
  exact congrArg Finset.card heq

lemma IsMinimum.reverseWith {L : Partial G ends bound} (hL : L.IsMinimum)
    (ends' : Fin k → Bool → V)
    (h0 : ∀ j, ends' j false = ends j true) (h1 : ∀ j, ends' j true = ends j false) :
    (L.reverseWith ends' h0 h1).IsMinimum := by
  constructor
  · intro K
    have hh := hL.1 (K.reverseWith ends (fun j => (h1 j).symm) (fun j => (h0 j).symm))
    rw [reverseWith_resolvedCount] at hh
    rw [reverseWith_resolvedCount]
    exact hh
  · intro K hres
    have hresBack : (K.reverseWith ends (fun j => (h1 j).symm) (fun j => (h0 j).symm)).resolvedCount = L.resolvedCount := by
      rw [reverseWith_resolvedCount, hres, reverseWith_resolvedCount]
    have hh := hL.2 _ hresBack
    rw [reverseWith_order] at hh
    rw [reverseWith_order]
    exact hh

lemma reverseWith_unresolved (L : Partial G ends bound) (ends' : Fin k → Bool → V)
    (h0 : ∀ j, ends' j false = ends j true) (h1 : ∀ j, ends' j true = ends j false)
    (i : Fin k) (hi : L.route i = none) : (L.reverseWith ends' h0 h1).route i = none := by
  simp only [reverseWith, hi, Option.map_none]

variable [Fintype V]

lemma reverseWith_firstNeighbors (L : Partial G ends bound) (ends' : Fin k → Bool → V)
    (h0 : ∀ j, ends' j false = ends j true) (h1 : ∀ j, ends' j true = ends j false)
    (i : Fin k) (b : Bool) :
    (L.reverseWith ends' h0 h1).firstNeighbors i b = L.firstNeighbors i (!b) := by
  cases b
  · simp only [firstNeighbors, reverseWith_vertices]
    exact congrArg (fun x => G.neighborFinset x \ L.vertices) (h0 i)
  · simp only [firstNeighbors, reverseWith_vertices]
    exact congrArg (fun x => G.neighborFinset x \ L.vertices) (h1 i)

lemma reverseWith_side (L : Partial G ends bound) (ends' : Fin k → Bool → V)
    (h0 : ∀ j, ends' j false = ends j true) (h1 : ∀ j, ends' j true = ends j false)
    (i : Fin k) (b : Bool) : (L.reverseWith ends' h0 h1).side i b = L.side i (!b) := by
  ext v
  simp only [mem_side, reverseWith_vertices, reverseWith_firstNeighbors]

lemma NoBothSides.reverseWith (hNoBoth : NoBothSides G ends bound)
    (ends' : Fin k → Bool → V)
    (h0 : ∀ j, ends' j false = ends j true) (h1 : ∀ j, ends' j true = ends j false) :
    NoBothSides G ends' bound := by
  rintro ⟨K, i, hK, hi, hS, hT⟩
  let J := K.reverseWith ends (fun j => (h1 j).symm) (fun j => (h0 j).symm)
  have hJ : J.IsMinimum := hK.reverseWith ends (fun j => (h1 j).symm) (fun j => (h0 j).symm)
  have hiJ : J.route i = none := reverseWith_unresolved K ends _ _ i hi
  have hJS : J.side i false = K.side i true := reverseWith_side K ends _ _ i false
  have hJT : J.side i true = K.side i false := reverseWith_side K ends _ _ i true
  exact hNoBoth ⟨J, i, hJ, hiJ, hJS.symm ▸ hT, hJT.symm ▸ hS⟩

end HadwigerConstant.Linkage.ThomasWollan.Partial
