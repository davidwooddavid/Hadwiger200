import HadwigerConstant.CriticalConnectivity.OptimalClasses
import HadwigerConstant.Knitting.Contained
import HadwigerConstant.RootedHosts.ProtectedDefinitions

/-! # Actual finite cut colour classes and all their partition properties -/
set_option autoImplicit false
namespace HadwigerConstant.CriticalConnectivity
open Graph Knitting RootedHosts
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable def colourPart (S : Finset V) {n : ℕ}
    (c : (G.induce (S : Set V)).Coloring (Fin n)) (i : Fin n) : Finset V :=
  (Finset.univ.filter (fun x : (S : Set V) => c x = i)).image Subtype.val

omit [Fintype V] in
lemma mem_colourPart (S : Finset V) {n : ℕ}
    (c : (G.induce (S : Set V)).Coloring (Fin n)) (i : Fin n) (v : V) :
    v ∈ colourPart S c i ↔ ∃ hv : v ∈ S, c ⟨v, hv⟩ = i := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact ⟨x.property, (Finset.mem_filter.mp hx).2⟩
  · rintro ⟨hv, hc⟩
    exact Finset.mem_image.mpr ⟨⟨v, hv⟩, by simp [hc], rfl⟩

omit [Fintype V] in
lemma colourPart_subset (S : Finset V) {n : ℕ}
    (c : (G.induce (S : Set V)).Coloring (Fin n)) (i : Fin n) : colourPart S c i ⊆ S := by
  intro x hx
  exact ((mem_colourPart S c i x).mp hx).choose

omit [Fintype V] in
lemma colourPart_disjoint (S : Finset V) {n : ℕ}
    (c : (G.induce (S : Set V)).Coloring (Fin n)) : Pairwise fun i j =>
    Disjoint (colourPart S c i) (colourPart S c j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hxS, hxi⟩ := (mem_colourPart S c i x).mp hx
  obtain ⟨_, hxj⟩ := (mem_colourPart S c j x).mp hy
  exact hij (hxi.symm.trans hxj)

omit [Fintype V] in
lemma mem_own_colourPart (S : Finset V) {n : ℕ}
    (c : (G.induce (S : Set V)).Coloring (Fin n)) (x : (S : Set V)) :
    x.val ∈ colourPart S c (c x) := (mem_colourPart S c _ x.val).mpr ⟨x.property, rfl⟩

omit [Fintype V] in
lemma colourPart_nonempty (S : Finset V) {n : ℕ}
    (c : (G.induce (S : Set V)).Coloring (Fin n)) (hc : Function.Surjective c) (i : Fin n) :
    (colourPart S c i).Nonempty := by
  obtain ⟨x, hx⟩ := hc i
  exact ⟨x.val, (mem_colourPart S c i x.val).mpr ⟨x.property, hx⟩⟩

omit [Fintype V] in
lemma colourPart_independent (S : Finset V) {n : ℕ}
    (c : (G.induce (S : Set V)).Coloring (Fin n)) (i : Fin n) :
    G.IsIndepSet (colourPart S c i : Set V) := by
  intro x hx y hy _hxy hAdj
  obtain ⟨hxS, hxi⟩ := (mem_colourPart S c i x).mp hx
  obtain ⟨hyS, hyi⟩ := (mem_colourPart S c i y).mp hy
  exact c.valid (show (G.induce (S : Set V)).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from hAdj) (hxi.trans hyi.symm)

lemma optimal_colourParts_touch (S : Finset V)
    (c : (G.induce (S : Set V)).Coloring (Fin (chromaticNumberNat (G.induce (S : Set V))))) :
    ∀ i j, i ≠ j → AdjacentSets G (colourPart S c i : Set V) (colourPart S c j : Set V) := by
  intro i j hij
  obtain ⟨x, y, hxi, hyj, hAdj⟩ := optimal_classes_touch c i j hij
  exact ⟨x.val, (mem_colourPart S c i x.val).mpr ⟨x.property, hxi⟩,
    y.val, (mem_colourPart S c j y.val).mpr ⟨y.property, hyj⟩, hAdj⟩

omit [Fintype V] in
lemma colourParts_admissible (S : Finset V) {n : ℕ}
    (c : (G.induce (S : Set V)).Coloring (Fin n)) (hc : Function.Surjective c) :
    AdmissibleFamily (colourPart S c) S.card S.card := by
  have hcard : n ≤ S.card := by
    have hh := Fintype.card_le_of_surjective c hc
    have hS : Fintype.card (S : Set V) = S.card := by
      apply Fintype.card_of_finset' S
      intro x
      rfl
    simpa only [Fintype.card_fin, hS] using hh
  refine ⟨fun i => Finset.card_le_card (colourPart_subset S c i), ?_⟩
  exact (Finset.card_filter_le _ _).trans (by simpa using hcard)

end HadwigerConstant.CriticalConnectivity
