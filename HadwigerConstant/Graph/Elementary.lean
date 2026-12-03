import HadwigerConstant.Graph.ListColoring
import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Elementary list-colouring facts

This file follows paper Lemma `del:elementary`, parts (i) and (ii).
For part (i), extend a subgraph's lists to the ambient graph and restrict a
colouring. For part (ii), colour the deleted vertices first, forbid the colours
of their neighbours in each remaining list, colour the remaining induced graph,
and glue the two proper colourings. No list-chromatic subadditivity is assumed.
-/

namespace HadwigerConstant.Graph

universe u v

variable {V : Type u} {α : Type v} {G : SimpleGraph V}

/-- Paper `del:elementary` (i), predicate form: every subgraph inherits choosability. -/
theorem Choosable.subgraph {k : ℕ} (h : Choosable G k) (H : G.Subgraph) :
    Choosable H.coe k :=
  (h.induce H.verts).mono_graph (fun _ _ hxy => H.adj_sub hxy)

/-- Paper `del:elementary` (i): a subgraph's list chromatic number cannot increase. -/
theorem listChromaticNumber_subgraph_le [Finite V] (H : G.Subgraph) :
    listChromaticNumber H.coe ≤ listChromaticNumber G :=
  listChromaticNumber_le_iff_choosable.mpr
    ((choosable_listChromaticNumber G).subgraph H)

/-- Paper `del:elementary` (i), induced-subgraph form used by deletion arguments. -/
theorem listChromaticNumber_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    listChromaticNumber (G.induce S) ≤ listChromaticNumber G :=
  listChromaticNumber_le_iff_choosable.mpr
    ((choosable_listChromaticNumber G).induce S)

/-- Paper `del:elementary` (ii), its list-extension argument over any palette.
Only colours on neighbours in `Z` are removed from a remaining vertex's list. -/
theorem listColorable_of_choosable_delete [Finite V] (Z : Set V) {s : ℕ}
    (h : Choosable (G.induce Zᶜ) s) (L : V → Finset α)
    (hL : ∀ x, s + Nat.card Z ≤ (L x).card) : ListColorable G L := by
  classical
  letI := Fintype.ofFinite Z
  have hZ (z : Z) : Nat.card Z ≤ (L z.val).card :=
    (Nat.le_add_left (Nat.card Z) s).trans (hL z.val)
  obtain ⟨cZ, hcZ⟩ := (choosable_card (G.induce Z)).listColorable
    (fun z => L z.val) hZ
  let forbidden (x : V) : Finset α :=
    (Finset.univ.filter (fun z : Z => G.Adj x z.val)).image cZ
  have forbidden_card (x : V) : (forbidden x).card ≤ Nat.card Z := by
    calc
      (forbidden x).card ≤
          (Finset.univ.filter (fun z : Z => G.Adj x z.val)).card :=
        Finset.card_image_le
      _ ≤ Fintype.card Z := Finset.card_le_univ _
      _ = Nat.card Z := Nat.card_eq_fintype_card.symm
  have mem_forbidden {x : V} (z : Z) (hxz : G.Adj x z.val) :
      cZ z ∈ forbidden x :=
    Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hxz⟩, rfl⟩
  let residual (x : (Zᶜ : Set V)) : Finset α := L x.val \ forbidden x.val
  have residual_card (x : (Zᶜ : Set V)) : s ≤ (residual x).card := by
    have hbound : s + (forbidden x.val).card ≤ (L x.val).card :=
      (Nat.add_le_add_left (forbidden_card x.val) s).trans (hL x.val)
    exact (Nat.le_sub_of_add_le hbound).trans (Finset.le_card_sdiff _ _)
  obtain ⟨cR, hcR⟩ := h.listColorable residual residual_card
  have residual_mem (x : (Zᶜ : Set V)) : cR x ∈ L x.val ∧ cR x ∉ forbidden x.val :=
    Finset.mem_sdiff.mp (hcR x)
  let c (x : V) : α := if hx : x ∈ Z then cZ ⟨x, hx⟩ else cR ⟨x, hx⟩
  refine ⟨SimpleGraph.Coloring.mk c ?_, ?_⟩
  · intro x y hxy heq
    by_cases hx : x ∈ Z
    · by_cases hy : y ∈ Z
      · apply cZ.valid (show (G.induce Z).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
        simpa [c, hx, hy] using heq
      · apply (residual_mem ⟨y, hy⟩).2
        have heq' : cZ ⟨x, hx⟩ = cR ⟨y, hy⟩ := by
          simpa [c, hx, hy] using heq
        rw [← heq']
        exact mem_forbidden ⟨x, hx⟩ hxy.symm
    · by_cases hy : y ∈ Z
      · apply (residual_mem ⟨x, hx⟩).2
        have heq' : cR ⟨x, hx⟩ = cZ ⟨y, hy⟩ := by
          simpa [c, hx, hy] using heq
        rw [heq']
        exact mem_forbidden ⟨y, hy⟩ hxy
      · apply cR.valid (show (G.induce Zᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
        simpa [c, hx, hy] using heq
  · intro x
    change c x ∈ L x
    by_cases hx : x ∈ Z
    · simpa [c, hx] using hcZ ⟨x, hx⟩
    · simpa [c, hx] using (residual_mem ⟨x, hx⟩).1

/-- Paper `del:elementary` (ii), predicate form of the proved deletion extension. -/
theorem Choosable.of_delete [Finite V] (Z : Set V) {s : ℕ}
    (h : Choosable (G.induce Zᶜ) s) : Choosable G (s + Nat.card Z) := by
  intro L hL
  exact listColorable_of_choosable_delete Z h L hL

/-- Paper `del:elementary` (ii), the additive inequality before rearranging. -/
theorem listChromaticNumber_le_delete_add_card [Finite V] (G : SimpleGraph V) (Z : Set V) :
    listChromaticNumber G ≤ listChromaticNumber (G.induce Zᶜ) + Nat.card Z :=
  listChromaticNumber_le_iff_choosable.mpr
    ((choosable_listChromaticNumber (G.induce Zᶜ)).of_delete Z)

/-- Paper `del:elementary` (ii), exactly its natural-number subtraction form. -/
theorem listChromaticNumber_sub_card_le_delete [Finite V] (G : SimpleGraph V) (Z : Set V) :
    listChromaticNumber G - Nat.card Z ≤ listChromaticNumber (G.induce Zᶜ) :=
  Nat.sub_le_iff_le_add.mpr (listChromaticNumber_le_delete_add_card G Z)

end HadwigerConstant.Graph
