import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.Mader
import HadwigerConstant.NorinSteiner.Vendor.Graph.ChromaticSlice
import HadwigerConstant.NorinSteiner.Vendor.Graph.Linkedness.Massed
import Mathlib

/-!
# The hub (Lemma 7.1 of the paper)

Let `m ≥ 1` and `q = ⌈25m/2⌉ + 1`. Every graph `F` with `χ(F) ≥ q` has an `m`-linked
induced subgraph `H₀` with `v(H₀) > 10m` and `χ(H₀) ≤ q`.

The proof uses Lemma 6.5 (`mader_sharp`) and the density form of the Thomas–Wollan
linkage theorem, which is stated here as the hypothesis `TWDensity`.
-/

namespace HadwigerConstant

open HadwigerLean

universe u

/-- Thomas and Wollan, Corollary 1.2: every `2m`-connected graph with at least `5m`
edges per vertex is `m`-linked. -/
def TWDensity : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) (m : ℕ), 1 ≤ m →
    VertexConnected H (2 * m) → (5 * m : ℝ) * Fintype.card W ≤ (edgeCount H : ℝ) →
    Linkedness.KLinked H m

section Critical

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Extending a colouring of `G[s - v]` to `G[s]` when `v` has few neighbours in `s`.
This is the inner step of `HadwigerLean.colorable_of_induced_low_degree`. -/
theorem colorable_of_erase (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V)
    (hv : v ∈ s) (d : ℕ) (hcol : (G.induce (s.erase v : Set V)).Colorable d)
    (hdeg : (G.induce (s : Set V)).degree ⟨v, hv⟩ < d) :
    (G.induce (s : Set V)).Colorable d := by
  classical
  let t : Finset V := s.erase v
  let C : (G.induce (t : Set V)).Coloring (Fin d) := Classical.choice hcol
  let N : Finset V := G.neighborFinset v ∩ s
  have hNmap : N =
      ((G.induce (s : Set V)).neighborFinset ⟨v, hv⟩).map
        (.subtype (· ∈ (s : Set V))) := by
    ext x
    simp [N, SimpleGraph.mem_neighborFinset, and_comm, and_left_comm]
  have hNcard : N.card < d := by
    rw [hNmap, Finset.card_map]
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hdeg
  have hNa {x : V} (hx : x ∈ N) : G.Adj v x :=
    (G.mem_neighborFinset v x).mp (Finset.mem_inter.mp hx).1
  have hNs {x : V} (hx : x ∈ N) : x ∈ s := (Finset.mem_inter.mp hx).2
  have hNt {x : V} (hx : x ∈ N) : x ∈ t :=
    Finset.mem_erase.mpr ⟨(G.ne_of_adj (hNa hx)).symm, hNs hx⟩
  let neighborColor : N → Fin d := fun x => C ⟨x.1, hNt x.2⟩
  let used : Finset (Fin d) := Finset.univ.image neighborColor
  have hused : used.card ≤ N.card := by
    simpa [used] using
      (Finset.card_image_le (s := (Finset.univ : Finset N)) (f := neighborColor))
  have hmissing : ∃ a : Fin d, a ∉ used := by
    by_contra h
    push Not at h
    have hsubset : (Finset.univ : Finset (Fin d)) ⊆ used := fun a _ => h a
    have hcard := Finset.card_le_card hsubset
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨a, ha⟩ := hmissing
  let color : {x : V // x ∈ (s : Set V)} → Fin d := fun x =>
    if hx : x.1 = v then a else C ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro x y hxy
  change G.Adj x.1 y.1 at hxy
  by_cases hx : x.1 = v
  · by_cases hy : y.1 = v
    · rw [hx, hy] at hxy
      exact False.elim (G.irrefl hxy)
    · have hyN : y.1 ∈ N := by
        apply Finset.mem_inter.mpr
        exact ⟨(G.mem_neighborFinset v y.1).mpr (by simpa only [hx] using hxy), y.2⟩
      have hcy : C ⟨y.1, hNt hyN⟩ ∈ used := by
        apply Finset.mem_image.mpr
        exact ⟨⟨y.1, hyN⟩, Finset.mem_univ _, rfl⟩
      intro heq
      have heq' : a = C ⟨y.1, hNt hyN⟩ := by
        simpa only [color, dif_pos hx, dif_neg hy] using heq
      exact ha (heq' ▸ hcy)
  · by_cases hy : y.1 = v
    · have hxN : x.1 ∈ N := by
        apply Finset.mem_inter.mpr
        exact ⟨(G.mem_neighborFinset v x).mpr (by simpa only [hy] using hxy.symm), x.2⟩
      have hcx : C ⟨x.1, hNt hxN⟩ ∈ used := by
        apply Finset.mem_image.mpr
        exact ⟨⟨x.1, hxN⟩, Finset.mem_univ _, rfl⟩
      intro heq
      have heq' : C ⟨x.1, hNt hxN⟩ = a := by
        simpa only [color, dif_neg hx, dif_pos hy] using heq
      exact ha (heq' ▸ hcx)
    · have hxy' : (G.induce (t : Set V)).Adj
          ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
          ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ := hxy
      simpa only [color, dif_neg hx, dif_neg hy] using C.valid hxy'

/-- A vertex-critical induced subgraph: if `χ(F) ≥ q ≥ 1`, then some induced subgraph
`F[S]` has `χ(F[S]) = q` and minimum degree at least `q - 1`. -/
theorem exists_critical (F : SimpleGraph V) [DecidableRel F.Adj] (q : ℕ) (hq1 : 1 ≤ q)
    (hq : q ≤ chromatic F) :
    ∃ S : Finset V, chromatic (F.induce (S : Set V)) = q ∧
      ∀ (v : V) (hv : v ∈ S), q - 1 ≤ (F.induce (S : Set V)).degree ⟨v, hv⟩ := by
  classical
  let P : Finset (Finset V) :=
    Finset.univ.filter fun S => q ≤ chromatic (F.induce (S : Set V))
  have hP : P.Nonempty := by
    refine ⟨Finset.univ, ?_⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [chromatic_induce_univ_finset]; exact hq
  obtain ⟨S, hSP, hSmin⟩ := Finset.exists_min_image P Finset.card hP
  have hS : q ≤ chromatic (F.induce (S : Set V)) := by
    simpa [P] using hSP
  have herase : ∀ v ∈ S, chromatic (F.induce (S.erase v : Set V)) < q := by
    intro v hv
    by_contra hc
    push Not at hc
    have hmem : S.erase v ∈ P := by simpa [P] using hc
    have := hSmin _ hmem
    have := Finset.card_erase_lt_of_mem hv
    omega
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have : chromatic (F.induce ((∅ : Finset V) : Set V)) = 0 := by
      rw [chromatic_eq_zero_iff]
      simp
    omega
  obtain ⟨v0, hv0⟩ := hSne
  have hle : chromatic (F.induce (S : Set V)) ≤ q := by
    have h1 := chromatic_induce_le_erase_add_one F S v0 hv0
    have h2 := herase v0 hv0
    omega
  refine ⟨S, le_antisymm hle hS, ?_⟩
  intro v hv
  by_contra hdeg
  push Not at hdeg
  have hcol : (F.induce (S.erase v : Set V)).Colorable (q - 1) := by
    apply (chromatic_le_iff_colorable _ _).mp
    have := herase v hv
    omega
  have hcolS := colorable_of_erase F S v hv (q - 1) hcol hdeg
  have := (chromatic_le_iff_colorable _ _).mpr hcolS
  omega

end Critical

/-- **Lemma 7.1 (the hub), conditional on `TWDensity`.** Let `m ≥ 1` and
`q = ⌈25m/2⌉ + 1`. If `χ(F) ≥ q`, then `F` has an `m`-linked induced subgraph
(given by an injective parametrisation `g`) with more than `10m` vertices and
chromatic number at most `q`. -/
theorem hub (hTW : TWDensity.{u}) {V : Type u} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (m : ℕ) (hm : 1 ≤ m)
    (hχ : ⌈(25 * m : ℝ) / 2⌉₊ + 1 ≤ chromatic F) :
    ∃ (X : Type u) (_ : Fintype X) (_ : DecidableEq X) (g : X ↪ V),
      Linkedness.KLinked (F.comap g) m ∧ 10 * m < Fintype.card X ∧
      chromatic (F.comap g) ≤ ⌈(25 * m : ℝ) / 2⌉₊ + 1 := by
  classical
  set q := ⌈(25 * m : ℝ) / 2⌉₊ + 1 with hqdef
  obtain ⟨S, hSχ, hSdeg⟩ := exists_critical F q (by omega) hχ
  -- `S` is non-empty, so `F0` has vertices
  have hSne : 0 < Fintype.card ↥(S : Set V) := by
    rw [show Fintype.card ↥(S : Set V) = S.card by simpa using Fintype.card_coe S]
    rcases Finset.eq_empty_or_nonempty S with h | h
    · subst h
      have : chromatic (F.induce ((∅ : Finset V) : Set V)) = 0 := by
        rw [chromatic_eq_zero_iff]; simp
      omega
    · exact h.card_pos
  set F0 := F.induce (S : Set V) with hF0
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq1 : (25 * m : ℝ) / 2 ≤ ((q - 1 : ℕ) : ℝ) := by
    have : q - 1 = ⌈(25 * m : ℝ) / 2⌉₊ := by omega
    rw [this]; exact Nat.le_ceil _
  -- density of `F0` is at least `25m/4`
  have hdens : (25 * m : ℝ) / 4 ≤ edgeDensity F0 := by
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges F0
    have hlow : ∀ x : ↥(S : Set V), q - 1 ≤ F0.degree x := fun x => hSdeg x.1 x.2
    have hge : Fintype.card ↥(S : Set V) * (q - 1) ≤ ∑ x, F0.degree x := by
      calc Fintype.card ↥(S : Set V) * (q - 1) = ∑ _x : ↥(S : Set V), (q - 1) := by
            simp
        _ ≤ ∑ x, F0.degree x := Finset.sum_le_sum fun x _ => hlow x
    have hE : edgeCount F0 = F0.edgeFinset.card := edgeCount_eq_card_edgeFinset F0
    have hgeR : (Fintype.card ↥(S : Set V) : ℝ) * ((q - 1 : ℕ) : ℝ) ≤
        2 * (edgeCount F0 : ℝ) := by
      have : Fintype.card ↥(S : Set V) * (q - 1) ≤ 2 * edgeCount F0 := by
        rw [hE, ← hsum]; exact hge
      exact_mod_cast this
    have hnR : (0 : ℝ) < Fintype.card ↥(S : Set V) := by exact_mod_cast hSne
    unfold edgeDensity
    rw [le_div_iff₀ hnR]
    nlinarith
  have hdens2 : 2 * ((2 * m : ℕ) : ℝ) ≤ edgeDensity F0 := by push_cast; nlinarith
  obtain ⟨X, instX, f, hconn, -, hord, hedge, -⟩ :=
    mader_sharp F0 (2 * m) (by omega) hSne hdens2
  letI := instX
  set γ := edgeDensity F0 with hγ
  set γ' := (γ + Real.sqrt (γ ^ 2 - 2 * γ * ((2 * m : ℕ) : ℝ))) / 2 with hγ'
  -- `γ' ≥ 5m`
  have h5 : (5 * m : ℝ) ≤ γ' := by
    rw [hγ']
    push_cast
    by_cases hbig : (10 * m : ℝ) ≤ γ
    · have := Real.sqrt_nonneg (γ ^ 2 - 2 * γ * (2 * (m : ℝ)))
      linarith
    · push Not at hbig
      have hsq : (10 * m - γ) ≤ Real.sqrt (γ ^ 2 - 2 * γ * (2 * (m : ℝ))) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith
      linarith
  set H := F0.comap f with hH
  have hXcard : (10 * m : ℝ) < Fintype.card X := by linarith
  have hconn2 : VertexConnected H (2 * m) := hconn.of_le (by omega)
  have hedge5 : (5 * m : ℝ) * Fintype.card X ≤ (edgeCount H : ℝ) := by
    have : (5 * m : ℝ) * Fintype.card X ≤ γ' * Fintype.card X :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    linarith
  have hlink : Linkedness.KLinked H m := hTW X H m hm hconn2 hedge5
  let g : X ↪ V := f.trans (Function.Embedding.subtype (· ∈ (S : Set V)))
  refine ⟨X, instX, inferInstance, g, hlink, ?_, ?_⟩
  · exact_mod_cast hXcard
  · -- `χ(H) ≤ χ(F0) = q`
    have hcol : F0.Colorable q := by
      rw [← hSχ]; exact colorable_chromatic F0
    obtain ⟨C⟩ := hcol
    have : (F.comap g).Colorable q := ⟨C.comp (SimpleGraph.Embedding.comap f F0).toHom⟩
    exact (chromatic_le_iff_colorable _ _).mpr this

end HadwigerConstant
