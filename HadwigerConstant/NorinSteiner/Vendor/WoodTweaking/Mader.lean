import HadwigerConstant.NorinSteiner.Vendor.Graph.DensityConnectivity
import Mathlib

/-!
# A sharpened form of Mader's lemma (Lemma 6.5 of the paper)

Let `k ≥ 1` and let `G` be a non-null graph with density `γ = e(G)/v(G) ≥ 2k`.
Then `G` has a `(k+1)`-connected subgraph `H` with `δ(H) > γ`, `v(H) > 2γ'` and
`e(H) > γ' v(H) ≥ (γ - k) v(H)`, where `γ' = (γ + √(γ² - 2γk))/2`.

The helper lemmas in the first section are copied from
`HadwigerLean.Graph.DensityConnectivity` (Norin–Steiner), where they are private.
-/

namespace HadwigerConstant
namespace MaderAux

open HadwigerLean

universe u

variable {V : Type u} [Fintype V]

noncomputable def edgeCountOn (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact (G.edgeFinset ∩ S.sym2).card

theorem edgeCount_induce_eq_edgeCountOn (G : SimpleGraph V) (S : Finset V) :
    edgeCount (G.induce (S : Set V)) = edgeCountOn G S := by
  classical
  letI : Fintype ↥(S : Set V) := Subtype.fintype _
  have h := congrArg Finset.card (G.map_edgeFinset_induce (s := (S : Set V)))
  simp only [Finset.card_map] at h
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at h
  simpa [edgeCountOn, edgeCount] using h


theorem edgeCount_le_induce_add [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (hcover : A ∪ B = Finset.univ)
    (hnocross : ∀ ⦃x y : V⦄, x ∈ A → x ∉ B → y ∈ B → y ∉ A → ¬ G.Adj x y) :
    edgeCount G ≤ edgeCount (G.induce (A : Set V)) +
      edgeCount (G.induce (B : Set V)) := by
  classical
  have hedge : G.edgeFinset ⊆
      (G.edgeFinset ∩ A.sym2) ∪ (G.edgeFinset ∩ B.sym2) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he
      have hx : x ∈ A ∨ x ∈ B := by
        have hh : x ∈ A ∪ B := by rw [hcover]; simp
        simpa using hh
      have hy : y ∈ A ∨ y ∈ B := by
        have hh : y ∈ A ∪ B := by rw [hcover]; simp
        simpa using hh
      have hcross : x ∈ A → x ∉ B → y ∈ B → y ∉ A → False := by
        intro hxa hxb hyb hya
        exact hnocross hxa hxb hyb hya hxy
      have hcross' : x ∈ B → x ∉ A → y ∈ A → y ∉ B → False := by
        intro hxb hxa hya hyb
        exact hnocross hya hyb hxb hxa hxy.symm
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mk_mem_sym2_iff]
      tauto
  calc
    edgeCount G = G.edgeFinset.card := edgeCount_eq_card_edgeFinset G
    _ ≤ ((G.edgeFinset ∩ A.sym2) ∪ (G.edgeFinset ∩ B.sym2)).card :=
      Finset.card_le_card hedge
    _ ≤ (G.edgeFinset ∩ A.sym2).card + (G.edgeFinset ∩ B.sym2).card :=
      Finset.card_union_le _ _
    _ = edgeCount (G.induce (A : Set V)) + edgeCount (G.induce (B : Set V)) := by
      rw [edgeCount_induce_eq_edgeCountOn, edgeCount_induce_eq_edgeCountOn]
      unfold edgeCountOn
      congr 1 <;> congr 1 <;> ext e <;> simp

def DensityCut [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ A B : Finset V,
    A ∪ B = Finset.univ ∧
    (A ∩ B).card < k ∧
    (A \ B).Nonempty ∧
    (B \ A).Nonempty ∧
    (∀ ⦃x y : V⦄, x ∈ A → x ∉ B → y ∈ B → y ∉ A → ¬ G.Adj x y)
theorem densityCut_of_not_vertexConnected [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (horder : k < Fintype.card V)
    (hnot : ¬ VertexConnected G k) : DensityCut G k := by
  classical
  have hfail : ∃ U : Finset V, U.card < k ∧
      ¬ (G.induce (U : Set V)ᶜ).Connected := by
    by_contra hc
    apply hnot
    refine ⟨horder, ?_⟩
    intro U hU
    by_contra hn
    exact hc ⟨U, hU, hn⟩
  obtain ⟨U, hU, hconn⟩ := hfail
  let H := G.induce (U : Set V)ᶜ
  have hcomp : 0 < Uᶜ.card := by
    have hsum := Finset.card_compl_add_card U
    omega
  haveI : Nonempty ↥((U : Set V)ᶜ) := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcomp
    exact ⟨⟨v, by simpa using hv⟩⟩
  have hpre : ¬ H.Preconnected := by
    intro hp
    exact hconn ⟨hp⟩
  obtain ⟨x, y, hxy⟩ : ∃ x y : ↥((U : Set V)ᶜ), ¬ H.Reachable x y := by
    simpa [SimpleGraph.Preconnected] using hpre
  let R : Finset V := Finset.univ.filter fun z =>
    ∃ hz : z ∉ U, H.Reachable x ⟨z, hz⟩
  have hR (z : V) : z ∈ R ↔ ∃ hz : z ∉ U, H.Reachable x ⟨z, hz⟩ := by
    simp [R]
  let A : Finset V := U ∪ R
  let B : Finset V := Rᶜ
  have hdisj : Disjoint U R := by
    apply Finset.disjoint_left.mpr
    intro z hzU hzR
    obtain ⟨hz, _⟩ := (hR z).mp hzR
    exact hz hzU
  have hoverlap : A ∩ B = U := by
    ext z
    simp only [A, B, Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
    constructor
    · rintro ⟨hzU | hzR, hznotR⟩
      · exact hzU
      · exact (hznotR hzR).elim
    · intro hzU
      exact ⟨Or.inl hzU, Finset.disjoint_left.mp hdisj hzU⟩
  have hcover : A ∪ B = Finset.univ := by
    ext z
    simp only [A, B, Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
    by_cases hz : z ∈ R
    · exact Or.inl (Or.inr hz)
    · exact Or.inr hz
  have hxR : (x : V) ∈ R := (hR x).mpr ⟨x.property, SimpleGraph.Reachable.refl x⟩
  have hyR : (y : V) ∉ R := by
    intro hy
    obtain ⟨hyU, hyReach⟩ := (hR y).mp hy
    exact hxy (by simpa using hyReach)
  have hxleft : (A \ B).Nonempty := by
    refine ⟨x, ?_⟩
    simp [A, B, hxR]
  have hyright : (B \ A).Nonempty := by
    refine ⟨y, ?_⟩
    have hyU : (y : V) ∉ U := y.property
    simp [A, B, hyR, hyU]
  refine ⟨A, B, hcover, ?_, hxleft, hyright, ?_⟩
  · rw [hoverlap]
    exact hU
  intro a b haA haB hbB hbA hab
  have haR : a ∈ R := by
    rcases Finset.mem_union.mp haA with haU | haR
    · exact False.elim (haB (Finset.mem_compl.mpr (fun haR =>
        Finset.disjoint_left.mp hdisj haU haR)))
    · exact haR
  have hbnotR : b ∉ R := by
    intro hbR
    exact hbA (Finset.mem_union.mpr (Or.inr hbR))
  have hbU : b ∉ U := by
    intro hbU
    exact hbA (Finset.mem_union.mpr (Or.inl hbU))
  obtain ⟨haU, haReach⟩ := (hR a).mp haR
  have habH : H.Adj (⟨a, haU⟩ : ↥((U : Set V)ᶜ)) ⟨b, hbU⟩ := hab
  exact hbnotR ((hR b).mpr ⟨hbU, haReach.trans habH.reachable⟩)

theorem degree_lt_card_part [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) (hcover : A ∪ B = Finset.univ)
    (hnocross : ∀ ⦃x y : V⦄, x ∈ A → x ∉ B → y ∈ B → y ∉ A → ¬ G.Adj x y)
    {x : V} (hxA : x ∈ A) (hxB : x ∉ B) : G.degree x < A.card := by
  classical
  have hneighbors : G.neighborFinset x ⊆ A := by
    intro y hy
    by_contra hyA
    have hyB : y ∈ B := by
      have h : y ∈ A ∪ B := by rw [hcover]; simp
      rcases Finset.mem_union.mp h with hh | hh
      · exact False.elim (hyA hh)
      · exact hh
    exact hnocross hxA hxB hyB hyA ((G.mem_neighborFinset x y).mp hy)
  have hproper : G.neighborFinset x ⊂ A :=
    (Finset.ssubset_iff_of_subset hneighbors).mpr ⟨x, hxA, by simp⟩
  exact Finset.card_lt_card hproper

/-- Composing an embedding of a subtype with the subtype inclusion. -/
theorem comap_induce_trans {W : Type u} (G : SimpleGraph W) (S : Set W)
    {X : Type u} (f : X ↪ S) :
    (G.induce S).comap f = G.comap (f.trans (Function.Embedding.subtype (· ∈ S))) := rfl

/-- The conclusion of the induction: a `(k+1)`-connected subgraph, given by an
injective parametrisation, with minimum degree above `γ` and more than
`γ (v - k)` edges. -/
def MaderWitness {W : Type u} [Fintype W] (G : SimpleGraph W) (k : ℕ) (γ : ℝ) : Prop :=
  ∃ (X : Type u) (_ : Fintype X) (f : X ↪ W),
    VertexConnected (G.comap f) (k + 1) ∧
    (∀ x : X, γ < (((G.comap f).neighborSet x).ncard : ℝ)) ∧
    γ * ((Fintype.card X : ℝ) - k) < (edgeCount (G.comap f) : ℝ)

theorem MaderWitness.of_induce {W : Type u} [Fintype W]
    (G : SimpleGraph W) (S : Set W) [Fintype S] {k : ℕ} {γ : ℝ}
    (h : MaderWitness (G.induce S) k γ) : MaderWitness G k γ := by
  classical
  obtain ⟨X, instX, f, h1, h2, h3⟩ := h
  exact ⟨X, instX, f.trans (Function.Embedding.subtype (· ∈ S)), h1, h2, h3⟩

theorem ncard_neighborSet_eq_degree {W : Type u} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (v : W) : (G.neighborSet v).ncard = G.degree v := by
  rw [Set.ncard_eq_toFinset_card', ← G.card_neighborFinset_eq_degree]
  rfl

theorem MaderWitness.self {W : Type u} [instW : Fintype W] (G : SimpleGraph W) {k : ℕ} {γ : ℝ}
    (h1 : VertexConnected G (k + 1))
    (h2 : ∀ x : W, γ < ((G.neighborSet x).ncard : ℝ))
    (h3 : γ * ((Fintype.card W : ℝ) - k) < (edgeCount G : ℝ)) : MaderWitness G k γ :=
  ⟨W, instW, Function.Embedding.refl W, h1, h2, h3⟩

theorem edgeCount_le_choose (W : Type u) [Fintype W] (G : SimpleGraph W) :
    edgeCount G ≤ (Fintype.card W).choose 2 := by
  classical
  rw [edgeCount_eq_card_edgeFinset]
  exact SimpleGraph.card_edgeFinset_le_card_choose_two

/-- The induction behind Mader's lemma, with the density bound recorded. -/
theorem mader_aux (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) (hγ : 2 * (k : ℝ) ≤ γ) :
    ∀ (n : ℕ) (W : Type u) [Fintype W] (G : SimpleGraph W),
      Fintype.card W = n → 2 * k ≤ n →
      γ * ((n : ℝ) - k) < (edgeCount G : ℝ) → MaderWitness G k γ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W instW G hcard hn hadm
    classical
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hγpos : 0 ≤ γ := by linarith
    -- no admissible graph has exactly `2k` vertices
    have hn2 : 2 * k < n := by
      rcases Nat.lt_or_ge (2 * k) n with h | h
      · exact h
      · exfalso
        have hn' : n = 2 * k := by omega
        have hch := edgeCount_le_choose W G
        rw [hcard, hn'] at hch
        have hchR : (edgeCount G : ℝ) ≤ ((2 * k).choose 2 : ℕ) := by exact_mod_cast hch
        rw [Nat.cast_choose_two] at hchR
        rw [hn'] at hadm
        push_cast at hadm hchR
        nlinarith
    by_cases hlow : ∃ v : W, ((G.neighborSet v).ncard : ℝ) ≤ γ
    · obtain ⟨v, hv⟩ := hlow
      let H := G.induce (({v} : Set W)ᶜ)
      have hcardH : Fintype.card ↥(({v} : Set W)ᶜ) = n - 1 := by
        rw [card_compl_singleton_eq_sub_one, hcard]
      have hbal : edgeCount H + G.degree v = edgeCount G :=
        edgeCount_induce_compl_singleton_add_degree G v
      have hdeg : (G.degree v : ℝ) ≤ γ := by
        rw [← ncard_neighborSet_eq_degree]; exact hv
      have hadmH : γ * (((n - 1 : ℕ) : ℝ) - k) < (edgeCount H : ℝ) := by
        have hbalR : (edgeCount H : ℝ) + G.degree v = edgeCount G := by exact_mod_cast hbal
        have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [this]; nlinarith
      have hrec := ih (n - 1) (by omega) _ H hcardH (by omega) hadmH
      exact MaderWitness.of_induce G (({v} : Set W)ᶜ) hrec
    push Not at hlow
    by_cases hvc : VertexConnected G (k + 1)
    · exact MaderWitness.self G hvc hlow (by rw [hcard]; exact hadm)
    have horder : k + 1 < Fintype.card W := by omega
    obtain ⟨A, B, hcover, hoverlap, hleft, hright, hnocross⟩ :=
      densityCut_of_not_vertexConnected G (k + 1) horder hvc
    have hAcard : Fintype.card ↥(A : Set W) = A.card := by simpa using Fintype.card_coe A
    have hBcard : Fintype.card ↥(B : Set W) = B.card := by simpa using Fintype.card_coe B
    have hnocross' : ∀ ⦃x y : W⦄, x ∈ B → x ∉ A → y ∈ A → y ∉ B → ¬ G.Adj x y := by
      intro x y hxB hxA hyA hyB hxy
      exact hnocross hyA hyB hxB hxA hxy.symm
    have hcover' : B ∪ A = Finset.univ := by simpa [Finset.union_comm] using hcover
    have hAproper : A.card < n := by
      obtain ⟨v, hv⟩ := hright
      have hs : A ⊂ Finset.univ :=
        (Finset.ssubset_iff_of_subset (Finset.subset_univ A)).mpr
          ⟨v, Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩
      simpa [hcard] using Finset.card_lt_card hs
    have hBproper : B.card < n := by
      obtain ⟨v, hv⟩ := hleft
      have hs : B ⊂ Finset.univ :=
        (Finset.ssubset_iff_of_subset (Finset.subset_univ B)).mpr
          ⟨v, Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩
      simpa [hcard] using Finset.card_lt_card hs
    have hAmin : 2 * k ≤ A.card := by
      obtain ⟨v, hv⟩ := hleft
      have hv' := Finset.mem_sdiff.mp hv
      have hside := degree_lt_card_part G A B hcover hnocross hv'.1 hv'.2
      have hl := hlow v
      rw [ncard_neighborSet_eq_degree] at hl
      have : (2 * k : ℝ) < A.card := by
        have : (G.degree v : ℝ) < A.card := by exact_mod_cast hside
        linarith
      exact_mod_cast this.le
    have hBmin : 2 * k ≤ B.card := by
      obtain ⟨v, hv⟩ := hright
      have hv' := Finset.mem_sdiff.mp hv
      have hside := degree_lt_card_part G B A hcover' hnocross' hv'.1 hv'.2
      have hl := hlow v
      rw [ncard_neighborSet_eq_degree] at hl
      have : (2 * k : ℝ) < B.card := by
        have : (G.degree v : ℝ) < B.card := by exact_mod_cast hside
        linarith
      exact_mod_cast this.le
    by_cases hA : γ * ((A.card : ℝ) - k) < (edgeCount (G.induce (A : Set W)) : ℝ)
    · exact MaderWitness.of_induce G (A : Set W)
        (ih A.card hAproper _ (G.induce (A : Set W)) hAcard hAmin hA)
    by_cases hB : γ * ((B.card : ℝ) - k) < (edgeCount (G.induce (B : Set W)) : ℝ)
    · exact MaderWitness.of_induce G (B : Set W)
        (ih B.card hBproper _ (G.induce (B : Set W)) hBcard hBmin hB)
    push Not at hA hB
    have hsum : A.card + B.card = n + (A ∩ B).card := by
      have h := Finset.card_union_add_card_inter A B
      rw [hcover] at h
      simpa [hcard] using h.symm
    have hsumR : (A.card : ℝ) + B.card = n + (A ∩ B).card := by exact_mod_cast hsum
    have hovR : ((A ∩ B).card : ℝ) ≤ k := by
      have : (A ∩ B).card ≤ k := by omega
      exact_mod_cast this
    have hcount := edgeCount_le_induce_add G A B hcover hnocross
    have hcountR : (edgeCount G : ℝ) ≤ edgeCount (G.induce (A : Set W)) +
        edgeCount (G.induce (B : Set W)) := by exact_mod_cast hcount
    nlinarith

end MaderAux

open MaderAux in
/-- **Lemma 6.5 (sharpened Mader).** Let `k ≥ 1` and let `G` be a non-null graph with
density `γ = e(G)/v(G) ≥ 2k`, and let `γ' = (γ + √(γ² - 2γk))/2`. Then `G` has a
`(k+1)`-connected subgraph `H` (given by an injective parametrisation) with
`δ(H) > γ`, `v(H) > 2γ'` and `e(H) > γ' v(H) ≥ (γ - k) v(H)`. -/
theorem mader_sharp {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hne : 0 < Fintype.card V) (hγ : 2 * (k : ℝ) ≤ HadwigerLean.edgeDensity G) :
    let γ := HadwigerLean.edgeDensity G
    let γ' := (γ + Real.sqrt (γ ^ 2 - 2 * γ * k)) / 2
    ∃ (X : Type u) (_ : Fintype X) (f : X ↪ V),
      HadwigerLean.VertexConnected (G.comap f) (k + 1) ∧
      (∀ x : X, γ < (((G.comap f).neighborSet x).ncard : ℝ)) ∧
      2 * γ' < (Fintype.card X : ℝ) ∧
      γ' * (Fintype.card X : ℝ) < (HadwigerLean.edgeCount (G.comap f) : ℝ) ∧
      (γ - k) * (Fintype.card X : ℝ) ≤ γ' * (Fintype.card X : ℝ) := by
  intro γ γ'
  classical
  set n := Fintype.card V with hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hne
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (HadwigerLean.edgeCount G : ℝ) = γ * n := by
    simp only [γ, HadwigerLean.edgeDensity]; rw [← hn]; field_simp
  -- `n ≥ 4k + 1`, so `G` is admissible
  have hch := edgeCount_le_choose V G
  have hchR : (HadwigerLean.edgeCount G : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by exact_mod_cast hch
  rw [Nat.cast_choose_two] at hchR
  have hn2k : 2 * k ≤ n := by
    have : (2 * k : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hadm : γ * ((n : ℝ) - k) < (HadwigerLean.edgeCount G : ℝ) := by
    rw [he]; nlinarith
  obtain ⟨X, instX, f, hconn, hdeg, hedge⟩ := mader_aux k hk γ hγ n V G rfl hn2k hadm
  letI := instX
  refine ⟨X, instX, f, hconn, hdeg, ?_⟩
  set m := Fintype.card X with hm
  set H := G.comap f
  have hmR : (m : ℝ) = Fintype.card X := rfl
  -- `m > γ`, from a vertex of degree above `γ`
  have hXne : Nonempty X := by
    have := hconn.1
    exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x0⟩ := hXne
  have hdegle : ((H.neighborSet x0).ncard : ℝ) ≤ (m : ℝ) - 1 := by
    have h1 : (H.neighborSet x0).ncard = H.degree x0 := ncard_neighborSet_eq_degree H x0
    have h2 : H.degree x0 < m := H.degree_lt_card_verts x0
    rw [h1]
    have : (H.degree x0 : ℝ) + 1 ≤ m := by exact_mod_cast h2
    linarith
  have hmγ : γ < m := by linarith [hdeg x0]
  -- `e(H) ≤ m(m-1)/2`
  have hchH := edgeCount_le_choose X H
  have hchHR : (HadwigerLean.edgeCount H : ℝ) ≤ ((m.choose 2 : ℕ) : ℝ) := by exact_mod_cast hchH
  rw [Nat.cast_choose_two] at hchHR
  have hγ0 : 0 ≤ γ := by linarith
  have hdisc : 0 ≤ γ ^ 2 - 2 * γ * k := by nlinarith
  set ρ := Real.sqrt (γ ^ 2 - 2 * γ * k) with hρ
  have hρsq : ρ ^ 2 = γ ^ 2 - 2 * γ * k := Real.sq_sqrt hdisc
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρle : ρ ≤ γ := by nlinarith
  have hρge : γ - 2 * k ≤ ρ := by nlinarith
  -- `m > γ + ρ`
  have hm2 : γ + ρ < m := by
    by_contra hc
    push Not at hc
    have h1 : (m : ℝ) - γ ≤ ρ := by linarith
    have h2 : 0 < (m : ℝ) - γ := by linarith
    have h3 : ((m : ℝ) - γ) ^ 2 ≤ ρ ^ 2 := by nlinarith
    nlinarith
  have hγ'def : γ' = (γ + ρ) / 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hγ'def]; linarith
  · rw [hγ'def]
    nlinarith [mul_le_mul_of_nonneg_left hm2.le (by linarith : (0 : ℝ) ≤ γ - ρ)]
  · rw [hγ'def]
    have : γ - k ≤ (γ + ρ) / 2 := by linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)

end HadwigerConstant
