import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.TW16Defs

/-!
# Thomas–Wollan Theorem 1.6, task T3: the flip calculus (Claims 4.6–4.9, F1, M1, M2)

Blueprint `HadwigerConstant/TW16_blueprint.md`, §5 and §8 (M1, M2).

Each theorem takes `S : Setting G P` (for uniformity; mostly unused) and, as explicit
hypotheses, the claim Props it uses.  Hypotheses actually used:

* `claim4_6   : ClaimF0, Claim4_4d`
* `claim4_6c  : Claim4_6, Claim4_4, ClaimF0`
* `claimF1    : ClaimF0, Claim4_6c, Claim4_4d`
* `claimRelSymm : ClaimF1`
* `claimRelInv  : ClaimF0`
* `claim4_7   : ClaimF0, Claim4_6c`
* `claim4_8   : Claim4_4, Claim4_6c, ClaimF0, ClaimFcomm`
* `claim4_8R  : Claim4_8, Claim4_7` (and the proved `claimR0`)
* `claim4_9   : Claim4_8R, ClaimRelSymm, Claim4_4, ClaimRelInv`
* `claimM1    : ClaimF0, Claim4_6c, ClaimF1`
* `claimM2    : ClaimM1`

(Claim 4.3 and `ClaimF0exists` are not needed: Claim 4.4(d) already supplies the
neighbour counts.)  `flip_claims_of_base` bundles all eleven claims
from `ClaimF0, ClaimFcomm, Claim4_4, Claim4_4d`.  No Prop problems were found.
-/

namespace HadwigerConstant
namespace TW16

open HadwigerLean HadwigerLean.Linkedness PL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {k : ℕ} {P : IndexedPairs (Fin k) V}

/-! ## Helper lemmas -/

theorem flip_mid_exists {L L' : PL G P} {v : V} {j : Fin k} {m : ℕ} (h : L.IsFlip L' v j m) :
    ∃ u₂, (L.seq j)[m]? = some u₂ := by
  have hm : m < (L.seq j).length := by have := h.window.2.1; omega
  exact ⟨_, List.getElem?_eq_getElem hm⟩

theorem flip_mem_verts_of_get {L : PL G P} {j : Fin k} {m : ℕ} {x : V}
    (h : (L.seq j)[m]? = some x) : x ∈ L.verts :=
  mem_verts.mpr (Or.inr ⟨j, List.mem_of_getElem? h⟩)

theorem flip_get_new {L L' : PL G P} {v : V} {j : Fin k} {m : ℕ} (h : L.IsFlip L' v j m) :
    (L'.seq j)[m]? = some v := by
  have hm : m < (L.seq j).length := by have := h.window.2.1; omega
  rw [h.seq_eq, Function.update_self, List.getElem?_set_self hm]

theorem flip_get_other {L L' : PL G P} {v : V} {j : Fin k} {m : ℕ} (h : L.IsFlip L' v j m)
    {j' : Fin k} {m' : ℕ} (hne : j' ≠ j ∨ m' ≠ m) : (L'.seq j')[m']? = (L.seq j')[m']? := by
  rw [h.seq_eq]
  by_cases hj : j' = j
  · subst hj
    rcases hne with h1 | h1
    · exact absurd rfl h1
    · rw [Function.update_self, List.getElem?_set_ne (Ne.symm h1)]
  · rw [Function.update_of_ne hj]

theorem flip_bool_cases (b b' : Bool) : b = b' ∨ b = !b' := by
  cases b <;> cases b' <;> simp

/-- Forward inclusion of Claim 4.6(a): a vertex of `cl L i b` other than the flip vertex
stays in `cl L' i b`. -/
theorem flip_cl_fwd (h44d : Claim4_4d G P) {L L' : PL G P} {v u₂ : V} {i : Fin k} {b : Bool}
    (hL : L.Minimal) (hi : L.seq i = []) (hV : L'.verts = insert v (L.verts.erase u₂))
    {x : V} (hx : x ∈ L.cl i b) (hxv : x ≠ v) : x ∈ L'.cl i b := by
  have hxL : x ∉ L.verts := not_mem_verts_of_mem_cl hx
  have hnotin : ∀ y, y ∉ L.verts → y ≠ v → y ∉ L'.verts := by
    intro y hy hyv
    rw [hV, Finset.mem_insert, Finset.mem_erase]
    rintro (h | ⟨-, h⟩)
    · exact hyv h
    · exact hy h
  obtain ⟨-, h6⟩ := h44d L hL i hi b x hx
  obtain ⟨y, hy, hyv⟩ :=
    Finset.exists_mem_ne (by omega : 1 < (G.neighborFinset x ∩ L.nbr i b).card) v
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
  obtain ⟨hxy, hyn⟩ := hy
  rw [mem_nbr] at hyn
  exact mem_cl.mpr ⟨hnotin x hxL hxv, Or.inr ⟨y, mem_nbr.mpr ⟨hyn.1, hnotin y hyn.2 hyv⟩, hxy⟩⟩

/-- A vertex with a neighbour in `nbr L i b`: pick such a neighbour (from Claim 4.4(d)). -/
theorem flip_exists_nbr (h44d : Claim4_4d G P) {L : PL G P} {i : Fin k} {b : Bool}
    (hL : L.Minimal) (hi : L.seq i = []) {x : V} (hx : x ∈ L.cl i b) :
    ∃ w ∈ L.nbr i b, G.Adj x w := by
  obtain ⟨-, h6⟩ := h44d L hL i hi b x hx
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x ∩ L.nbr i b).card)
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
  exact ⟨w, hw.2, hw.1⟩

/-! ## Claim 4.6 -/

theorem claim4_6 (S : Setting G P) (hF0 : ClaimF0 G P) (h44d : Claim4_4d G P) :
    Claim4_6 G P := by
  intro L L' v j m i b u₂ hL hi hf hu
  obtain ⟨-, -, hV, hL', hi', -, hu₂L', -, hf'⟩ := hF0 L L' v j m i u₂ hL hi hf hu
  have hv' := flip_get_new hf
  obtain ⟨-, -, hV', -, -, -, -, -, -⟩ := hF0 L' L u₂ j m i v hL' hi' hf' hv'
  have hu₂L : u₂ ∈ L.verts := flip_mem_verts_of_get hu
  have hvL' : v ∈ L'.verts := flip_mem_verts_of_get hv'
  have ha : (L'.cl i b).erase u₂ = (L.cl i b).erase v := by
    ext x
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hxu, hx⟩
      exact ⟨fun hxv => not_mem_verts_of_mem_cl hx (hxv ▸ hvL'),
        flip_cl_fwd h44d hL' hi' hV' hx hxu⟩
    · rintro ⟨hxv, hx⟩
      exact ⟨fun hxu => not_mem_verts_of_mem_cl hx (hxu ▸ hu₂L),
        flip_cl_fwd h44d hL hi hV hx hxv⟩
  refine ⟨ha, ?_⟩
  constructor
  · intro hu2
    obtain ⟨w, hw, hadj⟩ := flip_exists_nbr h44d hL' hi' hu2
    refine ⟨w, ?_, hadj⟩
    rw [← ha]
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, nbr_subset_cl _ _ _ hw⟩
  · rintro ⟨w, hw, hadj⟩
    rw [← ha] at hw
    obtain ⟨-, hw⟩ := Finset.mem_erase.mp hw
    exact (h44d L' hL' i hi' b w hw).1 u₂ hadj.symm hu₂L'

/-! ## Corollary 4.6c -/

theorem claim4_6c (S : Setting G P) (h46 : Claim4_6 G P) (h44 : Claim4_4 G P)
    (hF0 : ClaimF0 G P) : Claim4_6c G P := by
  intro L L' v j m i b u₂ hL hi hf hu hv
  obtain ⟨-, -, -, hL', hi', -, hu₂L', -, -⟩ := hF0 L L' v j m i u₂ hL hi hf hu
  obtain ⟨haB, hbB⟩ := h46 L L' v j m i b u₂ hL hi hf hu
  obtain ⟨haN, -⟩ := h46 L L' v j m i (!b) u₂ hL hi hf hu
  obtain ⟨hdisj, -, -⟩ := h44 L hL i hi b
  obtain ⟨hdisj', -, hcov'⟩ := h44 L' hL' i hi' b
  have hvN : v ∉ L.cl i (!b) := Finset.disjoint_left.mp hdisj hv
  constructor
  · intro hp
    have hu2 : u₂ ∈ L'.cl i b := hbB.mpr hp
    have hu2N : u₂ ∉ L'.cl i (!b) := Finset.disjoint_left.mp hdisj' hu2
    refine ⟨?_, ?_⟩
    · rw [← haB, Finset.insert_erase hu2]
    · rw [← Finset.erase_eq_of_notMem hu2N, haN, Finset.erase_eq_of_notMem hvN]
  · intro hnp
    have hu2 : u₂ ∉ L'.cl i b := fun h => hnp (hbB.mp h)
    have hu2N : u₂ ∈ L'.cl i (!b) := by
      have : u₂ ∈ Finset.univ \ L'.verts := by simp [hu₂L']
      rw [← hcov'] at this
      rcases Finset.mem_union.mp this with h | h
      · exact absurd h hu2
      · exact h
    refine ⟨?_, ?_⟩
    · rw [← haB, Finset.erase_eq_of_notMem hu2]
    · rw [← Finset.erase_eq_of_notMem hvN, ← haN, Finset.insert_erase hu2N]

/-! ## Lemma F1 -/

theorem claimF1 (S : Setting G P) (hF0 : ClaimF0 G P) (h46c : Claim4_6c G P)
    (h44d : Claim4_4d G P) : ClaimF1 G P := by
  intro L L' i b v j m u₂ hL hi hp hu
  obtain ⟨hf, hv, u₀, hu', hw⟩ := hp
  rw [hu] at hu'
  obtain rfl := Option.some_inj.mp hu'
  obtain ⟨-, -, -, hL', hi', -, -, -, hf'⟩ := hF0 L L' v j m i u₂ hL hi hf hu
  obtain ⟨hcl, -⟩ := (h46c L L' v j m i b u₂ hL hi hf hu hv).1 hw
  have huL : u₂ ∉ (L.cl i b).erase v := fun h =>
    not_mem_verts_of_mem_cl (Finset.mem_of_mem_erase h) (flip_mem_verts_of_get hu)
  have hp' : ProperFlip i b L' L u₂ j m := by
    refine ⟨hf', ?_, v, flip_get_new hf, ?_⟩
    · rw [hcl]; exact Finset.mem_insert_self _ _
    · obtain ⟨w, hwn, hadj⟩ := flip_exists_nbr h44d hL hi hv
      refine ⟨w, ?_, hadj⟩
      rw [hcl, Finset.erase_insert huL]
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, nbr_subset_cl _ _ _ hwn⟩
  exact ⟨hL', hi', hp', hL', hi', j, m, hp'⟩

/-- Data extracted from a step (via F0 and 4.6c). -/
theorem flip_step_data (hF0 : ClaimF0 G P) (h46c : Claim4_6c G P) {i : Fin k} {b : Bool}
    {v : V} {L L' : PL G P} (h : Step i b v L L') :
    ∃ j m u₂, ProperFlip i b L L' v j m ∧ (L.seq j)[m]? = some u₂ ∧
      u₂ ∈ L.verts ∧ v ∈ L.cl i b ∧ L'.Minimal ∧ L'.seq i = [] ∧
      L'.cl i b = insert u₂ ((L.cl i b).erase v) ∧ L'.cl i (!b) = L.cl i (!b) := by
  obtain ⟨hL, hi, j, m, hp⟩ := h
  obtain ⟨hf, hv, u₂, hu, hw⟩ := hp
  obtain ⟨-, -, -, hL', hi', -, -, -, -⟩ := hF0 L L' v j m i u₂ hL hi hf hu
  obtain ⟨h1, h2⟩ := (h46c L L' v j m i b u₂ hL hi hf hu hv).1 hw
  exact ⟨j, m, u₂, ⟨hf, hv, u₂, hu, hw⟩, hu, flip_mem_verts_of_get hu, hv, hL', hi', h1, h2⟩

/-- A step is symmetric (from F1). -/
theorem flip_step_symm (hF1 : ClaimF1 G P) {i : Fin k} {b : Bool} {v : V} {L L' : PL G P}
    (h : Step i b v L L') : ∃ u₂, Step i b u₂ L' L := by
  obtain ⟨hL, hi, j, m, hp⟩ := h
  obtain ⟨u₂, hu⟩ := flip_mid_exists hp.1
  exact ⟨u₂, (hF1 L L' i b v j m u₂ hL hi hp hu).2.2.2⟩

/-! ## Symmetry and invariance of relatedness -/

theorem claimRelSymm (S : Setting G P) (hF1 : ClaimF1 G P) : ClaimRelSymm G P := by
  intro i L L' h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨b, v, hs⟩ := hst
    obtain ⟨u₂, hs'⟩ := flip_step_symm hF1 hs
    exact Relation.ReflTransGen.head ⟨b, u₂, hs'⟩ ih

theorem claimRelInv (S : Setting G P) (hF0 : ClaimF0 G P) : ClaimRelInv G P := by
  intro i L0 L hL0 hi0 h
  induction h with
  | refl => exact ⟨hL0, hi0⟩
  | tail _ hst ih =>
    obtain ⟨b, v, hL, hi, j, m, hp⟩ := hst
    obtain ⟨u₂, hu⟩ := flip_mid_exists hp.1
    obtain ⟨-, -, -, hL', hi', -⟩ := hF0 _ _ v j m i u₂ hL hi hp.1 hu
    exact ⟨hL', hi'⟩

/-! ## Claim 4.7 -/

theorem claim4_7 (S : Setting G P) (hF0 : ClaimF0 G P) (h46c : Claim4_6c G P) :
    Claim4_7 G P := by
  have hstep : ∀ (i : Fin k) b v (L L' : PL G P), Step i b v L L' →
      L'.cl i (!b) = L.cl i (!b) ∧ (L'.cl i b).card = (L.cl i b).card := by
    intro i b v L L' h
    obtain ⟨j, m, u₂, -, -, hu₂, hv, -, -, hb, hnb⟩ := flip_step_data hF0 h46c h
    refine ⟨hnb, ?_⟩
    rw [hb, Finset.card_insert_of_notMem, Finset.card_erase_of_mem hv]
    · have := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    · intro hm
      exact not_mem_verts_of_mem_cl (Finset.mem_of_mem_erase hm) hu₂
  refine ⟨?_, fun i b v L L' h => (hstep i b v L L' h).1⟩
  intro i L L' h b
  induction h with
  | refl => rfl
  | tail _ hst ih =>
    obtain ⟨b', v, hs⟩ := hst
    rw [← ih]
    obtain ⟨h1, h2⟩ := hstep _ _ _ _ _ hs
    rcases flip_bool_cases b b' with rfl | rfl
    · exact h2
    · exact congrArg Finset.card h1

/-! ## Claim 4.8 (Gen(b)) -/

theorem claim4_8 (S : Setting G P) (h44 : Claim4_4 G P) (h46c : Claim4_6c G P)
    (hF0 : ClaimF0 G P) (hFc : ClaimFcomm G P) : Claim4_8 G P := by
  intro i b v₁ v₂ L L₁ L₂ h1 h2
  have hL : L.Minimal := h1.1
  have hi : L.seq i = [] := h1.2.1
  obtain ⟨j₁, m₁, u, hp1, hu, huL, hv₁, hL₁, hi₁, hb1, hnb1⟩ := flip_step_data hF0 h46c h1
  obtain ⟨j₂, m₂, w, hp2, hw, -, hv₂', -, -, -, -⟩ := flip_step_data hF0 h46c h2
  have hv₂ : v₂ ∈ L.cl i (!b) := hnb1 ▸ hv₂'
  obtain ⟨hdisj, hnadj, -⟩ := h44 L hL i hi b
  obtain ⟨hdisj1, -, -⟩ := h44 L₁ hL₁ i hi₁ b
  have huL₁ : u ∈ L₁.cl i b := by rw [hb1]; exact Finset.mem_insert_self _ _
  have hv₂u : v₂ ≠ u := by
    rintro rfl
    exact Finset.disjoint_left.mp hdisj1 huL₁ hv₂'
  have hA : ∀ c, m₂ ≤ c + 1 → c ≤ m₂ + 1 → (L₁.seq j₂)[c]? ≠ some v₁ := by
    intro c hc1 hc2 hc
    exact hnadj v₁ hv₁ v₂ hv₂ (hp2.1.window.2.2 c hc1 hc2 v₁ hc).symm
  have hB : (L.seq j₁)[m₁]? ≠ some v₂ := by
    rw [hu]
    intro h
    exact hv₂u (Option.some_inj.mp h).symm
  obtain ⟨hsep, L₁', hf1', hf2'⟩ := hFc L L₁ L₂ v₁ v₂ j₁ j₂ m₁ m₂ hp1.1 hp2.1 hA hB
  have hne : j₂ ≠ j₁ ∨ m₂ ≠ m₁ := by
    by_cases hj : j₁ = j₂
    · right
      have := hsep hj
      omega
    · exact Or.inl (Ne.symm hj)
  have hne' : j₁ ≠ j₂ ∨ m₁ ≠ m₂ := by
    rcases hne with h | h
    · exact Or.inl (Ne.symm h)
    · exact Or.inr (Ne.symm h)
  have hw' : (L.seq j₂)[m₂]? = some w := by rw [← flip_get_other hp1.1 hne]; exact hw
  have hs1' : Step i (!b) v₂ L L₁' := by
    refine ⟨hL, hi, j₂, m₂, hf1', hv₂, w, hw', ?_⟩
    obtain ⟨w0, hw0, z, hz, hadj⟩ := hp2.2.2
    rw [hw] at hw0
    obtain rfl := Option.some_inj.mp hw0
    rw [hnb1] at hz
    exact ⟨z, hz, hadj⟩
  obtain ⟨-, -, -, -, -, -, -, hL₁', hi₁', -, hcl⟩ := flip_step_data hF0 h46c hs1'
  simp only [Bool.not_not] at hcl
  have hu' : (L₁'.seq j₁)[m₁]? = some u := by rw [flip_get_other hf1' hne']; exact hu
  refine ⟨L₁', hs1', hL₁', hi₁', j₁, m₁, hf2', hcl ▸ hv₁, u, hu', ?_⟩
  obtain ⟨u0, hu0, z, hz, hadj⟩ := hp1.2.2
  rw [hu] at hu0
  obtain rfl := Option.some_inj.mp hu0
  rw [hcl]
  exact ⟨z, hz, hadj⟩

/-! ## Lemma 4.8R (reordering) -/

theorem flip_relSide_cl (h47 : Claim4_7 G P) {i : Fin k} {b : Bool} {L L' : PL G P}
    (h : RelSide i b L L') : L'.cl i (!b) = L.cl i (!b) := by
  induction h with
  | refl => rfl
  | tail _ hst ih =>
    obtain ⟨v, hs⟩ := hst
    rw [h47.2 _ _ _ _ _ hs, ih]

theorem flip_rtg_mono {α : Type*} {r p : α → α → Prop} (hrp : ∀ a b, r a b → p a b) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b :=
  Relation.ReflTransGen.mono hrp a b h

theorem flip_relSide_rel {i : Fin k} {b : Bool} {L L' : PL G P} (h : RelSide i b L L') :
    Rel i L L' :=
  flip_rtg_mono (fun _ _ ⟨v, hs⟩ => ⟨b, v, hs⟩) h

theorem claim4_8R (S : Setting G P) (h48 : Claim4_8 G P) (h47 : Claim4_7 G P) :
    Claim4_8R G P := by
  intro i b L L' h
  have hcomm : ∀ x y z : PL G P, (∃ v, Step i b v x y) → (∃ v, Step i (!b) v y z) →
      ∃ w, (∃ v, Step i (!b) v x w) ∧ (∃ v, Step i b v w z) := by
    rintro x y z ⟨v₁, h1⟩ ⟨v₂, h2⟩
    obtain ⟨w, hw1, hw2⟩ := h48 i b v₁ v₂ x y z h1 h2
    exact ⟨w, ⟨v₂, hw1⟩, ⟨v₁, hw2⟩⟩
  have h' : Relation.ReflTransGen
      (fun x y => (∃ v, Step i b v x y) ∨ (∃ v, Step i (!b) v x y)) L L' := by
    refine flip_rtg_mono ?_ h
    rintro x y ⟨b', v, hs⟩
    rcases flip_bool_cases b' b with rfl | rfl
    · exact Or.inl ⟨v, hs⟩
    · exact Or.inr ⟨v, hs⟩
  obtain ⟨M, hLM, hML'⟩ := claimR0 _ _ hcomm L L' h'
  have hLM' : RelSide i (!b) L M := hLM
  have hML'' : RelSide i b M L' := hML'
  refine ⟨M, hLM', hML'', ?_, (flip_relSide_cl h47 hML'').symm⟩
  have := flip_relSide_cl h47 hLM'
  rwa [Bool.not_not] at this

/-! ## Claim 4.9 -/

theorem claim4_9 (S : Setting G P) (h48R : Claim4_8R G P) (hSymm : ClaimRelSymm G P)
    (h44 : Claim4_4 G P) (hInv : ClaimRelInv G P) : Claim4_9 G P := by
  intro L0 i hL0 hi0 b
  have key : ∀ x ∈ L0.tl i b, ∀ y ∈ L0.tl i (!b), x ≠ y ∧ ¬ G.Adj x y := by
    intro x hx y hy
    obtain ⟨Lx, hRx, hxL⟩ := mem_tl.mp hx
    obtain ⟨Ly, hRy, hyL⟩ := mem_tl.mp hy
    have hxy : Rel i Lx Ly := (hSymm i L0 Lx hRx).trans hRy
    obtain ⟨M, hxM, -, hMb, hMnb⟩ := h48R i b Lx Ly hxy
    have hRM : Rel i L0 M := hRx.trans (flip_relSide_rel hxM)
    obtain ⟨hM, hiM⟩ := hInv i L0 M hL0 hi0 hRM
    obtain ⟨hdisj, hnadj, -⟩ := h44 M hM i hiM b
    rw [← hMb] at hxL
    rw [← hMnb] at hyL
    refine ⟨?_, hnadj x hxL y hyL⟩
    rintro rfl
    exact Finset.disjoint_left.mp hdisj hxL hyL
  refine ⟨?_, fun x hx y hy => (key x hx y hy).2⟩
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact (key x hx x hx').1 rfl

/-! ## Lemmas M1, M2 -/

theorem claimM1 (S : Setting G P) (hF0 : ClaimF0 G P) (h46c : Claim4_6c G P)
    (hF1 : ClaimF1 G P) : ClaimM1 G P := by
  intro i b0 W L L' h
  obtain ⟨b, v, hs, hvW, hW⟩ := h
  obtain ⟨j, m, u₂, hp, hu, hu₂, hv, -, -, hb, hnb⟩ := flip_step_data hF0 h46c hs
  have hW' : W ⊆ L'.cl i (!b0) := by
    rcases flip_bool_cases b b0 with rfl | rfl
    · rw [hnb]; exact hW
    · intro x hx
      rw [hb]
      have hxv : x ≠ v := fun h => hvW (h ▸ hx)
      have := hW hx
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxv, this⟩)
  refine ⟨hW', b, u₂, (hF1 L L' i b v j m u₂ hs.1 hs.2.1 hp hu).2.2.2, ?_, hW'⟩
  intro hu₂W
  exact not_mem_verts_of_mem_cl (hW hu₂W) hu₂

theorem claimM2 (S : Setting G P) (hM1 : ClaimM1 G P) : ClaimM2 G P := by
  intro i b0 W L L' h
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine flip_rtg_mono ?_ h
    rintro x y ⟨b, v, hs, -, -⟩
    exact ⟨b, v, hs⟩
  · intro hW
    induction h with
    | refl => exact hW
    | tail _ hst ih => exact (hM1 _ _ _ _ _ hst).1
  · intro W' hW'
    refine flip_rtg_mono ?_ h
    rintro x y ⟨b, v, hs, hvW, hW⟩
    exact ⟨b, v, hs, fun h => hvW (hW' h), hW'.trans hW⟩
  · induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih => exact Relation.ReflTransGen.head (hM1 _ _ _ _ _ hst).2 ih

/-! ## Bundle: all T3 claims from the base hypotheses -/

/-- All claims of task T3 from `ClaimF0`, `ClaimFcomm`, `Claim4_4`, `Claim4_4d`. -/
theorem flip_claims_of_base (S : Setting G P) (hF0 : ClaimF0 G P) (hFc : ClaimFcomm G P)
    (h44 : Claim4_4 G P) (h44d : Claim4_4d G P) :
    Claim4_6 G P ∧ Claim4_6c G P ∧ ClaimF1 G P ∧ ClaimRelSymm G P ∧ ClaimRelInv G P ∧
      Claim4_7 G P ∧ Claim4_8 G P ∧ Claim4_8R G P ∧ Claim4_9 G P ∧ ClaimM1 G P ∧
      ClaimM2 G P := by
  have h46 := claim4_6 S hF0 h44d
  have h46c := claim4_6c S h46 h44 hF0
  have hF1 := claimF1 S hF0 h46c h44d
  have hSymm := claimRelSymm S hF1
  have hInv := claimRelInv S hF0
  have h47 := claim4_7 S hF0 h46c
  have h48 := claim4_8 S h44 h46c hF0 hFc
  have h48R := claim4_8R S h48 h47
  have h49 := claim4_9 S h48R hSymm h44 hInv
  have hM1 := claimM1 S hF0 h46c hF1
  have hM2 := claimM2 S hM1
  exact ⟨h46, h46c, hF1, hSymm, hInv, h47, h48, h48R, h49, hM1, hM2⟩

end TW16
end HadwigerConstant
