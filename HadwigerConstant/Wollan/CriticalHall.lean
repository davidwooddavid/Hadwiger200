import Mathlib.Combinatorics.Hall.Basic

/-!
# The critical Hall set in Wollan's neighbourhood-cover matching

This is the matching step of Wollan Lemma3.1, used in the rooted-target
separator transfer. A minimal deficient left set has an actual matching
covering every vertex in its full neighbourhood, in the reverse direction.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open scoped Classical
universe u v
variable {A : Type u} {B : Type v} [DecidableEq A] [Fintype B] [DecidableEq B]
  (r : A → B → Prop)

noncomputable def hallNeighbours (S : Finset A) : Finset B :=
  S.biUnion (fun a => Finset.univ.filter (r a))

theorem mem_hallNeighbours (S : Finset A) (b : B) :
    b ∈ hallNeighbours r S ↔ ∃ a ∈ S, r a b := by
  simp only [hallNeighbours, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

def CriticalDeficient (S : Finset A) : Prop :=
  (hallNeighbours r S).card < S.card ∧
    ∀ T ⊂ S, T.card ≤ (hallNeighbours r T).card

theorem exists_critical_deficient (S : Finset A) (hS : (hallNeighbours r S).card < S.card) :
    ∃ T ⊆ S, CriticalDeficient r T := by
  let C := S.powerset.filter (fun T => (hallNeighbours r T).card < T.card)
  have hC : C.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hS⟩⟩
  obtain ⟨T, hT, hmin⟩ := C.exists_min_image Finset.card hC
  have hTS := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  refine ⟨T, hTS, (Finset.mem_filter.mp hT).2, ?_⟩
  intro U hUT
  by_contra hU
  have hUC : U ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hUT.subset.trans hTS), Nat.lt_of_not_ge hU⟩
  exact (not_lt_of_ge (hmin U hUC)) (Finset.card_lt_card hUT)

theorem critical_reverse_hall {S : Finset A} (hS : CriticalDeficient r S)
    (T : Finset B) (hT : T ⊆ hallNeighbours r S) :
    T.card ≤ (S.filter (fun a => ∃ b ∈ T, r a b)).card := by
  by_contra h
  let P := S.filter (fun a => ∃ b ∈ T, r a b)
  let D := S \ P
  have hP : P ⊆ S := Finset.filter_subset _ _
  have hlt : P.card < T.card := Nat.lt_of_not_ge h
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb⟩ := hTne
  obtain ⟨a, ha, hab⟩ := (mem_hallNeighbours r S b).mp (hT hb)
  have haP : a ∈ P := Finset.mem_filter.mpr ⟨ha, b, hb, hab⟩
  have hDstrict : D ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
    intro he
    have haD : a ∈ D := he.symm ▸ ha
    exact (Finset.mem_sdiff.mp haD).2 haP
  have hN : hallNeighbours r D ⊆ hallNeighbours r S \ T := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := (mem_hallNeighbours r D y).mp hy
    obtain ⟨hxS, hxP⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨(mem_hallNeighbours r S y).mpr ⟨x, hxS, hxy⟩, ?_⟩
    intro hyT
    exact hxP (Finset.mem_filter.mpr ⟨hxS, y, hyT, hxy⟩)
  have hDc := Finset.card_sdiff_of_subset hP
  have hNc := Finset.card_sdiff_of_subset hT
  have hBound := Finset.card_le_card hN
  have hMin := hS.2 D hDstrict
  have hDef := hS.1
  have hPc := Finset.card_le_card hP
  have hTc := Finset.card_le_card hT
  change D.card = S.card - P.card at hDc
  omega

/-- The literal reversed matching promised in source Lemma3.1. -/
theorem critical_neighbour_matching {S : Finset A} (hS : CriticalDeficient r S) :
    ∃ f : (hallNeighbours r S) → A, Function.Injective f ∧
      ∀ b, f b ∈ S ∧ r (f b) b.val := by
  let C : (hallNeighbours r S) → Finset A := fun b => S.filter (fun a => r a b.val)
  have hHall : ∀ T : Finset (hallNeighbours r S), T.card ≤ (T.biUnion C).card := by
    intro T
    let U := T.image Subtype.val
    have hUS : U ⊆ hallNeighbours r S := by
      intro b hb
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
      exact x.property
    have hUcard : U.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hEq : S.filter (fun a => ∃ b ∈ U, r a b) = T.biUnion C := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion, C, U, Finset.mem_image]
      aesop
    have hc := critical_reverse_hall r hS U hUS
    rwa [hUcard, hEq] at hc
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective C).mp hHall
  exact ⟨f, hf, fun b => Finset.mem_filter.mp (hmem b)⟩

end HadwigerConstant.Wollan
