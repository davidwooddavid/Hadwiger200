import HadwigerConstant.Separation.FirstSystem
import HadwigerConstant.History.MixedBatch
import HadwigerConstant.Paths.RelativeExtraction

/-!
# The mixed system in one separation round

The old region supplies the connectivity needed for relative
augmentation. The saved first system remains in the full round ambient
graph. The actual overlap with the new region supplies the new starts.
Minimising the mixed-system weight gives exactly the history data.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace HadwigerConstant.Separation
open Graph History Paths Paths.RelativeAugmentation
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a k : ℕ}

noncomputable def liftInducedIso (A : Set V) (H : Finset V) (hHA : (H : Set V) ⊆ A) :
    ((G.induce A).induce (liftFinset A H : Set A)) ≃g G.induce (H : Set V) where
  toEquiv :=
    { toFun := fun x => ⟨x.val.val, (mem_liftFinset A H x.val).mp x.property⟩
      invFun := fun x => ⟨⟨x.val, hHA x.property⟩, (mem_liftFinset A H _).mpr x.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  map_rel_iff' := Iff.rfl

theorem exists_mixed_batch {S : FootprintState V a} (B : FirstBatch G t S) (H C : Finset V)
    (hInter : H ∩ S.footprint = S.tips)
    (hH : VertexConnected (G.induce (H : Set V)) k) (hak : 2 * a ≤ k)
    (hJH : B.district ⊆ H) (hJcard : 2 * a ≤ B.district.card)
    (hCF : Disjoint C B.minusFootprint) (hCommon : a ≤ (C ∩ H).card) :
    ∃ M : MixedBatch B, M.region = C := by
  let A := ambient S.footprint S.tips
  let W₀ := liftFinset A S.tips
  let C₀ := liftFinset A C
  let J₀ := liftFinset A B.district
  let H₀ := liftFinset A H
  have hHA : (H : Set V) ⊆ A := region_inside_ambient S H hInter
  have hCA : (C : Set V) ⊆ A := by
    intro v hv hbad
    exact Finset.disjoint_left.mp hCF hv (Finset.mem_union_left _ (Finset.mem_sdiff.mp hbad).1)
  have hJA : (B.district : Set V) ⊆ A := fun _ hv => hHA (hJH hv)
  have hWcard : W₀.card = a := S.ambient_tip_count
  have hJcard₀ : J₀.card = B.district.card := liftFinset_card A B.district hJA
  have hConn : VertexConnected ((G.induce A).induce (H₀ : Set A)) (W₀.card + W₀.card) := by
    have hc := hH.mono _ hak
    have hc' := hc.iso (liftInducedIso (G := G) A H hHA).symm
    rw [hWcard]
    simpa only [two_mul] using hc'
  have hMassCard : (C₀.filter fun c => c ∈ (H₀ : Set A)).card = (C ∩ H).card := by
    have himage : (C₀.filter fun c => c ∈ (H₀ : Set A)).image Subtype.val = C ∩ H := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨x, ⟨hxC, hxH⟩, rfl⟩
        exact ⟨(mem_liftFinset A C x).mp hxC, (mem_liftFinset A H x).mp hxH⟩
      · rintro ⟨hvC, hvH⟩
        exact ⟨⟨v, hCA hvC⟩, ⟨(mem_liftFinset A C _).mpr hvC,
          (mem_liftFinset A H _).mpr hvH⟩, rfl⟩
    rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective]
  have hAvoid : ∀ v ∈ B.system.vertices, v ∉ C₀ := by
    intro v hv hvC
    have hvQ : v.val ∈ B.globalSystem.vertices := by
      rw [FirstBatch.globalSystem, liftSystem_vertices]
      exact ⟨v, hv, rfl⟩
    have hvOld : v.val ∈ B.minusFootprint :=
      Finset.mem_union_right _ (Finset.mem_union_right _ ((MinCost.mem_systemVertices _ _).mpr hvQ))
    exact Finset.disjoint_left.mp hCF ((mem_liftFinset A C v).mp hvC) hvOld
  have hMass : W₀.card ≤ (C₀.filter fun c => c ∈ (H₀ : Set A)).card := by
    rw [hWcard, hMassCard]
    exact hCommon
  let Q := SavedSystem.ofPathSystem B.system hAvoid
  obtain ⟨P⟩ := relative_augmentation_saved (a := W₀.card) Q (H₀ : Set A) hConn.change_fintype
    (by
      convert hMass using 1
      congr 1
      ext v
      simp only [Finset.mem_filter])
    (by intro v hvJ; exact (mem_liftFinset A H v).mpr (hJH ((mem_liftFinset A B.district v).mp hvJ)))
    (by rw [hWcard, hJcard₀]; omega)
  obtain ⟨P₀, hP₀⟩ := MixedSystem.exists_minimum_weight
    (J₀ ∪ MinCost.systemVertices B.system) ⟨P⟩
  exact ⟨⟨C, hCF, P₀, hP₀⟩, rfl⟩

assert_no_sorry liftInducedIso
assert_no_sorry exists_mixed_batch
#print axioms exists_mixed_batch
end HadwigerConstant.Separation
