import HadwigerConstant.History.InducedPaths
import HadwigerConstant.History.Shorten
import HadwigerConstant.History.SystemCoverage

/-!
# The round ambient graph and the first-entry phase identities

The ambient graph excludes the preceding footprint except its current
tips. Thus a minimum first-system path meets that footprint only at its
own first vertex. The same ambient rule and exact tip coverage give the
mixed-phase identity V(P)-Fminus = V(P)-K used in9.1.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} (G : SimpleGraph V)

noncomputable def ambient (F W : Finset V) : Set V := ((F \ W : Finset V) : Set V)ᶜ

noncomputable def liftFinset (A : Set V) (S : Finset V) : Finset A := S.subtype A

@[simp] theorem mem_liftFinset (A : Set V) (S : Finset V) (v : A) :
    v ∈ liftFinset A S ↔ v.val ∈ S := Finset.mem_subtype

theorem liftFinset_image (A : Set V) (S : Finset V) (hSA : (S : Set V) ⊆ A) :
    (liftFinset A S).image Subtype.val = S := by
  ext v
  simp only [Finset.mem_image, mem_liftFinset]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hv
    exact ⟨⟨v, hSA hv⟩, hv, rfl⟩

theorem liftFinset_card (A : Set V) (S : Finset V) (hSA : (S : Set V) ⊆ A) :
    (liftFinset A S).card = S.card := by
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftFinset_image A S hSA]

theorem tips_in_ambient (F W : Finset V) : (W : Set V) ⊆ ambient F W := by
  intro v hv hbad
  exact (Finset.mem_sdiff.mp hbad).2 hv

theorem ambient_old_is_tip (F W : Finset V) {v : V} (hvA : v ∈ ambient F W) (hvF : v ∈ F) :
    v ∈ W := by
  by_contra hvW
  exact hvA (Finset.mem_sdiff.mpr ⟨hvF, hvW⟩)

theorem first_path_old_contact (F W J : Finset V) {q : ℕ}
    (Q : PathSystem (G.induce (ambient F W))
      (liftFinset (ambient F W) W : Set (ambient F W))
      (liftFinset (ambient F W) J : Set (ambient F W)) q)
    (hQ : Q.IsMinimum) (i : Fin q) (v : V)
    (hv : v ∈ (liftPath G (ambient F W) (Q.path i)).vertices) (hvF : v ∈ F) :
    v = (liftPath G (ambient F W) (Q.path i)).start := by
  rw [liftPath_vertices] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  have hxW := ambient_old_is_tip F W x.property hvF
  have he := PathSystem.IsMinimum.start_unique Q hQ i x hx (mem_liftFinset _ _ x |>.mpr hxW)
  exact congrArg Subtype.val he

theorem first_path_new_phase (p : GraphPath G) (hp : 0 < p.length) (F : Finset V)
    (hstart : p.start ∈ F) (hcontact : ∀ v ∈ p.vertices, v ∈ F → v = p.start) :
    p.vertices \ (F : Set V) = (afterStart p).vertices := by
  rw [afterStart_vertices p hp]
  ext v
  constructor
  · intro hv
    exact ⟨hv.1, fun he => hv.2 (he ▸ hstart)⟩
  · intro hv
    exact ⟨hv.1, fun hvF => hv.2 (hcontact v hv.1 hvF)⟩

theorem mixed_new_phase (F W : Finset V) (P K : Set V)
    (hP : P ⊆ ambient F W) (hWK : (W : Set V) ⊆ K) :
    P \ ((F : Set V) ∪ K) = P \ K := by
  ext v
  constructor
  · intro hv
    exact ⟨hv.1, fun hvK => hv.2 (Or.inr hvK)⟩
  · intro hv
    refine ⟨hv.1, ?_⟩
    rintro (hvF | hvK)
    · exact hv.2 (hWK (ambient_old_is_tip F W (hP hv.1) hvF))
    · exact hv.2 hvK

theorem first_system_covers_tips (F W J : Finset V) {q : ℕ}
    (Q : PathSystem (G.induce (ambient F W))
      (liftFinset (ambient F W) W : Set (ambient F W))
      (liftFinset (ambient F W) J : Set (ambient F W)) q) (hq : q = W.card) :
    (W : Set V) ⊆ (liftSystem G (ambient F W) Q).vertices := by
  have hcard := liftFinset_card (ambient F W) W (tips_in_ambient F W)
  have hcover := system_covers_starts_of_card Q (hq.trans hcard.symm)
  intro w hw
  let v : ambient F W := ⟨w, tips_in_ambient F W hw⟩
  have hv : v ∈ liftFinset (ambient F W) W := (mem_liftFinset _ _ v).mpr hw
  rw [liftSystem_vertices]
  exact ⟨v, hcover hv, rfl⟩

theorem mixed_new_phase_after_first (F W J : Finset V) {q : ℕ}
    (Q : PathSystem (G.induce (ambient F W))
      (liftFinset (ambient F W) W : Set (ambient F W))
      (liftFinset (ambient F W) J : Set (ambient F W)) q) (hq : q = W.card)
    (P : Set V) (hP : P ⊆ ambient F W) :
    P \ (((F : Set V) ∪ (J : Set V)) ∪ (liftSystem G (ambient F W) Q).vertices) =
      P \ ((J : Set V) ∪ (liftSystem G (ambient F W) Q).vertices) := by
  have hWK : (W : Set V) ⊆ (J : Set V) ∪ (liftSystem G (ambient F W) Q).vertices :=
    fun _ hw => Or.inr (first_system_covers_tips G F W J Q hq hw)
  simpa only [Set.union_assoc] using mixed_new_phase F W P
    ((J : Set V) ∪ (liftSystem G (ambient F W) Q).vertices) hP hWK

assert_no_sorry mem_liftFinset
assert_no_sorry liftFinset_image
assert_no_sorry liftFinset_card
assert_no_sorry tips_in_ambient
assert_no_sorry ambient_old_is_tip
assert_no_sorry first_path_old_contact
assert_no_sorry first_path_new_phase
assert_no_sorry mixed_new_phase
assert_no_sorry first_system_covers_tips
assert_no_sorry mixed_new_phase_after_first
#print axioms first_path_old_contact
#print axioms mixed_new_phase
end HadwigerConstant.History
