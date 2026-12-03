import HadwigerConstant.Separation.Parameter
import HadwigerConstant.Graph.VertexConnectivity
import HadwigerConstant.Graph.ConnectivityInstances
import HadwigerConstant.Graph.IsoInvariants
import HadwigerConstant.History.Ambient

/-!
# The exact losses from deleting the small region intersection

Deleting fewer than a vertices from a k-connected region retains
(k-a)-connectivity and loses at most a in either colouring parameter.
The connectivity proof joins the two actual deletion sets in the
original region. Nested induced graphs are flattened explicitly.
-/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

theorem vertexConnected_delete {k : ℕ} (hG : VertexConnected G k) (Z : Finset V) (hZ : Z.card ≤ k) :
    VertexConnected (G.induce {v | v ∉ Z}) (k - Z.card) := by
  have hcardZ : Fintype.card {v : V // v ∈ Z} = Z.card :=
    Fintype.card_of_subtype Z (fun _ => Iff.rfl)
  have hcard : Fintype.card {v : V // v ∉ Z} = Fintype.card V - Z.card := by
    rw [Fintype.card_subtype_compl, hcardZ]
  refine ⟨?_, ?_⟩
  · have hcard' : Fintype.card ↑({v : V | v ∉ Z} : Set V) = Fintype.card V - Z.card := by
      let e : ↑({v : V | v ∉ Z} : Set V) ≃ {v : V // v ∉ Z} :=
        { toFun := fun x => ⟨x.val, x.property⟩
          invFun := fun x => ⟨x.val, x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (Fintype.card_congr e).trans hcard
    rw [hcard']
    have hn := hG.1
    omega
  intro D hD
  let T := Z ∪ D.image Subtype.val
  have hT : T.card < k := by
    have hu := Finset.card_union_le Z (D.image Subtype.val)
    have hi := Finset.card_image_le (s := D) (f := Subtype.val)
    dsimp only [T]
    omega
  have hc := hG.2 T hT
  let f : (G.induce {v | v ∉ T}) →g ((G.induce {v | v ∉ Z}).induce {v | v ∉ D}) :=
    { toFun := fun x => ⟨⟨x.val, fun hx => x.property (Finset.mem_union_left _ hx)⟩,
        fun hx => x.property (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hx, rfl⟩))⟩
      map_rel' := fun h => h }
  apply hc.map f
  intro y
  refine ⟨⟨y.val.val, ?_⟩, ?_⟩
  · intro hy
    rcases Finset.mem_union.mp hy with hz | hd
    · exact y.val.property hz
    · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hd
      exact y.property ((Subtype.ext hxy : x = y.val) ▸ hx)
  · exact Subtype.ext (Subtype.ext rfl)

noncomputable def inducedDeleteIso (A : Set V) (Z : Finset V) :
    ((G.induce A).induce (History.liftFinset A Z : Set A)ᶜ) ≃g
      G.induce {v | v ∈ A ∧ v ∉ Z} where
  toEquiv :=
    { toFun := fun x => ⟨x.val.val, x.val.property,
        fun hz => x.property ((History.mem_liftFinset A Z x.val).mpr hz)⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩,
        (fun h => x.property.2 ((History.mem_liftFinset A Z _).mp h))⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  map_rel_iff' := Iff.rfl

omit [Fintype V] in
theorem liftFinset_card_le (A : Set V) (Z : Finset V) : (History.liftFinset A Z).card ≤ Z.card := by
  have hsub : (History.liftFinset A Z).image Subtype.val ⊆ Z := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact (History.mem_liftFinset A Z x).mp hx
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  exact Finset.card_le_card hsub

theorem induced_delete_loss (kind : ColouringKind) (A : Set V) (Z : Finset V) :
    (kind.value (G.induce A) : ℝ) - Z.card ≤ kind.value (G.induce {v | v ∈ A ∧ v ∉ Z}) := by
  have h := kind.delete_set_loss (G.induce A) (History.liftFinset A Z : Set A)
  rw [kind.value_iso (inducedDeleteIso (G := G) A Z)] at h
  have hc : (Nat.card (History.liftFinset A Z : Set A) : ℝ) ≤ Z.card := by
    simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using
      (show ((History.liftFinset A Z).card : ℝ) ≤ Z.card by exact_mod_cast liftFinset_card_le A Z)
  linarith


noncomputable def inducedCongrIso (A B : Set V) (hAB : ∀ v, v ∈ A ↔ v ∈ B) :
    G.induce A ≃g G.induce B where
  toEquiv :=
    { toFun := fun x => ⟨x.val, (hAB x.val).mp x.property⟩
      invFun := fun x => ⟨x.val, (hAB x.val).mpr x.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  map_rel_iff' := Iff.rfl

theorem induced_vertexConnected_delete (A : Set V) {k : ℕ}
    (hA : VertexConnected (G.induce A) k) (Z : Finset V) (hZ : Z.card ≤ k) :
    VertexConnected (G.induce {v | v ∈ A ∧ v ∉ Z}) (k - Z.card) := by
  let D := History.liftFinset A Z
  have hDZ : D.card ≤ Z.card := liftFinset_card_le A Z
  have hD := vertexConnected_delete hA D (hDZ.trans hZ)
  let e := (inducedCongrIso (G := G.induce A) {v : A | v ∉ D} (D : Set A)ᶜ
    (fun _ => Iff.rfl)).trans (inducedDeleteIso (G := G) A Z)
  have hD' : VertexConnected ((G.induce A).induce {v : A | v ∉ D}) (k - D.card) := hD.change_fintype
  have hc := hD'.iso e
  exact hc.mono _ (by omega)

assert_no_sorry vertexConnected_delete
assert_no_sorry inducedDeleteIso
assert_no_sorry liftFinset_card_le
assert_no_sorry induced_delete_loss
assert_no_sorry inducedCongrIso
assert_no_sorry induced_vertexConnected_delete
#print axioms induced_delete_loss
end HadwigerConstant.Separation
