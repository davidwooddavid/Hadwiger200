import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.Hub
import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.TW16Defs
import HadwigerConstant.NorinSteiner.Vendor.Graph.Linkedness.RigidNoRigid
import HadwigerConstant.NorinSteiner.Vendor.Graph.Linkedness.CoreTightDichotomy
import HadwigerConstant.NorinSteiner.Vendor.Graph.Linkedness.KLinkedRooted
import HadwigerConstant.NorinSteiner.Vendor.Graph.Linkedness.NestedRootedTransport
import Mathlib.Tactic

/-!
# Thomas–Wollan Corollary 1.2 (`TWDensity`) from Theorem 1.6: the skeleton

Norin–Steiner's linkedness chain
(`HadwigerLean/Graph/Linkedness/`) proves Thomas–Wollan Theorem 1.1 with
`α = 8`.  Almost all of it is generic in the massed constant; the constant `8`
is hard-coded only in the outer layers (the double induction, the extremal
argument, the dense-core lemma and the Theorem 1.5 core).  Here we restate those
layers generically in a natural number `r` (the massed constant, `r = α k`):

* `CoreStep r k`        : TW Theorem 1.6 shape (degree `≥ r`, order `≤ 2r` ⇒ a
                          `k`-linked induced subgraph on `≥ 2k` vertices);
* `NoRigidStepR r k`    : TW Claims 2.1–2.2 (NS D.1), true for every `r`;
* `ExtremalStepR r k`   : TW Claims 2.3–2.4, end of Thm 1.4, proof of Thm 1.1
                          (NS D.2–D.5), true when `2k < r` and `CoreStep r k`;
* `MassedLinked r k`    : TW Theorem 1.1 at massed constant `r`.

Proved here (no `sorry`):
* `coreStep_of_theorem16Strong` : `Theorem16Strong → CoreStep (5k) k`;
* `exists_ambient_rooted_core`  : the ambient rooted core from `CoreStep`
                                  (replaces NS `exists_ambient_small_rooted_core`);
* `massedLinked_of_steps`       : the order/incidence double induction
                                  (generic copy of NS `rootedLinked_of_noRigidStep`);
* `massed_of_density`, `twDensity_of_massedLinked` : TW Corollary 1.2 from Thm 1.1;
* `twDensity_of_steps`          : `NoRigidHolds → ExtremalHolds → Theorem16Strong → TWDensity`.

Remaining (to be proved in later `TWD*.lean` files): `NoRigidHolds`, `ExtremalHolds`.
-/

namespace HadwigerConstant
namespace TWD

open HadwigerLean HadwigerLean.Linkedness

universe u

/-! ## The generic propositions -/

/-- TW Theorem 1.6 shape at degree `r`: every nonempty graph of minimum degree `≥ r`
on at most `2r` vertices has an induced `k`-linked subgraph on at least `2k` vertices.
(The bound `2k ≤ |T|` is essential: `KLinked` is vacuous on fewer than `2k` vertices.) -/
def CoreStep (r k : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x, r ≤ G.degree x) → Fintype.card V ≤ 2 * r →
    ∃ T : Finset V, 2 * k ≤ T.card ∧ KLinked (G.induce (T : Set V)) k

/-- TW Theorem 1.1 at massed constant `r` (NS massed-pair form, `|X| ≤ 2k`). -/
def MassedLinked (r k : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X : Finset V),
    X.card ≤ 2 * k → MassedPair G (X : Set V) (r : ℝ) → RootedLinked G X

/-- Generic version of NS `SmallerOrderMassedLinked` (which has `8 * k` for `r`). -/
def SmallerOrderMassedLinkedR (r k : ℕ) (V : Type u) [Fintype V] : Prop :=
  ∀ {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (Y : Finset W),
    Fintype.card W < Fintype.card V →
    Y.card ≤ 2 * k →
    MassedPair H (Y : Set W) (r : ℝ) →
    RootedLinked H Y

/-- TW Claims 2.1–2.2 / NS D.1 (generic copy of NS `noRigid_of_smaller_order`). -/
def NoRigidStepR (r k : ℕ) : Prop :=
  ∀ {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (Y : Finset W),
    Y.card ≤ 2 * k →
    MassedPair H (Y : Set W) (r : ℝ) →
    ¬ RootedLinked H Y →
    SmallerOrderMassedLinkedR.{u} r k W →
    NoRigidSeparation H (Y : Set W)

/-- TW Claims 2.3–2.4, end of Theorem 1.4 and the proof of Theorem 1.1 / NS D.2–D.5
(generic copy of NS `rootedLinked_of_massed_extremal`). -/
def ExtremalStepR (r k : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V),
    X.card ≤ 2 * k →
    MassedPair G (X : Set V) (r : ℝ) →
    (∀ x ∈ X, (X.erase x \ G.neighborFinset x).card ≤ 1) →
    NoRigidSeparation G (X : Set V) →
    SmallerOrderMassedLinkedR.{u} r k V →
    (∀ H : SimpleGraph V,
      edgeIncidenceSetCount H (X : Set V)ᶜ <
        edgeIncidenceSetCount G (X : Set V)ᶜ →
      MassedPair H (X : Set V) (r : ℝ) →
      RootedLinked H X) →
    RootedLinked G X

/-- Step N (to prove): the no-rigid step holds for every massed constant. -/
def NoRigidHolds : Prop := ∀ r k : ℕ, NoRigidStepR.{u} r k

/-- Step E (to prove): the extremal step holds whenever `2k < r` and the core step is
available at degree `r`. -/
def ExtremalHolds : Prop :=
  ∀ r k : ℕ, 0 < k → 2 * k < r → CoreStep.{u} r k → ExtremalStepR.{u} r k

/-! ## Step C: the core step from Theorem 1.6 -/

/-- TW Theorem 1.6 (strong form) is exactly the core step at `r = 5k`. -/
theorem coreStep_of_theorem16Strong (h : TW16.Theorem16Strong.{u}) (k : ℕ) :
    CoreStep.{u} (5 * k) k := by
  intro V _ _ _ G _ hdeg hcard
  obtain ⟨T, hT, -, hlink⟩ := h G k hdeg (by omega)
  exact ⟨T, hT, hlink⟩

/-- Replacement for NS `exists_ambient_small_rooted_core`: a small dense induced
subgraph contains an induced core on `≥ 2k` vertices that is rooted-linked at every
root set of size `≤ 2k`. -/
theorem exists_ambient_rooted_core {r k : ℕ} (hk : 0 < k) (hcore : CoreStep.{u} r k)
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : S.Nonempty)
    (horder : S.card ≤ 2 * r)
    (hdegree : ∀ v : (S : Set V), r ≤ (G.induce (S : Set V)).degree v) :
    ∃ J : Finset V, J.Nonempty ∧ J ⊆ S ∧ 2 * k ≤ J.card ∧
      (∀ Y : Finset (J : Set V), Y.card ≤ 2 * k →
        RootedLinked (G.induce (J : Set V)) Y) := by
  classical
  obtain ⟨v, hv⟩ := hS
  letI : Nonempty (S : Set V) := ⟨⟨v, hv⟩⟩
  have horder' : Fintype.card (S : Set V) ≤ 2 * r := by simpa using horder
  obtain ⟨T, hT, hTlink⟩ := hcore (G.induce (S : Set V)) hdegree horder'
  have hTrooted : ∀ Y : Finset (T : Set (S : Set V)), Y.card ≤ 2 * k →
      RootedLinked ((G.induce (S : Set V)).induce (T : Set (S : Set V))) Y := by
    intro Y hY
    exact rootedLinked_of_kLinked_and_order _ k hTlink (by simpa using hT) Y hY
  let J : Finset V := T.image Subtype.val
  have hJcard : J.card = T.card := Finset.card_image_of_injective T Subtype.val_injective
  have hJsub : J ⊆ S := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  have hJnon : J.Nonempty := by
    rw [← Finset.card_pos, hJcard]
    omega
  exact ⟨J, hJnon, hJsub, hJcard ▸ hT,
    rootedLinked_induce_image_of_nested G (S : Set V) T k hTrooted⟩

/-! ## The double induction (generic copy of NS `rootedLinked_of_noRigidStep`) -/

theorem massedLinked_of_steps (r k : ℕ) (hNo : NoRigidStepR.{u} r k)
    (hEx : ExtremalStepR.{u} r k) : MassedLinked.{u} r k := by
  classical
  have hOrder : ∀ n : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (X : Finset V),
      Fintype.card V = n →
      X.card ≤ 2 * k →
      MassedPair G (X : Set V) (r : ℝ) →
      RootedLinked G X := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ G X hcard hX hm
      have hSmall : SmallerOrderMassedLinkedR.{u} r k V := by
        intro W _ _ H Y hW hY hmY
        exact ih (Fintype.card W) (by omega) H Y rfl hY hmY
      have hInc : ∀ m : ℕ, ∀ (H : SimpleGraph V) (Y : Finset V),
          edgeIncidenceSetCount H (Y : Set V)ᶜ = m →
          Y.card ≤ 2 * k →
          MassedPair H (Y : Set V) (r : ℝ) →
          RootedLinked H Y := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ihInc =>
          intro H Y hρ hY hmY
          by_contra hbad
          obtain ⟨q, P, hP, hne, hPY, hbadP⟩ :=
            exists_bad_pairing_of_not_rootedLinked H Y hbad
          let Hs := rootPairSaturation H Y P
          have hmassBad := rootPairSaturation_massed_bad Y P (r : ℝ) hmY hbadP
          have hmHs : MassedPair Hs (Y : Set V) (r : ℝ) := hmassBad.1
          have hbadHs : ¬ RootedLinked Hs Y := by
            intro hlinked
            exact hmassBad.2 (hlinked q P hP hne hPY)
          have hmissing : ∀ y ∈ Y,
              (Y.erase y \ Hs.neighborFinset y).card ≤ 1 := by
            intro y hy
            exact rootPairSaturation_missing H Y P hP y hy
          have hNoR : NoRigidSeparation Hs (Y : Set V) :=
            hNo Hs Y hY hmHs hbadHs hSmall
          have hρHs : edgeIncidenceSetCount Hs (Y : Set V)ᶜ = m := by
            rw [rootPairSaturation_incidence]
            exact hρ
          have hSame : ∀ H' : SimpleGraph V,
              edgeIncidenceSetCount H' (Y : Set V)ᶜ <
                edgeIncidenceSetCount Hs (Y : Set V)ᶜ →
              MassedPair H' (Y : Set V) (r : ℝ) →
              RootedLinked H' Y := by
            intro H' hlt hmH'
            exact ihInc (edgeIncidenceSetCount H' (Y : Set V)ᶜ)
              (by omega) H' Y rfl hY hmH'
          exact hbadHs (hEx Hs Y hY hmHs hmissing hNoR hSmall hSame)
      exact hInc (edgeIncidenceSetCount G (X : Set V)ᶜ) G X rfl hX hm
  intro V _ _ G X hX hm
  exact hOrder (Fintype.card V) G X rfl hX hm

/-! ## TW Corollary 1.2 from Theorem 1.1 (the TW argument, `α = 5`) -/

theorem choose_two_lt_five (m : ℕ) (hm : 0 < m) :
    (2 * m + 1).choose 2 < (5 * m) * (2 * m) := by
  rw [Nat.choose_two_right]
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hsub]
  have hmul : (2 * m + 1) * (2 * m) = 2 * (m * (2 * m + 1)) := by ring
  rw [hmul, Nat.mul_div_cancel_left] <;> norm_num
  nlinarith

/-- A `2m`-connected graph with `|E| ≥ 5m|V|` and any `2m` roots form a
`5m`-massed pair (TW, proof of Corollary 1.2). -/
theorem massed_of_density {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) (hm : 1 ≤ m)
    (hconn : VertexConnected G (2 * m))
    (hE : (5 * m : ℝ) * Fintype.card V ≤ (edgeCount G : ℝ))
    (X : Finset V) (hX : X.card = 2 * m) :
    MassedPair G (X : Set V) ((5 * m : ℕ) : ℝ) := by
  classical
  apply massed_of_vertexConnected_and_global X (2 * m) _ hconn (by omega)
  have hEn : (5 * m) * Fintype.card V ≤ edgeCount G := by exact_mod_cast hE
  have hupper := edgeCount_le_incidence_add_internal G X
  have hchoose : (X.card + 1).choose 2 < (5 * m) * X.card := by
    rw [hX]
    exact choose_two_lt_five m (by omega)
  have hsize : (Xᶜ).card + X.card = Fintype.card V :=
    Finset.card_compl_add_card X
  have hmul : (5 * m) * Fintype.card V =
      (5 * m) * (Xᶜ).card + (5 * m) * X.card := by
    rw [← hsize, mul_add]
  have hnat : (5 * m) * (Xᶜ).card < edgeIncidenceCount G Xᶜ := by
    omega
  have hsub : Nat.card {v : V // v ∉ (X : Set V)} = (Xᶜ).card := by
    rw [Nat.card_eq_fintype_card]
    apply Fintype.card_of_finset' (p := {v : V | v ∉ (X : Set V)}) (Xᶜ)
    intro v
    simp
  rw [hsub]
  have hinc : edgeIncidenceSetCount G (X : Set V)ᶜ =
      edgeIncidenceCount G Xᶜ := by
    simpa using incidenceSetCount_eq_finsetCount G Xᶜ
  rw [hinc]
  exact_mod_cast hnat

/-- TW Corollary 1.2 from Theorem 1.1 at `α = 5`. -/
theorem twDensity_of_massedLinked
    (h : ∀ k : ℕ, 0 < k → MassedLinked.{u} (5 * k) k) : TWDensity.{u} := by
  intro W _ _ H m hm hconn hE
  classical
  intro P hP hne
  let X := terminalFinset P
  have hX : X.card = 2 * m := terminalFinset_card_eq_two_mul m P hP hne
  obtain ⟨L, _⟩ := h m (by omega) H X (by omega)
    (massed_of_density H m hm hconn hE X hX)
    m P hP hne (terminals_subset_terminalFinset P)
  exact ⟨L⟩

/-! ## The final reduction -/

/-- TW Theorem 1.1 with `α = 5`, from the two remaining steps and Theorem 1.6. -/
theorem massedLinked_five (hN : NoRigidHolds.{u}) (hE : ExtremalHolds.{u})
    (h16 : TW16.Theorem16Strong.{u}) (k : ℕ) (hk : 0 < k) :
    MassedLinked.{u} (5 * k) k :=
  massedLinked_of_steps (5 * k) k (hN (5 * k) k)
    (hE (5 * k) k hk (by omega) (coreStep_of_theorem16Strong h16 k))

/-- **TW Corollary 1.2** from the remaining steps `NoRigidHolds`, `ExtremalHolds`
and TW Theorem 1.6 (`theorem16Strong_holds`). -/
theorem twDensity_of_steps (hN : NoRigidHolds.{u}) (hE : ExtremalHolds.{u})
    (h16 : TW16.Theorem16Strong.{u}) : TWDensity.{u} :=
  twDensity_of_massedLinked (massedLinked_five hN hE h16)

end TWD
end HadwigerConstant
