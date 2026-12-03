import HadwigerConstant.NorinSteiner.Vendor.Graph.MassedPair
import HadwigerConstant.Graph.Massed

/-!
# The exact massed-pair convention

The cited library uses sets and quantifies over every separation. The
manuscript uses finite sets and omits trivial separations. The omitted
cases have an empty far shore or cannot have order below the root size.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem mem_incidentEdges_iff_edge_and_end (Y : Finset V) (e : Sym2 V) :
    e ∈ incidentEdges G Y ↔ e ∈ G.edgeSet ∧ ∃ x ∈ Y, x ∈ e := by
  obtain ⟨⟨a, b⟩⟩ := e
  simp only [mem_incidentEdges_pair, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
  aesop

/-- Both incident-edge counts count each actual edge exactly once. -/
theorem norinSteiner_incidentCount_eq (Y : Finset V) :
    HadwigerLean.edgeIncidenceSetCount G (Y : Set V) = rho G Y := by
  let e : HadwigerLean.edgeIncidenceSet G (Y : Set V) ≃ (incidentEdges G Y) := {
    toFun := fun z => ⟨z.val.val,
      (mem_incidentEdges_iff_edge_and_end G Y z.val.val).mpr ⟨z.val.property, z.property⟩⟩
    invFun := fun z => ⟨⟨z.val,
      ((mem_incidentEdges_iff_edge_and_end G Y z.val).mp z.property).1⟩,
      ((mem_incidentEdges_iff_edge_and_end G Y z.val).mp z.property).2⟩
    left_inv := by intro z; rfl
    right_inv := by intro z; rfl
  }
  calc
    HadwigerLean.edgeIncidenceSetCount G (Y : Set V) =
        Nat.card (incidentEdges G Y) := Nat.card_congr e
    _ = rho G Y := by simp [rho]

noncomputable def separationOfNorinSteiner (S : HadwigerLean.VertexSeparation G) :
    Separation G where
  left := S.left.toFinset
  right := S.right.toFinset
  cover := by
    ext v
    have hv : v ∈ S.left ∪ S.right := by rw [S.cover]; trivial
    simpa using hv
  no_cross := by
    intro x hx hxr y hy hyl hxy
    exact S.no_cross (by simpa using hx) (by simpa using hxr)
      (by simpa using hy) (by simpa using hyl) hxy

/-- The paper's nontrivial-separation convention implies the full set convention. -/
theorem Massed.norinSteiner {X : Finset V} {mass : ℝ} (h : Massed G X mass) :
    HadwigerLean.MassedPair G (X : Set V) mass := by
  constructor
  · have hcard : Nat.card {v : V // v ∉ (X : Set V)} = Xᶜ.card := by
      rw [Nat.card_eq_fintype_card]
      apply Fintype.card_of_finset' (p := {v : V | v ∉ (X : Set V)}) Xᶜ
      intro v
      simp
    rw [hcard, ← Finset.coe_compl, norinSteiner_incidentCount_eq]
    exact h.1
  · intro S hX horder
    let T := separationOfNorinSteiner G S
    have hleft : (T.left : Set V) = S.left := by simp [T, separationOfNorinSteiner]
    have hright : (T.right : Set V) = S.right := by simp [T, separationOfNorinSteiner]
    have hfar : ((T.right \ T.left : Finset V) : Set V) = S.strictRight := by
      simp [T, separationOfNorinSteiner, HadwigerLean.VertexSeparation.strictRight]
    have hsep : (T.separator : Set V) = S.separator := by
      simp [T, separationOfNorinSteiner, Separation.separator,
        HadwigerLean.VertexSeparation.separator]
    have hXT : X ⊆ T.left := by
      intro x hx
      have := hX hx
      simpa [T, separationOfNorinSteiner] using this
    have hsmall : T.order < X.card := by
      simpa only [← hsep, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        Separation.order] using horder
    by_cases hfarEmpty : T.right \ T.left = ∅
    · rw [← hfar, hfarEmpty]
      simp [HadwigerLean.edgeIncidenceSetCount, HadwigerLean.edgeIncidenceSet]
    have hnear : (T.left \ T.right).Nonempty := by
      by_contra hn
      have hsub : T.left ⊆ T.right := by
        intro x hx
        by_contra hxr
        exact hn ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxr⟩⟩
      have hXsep : X ⊆ T.separator := by
        intro x hx
        exact Finset.mem_inter.mpr ⟨hXT hx, hsub (hXT hx)⟩
      have := Finset.card_le_card hXsep
      change X.card ≤ T.order at this
      omega
    have hT : T.Nontrivial := ⟨hnear, Finset.nonempty_iff_ne_empty.mpr hfarEmpty⟩
    have hshore := h.2 T hT hXT hsmall
    rw [← hfar, norinSteiner_incidentCount_eq]
    simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hshore

end HadwigerConstant.Graph
