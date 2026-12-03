import HadwigerConstant.RootedHosts.ProtectedBase

/-!
# Isolated vertices in protected-spare instances

When r>Delta, the input conditions already exclude isolated roots and
isolated vertices in any input set. Only an unused isolated vertex can
remain, which is removed by the subsequent order-minimality argument.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {k ell Δ : ℕ} {roots : Fin k → V}

private lemma isolated_reachable_eq {C : Finset V} (v w : (C : Set V))
    (hiso : ∀ y, ¬ G.Adj v.val y) (hReach : (G.induce (C : Set V)).Reachable v w) : v = w := by
  obtain ⟨p⟩ := hReach
  cases p with
  | nil => rfl
  | cons hadj _ => exact (hiso _ hadj).elim

lemma InputFamily.isolated_input_singleton (C : InputFamily G roots ell)
    (i : Fin ell) (v : V) (hv : v ∈ C.set i) (hvR : v ∉ rootSet roots)
    (hiso : ∀ y, ¬ G.Adj v y) : C.set i = {v} := by
  rcases C.components i with hc | hr
  · ext w
    constructor
    · intro hw
      have he := isolated_reachable_eq (⟨v, hv⟩ : (C.set i : Set V)) ⟨w, hw⟩ hiso (hc.preconnected _ _)
      exact Finset.mem_singleton.mpr (congrArg Subtype.val he).symm
    · intro hw
      rw [Finset.mem_singleton] at hw
      exact hw ▸ hv
  · obtain ⟨r, hrR, hvr⟩ := hr ⟨v, hv⟩
    have he := isolated_reachable_eq (⟨v, hv⟩ : (C.set i : Set V)) r hiso hvr
    have heval : v = r.val := congrArg Subtype.val he
    exact (hvR (by rw [heval]; exact hrR)).elim

variable [Fintype V] [DecidableEq V]

/-- An isolated root gives the literal order-(k-1) separation in10.1. -/
theorem InputFamily.root_not_isolated (C : InputFamily G roots ell)
    (hRoots : Function.Injective roots) (hk : 2 ≤ k) (hr : Δ < ell - 3 * k / 2)
    (hC : C.Hypotheses Δ) (v : V) (hv : v ∈ rootSet roots) :
    ¬ (∀ y, ¬ G.Adj v y) := by
  intro hiso
  let T : Separation G :=
    { left := rootSet roots
      right := Finset.univ.erase v
      cover := by
        ext w
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
        by_cases hw : w = v
        · exact Or.inl (hw ▸ hv)
        · exact Or.inr hw
      no_cross := by
        intro x hx hxr y _hy _hyl hxy
        have hxeq : x = v := by simpa only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] using hxr
        exact hiso y (hxeq ▸ hxy) }
  have hSep : T.separator = (rootSet roots).erase v := by
    ext w
    simp only [T, Separation.separator, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  have hOrder : T.order < k := by
    dsimp [Separation.order]
    rw [hSep, Finset.card_erase_of_mem hv, rootSet_card roots hRoots]
    omega
  have hBound := hC.2 T (Finset.Subset.refl _) hOrder
  have hFilter : (Finset.univ.filter fun i => Disjoint (C.set i) T.left) = C.freeIndices := by
    ext i
    simp only [InputFamily.freeIndices, Finset.mem_filter]
    rfl
  rw [hFilter] at hBound
  have hLower := C.free_card_lower
  omega

/-- An isolated non-root input would miss too many whole root-free inputs. -/
theorem InputFamily.input_not_isolated (C : InputFamily G roots ell)
    (hk : 2 ≤ k) (hr : Δ < ell - 3 * k / 2) (hC : C.Hypotheses Δ)
    (i : Fin ell) (v : V) (hv : v ∈ C.set i) (hvR : v ∉ rootSet roots) :
    ¬ (∀ y, ¬ G.Adj v y) := by
  intro hiso
  have hSingle := C.isolated_input_singleton i v hv hvR hiso
  have hiFree : i ∈ C.freeIndices := by
    apply (C.mem_freeIndices i).mpr
    rw [hSingle]
    exact Finset.disjoint_singleton_left.mpr hvR
  have hSub : C.freeIndices.erase i ⊆ (Finset.univ.filter fun j => j ≠ i ∧ j ∈ C.freeIndices ∧
      ¬ AdjacentSets G (C.set i : Set V) (C.set j : Set V)) := by
    intro j hj
    obtain ⟨hji, hjFree⟩ := Finset.mem_erase.mp hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hji, hjFree, ?_⟩
    rintro ⟨x, hx, y, _hy, hxy⟩
    have hxeq : x = v := by simpa only [hSingle, Finset.mem_coe, Finset.mem_singleton] using hx
    exact hiso y (hxeq ▸ hxy)
  have hBound := (Finset.card_le_card hSub).trans (hC.1 i)
  rw [Finset.card_erase_of_mem hiFree] at hBound
  have hLower := C.free_card_lower
  omega

assert_no_sorry InputFamily.isolated_input_singleton
assert_no_sorry InputFamily.root_not_isolated
assert_no_sorry InputFamily.input_not_isolated
#print axioms InputFamily.input_not_isolated
end HadwigerConstant.RootedHosts
