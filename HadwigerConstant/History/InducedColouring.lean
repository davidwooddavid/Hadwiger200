import HadwigerConstant.History.InducedPaths
import HadwigerConstant.Graph.RealParameters
import HadwigerConstant.Graph.Elementary

/-!
# Restricting the final deletion bounds to the actual footprint

The exceptional set can extend outside the footprint. The induced
complement of the enlarged deletion set is therefore an induced
subgraph of the footprint complement. These explicit colouring bridges
keep that monotonicity step separate from list-colouring extension.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

theorem choosable_of_iso (e : G ≃g H) {k : ℕ} (h : Choosable H k) : Choosable G k := by
  intro L hL
  obtain ⟨c, hc⟩ := h (fun w => L (e.symm w)) (fun w => hL (e.symm w))
  refine ⟨c.comap e.toHom, ?_⟩
  intro x
  change c (e x) ∈ L x
  simpa only [RelIso.symm_apply_apply] using hc (e x)

variable [Fintype V]

theorem induced_list_mono (A B : Set V) (hAB : A ⊆ B) :
    listChromaticNumber (G.induce A) ≤ listChromaticNumber (G.induce B) := by
  apply listChromaticNumber_le_iff_choosable.mpr
  exact choosable_of_iso (flattenSubsetIso G B A hAB).symm
    ((choosable_listChromaticNumber (G.induce B)).induce {x : B | x.val ∈ A})

theorem induced_chromatic_mono (A B : Set V) (hAB : A ⊆ B) :
    chromaticNumberNat (G.induce A) ≤ chromaticNumberNat (G.induce B) := by
  obtain ⟨c⟩ := colorable_chromaticNumberNat (G.induce B)
  apply chromaticNumberNat_le_iff_colorable.mpr
  let f : (G.induce A) →g (G.induce B) :=
    { toFun := fun x => ⟨x.val, hAB x.property⟩
      map_rel' := fun h => h }
  exact ⟨c.comap f⟩

assert_no_sorry choosable_of_iso
assert_no_sorry induced_list_mono
assert_no_sorry induced_chromatic_mono
#print axioms induced_list_mono
end HadwigerConstant.History
