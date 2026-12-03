import HadwigerConstant.Graph.Woven
import HadwigerConstant.Graph.RootedComplete

/-!
# The precise clique/linkage compatibility inside a district

All two-a mixed-path ends are distinct. Wovenness is applied to the
selected old ends as roots and to all old/new end pairs. Its intersection
condition then allows only an old end in the branch with that same label.
-/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {a : ℕ}

/-- The actual outputs of one wovenness application, with the paper's
label-specific intersection conclusion. No compatibility input is assumed. -/
theorem woven_ports [DecidableEq V] (I : Finset (Fin a)) (ends : Fin a → Bool → V)
    (hends : Function.Injective fun x : Fin a × Bool => ends x.1 x.2)
    (hW : Woven G I.card a) :
    ∃ N : MinorModel G (⊤ : SimpleGraph I),
    ∃ Q : Linkage G ends,
      N.RootedAt (fun j : I => ends j.val false) ∧
      ∀ i j v, v ∈ (Q.path i).vertices → v ∈ N.branch j →
        i = j.val ∧ v = ends i false := by
  have hUnique (i j : Fin a) (b c : Bool) (h : ends i b = ends j c) : i = j ∧ b = c := by
    have he := hends (a₁ := (i, b)) (a₂ := (j, c)) h
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  let R : Finset V := I.image (fun i => ends i false)
  have hinj : Function.Injective fun i : Fin a => ends i false := by
    intro i j hij
    exact (hUnique i j false false hij).1
  have hRcard : R.card = I.card := Finset.card_image_of_injective _ hinj
  have hd : DisjointPairEnds ends := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    have hp (k : Fin a) (hk : v ∈ ({ends k false, ends k true} : Finset V)) :
        ∃ b : Bool, v = ends k b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨b, hb⟩ := hp i hvi
    obtain ⟨c, hc⟩ := hp j hvj
    exact hij (hUnique i j b c (hb.symm.trans hc)).1
  obtain ⟨W⟩ := hW R hRcard a le_rfl ends hd
  let e : I ↪ R :=
    { toFun := fun j => ⟨ends j.val false, Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩⟩
      inj' := by intro i j hij; exact Subtype.ext (hinj (congrArg Subtype.val hij)) }
  let N := W.model.reindex_complete e
  have hRoot : N.RootedAt (fun j : I => ends j.val false) := fun j => W.rooted (e j)
  refine ⟨N, W.linkage, hRoot, ?_⟩
  intro i j v hvQ hvN
  change v ∈ W.model.branch (e j) at hvN
  obtain ⟨hvR, hvends⟩ := W.intersection i v hvQ ⟨e j, hvN⟩
  have hvOld : v = ends i false := by
    rcases hvends with h | h
    · exact h
    · obtain ⟨k, _hk, hkv⟩ := Finset.mem_image.mp hvR
      have hf : false = true := (hUnique k i false true (hkv.trans h)).2
      cases hf
  have hiR : ends i false ∈ R := hvOld ▸ hvR
  let r : R := ⟨ends i false, hiR⟩
  have hrj : r = e j := by
    by_contra hne
    have hvN' : ends i false ∈ W.model.branch (e j) := by simpa only [hvOld] using hvN
    exact Set.disjoint_left.mp (W.model.disjoint hne) (W.rooted r) hvN'
  have hij : i = j.val := hinj (congrArg Subtype.val hrj)
  exact ⟨hij, hvOld⟩

assert_no_sorry woven_ports
#print axioms woven_ports
end HadwigerConstant.Separation
