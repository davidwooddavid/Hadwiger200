import HadwigerConstant.Probability.UniformSubsetTransport
import HadwigerConstant.Probability.UniformConditioning

/-!
# Conditioning a fixed-size uniform sample to contain a named vertex

Erasing the prescribed vertex is a bijection onto fixed-size subsets of
its complement. Both the conditional law and its remaining sample are actual PMFs.
-/
namespace HadwigerConstant.Probability
open scoped Classical BigOperators
noncomputable section
universe u
variable {V : Type u} [Fintype V]

abbrev ContainingSubset (V : Type u) [Fintype V] (m : ℕ) (v : V) :=
  {S : SizedSubset V m // v ∈ S.val}

def containingSubsetEquiv (m : ℕ) (v : V) (hpos : 1 ≤ m) :
    ContainingSubset V m v ≃ SizedSubset {w : V // w ≠ v} (m-1) where
  toFun S := ⟨(S.val.val.erase v).subtype (fun w => w ≠ v), by
    rw [Finset.card_subtype]
    have hf : (S.val.val.erase v).filter (fun w => w ≠ v) = S.val.val.erase v := by
      apply Finset.filter_eq_self.mpr
      intro w hw
      exact (Finset.mem_erase.mp hw).1
    rw [hf, Finset.card_erase_of_mem S.property, S.val.property]⟩
  invFun T := ⟨⟨insert v (T.val.map (Function.Embedding.subtype _)), by
    rw [Finset.card_insert_of_notMem, Finset.card_map, T.property]
    · omega
    · simp only [Finset.mem_map, Function.Embedding.subtype_apply]
      rintro ⟨w,_,hw⟩
      exact w.property hw⟩, Finset.mem_insert_self _ _⟩
  left_inv S := by
    apply Subtype.ext
    apply Subtype.ext
    ext w
    by_cases hw : w = v
    · subst w; simp [S.property]
    · simp [hw]
  right_inv T := by
    apply Subtype.ext
    ext w
    simp [Finset.mem_subtype, w.property]

lemma containingSubset_card_pos (m : ℕ) (v : V) (hpos : 1 ≤ m)
    (hm : m ≤ Fintype.card V) : 0 < Fintype.card (ContainingSubset V m v) := by
  rw [Fintype.card_congr (containingSubsetEquiv m v hpos)]
  apply sizedSubset_card_pos
  have hc : Fintype.card {w : V // w ≠ v} = Fintype.card V-1 := by
    change Fintype.card ↥({v} : Set V)ᶜ = _
    rw [Fintype.card_compl_set]
    simp
  rw [hc]
  omega

/-- Uniform samples containing v erase to a uniform sample from V without v. -/
lemma uniformContaining_map_erase (m : ℕ) (v : V) (hpos : 1 ≤ m)
    (hm : m ≤ Fintype.card V) :
    (finiteUniform (ContainingSubset V m v) (containingSubset_card_pos m v hpos hm)).map
      (containingSubsetEquiv m v hpos) =
      uniformSubset (m-1) (by
        have hc : Fintype.card {w : V // w ≠ v} = Fintype.card V-1 := by
          change Fintype.card ↥({v} : Set V)ᶜ = _
          rw [Fintype.card_compl_set]
          simp
        rw [hc]; omega) := by
  exact finiteUniform_map_equiv (containingSubsetEquiv m v hpos) _ _

lemma uniformSubset_containing_supported (m : ℕ) (v : V) (hpos : 1 ≤ m)
    (hm : m ≤ Fintype.card V) :
    ∃ S ∈ {S : SizedSubset V m | v ∈ S.val}, S ∈ (uniformSubset m hm).support := by
  obtain ⟨S⟩ := Fintype.card_pos_iff.mp (containingSubset_card_pos m v hpos hm)
  refine ⟨S.val,S.property,?_⟩
  rw [PMF.mem_support_iff]
  change finiteUniform _ _ S.val ≠ 0
  rw [finiteUniform_apply]
  simp

/-- The uniform law on samples containing v is the literal PMF conditional law. -/
lemma uniformSubset_conditioned_containing (m : ℕ) (v : V) (hpos : 1 ≤ m)
    (hm : m ≤ Fintype.card V)
    (h : ∃ S ∈ {S : SizedSubset V m | v ∈ S.val}, S ∈ (uniformSubset m hm).support) :
    (finiteUniform (ContainingSubset V m v) (containingSubset_card_pos m v hpos hm)).map
      Subtype.val =
      (uniformSubset m hm).filter {S | v ∈ S.val} h := by
  exact finiteUniform_conditioning (fun S : SizedSubset V m => v ∈ S.val)
    (sizedSubset_card_pos hm) (containingSubset_card_pos m v hpos hm) h

end
end HadwigerConstant.Probability
