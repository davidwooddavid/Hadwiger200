import HadwigerConstant.Nguyen.PrefixVertices

/-!
# The actual residual carry and tail

The suffix is indexed without adding vertices or empty padding parts. Its
union is exactly the original independent class minus the coloured prefix.
-/

namespace HadwigerConstant.Nguyen

open scoped Classical

noncomputable section

universe u
variable {V : Type u} [DecidableEq V]

/-- The literal index of a position in the carry-plus-tail suffix. -/
def suffixIndex {n : ℕ} (a : Fin n) (i : Fin (n - a.val)) : Fin n :=
  ⟨a.val + i.val, by have ha := a.isLt; have hi := i.isLt; omega⟩

theorem suffixIndex_injective {n : ℕ} (a : Fin n) : Function.Injective (suffixIndex a) := by
  intro i j h
  apply Fin.ext
  have h' := congrArg Fin.val h
  simp only [suffixIndex] at h'
  omega

/-- Actual residual parts, with the carry at index zero. -/
def suffixPart {n : ℕ} (Q : Fin n → Finset V) (p : Equiv.Perm (Fin n)) (a : Fin n)
    (i : Fin (n - a.val)) : Finset V := Q (p (suffixIndex a i))

omit [DecidableEq V] in
/-- Distinct suffix positions still represent disjoint original parts. -/
theorem suffixPart_disjoint {n : ℕ} (Q : Fin n → Finset V)
    (hQ : Pairwise fun i j => Disjoint (Q i) (Q j))
    (p : Equiv.Perm (Fin n)) (a : Fin n) :
    Pairwise fun i j => Disjoint (suffixPart Q p a i) (suffixPart Q p a j) := by
  intro i j hij
  exact hQ (fun h => hij (suffixIndex_injective a (p.injective h)))

/-- Removing the actual permuted prefix leaves exactly its suffix parts. -/
theorem suffixPart_cover {n : ℕ} (Q : Fin n → Finset V)
    (hQ : Pairwise fun i j => Disjoint (Q i) (Q j)) (P : Finset V)
    (hcover : Finset.univ.biUnion Q = P)
    (p : Equiv.Perm (Fin n)) (a : Fin n) :
    Finset.univ.biUnion (suffixPart Q p a) = P \ prefixVertices Q p a.val := by
  have hsub (i : Fin n) : Q i ⊆ P := by
    intro x hx
    rw [← hcover]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    apply Finset.mem_sdiff.mpr
    refine ⟨hsub _ hxi, ?_⟩
    intro hxpre
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxpre
    have hja := (Finset.mem_filter.mp hj).2
    have hij : p (suffixIndex a i) ≠ p j := by
      intro heq
      have heq' := congrArg Fin.val (p.injective heq)
      simp only [suffixIndex] at heq'
      omega
    exact Finset.disjoint_left.mp (hQ hij) hxi hxj
  · intro hx
    obtain ⟨hxP, hxpre⟩ := Finset.mem_sdiff.mp hx
    rw [← hcover] at hxP
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hxP
    let i := p.symm j
    have hai : a.val ≤ i.val := by
      by_contra hn
      apply hxpre
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
      simpa only [i, Equiv.apply_symm_apply] using hxj
    let l : Fin (n - a.val) := ⟨i.val - a.val, by have hi := i.isLt; omega⟩
    have hl : suffixIndex a l = i := by
      apply Fin.ext
      change a.val + (i.val - a.val) = i.val
      omega
    refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, ?_⟩
    change x ∈ Q (p (suffixIndex a l))
    rw [hl]
    simpa only [i, Equiv.apply_symm_apply] using hxj

end
end HadwigerConstant.Nguyen
