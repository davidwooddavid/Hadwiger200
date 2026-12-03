import HadwigerConstant.Extraction.FirstSide

/-!
# Precolouring the second extraction side

After the first side is coloured, paper7.1 fixes its colours on the
separator and keeps the original precolours in the second open side.
The modified forbidden sets ensure compatibility of these precolours.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

universe u v
variable {V : Type u} {Color : Type v} [DecidableEq V] [DecidableEq Color]
  {G : SimpleGraph V} {U : Finset V} {L : V → Finset Color}

/-- The precolouring used when the second separator side is coloured. -/
def secondPrecolor (Z : Finset V) (g f : V → Color) (x : V) : Color :=
  if x ∈ Z then g x else f x

/-- The colours on Z and the retained far-side precolours form a
proper list precolouring. Both the original precolouring and the
first side's avoidance of the added neighbour colours are used. -/
theorem second_precoloring (S : VertexSplit G U) (A : Finset V)
    (f g : V → Color) (B : V → Finset Color)
    (hf : IsPartialColoring G L A f)
    (hg : IsPartialColoring G L (S.left ∪ S.cut) g)
    (hgf : ∀ x ∈ A ∩ (S.left ∪ S.cut), g x = f x)
    (hgB : ∀ x ∈ (S.left ∪ S.cut) \ (A ∩ (S.left ∪ S.cut)),
      g x ∉ firstForbidden G A S.right S.cut f B x) :
    IsPartialColoring G L (S.cut ∪ (A ∩ S.right))
      (secondPrecolor S.cut g f) := by
  classical
  have hcross : ∀ x ∈ S.cut, ∀ y ∈ A ∩ S.right, G.Adj x y → g x ≠ f y := by
    intro x hx y hy hxy heq
    by_cases hxA : x ∈ A
    · have hfx : g x = f x := hgf x
        (Finset.mem_inter.mpr ⟨hxA, Finset.mem_union_right _ hx⟩)
      exact hf.2 x hxA y (Finset.mem_inter.mp hy).1 hxy (hfx.symm.trans heq)
    · apply hgB x (Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_right _ hx, by simp [hxA]⟩)
      rw [heq]
      exact mem_firstForbidden hx (Finset.mem_inter.mp hy).1
        (Finset.mem_inter.mp hy).2 hxy.symm
  refine ⟨?_, ?_⟩
  · intro x hx
    by_cases hxZ : x ∈ S.cut
    · simpa [secondPrecolor, hxZ] using hg.1 x (Finset.mem_union_right _ hxZ)
    · have hxA : x ∈ A := (Finset.mem_inter.mp
        ((Finset.mem_union.mp hx).resolve_left hxZ)).1
      simpa [secondPrecolor, hxZ] using hf.1 x hxA
  · intro x hx y hy hxy heq
    by_cases hxZ : x ∈ S.cut
    · by_cases hyZ : y ∈ S.cut
      · apply hg.2 x (Finset.mem_union_right _ hxZ) y
          (Finset.mem_union_right _ hyZ) hxy
        simpa [secondPrecolor, hxZ, hyZ] using heq
      · apply hcross x hxZ y ((Finset.mem_union.mp hy).resolve_left hyZ) hxy
        simpa [secondPrecolor, hxZ, hyZ] using heq
    · have hxAR := (Finset.mem_union.mp hx).resolve_left hxZ
      by_cases hyZ : y ∈ S.cut
      · apply hcross y hyZ x hxAR hxy.symm
        simpa [secondPrecolor, hxZ, hyZ] using heq.symm
      · have hyAR := (Finset.mem_union.mp hy).resolve_left hyZ
        apply hf.2 x (Finset.mem_inter.mp hxAR).1 y
          (Finset.mem_inter.mp hyAR).1 hxy
        simpa [secondPrecolor, hxZ, hyZ] using heq

omit [DecidableEq Color] in
/-- The second-side cost is exactly k times the separator size plus
the original cost of the second open side. -/
theorem second_cost_eq (S : VertexSplit G U) (A : Finset V)
    (B : V → Finset Color) (k : ℕ) :
    cost k (S.cut ∪ (A ∩ S.right)) B (S.right ∪ S.cut) =
      k * S.cut.card + cost k A B S.right := by
  rw [cost_union k _ B S.disjoint_rc]
  have hright : cost k (S.cut ∪ (A ∩ S.right)) B S.right = cost k A B S.right := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxZ : x ∉ S.cut := Finset.disjoint_left.mp S.disjoint_rc hx
    simp [vertexCost, hxZ, hx]
  have hcut : cost k (S.cut ∪ (A ∩ S.right)) B S.cut = k * S.cut.card := by
    calc
      _ = ∑ _x ∈ S.cut, k := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [vertexCost, hx]
      _ = _ := by simp [Nat.mul_comm]
  omega

omit [DecidableEq Color] in
/-- The light-side and separator bounds pay for the second induction instance. -/
theorem second_cost_le (S : VertexSplit G U) (A : Finset V)
    (B : V → Finset Color) (k : ℕ) (hcut : S.cut.card < k)
    (hlight : cost k A B S.right ≤ k ^ 2) :
    cost k (S.cut ∪ (A ∩ S.right)) B (S.right ∪ S.cut) ≤ 2 * k ^ 2 := by
  rw [second_cost_eq]
  have hmul := Nat.mul_le_mul_left k hcut.le
  nlinarith

end HadwigerConstant.Extraction
