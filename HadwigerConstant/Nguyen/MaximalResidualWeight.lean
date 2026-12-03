import HadwigerConstant.Nguyen.ResidualExtension

/-! # The actual maximality argument in Nguyen Claim4.8 -/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped BigOperators Classical

noncomputable section

universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]

/-- An actual extension on one new class gives an actual extension on
the enlarged selected family, with the exact summed colour budget. -/
theorem ResidualExtension.insert {G : SimpleGraph V} {C : Finset ℕ}
    {F : V → Finset ℕ} {B : Finset V} {base : V → ℕ}
    {X : I → Finset V} {t : I → ℕ} {S : Finset I}
    (E : ResidualExtension G C F B base X t S) (i : I) (hi : i ∉ S)
    (g : V → ℕ)
    (hproper : IsPartialColoring G (fun _ => C) ((B ∪ S.biUnion X) ∪ X i) g)
    (hold : ∀ x ∈ B ∪ S.biUnion X, g x = E.colour x)
    (hforbidden : ∀ x ∈ X i, g x ∉ F x) (hcount : ((X i).image g).card ≤ t i) :
    Nonempty (ResidualExtension G C F B base X t (insert i S)) := by
  have himage : (S.biUnion X).image g = (S.biUnion X).image E.colour :=
    Finset.image_congr (fun x hx => hold x (Finset.mem_union_right B hx))
  refine ⟨{
    colour := g
    proper := ?_
    base_fixed := ?_
    forbidden := ?_
    colour_bound := ?_ }⟩
  · simpa only [Finset.biUnion_insert, Finset.union_left_comm, Finset.union_comm,
      Finset.union_assoc] using hproper
  · intro x hx
    exact (hold x (Finset.mem_union_left _ hx)).trans (E.base_fixed x hx)
  · intro x hx
    rw [Finset.biUnion_insert] at hx
    rcases Finset.mem_union.mp hx with hxNew | hxOld
    · exact hforbidden x hxNew
    · rw [hold x (Finset.mem_union_right B hxOld)]
      exact E.forbidden x hxOld
  · rw [Finset.biUnion_insert, Finset.image_union, Finset.sum_insert hi]
    rw [himage]
    have h := Finset.card_union_le ((X i).image g) ((S.biUnion X).image g)
    rw [himage] at h
    have hE := E.colour_bound
    omega

/-- A genuinely maximal positive-t family forces the corrected excess
to meet the exact actual-free-palette lower bound. This is Claim4.8
before the global old-colour budget is substituted. -/
theorem maximal_residual_weight_lower {G : SimpleGraph V} {C : Finset ℕ}
    {F : V → Finset ℕ} {B : Finset V} {base : V → ℕ}
    {X : I → Finset V} {t : I → ℕ} {S : Finset I}
    (E : ResidualExtension G C F B base X t S)
    (hS : ∀ j ∈ S, 0 < t j)
    (hmax : ∀ J : Finset I, (∀ j ∈ J, 0 < t j) →
      Nonempty (ResidualExtension G C F B base X t J) → J.card ≤ S.card)
    (i : I) (hi : i ∉ S) (hti : 0 < t i)
    (Piece : Finset V) (k x n : ℕ) (part : Fin n → Finset V)
    (hPiece : G.IsIndepSet (Piece : Set V)) (hX : X i ⊆ Piece)
    (hdisjoint : Disjoint (B ∪ S.biUnion X) (X i))
    (hcount : n = t i + 1) (hparts : Pairwise fun j l => Disjoint (part j) (part l))
    (hcover : Finset.univ.biUnion part = X i)
    (hfit : ∀ j, forbiddenWeight F (part j) < k)
    (hweight : forbiddenWeight F (X i) ≤ t i * k + x)
    (hfree : k ≤ (C \ ((B ∪ S.biUnion X) \ Piece).image E.colour).card) :
    t i * ((C \ ((B ∪ S.biUnion X) \ Piece).image E.colour).card - k) ≤ x := by
  by_contra hn
  have hsmall := Nat.lt_of_not_ge hn
  obtain ⟨g, hg, hold, hforbidden, hcolours⟩ := extend_residual_class G C F
    (B ∪ S.biUnion X) Piece (X i) E.colour k (t i) x n part
    hPiece hX hdisjoint E.proper hcount hparts hcover hfit hweight hfree hsmall
  have hExt := E.insert i hi g hg hold hforbidden hcolours
  have hpos : ∀ j ∈ insert i S, 0 < t j := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hti
    · exact hS j hj
  have hcard := hmax (insert i S) hpos hExt
  rw [Finset.card_insert_of_notMem hi] at hcard
  omega

end
end HadwigerConstant.Nguyen
