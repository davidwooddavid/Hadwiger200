import HadwigerConstant.Separation.RoundPaths
import HadwigerConstant.Separation.WovenPorts
import HadwigerConstant.Graph.MinorTransport

/-! # Lifting the district's actual clique and linkage to the original graph -/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph History Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a : ℕ} {F J : Finset V} {tips : Fin a → V}

namespace RoundPathData
variable (P : RoundPathData G F J tips)

omit [Fintype V] in
theorem finishes_injective : Function.Injective fun x : Fin a × Bool => (P.path x).finish := by
  intro i j hij
  by_contra hne
  change (P.path i).finish = (P.path j).finish at hij
  have hvj : (P.path i).finish ∈ (P.path j).vertices := by rw [hij]; exact (P.path j).finish_mem
  exact Set.disjoint_left.mp (P.disjoint hne) (P.path i).finish_mem hvj

noncomputable def ends (i : Fin a) (b : Bool) : (J : Set V) :=
  ⟨(P.path (i, b)).finish, P.finish_mem (i, b)⟩

omit [Fintype V] in
theorem ends_injective : Function.Injective fun x : Fin a × Bool => P.ends x.1 x.2 := by
  intro i j hij
  exact P.finishes_injective (congrArg Subtype.val hij)

omit [Fintype V] in
/-- The output inside J is lifted without losing any path or branch vertex.
Its only model/linkage contacts retain exactly the same label and old end. -/
theorem woven_pieces (I : Finset (Fin a)) (hW : Woven (G.induce (J : Set V)) I.card a) :
    ∃ Y : MinorModel G (⊤ : SimpleGraph I),
    ∃ Q : Linkage G (fun i b => (P.path (i, b)).finish),
      Y.RootedAt (fun j : I => (P.path (j.val, false)).finish) ∧
      (∀ j, Y.branch j ⊆ (J : Set V)) ∧
      (∀ i, (Q.path i).vertices ⊆ (J : Set V)) ∧
      ∀ i j v, v ∈ (Q.path i).vertices → v ∈ Y.branch j →
        i = j.val ∧ v = (P.path (i, false)).finish := by
  obtain ⟨N, L, hRoot, hContact⟩ := woven_ports I P.ends P.ends_injective hW
  let Y := (inducedMinorModel G (J : Set V)).comp N
  let Q : Linkage G (fun i b => (P.path (i, b)).finish) :=
    { path i := liftPath G (J : Set V) (L.path i)
      start_eq i := congrArg Subtype.val (L.start_eq i)
      finish_eq i := congrArg Subtype.val (L.finish_eq i)
      disjoint := by
        intro i j hij
        rw [liftPath_vertices, liftPath_vertices]
        apply Set.disjoint_left.mpr
        rintro v ⟨x, hx, hxv⟩ ⟨y, hy, hyv⟩
        have hxy : x = y := Subtype.ext (hxv.trans hyv.symm)
        exact Set.disjoint_left.mp (L.disjoint hij) hx (hxy ▸ hy) }
  have hYimage (j : I) : Y.branch j = Subtype.val '' N.branch j := by
    ext v
    constructor
    · rintro ⟨x, hx, hxv⟩
      exact ⟨x, hx, (Set.mem_singleton_iff.mp hxv).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, Set.mem_singleton _⟩
  refine ⟨Y, Q, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [hYimage]
    exact ⟨P.ends j.val false, hRoot j, rfl⟩
  · intro j v hv
    rw [hYimage] at hv
    obtain ⟨x, _, rfl⟩ := hv
    exact x.property
  · intro i
    exact liftPath_inside G (J : Set V) (L.path i)
  · intro i j v hvQ hvY
    change v ∈ (liftPath G (J : Set V) (L.path i)).vertices at hvQ
    rw [liftPath_vertices] at hvQ
    rw [hYimage] at hvY
    obtain ⟨x, hx, rfl⟩ := hvQ
    obtain ⟨y, hy, hyx⟩ := hvY
    have hxy : y = x := Subtype.ext hyx
    obtain ⟨hij, hxOld⟩ := hContact i j x hx (hxy ▸ hy)
    exact ⟨hij, congrArg Subtype.val hxOld⟩

assert_no_sorry finishes_injective
assert_no_sorry ends_injective
assert_no_sorry woven_pieces
#print axioms woven_pieces
end RoundPathData
end HadwigerConstant.Separation
