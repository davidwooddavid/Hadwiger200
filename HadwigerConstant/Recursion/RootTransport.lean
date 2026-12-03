import HadwigerConstant.Recursion.RootedPathLift
import HadwigerConstant.Separation.InitialExistence
import HadwigerConstant.Separation.InitialFixed

/-!
# Transporting the original roots to every internal separation piece

Minimum root-to-piece paths use every original root. An original root
already in the piece has its one-vertex path. Every other path meets
the piece only at its end, exactly as in the paper's fixed-root form.
-/

set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Graph History Paths Separation
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a : ℕ}

structure RootTransport (G : SimpleGraph V) (F : Finset V) (roots : Fin a → V) where
  path : Fin a → GraphPath G
  localRoot : Fin a → (F : Set V)
  start : ∀ i, (path i).start = roots i
  finish : ∀ i, (path i).finish = (localRoot i).val
  strict : ∀ i v, v ∈ (path i).vertices → v ∈ F → v = (path i).finish
  disjoint : Pairwise fun i j => Disjoint (path i).vertices (path j).vertices
  injective : Function.Injective localRoot
  fixed_zero : ∀ i, roots i ∈ F ↔ (path i).length = 0

noncomputable def rootTransportOfMinimum {F : Finset V} {roots : Fin a → V}
    (Q : MinimumInitialSystem G F roots) : RootTransport G F roots := by
  let path (i : Fin a) := Q.global.path (Q.rootIndex i)
  have hFinish (i) : (path i).finish ∈ F :=
    (mem_liftFinset _ _ _).mp (Q.system.finish_mem (Q.rootIndex i))
  let r (i : Fin a) : (F : Set V) := ⟨(path i).finish, hFinish i⟩
  have hr : Function.Injective r := by
    intro i j he
    exact Q.rootIndex.injective (system_finish_injective Q.global (congrArg (fun x : (F : Set V) => x.val) he))
  refine ⟨path, r, Q.rootIndex_start, fun _ => rfl, ?_, ?_, hr, Q.root_in_region_iff_zero⟩
  · intro i v hv hvF
    change v ∈ (liftPath G (((∅ : Finset V) : Set V)ᶜ) (Q.system.path (Q.rootIndex i))).vertices at hv
    rw [liftPath_vertices] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    exact congrArg Subtype.val (Q.minimum.finish_unique Q.system (Q.rootIndex i) w hw ((mem_liftFinset _ _ _).mpr hvF))
  · intro i j hij
    exact Q.global.disjoint (fun h => hij (Q.rootIndex.injective h))

/-- The source Menger construction of the transported roots. -/
theorem exists_root_transport (F : Finset V) (roots : Fin a → V) (hRoots : Function.Injective roots)
    (hG : VertexConnected G a) (hF : a ≤ F.card) : Nonempty (RootTransport G F roots) := by
  obtain ⟨Q⟩ := exists_rooted_initial_system F roots hRoots hG hF
  exact ⟨rootTransportOfMinimum Q⟩

/-- A local rooted model at these actual transported roots gives a
model at the original roots, with every original label unchanged. -/
theorem RootTransport.lift_model {F : Finset V} {roots : Fin a → V} (P : RootTransport G F roots)
    (M : MinorModel (G.induce (F : Set V)) (⊤ : SimpleGraph (Fin a))) (hM : M.RootedAt P.localRoot) :
    ∃ N : MinorModel G (⊤ : SimpleGraph (Fin a)), N.RootedAt roots := by
  have hEnd (i) : (⟨(P.path i).finish, by rw [P.finish]; exact (P.localRoot i).property⟩ : (F : Set V)) ∈ M.branch i := by
    have he : (⟨(P.path i).finish, by rw [P.finish]; exact (P.localRoot i).property⟩ : (F : Set V)) = P.localRoot i := Subtype.ext (P.finish i)
    rw [he]
    exact hM i
  let N := attach_root_paths M P.path (fun i => by rw [P.finish]; exact (P.localRoot i).property) hEnd P.strict P.disjoint
  refine ⟨N, ?_⟩
  intro i
  rw [← P.start]
  exact attach_root_paths_rooted M P.path _ hEnd P.strict P.disjoint i

assert_no_sorry rootTransportOfMinimum
assert_no_sorry exists_root_transport
assert_no_sorry RootTransport.lift_model
#print axioms RootTransport.lift_model
end HadwigerConstant.Recursion
