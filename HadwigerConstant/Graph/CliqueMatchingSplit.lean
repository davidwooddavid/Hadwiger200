import HadwigerConstant.Graph.WovenRootRestoration
import HadwigerConstant.Paths.ConnectedSupport

/-!
# Splitting a rooted clique-and-matching model

Lemma8.7 keeps the clique branches and extracts each prescribed path
from its two matching branches. The union of adjacent connected branches
is connected. Coincident pair ends use one branch, and vertex simplicity
forces the resulting path to be a single vertex. The construction proves
all disjointness on actual branch and path supports.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u v
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
variable {X : Finset V} {H : SimpleGraph X} {R : Type v}

/-- Extract the clique and prescribed disjoint linkage from their
rooted model, retaining all original root names. -/
theorem split_rooted_clique_matching (M : MinorModel G H) (hM : M.RootedAt Subtype.val)
    (c : R ↪ X) (hc : ∀ r t, r ≠ t → H.Adj (c r) (c t))
    {p : ℕ} (ends : Fin p → Bool → X)
    (hpairs : ∀ i, ends i false ≠ ends i true → H.Adj (ends i false) (ends i true))
    (hseparate : ∀ i j, i ≠ j → ∀ b d, ends i b ≠ ends j d)
    (hcross : ∀ i b r, ends i b ≠ c r) :
    ∃ N : MinorModel G (⊤ : SimpleGraph R), N.RootedAt (fun r => (c r).val) ∧
      ∃ Q : Linkage G (fun i b => (ends i b).val),
        ∀ i r, Disjoint (Q.path i).vertices (N.branch r) := by
  classical
  let N : MinorModel G (⊤ : SimpleGraph R) :=
    { branch r := M.branch (c r)
      connected r := M.connected (c r)
      disjoint := fun _ _ hne => M.disjoint (fun heq => hne (c.injective heq))
      adjacent := fun r t hrt => M.adjacent _ _ (hc r t (by simpa using hrt)) }
  let S (i : Fin p) := M.branch (ends i false) ∪ M.branch (ends i true)
  have hS (i : Fin p) : (G.induce (S i)).Connected := by
    by_cases hi : ends i false = ends i true
    · dsimp [S]
      rw [hi, Set.union_self]
      exact M.connected _
    · obtain ⟨x, hx, y, hy, hxy⟩ := M.adjacent _ _ (hpairs i hi)
      exact SimpleGraph.connected_induce_union (M.connected _).preconnected
        (M.connected _).preconnected hx hy hxy
  have hpath (i : Fin p) : ∃ q : Paths.GraphPath G,
      q.start = (ends i false).val ∧ q.finish = (ends i true).val ∧ q.vertices ⊆ S i :=
    Paths.exists_path_within (hS i) (Or.inl (hM _)) (Or.inr (hM _))
  choose path hstart hfinish hwithin using hpath
  have hdisj : Pairwise fun i j => Disjoint (path i).vertices (path j).vertices := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro v hvi hvj
    have hi := hwithin i hvi
    have hj := hwithin j hvj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact Set.disjoint_left.mp (M.disjoint (hseparate i j hij false false)) hi hj
    · exact Set.disjoint_left.mp (M.disjoint (hseparate i j hij false true)) hi hj
    · exact Set.disjoint_left.mp (M.disjoint (hseparate i j hij true false)) hi hj
    · exact Set.disjoint_left.mp (M.disjoint (hseparate i j hij true true)) hi hj
  let Q : Linkage G (fun i b => (ends i b).val) :=
    { path := path
      start_eq := hstart
      finish_eq := hfinish
      disjoint := hdisj }
  refine ⟨N, fun r => hM (c r), Q, ?_⟩
  intro i r
  apply Set.disjoint_left.mpr
  intro v hvi hvr
  rcases hwithin i hvi with hv | hv
  · exact Set.disjoint_left.mp (M.disjoint (hcross i false r)) hv hvr
  · exact Set.disjoint_left.mp (M.disjoint (hcross i true r)) hv hvr

end HadwigerConstant.Graph
