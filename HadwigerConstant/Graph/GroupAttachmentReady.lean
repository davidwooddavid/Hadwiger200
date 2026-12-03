import HadwigerConstant.Graph.GroupAttachmentPaths
import HadwigerConstant.Graph.GroupAttachmentGlue
import HadwigerConstant.Graph.RootedComplete
import HadwigerConstant.Graph.MinorTransport
import HadwigerConstant.Graph.JunctionPreparation
import HadwigerConstant.Knitting.IndexedPathTransport

/-!
# Completing group attachment from the actual augmented path system

This is the constructive part of Lemma10.5 after relative augmentation.
It realises the augmented endpoint partition in J, returns the groups
along the unchanged attachment paths, and attaches the rooted clique
inside F. The finite labels and every intersection are explicit.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open Knitting Paths Paths.RelativeAugmentation AttachmentPartition
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {I : Type} [Fintype I] [DecidableEq I]
variable {G : SimpleGraph V}

omit [Fintype V] in
/-- The full junction/path/rooted-model gluing step of10.5. The mixed
system is the actual output of the separately proved6.5 augmentation. -/
theorem group_attachment_of_mixed_system (T : TerminalGroups V I) (A : Finset I)
    (F J : Finset V) (P : MixedSystem G (terminals T) F J A.card)
    (hFZ : Disjoint F (terminals T)) (hFJ : Disjoint F J)
    (j : ℕ) (hj : 1 ≤ j) (hlinked : Linked (G.induce (J : Set V)) j)
    (hdegree : 2 * j ≤ (G.induce (J : Set V)).minDegree)
    (hbudget : junctionBudget T.terminalCount A.card (Fintype.card I)
      (undesignatedSingletons (fun i => (T.terminals i).card) A).card ≤ j)
    (hrooted : RootedComplete (G.induce (F : Set V)) A) :
    Nonempty (GroupRealisation G T A) := by
  let p := paths T A P
  let ep (i : I) : Finset (J : Set V) :=
    (group T A i).image (fun x => ⟨(p x).finish, finish_mem T A P x⟩)
  have hendinj : Function.Injective (fun x : Index T A =>
      (⟨(p x).finish, finish_mem T A P x⟩ : (J : Set V))) := by
    intro x y heq
    by_contra hne
    have hval : (p x).finish = (p y).finish := congrArg Subtype.val heq
    exact Set.disjoint_left.mp (paths_disjoint T A P hne) (p x).finish_mem
      (hval.symm ▸ (p y).finish_mem)
  have hc (i : I) : (ep i).card = (group T A i).card :=
    Finset.card_image_of_injective _ hendinj
  have hne (i : I) : (ep i).Nonempty := (groups_nonempty T A i).image _
  have hd : Pairwise fun i k => Disjoint (ep i) (ep k) := by
    intro i k hik
    apply Finset.disjoint_left.mpr
    intro v hvi hvk
    obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hvi
    obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hvk
    have hxy := hendinj (hxeq.trans hyeq.symm)
    exact Finset.disjoint_left.mp (groups_disjoint T A hik) hx (hxy.symm ▸ hy)
  have hpair : JunctionStarCounts.pairBudget (fun i => (ep i).card) ≤ j := by
    simp_rw [hc]
    rw [pairBudget_eq]
    exact hbudget
  obtain ⟨RJ⟩ := JunctionPreparation.junction_stars ep hne hd j hj hlinked hdegree hpair
  obtain ⟨R⟩ := transport_indexed_realisation_contained (group T A) p
    (finish_mem T A P) (finish_only T A P) (paths_disjoint T A P) RJ
  let R₀ : TerminalRealisation G T.terminals :=
    R.toTerminalRealisation.shrink (fun i v hv => original_start_mem_group T A P i hv)
  have hanchorinj : Function.Injective (anchor T A P) := by
    intro i k heq
    change (p (.inr i)).start = (p (.inr k)).start at heq
    by_contra hne
    have hidx : (Sum.inr i : Index T A) ≠ Sum.inr k := fun h => hne (Sum.inr.inj h)
    exact Set.disjoint_left.mp (paths_disjoint T A P hidx) (p (.inr i)).start_mem
      (heq.symm ▸ (p (.inr k)).start_mem)
  let r : A → (F : Set V) := fun i => ⟨anchor T A P i, anchor_mem T A P i⟩
  have hr : Function.Injective r := fun i k h => hanchorinj (congrArg Subtype.val h)
  obtain ⟨NF, hNF⟩ := hrooted r hr
  let N : MinorModel G (⊤ : SimpleGraph A) := (inducedMinorModel G (F : Set V)).comp NF
  have hNwithin : ∀ i, N.branch i ⊆ (F : Set V) := by
    rintro i x ⟨w, _, hx⟩
    have heq : x = w.val := Set.mem_singleton_iff.mp hx
    exact heq.symm ▸ w.property
  have hNroot : N.RootedAt (anchor T A P) := by
    intro i
    exact ⟨r i, hNF i, Set.mem_singleton _⟩
  have hRroot : ∀ i : A, anchor T A P i ∈ R₀.model.branch i.val := by
    intro i
    exact R.contains i.val (anchor_start_mem_group T A P i)
  have hintersection : ∀ i x, x ∈ R₀.model.branch i → x ∈ (F : Set V) →
      ∃ k : A, x = anchor T A P k := by
    intro i x hx hxF
    rcases R.within i hx with hxJ | hxp
    · exact (Finset.disjoint_left.mp hFJ hxF hxJ).elim
    · exact support_inter_host T A P hFZ hxp hxF
  exact ⟨attach_rooted_clique (F : Set V) R₀ N hNwithin (anchor T A P) hNroot hRroot hintersection⟩

end HadwigerConstant.Graph
