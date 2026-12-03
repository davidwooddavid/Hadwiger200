import HadwigerConstant.Graph.GroupAttachmentReady
import HadwigerConstant.Graph.ConnectivityInstances

/-!
# Group attachment through a linked junction

This completes Lemma10.5 using the actual saved paths, the whole graph's
connectivity and the two induced hosts F and J. Relative augmentation
keeps every old terminal and adds one root in F for each designated
part. The proved junction and rooted-model gluing finishes the construction.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open Paths Paths.RelativeAugmentation AttachmentPartition
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {I : Type} [Fintype I] [DecidableEq I]
variable {G : SimpleGraph V}

/-- Paper10.5, with the exact actual terminal partition and designated
label set. `RootedComplete` permits every injection of the designated
labels, which is exactly the rooted K_|A| host condition. -/
theorem group_attachment (T : TerminalGroups V I) (A : Finset I) (ha : 1 ≤ A.card)
    (F J : Finset V) (hFZ : Disjoint F (terminals T))
    (_hJZ : Disjoint J (terminals T)) (hFJ : Disjoint F J)
    (hG : VertexConnected G (T.terminalCount + A.card))
    (Q : PathSystem G (terminals T : Set V) (J : Set V) (terminals T).card)
    (havoid : ∀ v ∈ Q.vertices, v ∉ F)
    (j : ℕ) (hlinked : Linked (G.induce (J : Set V)) j)
    (hdegree : 2 * j ≤ (G.induce (J : Set V)).minDegree)
    (hJsize : T.terminalCount + A.card ≤ J.card) (hFsize : A.card ≤ F.card)
    (hbudget : junctionBudget T.terminalCount A.card (Fintype.card I)
      (undesignatedSingletons (fun i => (T.terminals i).card) A).card ≤ j)
    (hrooted : RootedComplete (G.induce (F : Set V)) A) :
    Nonempty (GroupRealisation G T A) := by
  have hparts : Fintype.card I ≤ T.terminalCount :=
    partCount_le_terminalCount (fun i => (T.terminals i).card)
      (fun i => Finset.card_pos.mpr (T.nonempty i))
  have hA : A.card ≤ Fintype.card I := Finset.card_le_univ A
  have hlower := (AttachmentPartition.junction_bounds T A).1
  have hj : 1 ≤ j := by omega
  have hZcard : (terminals T).card = T.terminalCount := T.card_union
  have hconn : VertexConnected G ((terminals T).card + A.card) := by
    simpa only [hZcard] using hG
  have hconnU : VertexConnected (G.induce Set.univ) ((terminals T).card + A.card) :=
    hconn.induce_univ
  have hTcard : (terminals T).card + A.card ≤ J.card := by
    simpa only [hZcard] using hJsize
  obtain ⟨P⟩ := relative_augmentation_saved (SavedSystem.ofPathSystem Q havoid)
    Set.univ hconnU.change_fintype (by simpa using hFsize) (fun _ _ => Set.mem_univ _) hTcard
  exact group_attachment_of_mixed_system T A F J P hFZ hFJ j hj hlinked hdegree hbudget hrooted

end HadwigerConstant.Graph
