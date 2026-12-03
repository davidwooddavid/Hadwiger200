import HadwigerConstant.Graph.AttachmentPartition
import HadwigerConstant.Paths.RelativeExtraction

/-!
# The actual attachment paths and their group labels

Lemma10.5 keeps every original terminal and adds one path from the
clique host for each designated group. These adapters reindex the
proved mixed path system without changing any path, and identify every
possible intersection of its support with the clique host.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph.AttachmentPartition

open Paths Paths.RelativeAugmentation
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {I : Type} [Fintype I] [DecidableEq I]
variable {G : SimpleGraph V}

noncomputable def terminals (T : TerminalGroups V I) : Finset V := Finset.univ.biUnion T.terminals

lemma terminal_value_injective (T : TerminalGroups V I) :
    Function.Injective (fun x : Σ i, ↥(T.terminals i) => x.2.val) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  change x.val = y.val at h
  have hij : i = j := by
    by_contra hn
    exact Finset.disjoint_left.mp (T.disjoint hn) x.property (h.symm ▸ y.property)
  subst j
  have hxy : x = y := Subtype.ext h
  subst y
  rfl

noncomputable def terminalEquiv (T : TerminalGroups V I) : (Σ i, ↥(T.terminals i)) ≃ terminals T := by
  let f : (Σ i, ↥(T.terminals i)) → terminals T := fun x =>
    ⟨x.2.val, Finset.mem_biUnion.mpr ⟨x.1, Finset.mem_univ _, x.2.property⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    exact terminal_value_injective T (congrArg Subtype.val h)
  · rintro ⟨v, hv⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    exact ⟨⟨i, ⟨v, hi⟩⟩, rfl⟩

noncomputable def designatedEquiv (A : Finset I) : A ≃ Fin A.card :=
  Fintype.equivFinOfCardEq (by simp)

noncomputable def indexEquiv (T : TerminalGroups V I) (A : Finset I) :
    Index T A ≃ (terminals T ⊕ Fin A.card) :=
  Equiv.sumCongr (terminalEquiv T) (designatedEquiv A)

noncomputable def paths (T : TerminalGroups V I) (A : Finset I) {F J : Finset V}
    (P : MixedSystem G (terminals T) F J A.card) : Index T A → GraphPath G :=
  fun x => P.path (indexEquiv T A x)

noncomputable def anchor (T : TerminalGroups V I) (A : Finset I) {F J : Finset V}
    (P : MixedSystem G (terminals T) F J A.card) (i : A) : V := (paths T A P (.inr i)).start

lemma start_original (T : TerminalGroups V I) (A : Finset I) {F J : Finset V}
    (P : MixedSystem G (terminals T) F J A.card) (i : I) (x : T.terminals i) :
    (paths T A P (.inl ⟨i, x⟩)).start = x.val := by
  exact P.start_Z (terminalEquiv T ⟨i, x⟩)

lemma anchor_mem (T : TerminalGroups V I) (A : Finset I) {F J : Finset V}
    (P : MixedSystem G (terminals T) F J A.card) (i : A) : anchor T A P i ∈ F :=
  P.start_C (designatedEquiv A i)

lemma paths_disjoint (T : TerminalGroups V I) (A : Finset I) {F J : Finset V}
    (P : MixedSystem G (terminals T) F J A.card) :
    Pairwise fun x y => Disjoint (paths T A P x).vertices (paths T A P y).vertices := by
  intro x y hxy
  exact P.disjoint (fun h => hxy ((indexEquiv T A).injective h))

lemma finish_mem (T : TerminalGroups V I) (A : Finset I) {F J : Finset V}
    (P : MixedSystem G (terminals T) F J A.card) (x : Index T A) :
    (paths T A P x).finish ∈ J := P.finish_T _

lemma finish_only (T : TerminalGroups V I) (A : Finset I) {F J : Finset V}
    (P : MixedSystem G (terminals T) F J A.card) (x : Index T A) (v : V)
    (hv : v ∈ (paths T A P x).vertices) (hvJ : v ∈ J) :
    v = (paths T A P x).finish := P.T_only_finish _ v hv hvJ

/-- The path support meets F only at its actual freely selected starts.
The disjointness from the old terminals excludes a fixed-source path. -/
lemma support_inter_host (T : TerminalGroups V I) (A : Finset I) {F J : Finset V}
    (P : MixedSystem G (terminals T) F J A.card) (hFZ : Disjoint F (terminals T))
    {v : V} (hv : ∃ x : Index T A, v ∈ (paths T A P x).vertices) (hvF : v ∈ F) :
    ∃ i : A, v = anchor T A P i := by
  obtain ⟨x, hx⟩ := hv
  have heq := P.C_only_start (indexEquiv T A x) v hx hvF
  cases x with
  | inl z =>
    have hz : (paths T A P (.inl z)).start = z.2.val := start_original T A P z.1 z.2
    have hzZ : z.2.val ∈ terminals T := (terminalEquiv T z).property
    exact (Finset.disjoint_left.mp hFZ hvF ((heq.trans hz).symm ▸ hzZ)).elim
  | inr i => exact ⟨i, heq⟩

lemma original_start_mem_group (T : TerminalGroups V I) (A : Finset I) {F J : Finset V}
    (P : MixedSystem G (terminals T) F J A.card) (i : I) {v : V} (hv : v ∈ T.terminals i) :
    v ∈ (group T A i).image (fun x => (paths T A P x).start) := by
  refine Finset.mem_image.mpr ⟨.inl ⟨i, ⟨v, hv⟩⟩, (mem_group_iff T A i _).mpr rfl, ?_⟩
  exact start_original T A P i ⟨v, hv⟩

lemma anchor_start_mem_group (T : TerminalGroups V I) (A : Finset I) {F J : Finset V}
    (P : MixedSystem G (terminals T) F J A.card) (i : A) :
    anchor T A P i ∈ (group T A i.val).image (fun x => (paths T A P x).start) :=
  Finset.mem_image.mpr ⟨.inr i, (mem_group_iff T A i.val _).mpr rfl, rfl⟩

end HadwigerConstant.Graph.AttachmentPartition
