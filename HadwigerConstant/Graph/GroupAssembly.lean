import HadwigerConstant.Graph.GroupGlue

/-!
# Assembly from small-terminal realisations

This file follows Corollary `root:groupassembly` (10.8). The occurrence
selection and application of the proved gluing lemma are formalised
here. The exact small-terminal realisation input supplied by Lemma
`root:knittingtransfer` remains an explicit hypothesis until that result
and its dependencies are proved. No realisation axiom is introduced.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph
namespace GroupAssembly

universe u
variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

/-- The exact special case of the four-terminal realisation input used
in Corollary `root:groupassembly`. Lemma `root:knittingtransfer` supplies
this property under the paper's connectivity and colouring hypotheses.
This declaration defines a proposition and asserts no graph has it. -/
def FourTerminalRealisable (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ T : TerminalGroups V (Fin n), T.terminalCount ≤ 4 * n →
    Nonempty (GroupRealisation G T ∅)

/-- Choose the occurrence vertices in Corollary `root:groupassembly`,
avoiding a prescribed forbidden set and remaining distinct within each
piece. A finite embedding implements the paper's cardinality choice. -/
theorem choose_occurrence_vertices {n p : ℕ} (F : Fin p → Finset V)
    (A : Fin p → Finset (Fin n)) (hA : ∀ i, (A i).Nonempty) (D : Finset V)
    (hsize : ∀ i, D.card + (A i).card ≤ (F i).card) :
    ∃ occ : Fin p → Fin n → V,
      (∀ i x, occ i x ∈ F i \ D) ∧
      ∀ i x y, x ∈ A i → y ∈ A i → occ i x = occ i y → x = y := by
  classical
  have hemb (i : Fin p) : Nonempty ((A i) ↪ ↥(F i \ D)) := by
    apply Function.Embedding.nonempty_of_card_le
    have h := Finset.card_le_card_sdiff_add_card (s := F i) (t := D)
    have hs := hsize i
    have hle : (A i).card ≤ (F i \ D).card := by omega
    simpa only [Fintype.card_coe] using hle
  let e (i : Fin p) : (A i) ↪ ↥(F i \ D) := Classical.choice (hemb i)
  choose a ha using hA
  let occ (i : Fin p) (x : Fin n) : V :=
    if hx : x ∈ A i then (e i ⟨x, hx⟩).val else (e i ⟨a i, ha i⟩).val
  refine ⟨occ, ?_, ?_⟩
  · intro i x
    by_cases hx : x ∈ A i <;> simp only [occ, hx, dite_true, dite_false]
    · exact (e i ⟨x, hx⟩).property
    · exact (e i ⟨a i, ha i⟩).property
  · intro i x y hx hy heq
    have heq' : e i ⟨x, hx⟩ = e i ⟨y, hy⟩ :=
      Subtype.ext (by simpa only [occ, dif_pos hx, dif_pos hy] using heq)
    exact congrArg Subtype.val ((e i).injective heq')

/-- Membership in the initial terminal group of Corollary
`root:groupassembly`, separated into an occurrence or the optional root. -/
theorem mem_initialGroup {n p : ℕ} (A : Fin p → Finset (Fin n))
    (occ : Fin p → Fin n → V) (roots : Fin n → Option V) (x : Fin n) (v : V) :
    v ∈ GroupGlue.initialGroup A occ roots x ↔
      (∃ i, x ∈ A i ∧ occ i x = v) ∨ roots x = some v := by
  simp [GroupGlue.initialGroup, GroupGlue.occurrenceIndices, Option.mem_def]

/-- The terminal-size estimate in Corollary `root:groupassembly`, before
substituting either four occurrences or three occurrences plus one root. -/
theorem card_initialGroup_le {n p : ℕ} (A : Fin p → Finset (Fin n))
    (occ : Fin p → Fin n → V) (roots : Fin n → Option V) (x : Fin n) :
    (GroupGlue.initialGroup A occ roots x).card ≤
      (GroupGlue.occurrenceIndices A x).card + (roots x).toFinset.card := by
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le _)

/-- Terminal groups in Corollary `root:groupassembly` are nonempty
because the incidence sets cover every label. -/
theorem initialGroup_nonempty {n p : ℕ} (A : Fin p → Finset (Fin n))
    (hcover : ∀ x, ∃ i, x ∈ A i) (occ : Fin p → Fin n → V)
    (roots : Fin n → Option V) (x : Fin n) :
    (GroupGlue.initialGroup A occ roots x).Nonempty := by
  obtain ⟨i, hi⟩ := hcover x
  exact ⟨occ i x, (mem_initialGroup A occ roots x _).mpr (Or.inl ⟨i, hi, rfl⟩)⟩

/-- The disjoint initial terminal groups in Corollary
`root:groupassembly`. Occurrences use disjoint pieces and distinct
vertices within a piece. Distinct roots avoid all occurrence vertices. -/
theorem initialGroups_disjoint {n p : ℕ} (F : Fin p → Set V)
    (hF : Pairwise fun i j => Disjoint (F i) (F j))
    (A : Fin p → Finset (Fin n)) (occ : Fin p → Fin n → V)
    (hpiece : ∀ i x, x ∈ A i → occ i x ∈ F i)
    (hinj : ∀ i x y, x ∈ A i → y ∈ A i → occ i x = occ i y → x = y)
    (roots : Fin n → Option V)
    (hroot : ∀ x y r s, roots x = some r → roots y = some s → r = s → x = y)
    (havoid : ∀ x r, roots x = some r → ∀ i y, y ∈ A i → r ≠ occ i y) :
    Pairwise fun x y => Disjoint (GroupGlue.initialGroup A occ roots x)
      (GroupGlue.initialGroup A occ roots y) := by
  have hlabel (i : Fin p) (x : Fin n) (j : Fin p) (y : Fin n)
      (hx : x ∈ A i) (hy : y ∈ A j) (heq : occ i x = occ j y) : x = y := by
    by_cases hij : i = j
    · subst j
      exact hinj i x y hx hy heq
    · have hyF : occ i x ∈ F j := heq.symm ▸ hpiece j y hy
      exact (Set.disjoint_left.mp (hF hij) (hpiece i x hx) hyF).elim
  intro x y hxy
  apply Finset.disjoint_left.mpr
  intro v hx hy
  rcases (mem_initialGroup A occ roots x v).mp hx with ⟨i, hxi, hix⟩ | hrx
  · rcases (mem_initialGroup A occ roots y v).mp hy with ⟨j, hyj, hjy⟩ | hry
    · exact hxy (hlabel i x j y hxi hyj (hix.trans hjy.symm))
    · exact havoid y v hry i x hxi hix.symm
  · rcases (mem_initialGroup A occ roots y v).mp hy with ⟨j, hyj, hjy⟩ | hry
    · exact havoid x v hrx j y hyj hjy.symm
    · exact hxy (hroot x y v v hrx hry rfl)

/-- Corollary `root:groupassembly` with optional roots and its exact
small-terminal realisation input supplied explicitly. The occurrence
choices, their budget and disjointness, and the gluing are proved here.
Connecting the paper's numerical hypotheses to this input is the
separate pending application of Lemma `root:knittingtransfer`. -/
theorem assemble_optional_roots {n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    (F : Fin p → Finset V)
    (hF : Pairwise fun i j => Disjoint (F i : Set V) (F j : Set V))
    (A : Fin p → Finset (Fin n)) (hA : ∀ i, (A i).Nonempty)
    (hcover : ∀ x, ∃ i, x ∈ A i)
    (hpair : ∀ x y, x ≠ y → ∃ i, x ∈ A i ∧ y ∈ A i)
    (hW : ∀ i, GroupWoven (G.induce (F i : Set V)) (A i).card (4 * n - (A i).card))
    (hsize : ∀ i, n + (A i).card < (F i).card)
    (roots : Fin n → Option V)
    (hroot : ∀ x y r s, roots x = some r → roots y = some s → r = s → x = y)
    (hcount : ∀ x, (GroupGlue.occurrenceIndices A x).card + (roots x).toFinset.card ≤ 4)
    (hrealise : FourTerminalRealisable G n) :
    ∃ M : CliqueModel G n, ∀ x r, roots x = some r → r ∈ M.branch x := by
  classical
  let D := Finset.univ.biUnion fun x : Fin n => (roots x).toFinset
  have hDcard : D.card ≤ n := by
    calc
      D.card ≤ ∑ x, (roots x).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _x : Fin n, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro x _
        cases roots x <;> simp
      _ = n := by simp
  have hsize' (i : Fin p) : D.card + (A i).card ≤ (F i).card := by
    have h := hsize i
    omega
  obtain ⟨occ, hocc, hinj⟩ := choose_occurrence_vertices F A hA D hsize'
  have hpiece : ∀ i x, x ∈ A i → occ i x ∈ (F i : Set V) := by
    intro i x _
    exact (Finset.mem_sdiff.mp (hocc i x)).1
  have hrootD (x : Fin n) (r : V) (hr : roots x = some r) : r ∈ D :=
    Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, by simp [hr]⟩
  have havoid : ∀ x r, roots x = some r → ∀ i y, y ∈ A i → r ≠ occ i y := by
    intro x r hr i y _ heq
    exact (Finset.mem_sdiff.mp (hocc i y)).2 (heq ▸ hrootD x r hr)
  have hScard (x : Fin n) : (GroupGlue.initialGroup A occ roots x).card ≤ 4 :=
    (card_initialGroup_le A occ roots x).trans (hcount x)
  let T : TerminalGroups V (Fin n) :=
    { terminals := GroupGlue.initialGroup A occ roots
      nonempty := initialGroup_nonempty A hcover occ roots
      disjoint := initialGroups_disjoint (fun i => (F i : Set V)) hF A occ hpiece hinj roots hroot havoid
      size_le_four := hScard }
  have hTcount : T.terminalCount ≤ 4 * n := by
    have h := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hScard x)
    simpa [TerminalGroups.terminalCount, T, Nat.mul_comm] using h
  obtain ⟨R⟩ := hrealise T hTcount
  exact GroupGlue.group_glue (by omega) hp (fun i => (F i : Set V)) hF A hA hcover hpair hW
    occ hpiece hinj roots hroot havoid hScard R.branch R.connected R.disjoint R.contains

/-- The unrooted assertion of Corollary `root:groupassembly`, conditional
only on the stated four-terminal realisation input from Lemma 10.3. -/
theorem unrooted_assembly {n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    (F : Fin p → Finset V)
    (hF : Pairwise fun i j => Disjoint (F i : Set V) (F j : Set V))
    (A : Fin p → Finset (Fin n)) (hA : ∀ i, (A i).Nonempty)
    (hcover : ∀ x, ∃ i, x ∈ A i)
    (hpair : ∀ x y, x ≠ y → ∃ i, x ∈ A i ∧ y ∈ A i)
    (hW : ∀ i, GroupWoven (G.induce (F i : Set V)) (A i).card (4 * n - (A i).card))
    (hsize : ∀ i, n + (A i).card < (F i).card)
    (hcount : ∀ x, (GroupGlue.occurrenceIndices A x).card ≤ 4)
    (hrealise : FourTerminalRealisable G n) : HasCliqueMinor G n := by
  have hroot : ∀ (x y : Fin n) (r s : V), (none : Option V) = some r →
      (none : Option V) = some s → r = s → x = y := by simp
  have hbudget : ∀ x, (GroupGlue.occurrenceIndices A x).card +
      (none : Option V).toFinset.card ≤ 4 := by simpa using hcount
  obtain ⟨M, _⟩ := assemble_optional_roots hn hp F hF A hA hcover hpair hW hsize
    (fun _ => none) hroot hbudget hrealise
  exact ⟨M⟩

/-- The rooted assertion of Corollary `root:groupassembly`, conditional
only on the stated four-terminal realisation input from Lemma 10.3. -/
theorem rooted_assembly {n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    (F : Fin p → Finset V)
    (hF : Pairwise fun i j => Disjoint (F i : Set V) (F j : Set V))
    (A : Fin p → Finset (Fin n)) (hA : ∀ i, (A i).Nonempty)
    (hcover : ∀ x, ∃ i, x ∈ A i)
    (hpair : ∀ x y, x ≠ y → ∃ i, x ∈ A i ∧ y ∈ A i)
    (hW : ∀ i, GroupWoven (G.induce (F i : Set V)) (A i).card (4 * n - (A i).card))
    (hsize : ∀ i, n + (A i).card < (F i).card)
    (hcount : ∀ x, (GroupGlue.occurrenceIndices A x).card ≤ 3)
    (hrealise : FourTerminalRealisable G n) (r : Fin n → V) (hinj : Function.Injective r) :
    ∃ M : CliqueModel G n, ∀ x, r x ∈ M.branch x := by
  have hroot : ∀ x y u v, some (r x) = some u → some (r y) = some v → u = v → x = y := by
    intro x y u v hx hy huv
    apply hinj
    exact (Option.some.inj hx).trans (huv.trans (Option.some.inj hy).symm)
  have hbudget : ∀ x, (GroupGlue.occurrenceIndices A x).card +
      (some (r x)).toFinset.card ≤ 4 := by
    intro x
    have h := hcount x
    simp only [Option.toFinset_some, Finset.card_singleton]
    omega
  obtain ⟨M, hM⟩ := assemble_optional_roots hn hp F hF A hA hcover hpair hW hsize
    (fun x => some (r x)) hroot hbudget hrealise
  exact ⟨M, fun x => hM x (r x) rfl⟩

end GroupAssembly
end HadwigerConstant.Graph
