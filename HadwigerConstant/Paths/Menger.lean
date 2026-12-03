import HadwigerConstant.Paths.Systems

/-!
# The finite vertex-Menger interface and elementary directions

The paper's `pre:menger` uses A--B paths whose only A vertex is their
start and whose only B vertex is their finish. In particular, a vertex of
A∩B is a length-zero path. This file records that exact convention,
normalises endpoint-only systems using the already proved minimum-length
lemmas, and proves the separator bound and the elementary cases.

The general augmentation/min-cut direction is not asserted here.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.Menger

universe u
variable {V : Type u} {G : SimpleGraph V} {A B : Set V}

/-- The precise A--B path convention in the paper's Section 3.1. -/
def IsABPath (A B : Set V) (p : GraphPath G) : Prop :=
  p.start ∈ A ∧ p.finish ∈ B ∧
    (∀ x ∈ p.vertices, x ∈ A → x = p.start) ∧
    (∀ x ∈ p.vertices, x ∈ B → x = p.finish)

/-- The strict endpoint convention on each member of an endpoint-only system. -/
def IsABSystem {q : ℕ} (Q : PathSystem G A B q) : Prop :=
  ∀ i, IsABPath A B (Q.path i)

def HasABPaths (G : SimpleGraph V) (A B : Set V) (q : ℕ) : Prop :=
  ∃ Q : PathSystem G A B q, IsABSystem Q

/-- Deleting Z leaves a strict A--B path. Endpoints in Z are forbidden too. -/
def Survives (G : SimpleGraph V) (A B : Set V) (Z : Finset V) : Prop :=
  ∃ p : GraphPath G, IsABPath A B p ∧ ∀ x ∈ p.vertices, x ∉ Z

/-- A finite vertex separator is allowed to meet either endpoint set. -/
def Separates (G : SimpleGraph V) (A B : Set V) (Z : Finset V) : Prop :=
  ∀ p : GraphPath G, IsABPath A B p → ∃ x ∈ p.vertices, x ∈ Z

/-- The exact quantified deletion hypothesis of paper `pre:menger`. -/
def NoSmallSeparator (G : SimpleGraph V) (A B : Set V) (j : ℕ) : Prop :=
  ∀ Z : Finset V, Z.card < j → Survives G A B Z

theorem survives_iff_not_separates (Z : Finset V) :
    Survives G A B Z ↔ ¬ Separates G A B Z := by
  classical
  unfold Survives Separates
  push Not
  rfl

/-- Reuse the paper's minimum-length truncation, rather than assuming strict endpoints. -/
theorem hasABPaths_of_endpoint_system {q : ℕ} (h : Nonempty (PathSystem G A B q)) :
    HasABPaths G A B q := by
  obtain ⟨Q, hQ⟩ := PathSystem.exists_minimum h
  refine ⟨Q, fun i => ⟨Q.start_mem i, Q.finish_mem i, ?_, ?_⟩⟩
  · intro x hx ha
    exact hQ.start_unique Q i x hx ha
  · intro x hx hb
    exact hQ.finish_unique Q i x hx hb

/-- The endpoint-only and strict path-packing existence statements agree. -/
theorem hasABPaths_iff_endpoint_system {q : ℕ} :
    HasABPaths G A B q ↔ Nonempty (PathSystem G A B q) := by
  exact ⟨fun ⟨Q, _⟩ => ⟨Q⟩, hasABPaths_of_endpoint_system⟩

/-- Every vertex in the intersection is itself an A--B path. -/
def trivialPath (v : V) : GraphPath G := ⟨v, v, .nil, by simp⟩

@[simp] theorem trivialPath_vertices (v : V) :
    (trivialPath (G := G) v).vertices = {v} := by
  ext x
  simp [trivialPath, GraphPath.vertices]

theorem trivialPath_isABPath {v : V} (ha : v ∈ A) (hb : v ∈ B) :
    IsABPath A B (trivialPath (G := G) v) := by
  refine ⟨ha, hb, ?_, ?_⟩ <;> intro x hx _ <;>
    simpa [trivialPath, GraphPath.vertices] using hx

/-- Every family of vertex-disjoint paths has distinct starts. -/
theorem starts_injective {q : ℕ} (Q : PathSystem G A B q) :
    Function.Injective fun i => (Q.path i).start := by
  intro i j heq
  change (Q.path i).start = (Q.path j).start at heq
  by_contra hne
  have hshared : (Q.path i).start ∈ (Q.path j).vertices := by
    rw [heq]
    exact (Q.path j).start_mem
  exact Set.disjoint_left.mp (Q.disjoint hne) (Q.path i).start_mem hshared

/-- The analogous endpoint injection at the B side. -/
theorem finishes_injective {q : ℕ} (Q : PathSystem G A B q) :
    Function.Injective fun i => (Q.path i).finish := by
  intro i j heq
  change (Q.path i).finish = (Q.path j).finish at heq
  by_contra hne
  have hshared : (Q.path i).finish ∈ (Q.path j).vertices := by
    rw [heq]
    exact (Q.path j).finish_mem
  exact Set.disjoint_left.mp (Q.disjoint hne) (Q.path i).finish_mem hshared

theorem hasABPaths_zero : HasABPaths G A B 0 := by
  exact ⟨PathSystem.empty G A B, fun i => Fin.elim0 i⟩

/-- A surviving path is exactly the one-path packing required by Menger. -/
theorem hasABPaths_one_of_path (p : GraphPath G) (hp : IsABPath A B p) :
    HasABPaths G A B 1 := by
  refine ⟨⟨fun _ => p, fun _ => hp.1, fun _ => hp.2.1, ?_⟩, fun _ => hp⟩
  intro i j hne
  exact (hne (Subsingleton.elim i j)).elim

/-- Paper `pre:menger` in the first nonempty case, including A∩B. -/
theorem menger_one (h : NoSmallSeparator G A B 1) : HasABPaths G A B 1 := by
  obtain ⟨p, hp, _⟩ := h ∅ (by simp)
  exact hasABPaths_one_of_path p hp

section Finite
variable [Fintype V]

/-- A packing cannot contain more paths than vertices, including length-zero paths. -/
theorem packing_le_card {q : ℕ} (Q : PathSystem G A B q) : q ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_injective _ (starts_injective Q)

omit [Fintype V] in
/-- A separator meets distinct paths at distinct vertices. This is the easy min-max direction. -/
theorem packing_le_separator {q : ℕ} (Q : PathSystem G A B q)
    (hQ : IsABSystem Q) (Z : Finset V) (hZ : Separates G A B Z) : q ≤ Z.card := by
  classical
  choose z hzpath hzZ using fun i => hZ (Q.path i) (hQ i)
  let f : Fin q → Z := fun i => ⟨z i, hzZ i⟩
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    have heq : z i = z j := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (Q.disjoint hne) (hzpath i) (heq.symm ▸ hzpath j)
  simpa using Fintype.card_le_of_injective f hf

omit [Fintype V] in
/-- Any packing of size j certifies every deletion hypothesis below j. -/
theorem noSmallSeparator_of_packing {j : ℕ} (h : HasABPaths G A B j) :
    NoSmallSeparator G A B j := by
  intro Z hZ
  apply (survives_iff_not_separates Z).mpr
  intro hsep
  obtain ⟨Q, hQ⟩ := h
  exact (not_lt_of_ge (packing_le_separator Q hQ Z hsep)) hZ

/-- The intersection case is fully handled by distinct length-zero paths. -/
theorem hasABPaths_of_intersection {j : ℕ} (hcard : j ≤ (A ∩ B).ncard) :
    HasABPaths G A B j := by
  classical
  letI : Fintype ↥(A ∩ B) := Fintype.ofFinite _
  have hc : Fintype.card (Fin j) ≤ Fintype.card ↥(A ∩ B) := by simpa using hcard
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let p : Fin j → GraphPath G := fun i => trivialPath (f i).val
  refine ⟨⟨p, fun i => (f i).property.1, fun i => (f i).property.2, ?_⟩, ?_⟩
  · intro i j hne
    rw [show (p i).vertices = {(f i).val} by simp [p],
      show (p j).vertices = {(f j).val} by simp [p]]
    rw [Set.disjoint_singleton]
    intro heq
    exact hne (f.injective (Subtype.ext heq))
  · intro i
    exact trivialPath_isABPath (f i).property.1 (f i).property.2

/-- Finite graphs admit a largest path packing, and the selected system has strict endpoints. -/
theorem exists_maximum_packing :
    ∃ k, HasABPaths G A B k ∧ ∀ q, HasABPaths G A B q → q ≤ k := by
  classical
  let P : ℕ → Prop := fun q => HasABPaths G A B q
  let k := Nat.findGreatest P (Fintype.card V)
  have hk : P k := Nat.findGreatest_spec (Nat.zero_le _) hasABPaths_zero
  refine ⟨k, hk, ?_⟩
  intro q hq
  obtain ⟨Q, hQ⟩ := hq
  exact Nat.le_findGreatest (packing_le_card Q) ⟨Q, hQ⟩

end Finite

assert_no_sorry hasABPaths_of_endpoint_system
assert_no_sorry packing_le_separator
assert_no_sorry hasABPaths_of_intersection
assert_no_sorry exists_maximum_packing
#print axioms packing_le_separator
#print axioms hasABPaths_of_intersection

end HadwigerConstant.Paths.Menger
