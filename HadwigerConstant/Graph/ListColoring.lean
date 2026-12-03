import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Union

/-!
# Finite-list colouring

The definitions use mathlib's proper graph colourings and finite sets of colours.
`Choosable` quantifies over natural-number lists. For finite graphs, the theorem
`Choosable.listColorable` proves that the same hypothesis handles finite lists
over any palette type, in any universe. The proof encodes the finite union of
all lists consistently into natural numbers. Thus this palette convention does
not weaken the paper's definition.

Definitions come from paper `subsec:list-history`. The other declarations are
elementary API lemmas for those definitions, with no numbered paper counterpart.
Only integer thresholds are defined here. These suffice for `thm:main`, whose
coefficient is 219. Real `k`-choosability corresponds to the integer ceiling of
`k`, whereas a real upper bound on the integer list chromatic number uses the
floor of that bound. These distinct conversions require separate bridges later.
This file does not claim either main graph-theoretic theorem.
-/

namespace HadwigerConstant.Graph

universe u v

variable {V : Type u} {α : Type v} {G : SimpleGraph V}

/-- Paper `subsec:list-history`: a proper colouring respecting one finite list assignment. -/
def ListColorable (G : SimpleGraph V) (L : V → Finset α) : Prop :=
  ∃ c : G.Coloring α, ∀ x, c x ∈ L x

/-- Paper `subsec:list-history`: integer choosability. Natural-number palettes
suffice for finite graphs, as proved below. -/
def Choosable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ x, k ≤ (L x).card) → ListColorable G L

/-- Elementary API for `subsec:list-history`: enlarge every list. -/
theorem ListColorable.mono {L M : V → Finset α}
    (h : ListColorable G L) (hLM : ∀ x, L x ⊆ M x) : ListColorable G M := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun x => hLM x (hc x)⟩

/-- Elementary API for `subsec:list-history`: delete edges with fixed lists. -/
theorem ListColorable.mono_graph {H : SimpleGraph V} {L : V → Finset α}
    (h : ListColorable H L) (hGH : G ≤ H) : ListColorable G L := by
  obtain ⟨c, hc⟩ := h
  exact ⟨SimpleGraph.Coloring.mk c (fun hxy => c.valid (hGH hxy)), hc⟩

/-- Elementary API for `subsec:list-history`: increase the list-size threshold. -/
theorem Choosable.mono {k m : ℕ} (h : Choosable G k) (hkm : k ≤ m) :
    Choosable G m := by
  intro L hL
  exact h L (fun x => hkm.trans (hL x))

/-- Elementary API for `subsec:list-history`: deleting edges preserves choosability. -/
theorem Choosable.mono_graph {H : SimpleGraph V} {k : ℕ}
    (h : Choosable H k) (hGH : G ≤ H) : Choosable G k := by
  intro L hL
  exact (h L hL).mono_graph hGH

/-- Elementary API for `subsec:list-history`: restrict a list colouring to an induced subgraph. -/
theorem ListColorable.induce {L : V → Finset α} (h : ListColorable G L)
    (S : Set V) : ListColorable (G.induce S) (fun x => L x.val) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c.comap (SimpleGraph.Embedding.induce (G := G) S).toHom, fun x => hc x.val⟩

/-- Elementary API for `subsec:list-history`: induced subgraphs inherit choosability.
Extend an assignment off the induced subgraph using one fixed list there. -/
theorem Choosable.induce {k : ℕ} (h : Choosable G k) (S : Set V) :
    Choosable (G.induce S) k := by
  classical
  intro L hL
  let M (x : V) : Finset ℕ := if hx : x ∈ S then L ⟨x, hx⟩ else Finset.range k
  have hM (x : V) : k ≤ (M x).card := by
    by_cases hx : x ∈ S
    · simpa [M, hx] using hL ⟨x, hx⟩
    · simp [M, hx]
  obtain ⟨c, hc⟩ := h M hM
  refine ⟨c.comap (SimpleGraph.Embedding.induce (G := G) S).toHom, ?_⟩
  intro x
  simpa [M, x.property] using hc x.val

/-- Elementary API for `subsec:list-history`: exact list sizes suffice by shrinking. -/
theorem choosable_iff_exact (k : ℕ) :
    Choosable G k ↔
      ∀ L : V → Finset ℕ, (∀ x, (L x).card = k) → ListColorable G L := by
  classical
  constructor
  · intro h L hL
    exact h L (fun x => (hL x).ge)
  · intro h L hL
    have hs (x : V) : ∃ s ⊆ L x, s.card = k :=
      Finset.exists_subset_card_eq (hL x)
    let M (x : V) : Finset ℕ := (hs x).choose
    have hM (x : V) : M x ⊆ L x ∧ (M x).card = k := (hs x).choose_spec
    exact (h M (fun x => (hM x).2)).mono (fun x => (hM x).1)

/-- Fidelity bridge for `subsec:list-history`: natural-palette choosability handles any palette.
The finite union of the lists is encoded consistently into natural numbers. -/
theorem Choosable.listColorable [Finite V] {k : ℕ} (h : Choosable G k)
    (L : V → Finset α) (hL : ∀ x, k ≤ (L x).card) : ListColorable G L := by
  classical
  letI := Fintype.ofFinite V
  let S : Finset α := Finset.univ.biUnion L
  let code : S ↪ ℕ := (Fintype.equivFin S).toEmbedding.trans
    ⟨Fin.val, Fin.val_injective⟩
  have inS {x : V} {a : α} (ha : a ∈ L x) : a ∈ S :=
    Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ha⟩
  let encode (x : V) : {a // a ∈ L x} ↪ ℕ :=
    ⟨fun a => code ⟨a.val, inS a.property⟩,
      fun a b hab => by
        apply Subtype.ext
        have hab' : (⟨a.val, inS a.property⟩ : S) = ⟨b.val, inS b.property⟩ :=
          code.injective hab
        exact congrArg (fun z : S => z.val) hab'⟩
  let N (x : V) : Finset ℕ := (L x).attach.map (encode x)
  have hN (x : V) : k ≤ (N x).card := by
    simpa [N] using hL x
  obtain ⟨c, hc⟩ := h N hN
  have preimage (x : V) : ∃ a ∈ (L x).attach, encode x a = c x :=
    Finset.mem_map.mp (hc x)
  let d (x : V) : {a // a ∈ L x} := (preimage x).choose
  have hcode (x : V) : encode x (d x) = c x := (preimage x).choose_spec.2
  refine ⟨SimpleGraph.Coloring.mk (fun x => (d x).val) ?_, fun x => (d x).property⟩
  intro x y hxy hd
  apply c.valid hxy
  rw [← hcode x, ← hcode y]
  exact congrArg code (Subtype.ext hd)

/-- Paper `subsec:list-history`: constant lists recover ordinary colourability. -/
theorem Choosable.colorable {k : ℕ} (h : Choosable G k) : G.Colorable k := by
  obtain ⟨c, hc⟩ := h (fun _ => Finset.range k) (fun _ => by simp)
  refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨c x, Finset.mem_range.mp (hc x)⟩) ?_⟩
  intro x y hxy heq
  exact c.valid hxy (congrArg Fin.val heq)

/-- Elementary API for `subsec:list-history`: zero choosability characterises the null graph. -/
theorem choosable_zero_iff : Choosable G 0 ↔ IsEmpty V := by
  constructor
  · intro h
    exact h.colorable.isEmpty
  · intro h L _
    letI := h
    exact ⟨SimpleGraph.Coloring.ofIsEmpty, fun x => isEmptyElim x⟩

/-- Finite existence for the minimum in `subsec:list-history`: one colour per graph vertex suffices.
Hall's theorem supplies distinct representatives, which form a proper colouring. -/
theorem choosable_card [Finite V] (G : SimpleGraph V) : Choosable G (Nat.card V) := by
  classical
  letI := Fintype.ofFinite V
  intro L hL
  have hall (s : Finset V) : s.card ≤ (s.biUnion L).card := by
    by_cases hs : s.Nonempty
    · obtain ⟨x, hx⟩ := hs
      calc
        s.card ≤ Fintype.card V := Finset.card_le_univ s
        _ ≤ (L x).card := by simpa using hL x
        _ ≤ (s.biUnion L).card := Finset.card_le_card (by
          intro a ha
          exact Finset.mem_biUnion.mpr ⟨x, hx, ha⟩)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨f, hf, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  exact ⟨SimpleGraph.Coloring.mk f (fun hxy heq => hxy.ne (hf heq)), hmem⟩

/-- Paper `subsec:list-history`: the list chromatic number of a finite graph. -/
noncomputable def listChromaticNumber [Finite V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find ⟨Nat.card V, choosable_card G⟩

/-- Elementary API for `subsec:list-history`: the defining minimum is attained. -/
theorem choosable_listChromaticNumber [Finite V] (G : SimpleGraph V) :
    Choosable G (listChromaticNumber G) := by
  classical
  exact Nat.find_spec ⟨Nat.card V, choosable_card G⟩

/-- Fidelity bridge for `subsec:list-history`: integer choosability and list-chromatic bounds agree. -/
theorem listChromaticNumber_le_iff_choosable [Finite V] {k : ℕ} :
    listChromaticNumber G ≤ k ↔ Choosable G k := by
  classical
  constructor
  · exact fun h => (choosable_listChromaticNumber G).mono h
  · exact fun h => Nat.find_min' ⟨Nat.card V, choosable_card G⟩ h

/-- Elementary API for `subsec:list-history`: bound the minimum by the finite order. -/
theorem listChromaticNumber_le_card [Finite V] (G : SimpleGraph V) :
    listChromaticNumber G ≤ Nat.card V :=
  listChromaticNumber_le_iff_choosable.mpr (choosable_card G)

/-- Paper `subsec:list-history`: constant lists show that list colouring is at least as demanding. -/
theorem chromaticNumber_le_listChromaticNumber [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≤ listChromaticNumber G :=
  SimpleGraph.chromaticNumber_le_iff_colorable.mpr
    (choosable_listChromaticNumber G).colorable

/-- Elementary API for `subsec:list-history`: list chromatic number zero characterises the null graph. -/
theorem listChromaticNumber_zero_iff [Finite V] :
    listChromaticNumber G = 0 ↔ IsEmpty V := by
  constructor
  · intro h
    apply choosable_zero_iff.mp
    exact listChromaticNumber_le_iff_choosable.mp h.le
  · intro h
    apply Nat.eq_zero_of_le_zero
    exact listChromaticNumber_le_iff_choosable.mpr (choosable_zero_iff.mpr h)

end HadwigerConstant.Graph
