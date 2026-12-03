import HadwigerConstant.Graph.ListColoring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Real list-size thresholds and real chromatic bounds

The definition in paper `subsec:list-history` permits a nonnegative real
list-size threshold. Because list cardinalities are integers, that threshold
uses a ceiling. A real upper bound on an integer chromatic number instead uses
a floor. This file proves both bridges and keeps the two conventions distinct.

For ordinary colourings, mathlib's chromatic number takes values in `ℕ∞`.
The finite natural-number representation below is the `ENat.toNat` of that same
number, with its equality back in `ℕ∞` proved. It is not a different colouring
invariant. These interfaces are used by the real-valued estimates in the paper.
-/

namespace HadwigerConstant.Graph

universe u v

variable {V : Type u} {α : Type v} {G : SimpleGraph V}

/-- Paper `subsec:list-history`: choosability at a nonnegative real list-size threshold. -/
def RealChoosable (G : SimpleGraph V) (k : ℝ) : Prop :=
  0 ≤ k ∧ ∀ L : V → Finset ℕ,
    (∀ x, k ≤ ((L x).card : ℝ)) → ListColorable G L

/-- Paper `subsec:list-history`: integer list sizes turn a real threshold into a ceiling. -/
theorem realChoosable_iff_choosable_ceil {k : ℝ} (hk : 0 ≤ k) :
    RealChoosable G k ↔ Choosable G ⌈k⌉₊ := by
  constructor
  · intro h L hL
    exact h.2 L (fun x => Nat.ceil_le.mp (hL x))
  · intro h
    exact ⟨hk, fun L hL => h L (fun x => Nat.ceil_le.mpr (hL x))⟩

/-- Paper `subsec:list-history`: the numerical form of real-threshold choosability
uses the ceiling, rather than the real threshold itself. -/
theorem realChoosable_iff_listChromaticNumber_le_ceil [Finite V] {k : ℝ} (hk : 0 ≤ k) :
    RealChoosable G k ↔ listChromaticNumber G ≤ ⌈k⌉₊ :=
  (realChoosable_iff_choosable_ceil hk).trans listChromaticNumber_le_iff_choosable.symm

/-- Fidelity bridge for `subsec:list-history`: the real-threshold statement works
with finite lists over any palette type on a finite graph. -/
theorem RealChoosable.listColorable [Finite V] {k : ℝ} (h : RealChoosable G k)
    (L : V → Finset α) (hL : ∀ x, k ≤ ((L x).card : ℝ)) : ListColorable G L :=
  ((realChoosable_iff_choosable_ceil h.1).mp h).listColorable L
    (fun x => Nat.ceil_le.mpr (hL x))

/-- Elementary API for `subsec:list-history`: increasing a real list-size threshold
preserves choosability. -/
theorem RealChoosable.mono {k m : ℝ} (h : RealChoosable G k) (hkm : k ≤ m) :
    RealChoosable G m :=
  ⟨h.1.trans hkm, fun L hL => h.2 L (fun x => hkm.trans (hL x))⟩

/-- Paper `subsec:list-history`: integer thresholds agree with the checked natural interface. -/
theorem realChoosable_natCast_iff (k : ℕ) :
    RealChoosable G (k : ℝ) ↔ Choosable G k := by
  rw [realChoosable_iff_choosable_ceil (Nat.cast_nonneg k), Nat.ceil_natCast]

/-- Paper `subsec:list-history`: a real upper bound on the integer list chromatic
number uses a floor, unlike a real list-size threshold. -/
theorem listChromaticNumber_real_le_iff [Finite V] {r : ℝ} (hr : 0 ≤ r) :
    (listChromaticNumber G : ℝ) ≤ r ↔ Choosable G ⌊r⌋₊ := by
  rw [← Nat.le_floor_iff hr, listChromaticNumber_le_iff_choosable]

/-- Elementary API for `subsec:list-history`: convert a natural choosability bound
to any larger real numerical upper bound. -/
theorem Choosable.listChromaticNumber_real_le [Finite V] {n : ℕ}
    (h : Choosable G n) {r : ℝ} (hnr : (n : ℝ) ≤ r) :
    (listChromaticNumber G : ℝ) ≤ r :=
  (Nat.cast_le.mpr (listChromaticNumber_le_iff_choosable.mpr h)).trans hnr

/-- The finite natural representation of the ordinary chromatic number defined
in paper `sec:introduction`, used in its later real-valued estimates. -/
noncomputable def chromaticNumberNat [Finite V] (G : SimpleGraph V) : ℕ :=
  ENat.toNat G.chromaticNumber

/-- Fidelity bridge for the ordinary chromatic number in `sec:introduction`:
the natural representation equals mathlib's number when embedded back in `ℕ∞`. -/
theorem coe_chromaticNumberNat [Finite V] (G : SimpleGraph V) :
    (chromaticNumberNat G : ℕ∞) = G.chromaticNumber := by
  apply le_antisymm
  · exact ENat.coe_toNat_le_self G.chromaticNumber
  · exact (SimpleGraph.colorable_chromaticNumber_of_fintype G).chromaticNumber_le

/-- Elementary API for `sec:introduction`: the natural chromatic minimum
is realised by an ordinary colouring. -/
theorem colorable_chromaticNumberNat [Finite V] (G : SimpleGraph V) :
    G.Colorable (chromaticNumberNat G) :=
  SimpleGraph.colorable_chromaticNumber_of_fintype G

/-- Fidelity bridge for `sec:introduction`: bounds on the finite natural
chromatic number are exactly ordinary colourability bounds. -/
theorem chromaticNumberNat_le_iff_colorable [Finite V] {n : ℕ} :
    chromaticNumberNat G ≤ n ↔ G.Colorable n := by
  constructor
  · exact fun h => (colorable_chromaticNumberNat G).mono h
  · exact fun h => ENat.toNat_le_of_le_coe h.chromaticNumber_le

/-- Paper `subsec:list-history`: the ordinary natural chromatic number is at most
the list chromatic number, using constant lists. -/
theorem chromaticNumberNat_le_listChromaticNumber [Finite V] (G : SimpleGraph V) :
    chromaticNumberNat G ≤ listChromaticNumber G :=
  chromaticNumberNat_le_iff_colorable.mpr (choosable_listChromaticNumber G).colorable

/-- Real-valued ordinary-colouring interface for the estimates following
`sec:introduction`: a real numerical upper bound uses its floor. -/
theorem chromaticNumberNat_real_le_iff [Finite V] {r : ℝ} (hr : 0 ≤ r) :
    (chromaticNumberNat G : ℝ) ≤ r ↔ G.Colorable ⌊r⌋₊ := by
  rw [← Nat.le_floor_iff hr, chromaticNumberNat_le_iff_colorable]

/-- Elementary null-graph convention from the preliminaries: the finite ordinary
chromatic number is zero precisely when the graph has no vertices. -/
theorem chromaticNumberNat_zero_iff [Finite V] :
    chromaticNumberNat G = 0 ↔ IsEmpty V := by
  constructor
  · intro h
    exact (chromaticNumberNat_le_iff_colorable.mp h.le).isEmpty
  · intro h
    letI := h
    exact Nat.eq_zero_of_le_zero
      (chromaticNumberNat_le_iff_colorable.mpr (SimpleGraph.Colorable.of_isEmpty 0))

end HadwigerConstant.Graph
