import HadwigerConstant.Combinatorics.ProjectiveAllocation

/-!
# Finite-field planes and the small-graph stages

This file instantiates the projective-plane construction of Section 3.3
over arbitrary finite fields and over `GaloisField p n`. It certifies the
exact orders `11`, `83`, and `9^(j+1)` used in Section 5.1. All geometric
properties come from mathlib's finite-field projective-plane construction.
-/

set_option autoImplicit false

namespace HadwigerConstant
namespace ProjectivePlaneIncidence

/-- Change only the certified order of the same incidence structure.
This transports the geometric counts of Section 3.3 along an equality of
natural orders. The underlying line-point sets are unchanged. -/
def withOrder {Point Line : Type*} [Fintype Point] [Fintype Line]
    [DecidableEq Point] [DecidableEq Line] {d : ℕ}
    (P : ProjectivePlaneIncidence Point Line d) (e : ℕ) (h : d = e) :
    ProjectivePlaneIncidence Point Line e where
  linePoints := P.linePoints
  line_card := fun l => by rw [P.line_card, h]
  point_degree := fun p => by rw [P.point_degree, h]
  point_count := by rw [P.point_count, h]
  line_count := by rw [P.line_count, h]
  unique_common_line := P.unique_common_line

end ProjectivePlaneIncidence

namespace FiniteFieldPlane

open scoped LinearAlgebra.Projectivization

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

/-- Projective points over a finite field, as in Section 3.3. Lines are
represented by projective normal vectors via mathlib's incidence instance. -/
abbrev Point := ℙ K (Fin 3 → K)

noncomputable instance pointFintype : Fintype (Point K) := Fintype.ofFinite _

noncomputable instance pointDecidableEq : DecidableEq (Point K) := Classical.decEq _

omit [DecidableEq K] in
/-- Exact point count from Section 3.3 for an arbitrary finite field. -/
theorem card_points :
    Fintype.card (Point K) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  have h := Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp)
  simpa [Point, Nat.card_eq_fintype_card, Finset.sum_range_succ, add_comm,
    add_left_comm, add_assoc] using h

/-- Mathlib's incidence order is exactly the finite-field cardinality.
This identifies its geometric interface with the paper's order parameter. -/
theorem order_eq_card :
    Configuration.ProjectivePlane.order (Point K) (Point K) = Fintype.card K := by
  have hinj : Function.Injective (fun r : ℕ => r ^ 2 + r + 1) := by
    apply StrictMono.injective
    intro a b hab
    have hsq : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hab) 2
    change a ^ 2 + a + 1 < b ^ 2 + b + 1
    omega
  apply hinj
  exact (Configuration.ProjectivePlane.card_points (Point K) (Point K)).symm.trans
    (card_points K)

/-- The finite-field plane data at its proved order, for Section 3.3 and
the projective planes used at the start of Section 5.1. -/
noncomputable def incidence :
    ProjectivePlaneIncidence (Point K) (Point K) (Fintype.card K) :=
  ProjectivePlaneIncidence.ofConfiguration.withOrder (Fintype.card K) (order_eq_card K)

/-- Unique intersection of distinct lines in the finite-field plane.
This is the line-pair property explicitly stated in Section 3.3. -/
theorem intersect_unique (l m : Point K) (hlm : l ≠ m) :
    ∃! p, p ∈ (incidence K).linePoints l ∧ p ∈ (incidence K).linePoints m := by
  classical
  let p : Point K := Configuration.HasPoints.mkPoint (P := Point K) (L := Point K) hlm
  have hp : p ∈ l ∧ p ∈ m := Configuration.HasPoints.mkPoint_ax hlm
  refine ⟨p, ?_, ?_⟩
  · simpa [incidence, ProjectivePlaneIncidence.withOrder,
      ProjectivePlaneIncidence.ofConfiguration] using hp
  · intro a ha
    have ha' : a ∈ l ∧ a ∈ m := by
      simpa [incidence, ProjectivePlaneIncidence.withOrder,
        ProjectivePlaneIncidence.ofConfiguration] using ha
    exact (Configuration.Nondegenerate.eq_or_eq ha'.1 hp.1 ha'.2 hp.2).resolve_right hlm

/-- Intersection existence extracted from the unique intersection for
the label-pair argument following `list:incidenceloads`. -/
theorem intersect (l m : Point K) (hlm : l ≠ m) :
    ∃ p, p ∈ (incidence K).linePoints l ∧ p ∈ (incidence K).linePoints m :=
  (intersect_unique K l m hlm).exists

end FiniteFieldPlane

namespace PrimePowerPlane

variable (p n : ℕ) [Fact p.Prime]

noncomputable instance fieldFintype : Fintype (GaloisField p n) := Fintype.ofFinite _

noncomputable instance fieldDecidableEq : DecidableEq (GaloisField p n) := Classical.decEq _

/-- The finite-field cardinality needed for the paper's prime-power
orders. A positive exponent is essential for mathlib's `GaloisField.card`. -/
theorem field_card (hn : n ≠ 0) : Fintype.card (GaloisField p n) = p ^ n := by
  simpa [Nat.card_eq_fintype_card] using GaloisField.card p n hn

/-- Points of the prime-power plane used in Section 5.1. -/
abbrev Point := FiniteFieldPlane.Point (GaloisField p n)

/-- Plane of exact order `p^n`, obtained from the constructed field of
that cardinality. The order is proved rather than hypothesized. -/
noncomputable def incidence (hn : n ≠ 0) :
    ProjectivePlaneIncidence (Point p n) (Point p n) (p ^ n) :=
  (FiniteFieldPlane.incidence (GaloisField p n)).withOrder (p ^ n) (field_card p n hn)

/-- Exact point count of the prime-power plane at the start of Section 5.1. -/
theorem card_points (hn : n ≠ 0) :
    Fintype.card (Point p n) = (p ^ n) ^ 2 + p ^ n + 1 := by
  change Fintype.card (FiniteFieldPlane.Point (GaloisField p n)) = _
  rw [FiniteFieldPlane.card_points, field_card p n hn]

/-- Exact line-pair intersection for the constructed prime-power plane. -/
theorem intersect_unique (hn : n ≠ 0) (l m : Point p n) (hlm : l ≠ m) :
    ∃! a, a ∈ (incidence p n hn).linePoints l ∧
      a ∈ (incidence p n hn).linePoints m :=
  FiniteFieldPlane.intersect_unique (GaloisField p n) l m hlm

/-- The label-pair intersection property of the prime-power plane. -/
theorem intersect (hn : n ≠ 0) (l m : Point p n) (hlm : l ≠ m) :
    ∃ a, a ∈ (incidence p n hn).linePoints l ∧
      a ∈ (incidence p n hn).linePoints m :=
  (intersect_unique p n hn l m hlm).exists

end PrimePowerPlane

namespace SmallGraphPlanes

/-- The projective-plane orders `d_j` at the start of Section 5.1. -/
def stageOrder : ℕ → ℕ
  | 0 => 11
  | 1 => 83
  | j + 2 => 9 ^ (j + 3)

/-- Identify the later-stage order with the formula displayed in
Section 5.1, using the paper's original stage variable. -/
theorem stageOrder_of_two_le (j : ℕ) (hj : 2 ≤ j) : stageOrder j = 9 ^ (j + 1) := by
  rcases j with _ | j
  · omega
  rcases j with _ | j
  · omega
  · simp [stageOrder, Nat.add_assoc]

/-- Prime bases for exactly the stage orders specified in Section 5.1. -/
def stagePrime : ℕ → ℕ
  | 0 => 11
  | 1 => 83
  | _ + 2 => 3

/-- Positive exponents for the stage fields in Section 5.1. -/
def stageExponent : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | j + 2 => 2 * (j + 3)

instance stagePrime_prime (j : ℕ) : Fact (stagePrime j).Prime := by
  constructor
  rcases j with _ | j
  · norm_num [stagePrime]
  rcases j with _ | j
  · norm_num [stagePrime]
  · norm_num [stagePrime]

/-- No stage uses exponent zero, as required by the finite-field count. -/
theorem stageExponent_ne_zero (j : ℕ) : stageExponent j ≠ 0 := by
  rcases j with _ | j
  · norm_num [stageExponent]
  rcases j with _ | j
  · norm_num [stageExponent]
  · simp [stageExponent]

/-- The exact prime-power expression for each paper stage order. -/
theorem prime_pow_exponent (j : ℕ) :
    stagePrime j ^ stageExponent j = stageOrder j := by
  rcases j with _ | j
  · norm_num [stagePrime, stageExponent, stageOrder]
  rcases j with _ | j
  · norm_num [stagePrime, stageExponent, stageOrder]
  · simp only [stagePrime, stageExponent, stageOrder]
    rw [pow_mul]
    norm_num

/-- Points of the constructed finite-field plane at a small-graph stage. -/
abbrev Point (j : ℕ) := PrimePowerPlane.Point (stagePrime j) (stageExponent j)

/-- Actual plane of order `d_j` for every stage in Section 5.1, including
the two separately chosen initial orders. -/
noncomputable def incidence (j : ℕ) :
    ProjectivePlaneIncidence (Point j) (Point j) (stageOrder j) :=
  (PrimePowerPlane.incidence (stagePrime j) (stageExponent j) (stageExponent_ne_zero j)).withOrder
    (stageOrder j) (prime_pow_exponent j)

/-- Stage point and line count `q_j = d_j^2+d_j+1` in Section 5.1. -/
theorem card_points (j : ℕ) :
    Fintype.card (Point j) = stageOrder j ^ 2 + stageOrder j + 1 :=
  (incidence j).point_count

/-- The first count stated explicitly after the stage definitions. -/
theorem card_stage_zero : Fintype.card (Point 0) = 133 := by
  simpa [stageOrder] using card_points 0

/-- The second count stated explicitly after the stage definitions. -/
theorem card_stage_one : Fintype.card (Point 1) = 6973 := by
  simpa [stageOrder] using card_points 1

/-- Unique intersection of distinct lines for every constructed stage. -/
theorem intersect_unique (j : ℕ) (l m : Point j) (hlm : l ≠ m) :
    ∃! a, a ∈ (incidence j).linePoints l ∧ a ∈ (incidence j).linePoints m :=
  PrimePowerPlane.intersect_unique (stagePrime j) (stageExponent j)
    (stageExponent_ne_zero j) l m hlm

end SmallGraphPlanes
end HadwigerConstant
