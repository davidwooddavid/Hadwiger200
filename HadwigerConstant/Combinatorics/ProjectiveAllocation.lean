import HadwigerConstant.Combinatorics.IntegerRounding

/-!
# Projective-plane label allocation

This file carries out the assignment of labels to lines in paper Section
3.3 and proves the actual finite-set conclusions of `list:incidenceloads`.
The assignment uses disjoint blocks of the prescribed natural sizes.
The pair-coverage proof follows the paper's same-line and distinct-lines
cases. The final namespace instantiates mathlib's finite-field plane
construction over prime fields, including the required orders 2 and 3.
-/

set_option autoImplicit false

namespace HadwigerConstant

/-- An assignment of a finite label type to lines with prescribed block
sizes. This is the finite allocation immediately before
`list:incidenceloads` in Section 3.3. -/
structure LineAllocation (Label Line : Type*) [Fintype Label] [Fintype Line]
    [DecidableEq Label] [DecidableEq Line] (n : Line → ℕ) where
  assignedLine : Label → Line
  card_fiber : ∀ l, (Finset.univ.filter fun a => assignedLine a = l).card = n l

namespace LineAllocation

variable {Label Line : Type*} [Fintype Label] [Fintype Line]
  [DecidableEq Label] [DecidableEq Line] {n : Line → ℕ}
variable (A : LineAllocation Label Line n)

/-- The block of labels assigned to a line in the allocation preceding
`list:incidenceloads`. -/
def block (l : Line) : Finset Label :=
  Finset.univ.filter fun a => A.assignedLine a = l

@[simp]
theorem mem_block (a : Label) (l : Line) :
    a ∈ A.block l ↔ A.assignedLine a = l := by
  simp [block]

/-- Each line block has the prescribed count from Section 3.3. -/
@[simp]
theorem card_block (l : Line) : (A.block l).card = n l :=
  A.card_fiber l

/-- Distinct line blocks are disjoint, so line counts can be added when
forming the point sets in `list:incidenceloads`. -/
theorem blocks_disjoint {l m : Line} (hlm : l ≠ m) :
    Disjoint (A.block l) (A.block m) := by
  apply Finset.disjoint_left.mpr
  intro a hal ham
  exact hlm ((A.mem_block a l).mp hal |>.symm.trans ((A.mem_block a m).mp ham))

/-- Every label is assigned to precisely one line, as required by the
allocation step preceding `list:incidenceloads`. -/
theorem existsUnique_block (a : Label) : ∃! l, a ∈ A.block l := by
  refine ⟨A.assignedLine a, by simp, ?_⟩
  intro l hl
  exact ((A.mem_block a l).mp hl).symm

/-- The line blocks partition the entire finite label type. -/
theorem union_blocks : Finset.univ.biUnion A.block = Finset.univ := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact ⟨A.assignedLine a, by simp⟩

/-- Construct prescribed line blocks by a bijection with the dependent
union of `Fin (n l)`. This implements the paper's instruction to assign
exactly `n l` labels to each line and requires only equality of totals. -/
noncomputable def ofCounts (n : Line → ℕ)
    (hcard : Fintype.card Label = ∑ l, n l) : LineAllocation Label Line n := by
  classical
  let e : Label ≃ Σ l, Fin (n l) := Fintype.equivOfCardEq (by simpa using hcard)
  refine ⟨fun a => (e a).1, ?_⟩
  intro l
  let fiberEquiv : {a : Label // (e a).1 = l} ≃ Fin (n l) :=
    (e.subtypeEquiv (fun _ => Iff.rfl)).trans (Equiv.sigmaSubtype l)
  simpa [Fintype.card_subtype] using Fintype.card_congr fiberEquiv

end LineAllocation

namespace ProjectivePlaneIncidence

variable {Point Line Label : Type*} [Fintype Point] [Fintype Line] [Fintype Label]
  [DecidableEq Point] [DecidableEq Line] [DecidableEq Label]
  {d : ℕ} {n : Line → ℕ}
variable (P : ProjectivePlaneIncidence Point Line d)

/-- The set `A_j` in Section 3.3 consists of the labels assigned to lines
through point `j`. -/
def pointLabels (A : LineAllocation Label Line n) (p : Point) : Finset Label :=
  Finset.univ.filter fun a => p ∈ P.linePoints (A.assignedLine a)

@[simp]
theorem mem_pointLabels (A : LineAllocation Label Line n) (p : Point) (a : Label) :
    a ∈ P.pointLabels A p ↔ p ∈ P.linePoints (A.assignedLine a) := by
  simp [pointLabels]

/-- The paper's point set is the union of the blocks on its incident
lines. The preceding allocation proves that these blocks are disjoint. -/
theorem pointLabels_eq_biUnion (A : LineAllocation Label Line n) (p : Point) :
    P.pointLabels A p = (P.linesThrough p).biUnion A.block := by
  ext a
  simp [pointLabels, linesThrough]

/-- The actual point-set cardinality is the sum of its incident natural
line counts, as used in `list:incidenceloads`. -/
theorem card_pointLabels (A : LineAllocation Label Line n) (p : Point) :
    (P.pointLabels A p).card = ∑ l ∈ P.linesThrough p, n l := by
  rw [P.pointLabels_eq_biUnion A p]
  rw [Finset.card_biUnion (fun l _ m _ hlm => A.blocks_disjoint hlm)]
  simp

/-- Real-cast form of the point-set cardinality for the error estimate
in `list:incidenceloads`. -/
theorem card_pointLabels_real (A : LineAllocation Label Line n) (p : Point) :
    ((P.pointLabels A p).card : ℝ) = ∑ l ∈ P.linesThrough p, (n l : ℝ) := by
  exact_mod_cast P.card_pointLabels A p

/-- The total point-set size in `list:incidenceloads`, before substituting
the total number of labels for the sum of the line counts. -/
theorem sum_card_pointLabels (A : LineAllocation Label Line n) :
    (∑ p, (P.pointLabels A p).card) = (d + 1) * ∑ l, n l := by
  have h := P.sum_point_loads (fun l => (n l : ℝ))
  simp_rw [← P.card_pointLabels_real A] at h
  exact_mod_cast h

/-- Every label occurs in exactly `d + 1` point sets, one for each point
of the label's assigned line, as stated after `list:incidenceloads`. -/
theorem label_occurrences (A : LineAllocation Label Line n) (a : Label) :
    (Finset.univ.filter fun p => a ∈ P.pointLabels A p).card = d + 1 := by
  have hsets : (Finset.univ.filter fun p => a ∈ P.pointLabels A p) =
      P.linePoints (A.assignedLine a) := by
    ext p
    simp
  rw [hsets, P.line_card]

/-- Pair coverage after `list:incidenceloads`. The first case uses a point
of the common assigned line. The second case uses the paper's geometric
intersection property for two distinct lines. Only existence of their
intersection is needed for this conclusion. -/
theorem label_pair_coverage (A : LineAllocation Label Line n)
    (hintersect : ∀ l m, l ≠ m → ∃ p, p ∈ P.linePoints l ∧ p ∈ P.linePoints m)
    (a b : Label) : ∃ p, a ∈ P.pointLabels A p ∧ b ∈ P.pointLabels A p := by
  by_cases hline : A.assignedLine a = A.assignedLine b
  · have hnonempty : (P.linePoints (A.assignedLine a)).Nonempty := by
      apply Finset.card_pos.mp
      rw [P.line_card]
      omega
    obtain ⟨p, hp⟩ := hnonempty
    refine ⟨p, (P.mem_pointLabels A p a).mpr hp, ?_⟩
    apply (P.mem_pointLabels A p b).mpr
    simpa [← hline] using hp
  · obtain ⟨p, hpa, hpb⟩ := hintersect _ _ hline
    exact ⟨p, (P.mem_pointLabels A p a).mpr hpa, (P.mem_pointLabels A p b).mpr hpb⟩

/-- Supply the line-intersection hypothesis for the mathlib projective
plane adapter. Its incidence axioms prove this geometric input. -/
theorem ofConfiguration_intersect [Membership Point Line]
    [Configuration.ProjectivePlane Point Line] (l m : Line) (hlm : l ≠ m) :
    ∃ p, p ∈ (ofConfiguration (Point := Point) (Line := Line)).linePoints l ∧
      p ∈ (ofConfiguration (Point := Point) (Line := Line)).linePoints m := by
  classical
  refine ⟨Configuration.HasPoints.mkPoint hlm, ?_⟩
  simpa [ofConfiguration] using Configuration.HasPoints.mkPoint_ax hlm

/-- The complete finite-label conclusions of `list:incidenceloads` and
the subsequent occurrence/pair-coverage assertions, conditional only on
the paper's finite incidence properties and the prescribed point loads.
The weights, rounding, block allocation and set cardinalities are proved. -/
theorem exists_weighted_label_sets
    (hintersect : ∀ l m, l ≠ m → ∃ p, p ∈ P.linePoints l ∧ p ∈ P.linePoints m)
    (hd : 0 < d) (u : Point → ℝ)
    (hpos : ∀ p, 1 / ((d : ℝ) + 1) < u p)
    (hsum : ∑ p, u p = (d : ℝ) + 1) (N : ℕ) :
    ∃ A : Point → Finset (Fin N),
      (∀ p, |((A p).card : ℝ) - u p * N| ≤ (d : ℝ) + 1) ∧
      (∑ p, (A p).card) = (d + 1) * N ∧
      (∀ a : Fin N, (Finset.univ.filter fun p => a ∈ A p).card = d + 1) ∧
      ∀ a b : Fin N, ∃ p, a ∈ A p ∧ b ∈ A p := by
  obtain ⟨n, htotal, _, hpoint, _⟩ := P.exists_rounded_line_counts hd u hpos hsum N
  let allocation : LineAllocation (Fin N) Line n :=
    LineAllocation.ofCounts n (by simpa using htotal.symm)
  refine ⟨P.pointLabels allocation, ?_, ?_, P.label_occurrences allocation,
    P.label_pair_coverage allocation hintersect⟩
  · intro p
    rw [P.card_pointLabels_real allocation]
    exact hpoint p
  · rw [P.sum_card_pointLabels allocation, htotal]

end ProjectivePlaneIncidence

namespace PrimeFieldPlane

open scoped LinearAlgebra.Projectivization

/-- Points of the paper's plane over a prime field. Mathlib represents
lines by their one-dimensional spaces of normal vectors in the same
three-dimensional space. Its projective-plane incidence instance proves
the geometric properties used in Section 3.3. -/
abbrev Point (q : ℕ) [Fact q.Prime] := ℙ (ZMod q) (Fin 3 → ZMod q)

noncomputable instance pointFintype (q : ℕ) [Fact q.Prime] : Fintype (Point q) :=
  Fintype.ofFinite _

noncomputable instance pointDecidableEq (q : ℕ) [Fact q.Prime] : DecidableEq (Point q) :=
  Classical.decEq _

/-- The projective-vector count in Section 3.3, obtained from mathlib's
cardinality formula for projectivization over a finite field. -/
theorem card_points (q : ℕ) [Fact q.Prime] :
    Fintype.card (Point q) = q ^ 2 + q + 1 := by
  have h := Projectivization.card_of_finrank (ZMod q) (Fin 3 → ZMod q)
    (n := 3) (by simp)
  simpa [Point, Nat.card_eq_fintype_card, Finset.sum_range_succ, add_comm,
    add_left_comm, add_assoc] using h

/-- Mathlib's incidence order equals the size of the prime field. This
checks the exact order needed for the paper's choices `d = 2` and `d = 3`. -/
theorem order_eq (q : ℕ) [Fact q.Prime] :
    Configuration.ProjectivePlane.order (Point q) (Point q) = q := by
  have hinj : Function.Injective (fun r : ℕ => r ^ 2 + r + 1) := by
    apply StrictMono.injective
    intro a b hab
    have hsq : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hab) 2
    change a ^ 2 + a + 1 < b ^ 2 + b + 1
    omega
  apply hinj
  exact (Configuration.ProjectivePlane.card_points (Point q) (Point q)).symm.trans
    (card_points q)

/-- The finite plane data of Section 3.3 over the prime field of size `q`.
The order is certified by `order_eq`, rather than supplied as a hypothesis. -/
noncomputable def incidence (q : ℕ) [Fact q.Prime] :
    ProjectivePlaneIncidence (Point q) (Point q) q := by
  let P := ProjectivePlaneIncidence.ofConfiguration
    (Point := Point q) (Line := Point q)
  exact
    { linePoints := P.linePoints
      line_card := fun l => by rw [P.line_card, order_eq]
      point_degree := fun p => by rw [P.point_degree, order_eq]
      point_count := card_points q
      line_count := card_points q
      unique_common_line := P.unique_common_line }

/-- The intersection property used by the paper's label-pair argument,
now provided by the constructed prime-field plane. -/
theorem intersect (q : ℕ) [Fact q.Prime] (l m : Point q) (hlm : l ≠ m) :
    ∃ p, p ∈ (incidence q).linePoints l ∧ p ∈ (incidence q).linePoints m := by
  exact ProjectivePlaneIncidence.ofConfiguration_intersect l m hlm

/-- The Fano-plane incidence data needed by the seven-piece construction. -/
noncomputable def orderTwo : ProjectivePlaneIncidence (Point 2) (Point 2) 2 :=
  incidence 2

/-- The order-three incidence data needed by the thirteen-piece construction. -/
noncomputable def orderThree : ProjectivePlaneIncidence (Point 3) (Point 3) 3 :=
  incidence 3

/-- The paper's complete weighted finite-label construction over a prime
field, including the required orders 2 and 3. The geometric hypotheses
are supplied by mathlib's proved finite-field plane construction. -/
theorem exists_weighted_label_sets (q : ℕ) [Fact q.Prime] (u : Point q → ℝ)
    (hpos : ∀ p, 1 / ((q : ℝ) + 1) < u p)
    (hsum : ∑ p, u p = (q : ℝ) + 1) (N : ℕ) :
    ∃ A : Point q → Finset (Fin N),
      (∀ p, |((A p).card : ℝ) - u p * N| ≤ (q : ℝ) + 1) ∧
      (∑ p, (A p).card) = (q + 1) * N ∧
      (∀ a : Fin N, (Finset.univ.filter fun p => a ∈ A p).card = q + 1) ∧
      ∀ a b : Fin N, ∃ p, a ∈ A p ∧ b ∈ A p := by
  exact (incidence q).exists_weighted_label_sets (intersect q)
    (Nat.Prime.pos (Fact.out : q.Prime)) u hpos hsum N

end PrimeFieldPlane
end HadwigerConstant
