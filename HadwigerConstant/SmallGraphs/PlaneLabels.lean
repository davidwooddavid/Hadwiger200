import HadwigerConstant.Combinatorics.FiniteFieldPlanes

/-! # The actual nonempty point blocks and line-label sets in thinning -/

namespace HadwigerConstant.SmallGraphs
open scoped Classical BigOperators
noncomputable section
universe u v

/-- Each label is assigned to one plane point. Every point receives a
nonempty block, with the exact source ceiling as its upper bound. -/
structure PointAssignment (Point : Type u) [Fintype Point] [DecidableEq Point] (t nu : ℕ) where
  point : Fin t → Point
  nonempty : ∀ p, (Finset.univ.filter (fun a => point a = p)).Nonempty
  bound : ∀ p, (Finset.univ.filter (fun a => point a = p)).card ≤ nu

theorem exists_pointAssignment (Point : Type u) [Fintype Point] [DecidableEq Point]
    (t : ℕ) (hP : 0 < Fintype.card Point) (hPt : Fintype.card Point ≤ t) :
    Nonempty (PointAssignment Point t (Nat.ceil ((t : ℝ) / Fintype.card Point))) := by
  let q := Fintype.card Point
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hP
  let w : Point → ℝ := fun _ => 1 / (q : ℝ)
  have hsum : ∑ p, w p = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (q : ℝ) * (1 / (q : ℝ)) = 1
    field_simp
  obtain ⟨n, hn, herr⟩ := IntegerRounding.exists_counts w (fun _ => by dsimp [w]; positivity) hsum t
  let A : LineAllocation (Fin t) Point n := LineAllocation.ofCounts n (by simpa using hn.symm)
  have hratio : 1 ≤ (t : ℝ) / q := by
    apply (le_div_iff₀ hq0).mpr
    have ht : (q : ℝ) ≤ t := by exact_mod_cast hPt
    simpa only [one_mul] using ht
  have hBounds (p : Point) : 0 < n p ∧ n p ≤ Nat.ceil ((t : ℝ) / q) := by
    have he := abs_lt.mp (herr p)
    have heq : w p * t = (t : ℝ) / q := by dsimp [w]; ring
    rw [heq] at he
    have hn0 : (0 : ℝ) < n p := by linarith [he.1]
    have hceil : (t : ℝ) / q ≤ (Nat.ceil ((t : ℝ) / q) : ℝ) := Nat.le_ceil _
    have hnceil : (n p : ℝ) < (Nat.ceil ((t : ℝ) / q) : ℝ) + 1 := by linarith [he.2]
    constructor
    · exact_mod_cast hn0
    · have hnNat : n p < Nat.ceil ((t : ℝ) / q) + 1 := by exact_mod_cast hnceil
      omega
  exact ⟨⟨A.assignedLine,
    (fun p => Finset.card_pos.mp (by rw [A.card_fiber]; exact (hBounds p).1)),
    (fun p => by rw [A.card_fiber]; exact (hBounds p).2)⟩⟩

namespace PointAssignment
variable {Point : Type u} {Line : Type v} [Fintype Point] [Fintype Line]
  [DecidableEq Point] [DecidableEq Line] {d t nu : ℕ}
  (P : ProjectivePlaneIncidence Point Line d) (A : PointAssignment Point t nu)

def lineLabels (l : Line) : Finset (Fin t) :=
  Finset.univ.filter (fun a => A.point a ∈ P.linePoints l)

lemma lineLabels_eq_blocks (l : Line) :
    A.lineLabels P l = (P.linePoints l).biUnion (fun p => Finset.univ.filter (fun a => A.point a = p)) := by
  ext a
  simp only [lineLabels, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  exact ⟨fun h => ⟨A.point a, h, rfl⟩, fun ⟨p, hp, he⟩ => he.symm ▸ hp⟩

lemma lineLabels_bound (l : Line) : (A.lineLabels P l).card ≤ (d + 1) * nu := by
  rw [A.lineLabels_eq_blocks P l]
  calc
    _ ≤ ∑ p ∈ P.linePoints l, (Finset.univ.filter (fun a => A.point a = p)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P.linePoints l, nu := Finset.sum_le_sum (fun p _ => A.bound p)
    _ = _ := by rw [Finset.sum_const, P.line_card]; simp

lemma lineLabels_nonempty (l : Line) : (A.lineLabels P l).Nonempty := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (P.linePoints l).card by rw [P.line_card]; omega)
  obtain ⟨a, ha⟩ := A.nonempty p
  refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact (Finset.mem_filter.mp ha).2.symm ▸ hp

lemma label_occurrences (a : Fin t) :
    (Finset.univ.filter (fun l => a ∈ A.lineLabels P l)).card = d + 1 := by
  have he : (Finset.univ.filter (fun l => a ∈ A.lineLabels P l)) =
      Finset.univ.filter (fun l => A.point a ∈ P.linePoints l) := by
    ext l
    simp only [lineLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [he, P.point_degree]

lemma pair_coverage (a b : Fin t) : ∃ l, a ∈ A.lineLabels P l ∧ b ∈ A.lineLabels P l := by
  by_cases hab : A.point a = A.point b
  · obtain ⟨l, hl⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter
        (fun l => A.point a ∈ P.linePoints l)).card by rw [P.point_degree]; omega)
    have ha := (Finset.mem_filter.mp hl).2
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab ▸ ha⟩⟩
  · obtain ⟨l, hl, _⟩ := P.unique_common_line _ _ hab
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.2⟩⟩

lemma total_lineLabels : (∑ l, (A.lineLabels P l).card) = (d + 1) * t := by
  have hcard (l : Line) : (A.lineLabels P l).card =
      ∑ a : Fin t, if a ∈ A.lineLabels P l then (1 : ℕ) else 0 := by simp
  simp_rw [hcard]
  rw [Finset.sum_comm]
  have hpoint (a : Fin t) : (∑ l, if a ∈ A.lineLabels P l then (1 : ℕ) else 0) = d + 1 := by
    convert A.label_occurrences P a using 1; simp only [Finset.sum_boole]; congr!
  simp_rw [hpoint]
  simp [mul_comm]

end PointAssignment
end
end HadwigerConstant.SmallGraphs
