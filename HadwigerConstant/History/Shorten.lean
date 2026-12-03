import HadwigerConstant.Paths.Systems

/-!
# Deleting the first vertex of every saved path

The shortened paths in9.1 are actual simple graph paths. Their vertex
sets are exactly the original sets minus the first vertex. The final
lemma derives pairwise disjointness from the chronological contact rule.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
universe u
variable {V : Type u} {G : SimpleGraph V}

def afterStart (p : GraphPath G) : GraphPath G where
  start := p.walk.snd
  finish := p.finish
  walk := p.walk.tail
  simple := p.simple.tail

theorem afterStart_vertices (p : GraphPath G) (hp : 0 < p.length) :
    (afterStart p).vertices = p.vertices \ {p.start} := by
  have hnil : ¬ p.walk.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr hp
  have hcons := p.walk.cons_support_tail hnil
  have hn := p.simple.support_nodup
  rw [← hcons] at hn
  have hnot : p.start ∉ p.walk.tail.support := (List.nodup_cons.mp hn).1
  ext v
  change v ∈ p.walk.tail.support ↔ v ∈ p.walk.support ∧ v ∉ ({p.start} : Set V)
  rw [← hcons, List.mem_cons, Set.mem_singleton_iff]
  constructor
  · intro hv
    exact ⟨Or.inr hv, fun he => hnot (he ▸ hv)⟩
  · rintro ⟨(he | hv), hne⟩
    · exact (hne he).elim
    · exact hv

theorem afterStart_subset (p : GraphPath G) (hp : 0 < p.length) :
    (afterStart p).vertices ⊆ p.vertices := by
  rw [afterStart_vertices p hp]
  exact Set.sdiff_subset

theorem afterStart_avoids (p : GraphPath G) (hp : 0 < p.length) (F : Set V)
    (hcontact : ∀ v ∈ p.vertices, v ∈ F → v = p.start) :
    Disjoint (afterStart p).vertices F := by
  rw [afterStart_vertices p hp]
  apply Set.disjoint_left.mpr
  intro v hv hvF
  exact hv.2 (hcontact v hv.1 hvF)

theorem tails_pairwise_disjoint {n : ℕ} (P : Fin n → GraphPath G)
    (hpos : ∀ i, 0 < (P i).length)
    (hcontact : ∀ i j, i < j → ∀ v ∈ (P i).vertices, v ∈ (P j).vertices → v = (P j).start) :
    Pairwise (fun i j => Disjoint (afterStart (P i)).vertices (afterStart (P j)).vertices) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro v hvi hvj
  rw [afterStart_vertices (P i) (hpos i)] at hvi
  rw [afterStart_vertices (P j) (hpos j)] at hvj
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact hvj.2 (hcontact i j hij v hvi.1 hvj.1)
  · exact hvi.2 (hcontact j i hji v hvj.1 hvi.1)

theorem path_length_pos_of_disjoint_ends (p : GraphPath G) {A B : Set V}
    (hAB : Disjoint A B) (ha : p.start ∈ A) (hb : p.finish ∈ B) : 0 < p.length := by
  apply SimpleGraph.Walk.not_nil_iff_lt_length.mp
  intro hnil
  apply Set.disjoint_left.mp hAB ha
  simpa only [hnil.eq] using hb

theorem tails_pairwise_disjoint_of_times {I : Type*} (P : I → GraphPath G) (time : I → ℕ)
    (hpos : ∀ i, 0 < (P i).length)
    (hsame : ∀ i j, i ≠ j → time i = time j → Disjoint (P i).vertices (P j).vertices)
    (hcontact : ∀ i j, time i < time j → ∀ v ∈ (P i).vertices,
      v ∈ (P j).vertices → v = (P j).start) :
    Pairwise (fun i j => Disjoint (afterStart (P i)).vertices (afterStart (P j)).vertices) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro v hvi hvj
  rw [afterStart_vertices (P i) (hpos i)] at hvi
  rw [afterStart_vertices (P j) (hpos j)] at hvj
  rcases lt_trichotomy (time i) (time j) with hlt | heq | hgt
  · exact hvj.2 (hcontact i j hlt v hvi.1 hvj.1)
  · exact Set.disjoint_left.mp (hsame i j hij heq) hvi.1 hvj.1
  · exact hvi.2 (hcontact j i hgt v hvj.1 hvi.1)

assert_no_sorry afterStart_vertices
assert_no_sorry afterStart_subset
assert_no_sorry afterStart_avoids
assert_no_sorry tails_pairwise_disjoint
assert_no_sorry path_length_pos_of_disjoint_ends
assert_no_sorry tails_pairwise_disjoint_of_times
#print axioms tails_pairwise_disjoint
end HadwigerConstant.History
