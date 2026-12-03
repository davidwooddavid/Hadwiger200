import HadwigerConstant.History.Contraction

/-!
# The history incidence bound for one disjoint connected family

The actual contraction graph turns adjacency to many saved paths into
the incidence hypothesis6.1. All outside vertices keep distinct names.
The only pending input is the explicitly named Norin--Postle theorem.
-/

set_option autoImplicit false
namespace HadwigerConstant.History.BlockContraction
open Graph Paths Deletion
open scoped Classical
universe u
variable {V : Type u} {I : Type} [Fintype V] [DecidableEq V] [Fintype I]
  (G : SimpleGraph V) (B : I → Set V)

theorem outside_many_blocks_bound (hNP : NorinPostleStatement.{u})
    (hconn : ∀ i, (G.induce (B i)).Connected)
    (hB : Pairwise (fun i j => Disjoint (B i) (B j))) (t : ℕ) (ht : 3 ≤ t)
    (hno : ¬ HasCliqueMinor G t) (η : ℝ) (hη : 0 < η) (T : Finset V)
    (hout : ∀ v ∈ T, ∀ i, v ∉ B i)
    (hmany : ∀ v ∈ T, (1 + η) * (t : ℝ) ≤ ((touching G B v).card : ℝ)) :
    (T.card : ℝ) ≤ incidenceCoefficient t η * Fintype.card I := by
  classical
  letI : Fintype (Outside B) := Fintype.ofFinite _
  letI : Fintype (Vertex B) := Fintype.ofFinite _
  let H := contractedGraph G B
  let A : Finset (Vertex B) := Finset.univ.image Sum.inl
  let TS : Finset (Outside B) := T.subtype (fun v => ∀ i, v ∉ B i)
  let TP : Finset (Vertex B) := TS.image Sum.inr
  have hTSimage : TS.image Subtype.val = T := by
    ext v
    simp only [TS, Finset.mem_image, Finset.mem_subtype]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hv
      exact ⟨⟨v, hout v hv⟩, hv, rfl⟩
  have hTPcard : TP.card = T.card := by
    rw [show TP.card = TS.card from Finset.card_image_of_injective _ Sum.inr_injective]
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, hTSimage]
  have hAcard : A.card = Fintype.card I := by
    rw [show A.card = (Finset.univ : Finset I).card from
      Finset.card_image_of_injective _ Sum.inl_injective]
    exact Finset.card_univ
  have hATP : Disjoint A TP := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxT
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxA
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hxT
    simpa only [reduceCtorEq] using hi.trans hv.symm
  have hfilter (v : Outside B) : A.filter (fun x => H.Adj (.inr v) x) =
      (touching G B v.val).image Sum.inl := by
    ext x
    cases x with
    | inl i => simp [A, H, inr_adj_inl, Finset.mem_image]
    | inr w => simp [A, Finset.mem_image]
  have hdegree (x : Vertex B) (hx : x ∈ TP) :
      (1 + η) * (t : ℝ) ≤ ((A.filter (fun y => H.Adj x y)).card : ℝ) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    rw [hfilter, Finset.card_image_of_injective _ Sum.inl_injective]
    exact hmany v.val (Finset.mem_subtype.mp hv)
  have hcross : (1 + η) * (t : ℝ) * TP.card ≤ crossEdges H A TP := by
    rw [crossEdges_comm H A TP, crossEdges_eq_sum H TP A hATP.symm]
    push_cast
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using
      Finset.sum_le_sum (fun x hx => hdegree x hx)
  have hbound := incidence_bound hNP H t ht (noCliqueMinor_contracted G B hconn hB hno)
    η hη A TP hATP hcross
  simpa only [hTPcard, hAcard] using hbound

theorem outside_many_paths_bound (hNP : NorinPostleStatement.{u}) (P : I → GraphPath G)
    (hP : Pairwise (fun i j => Disjoint (P i).vertices (P j).vertices))
    (t : ℕ) (ht : 3 ≤ t) (hno : ¬ HasCliqueMinor G t) (η : ℝ) (hη : 0 < η)
    (T : Finset V) (hout : ∀ v ∈ T, ∀ i, v ∉ (P i).vertices)
    (hmany : ∀ v ∈ T, (1 + η) * (t : ℝ) ≤
      ((touching G (fun i => (P i).vertices) v).card : ℝ)) :
    (T.card : ℝ) ≤ incidenceCoefficient t η * Fintype.card I :=
  outside_many_blocks_bound G (fun i => (P i).vertices) hNP
    (fun i => (P i).connected_vertices) hP t ht hno η hη T hout hmany

assert_no_sorry outside_many_blocks_bound
assert_no_sorry outside_many_paths_bound
#print axioms outside_many_paths_bound
end HadwigerConstant.History.BlockContraction
