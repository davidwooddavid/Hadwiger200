import HadwigerConstant.IntermediateDensity.PartitionMeans
import HadwigerConstant.Probability.UniformSubsetContaining
import HadwigerConstant.Probability.HypergeometricSubsetTail
import HadwigerConstant.Probability.UniformEventRestriction
import HadwigerConstant.Probability.EventMonotonicity

/-!
# The actual degree bad event for the four-fifths partition

Conditioning the uniform N-set to contain v leaves the literal uniform
(N-1)-set from V without v. The actual conditional mean has the paper's
0.004N margin, and the sharp hypergeometric tail yields n/50000.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace HadwigerConstant.IntermediateDensity
open Graph Probability Arithmetic.IntermediateDensity
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [instV : DecidableEq V] (G : SimpleGraph V)

theorem partition_degree_failure_bound (t : ℕ) (ht : Real.exp 11 ≤ (t : ℝ))
    (hn : 27*(t : ℝ) ≤ Fintype.card V)
    (hupper : (Fintype.card V : ℝ) ≤ 90*t+2)
    (v : V) (hdegree : ((Fintype.card V : ℝ)+27*t-2)/2 ≤ G.degree v) :
    let N := partitionSize (Fintype.card V)
    ∀ hN : N ≤ Fintype.card V,
      eventProbability (uniformSubset N hN)
        {S | v ∈ S.val  ∧  ((G.neighborFinset v  ∩  S.val).card : ℝ)<
          rowP (rowOf (Fintype.card V) t)*N} ≤
        Real.exp (-(1/50000 : ℝ)*Fintype.card V) := by
  cases Subsingleton.elim instV (Classical.typeDecidableEq V)
  dsimp only
  intro hN
  let n := Fintype.card V
  let N := partitionSize n
  let r := rowOf n t
  let U := {w : V // w ≠ v}
  letI : DecidableEq U := Classical.typeDecidableEq U
  let A : Finset U := (G.neighborFinset v).subtype (fun w => w ≠ v)
  let E : Set (SizedSubset V N) := {S | ((G.neighborFinset v  ∩  S.val).card : ℝ)<rowP r*N}
  have htbig := exp_eleven_large.trans_le ht
  have ht1000 : (1000 : ℝ) ≤ t := by linarith
  have hn10 : 10 ≤ n := by
    have hh : (10 : ℝ) ≤ n := by dsimp [n];linarith
    exact_mod_cast hh
  obtain ⟨hN2,hNlt,_hR,hNlow,_hNupper⟩ := partitionSize_bounds n hn10
  have hNpos : 1 ≤ N := by dsimp [N];omega
  have hNle : N ≤ n := by dsimp [N];omega
  have hUcard : Fintype.card U=n-1 := by
    change Fintype.card ↥({v} : Set V)ᶜ=n-1
    rw [Fintype.card_compl_set]
    simp only [Fintype.card_unique,n]
  have hm : N-1 ≤ Fintype.card U := by rw [hUcard];omega
  have hmpos : 1 ≤ N-1 := by dsimp [N];omega
  have hAcard : A.card=G.degree v := by
    dsimp [A]
    rw [Finset.card_subtype]
    have he : (G.neighborFinset v).filter (fun w => w ≠ v)=G.neighborFinset v := by
      apply Finset.filter_eq_self.mpr
      intro w hw
      exact ((G.mem_neighborFinset v w).mp hw).ne.symm
    rw [he,G.card_neighborFinset_eq_degree]
  have hMean := conditional_degree_mean_margin r n t N (G.degree v) ht1000 hn hupper
    (rowOf_range n t) hNlow (by exact_mod_cast hNle) hdegree
  have hMu : (rowP r+1/250)*(N : ℝ)<
      ((N-1 : ℕ) : ℝ)*A.card/(Fintype.card U : ℝ) := by
    rw [hAcard,hUcard,Nat.cast_sub hNpos,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    simpa only [mul_comm] using hMean
  let δ : ℝ := (1/250 : ℝ)*N
  let T : Set (SizedSubset U (N-1)) :=
    {S | ((S.val  ∩  A).card : ℝ) ≤ ((N-1 : ℕ) : ℝ)*A.card/(Fintype.card U : ℝ)-δ}
  have hTail := uniformSubset_lower_tail (N-1) hm hmpos A δ (by dsimp [δ];positivity)
  have hCount (S : ContainingSubset V N v) :
      (((containingSubsetEquiv N v hNpos S).val  ∩  A).card : ℝ)=
        ((G.neighborFinset v  ∩  S.val.val).card : ℝ) := by
    have he : ((containingSubsetEquiv N v hNpos S).val  ∩  A).image Subtype.val=
        G.neighborFinset v  ∩  S.val.val := by
      ext w
      constructor
      · intro hw
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hxS,hxA⟩ := Finset.mem_inter.mp hx
        have hxS' : x.val ∈ S.val.val.erase v := by
          change x ∈ (S.val.val.erase v).subtype (fun w => w ≠ v) at hxS
          exact Finset.mem_subtype.mp hxS
        have hxA' : x.val ∈ G.neighborFinset v := by
          simpa only [A,Finset.mem_subtype] using hxA
        exact Finset.mem_inter.mpr ⟨hxA',(Finset.mem_erase.mp hxS').2⟩
      · intro hw
        obtain ⟨hwN,hwS⟩ := Finset.mem_inter.mp hw
        have hne : w ≠ v := ((G.mem_neighborFinset v w).mp hwN).ne.symm
        refine Finset.mem_image.mpr ⟨⟨w,hne⟩,Finset.mem_inter.mpr ⟨?_,?_⟩,rfl⟩
        · change (⟨w,hne⟩ : U) ∈ (S.val.val.erase v).subtype (fun w => w ≠ v)
          exact Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hne,hwS⟩)
        · simpa only [A,Finset.mem_subtype] using hwN
    have hc := Finset.card_image_of_injective
      ((containingSubsetEquiv N v hNpos S).val  ∩  A) Subtype.val_injective
    rw [he] at hc
    exact_mod_cast hc.symm
  have hP := containingSubset_card_pos N v hNpos hNle
  have hMono := event_probability_mono
    (finiteUniform (ContainingSubset V N v) hP)
    (show Subtype.val ⁻¹' E  ⊆  containingSubsetEquiv N v hNpos ⁻¹' T by
      intro S hS
      change ((G.neighborFinset v  ∩  S.val.val).card : ℝ)<rowP r*N at hS
      change (((containingSubsetEquiv N v hNpos S).val  ∩  A).card : ℝ) ≤ _
      rw [hCount]
      dsimp only [δ]
      linarith)
  have hErase := uniformContaining_map_erase N v hNpos hNle
  have hCondTail : eventProbability (finiteUniform (ContainingSubset V N v) hP)
      (Subtype.val ⁻¹' E) ≤ Real.exp (-2*δ^2/((N-1 : ℕ) : ℝ)) := by
    calc
      _  ≤  eventProbability (finiteUniform (ContainingSubset V N v) hP)
          (containingSubsetEquiv N v hNpos ⁻¹' T) := hMono
      _ = eventProbability (uniformSubset (N-1) hm) T := by
        rw [← hErase, eventProbability_map]
      _  ≤  _ := hTail
  have hRate := degree_tail_rate (n : ℝ) N (Nat.cast_nonneg _) (by
    have hh : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by dsimp [N];exact hN2)
    linarith) hNlow
  have hRate' : Real.exp (-2*δ^2/((N-1 : ℕ) : ℝ)) ≤ Real.exp (-(1/50000 : ℝ)*n) := by
    rw [Nat.cast_sub hNpos,Nat.cast_one]
    dsimp only [δ]
    calc
      _ ≤ Real.exp (-(n : ℝ)/50000) := hRate
      _ = _ := by congr 1; ring
  have hJoint := uniform_joint_le_restricted (fun S : SizedSubset V N => v ∈ S.val) E
    (sizedSubset_card_pos hNle) (by simpa only [← Nat.card_eq_fintype_card] using hP)
  have hJoint' : eventProbability (uniformSubset N hNle)
      {S | v ∈ S.val ∧ S ∈ E} ≤
      eventProbability (finiteUniform (ContainingSubset V N v) hP) (Subtype.val ⁻¹' E) := by
    convert hJoint using 1 <;> congr!
  exact hJoint'.trans (hCondTail.trans hRate')

assert_no_sorry partition_degree_failure_bound
#print axioms partition_degree_failure_bound
end HadwigerConstant.IntermediateDensity
