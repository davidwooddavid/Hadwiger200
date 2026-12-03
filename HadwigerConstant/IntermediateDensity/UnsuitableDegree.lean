import HadwigerConstant.IntermediateDensity.UnsuitableUncovered
import HadwigerConstant.Probability.UniformTwoBlockHit

/-! # The minimum-degree part of the unsuitable-block probability -/
namespace HadwigerConstant.IntermediateDensity
open scoped Classical BigOperators
noncomputable section
universe u
variable {V : Type u} [Fintype V]
open Probability

/-- The choices of b−5 non-neighbour positions outside a prescribed position. -/
abbrev MissPositions (b : ℕ) (i : Fin b) := ↥((Finset.univ.erase i).powersetCard (b-5))

lemma missPositions_card (b : ℕ) (hb : 5 ≤ b) (i : Fin b) :
    Fintype.card (MissPositions b i) = (b-1).choose 4 := by
  simp only [MissPositions,Fintype.card_coe]
  rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin]
  rw [← Nat.choose_symm (by omega : b-5 ≤ b-1)]
  congr 1
  omega

lemma missPositions_subset {b : ℕ} {i : Fin b} (J : MissPositions b i) :
    J.val ⊆ Finset.univ.erase i := (Finset.mem_powersetCard.mp J.property).1

lemma missPositions_size {b : ℕ} {i : Fin b} (J : MissPositions b i) :
    J.val.card = b-5 := (Finset.mem_powersetCard.mp J.property).2

lemma sampled_misses_probability_le (G : SimpleGraph V) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hdeg : MinDegreeProportion G p)
    {b : ℕ} (hb5 : 5 ≤ b) (hb : b ≤ Fintype.card V)
    (i : Fin b) (J : MissPositions b i) :
    eventProbability (uniformEmbedding (by simpa only [Fintype.card_fin] using hb))
      {f : Fin b ↪ V | ∀ j ∈ J.val, ¬G.Adj (f i) (f j)} ≤ (1-p)^(b-5) := by
  let a : Unit ↪ Fin b := ⟨fun _ => i, by intro x y _; cases x; cases y; rfl⟩
  let c : J.val ↪ Fin b := Function.Embedding.subtype _
  have hac : Disjoint (Set.range a) (Set.range c) := by
    rw [Set.disjoint_left]
    rintro x ⟨u,rfl⟩ ⟨j,hj⟩
    have hji : j.val ≠ i := (Finset.mem_erase.mp (missPositions_subset J j.property)).1
    exact hji hj
  let A : (Unit ↪ V) → Finset V := fun f =>
    (Finset.univ.filter (fun w => ¬G.Adj (f ()) w)).erase (f ())
  have hI : Fintype.card Unit < Fintype.card V := by simp only [Fintype.card_unit]; omega
  have hbound (f : Unit ↪ V) (_ : True) :
      (((A f).card : ℝ)/((Fintype.card V-Fintype.card Unit : ℕ) : ℝ))^
        (Fintype.card J.val) ≤ (1-p)^(b-5) := by
    have hn : (1 : ℝ) < Fintype.card V := by exact_mod_cast hI
    have hcard : (Finset.univ.filter (G.Adj (f ()))).card+(A f).card+1 = Fintype.card V := by
      have hc := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset V)) (G.Adj (f ()))
      have hm : f () ∈ Finset.univ.filter (fun w => ¬G.Adj (f ()) w) := by simp
      have he := Finset.card_erase_of_mem hm
      have hpos := Finset.card_pos.mpr ⟨f (),hm⟩
      simp only [A] at *
      simp only [Finset.card_univ] at hc
      omega
    have hbase : ((A f).card : ℝ)/((Fintype.card V-1 : ℕ) : ℝ) ≤ 1-p := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V),Nat.cast_one]
      apply (div_le_iff₀ (by linarith)).mpr
      have hc : ((Finset.univ.filter (G.Adj (f ()))).card : ℝ)+((A f).card : ℝ)+1 =
          (Fintype.card V : ℝ) := by exact_mod_cast hcard
      have hd := hdeg (f ())
      nlinarith
    rw [Fintype.card_coe,missPositions_size J,Fintype.card_unit]
    exact pow_le_pow_left₀ (by positivity) hbase _
  have h := two_block_hit_probability_le a c hac
    (by simpa only [Fintype.card_fin] using hb) hI (fun _ => True) A
    ((1-p)^(b-5)) (pow_nonneg (by linarith) _) hbound
  convert h using 1
  congr 1
  ext f
  simp only [Set.mem_setOf_eq,true_and, A, Function.Embedding.trans_apply,
    Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,true_and]
  constructor
  · intro hf j
    exact ⟨by
      intro he
      have hji := f.injective he
      exact (Finset.mem_erase.mp (missPositions_subset J j.property)).1 hji,
      hf j j.property⟩
  · intro hf j hj
    exact (hf ⟨j,hj⟩).2

omit [Fintype V] in
lemma low_degree_miss_positions (G : SimpleGraph V) {b : ℕ} (hb5 : 5 ≤ b)
    (f : Fin b ↪ V) (i : Fin b)
    (hi : ((embeddingSet f).filter (G.Adj (f i))).card < 5) :
    ∃ J : MissPositions b i, ∀ j ∈ J.val, ¬G.Adj (f i) (f j) := by
  let D := Finset.univ.filter (fun j : Fin b => G.Adj (f i) (f j))
  let C := Finset.univ.filter (fun j : Fin b => ¬G.Adj (f i) (f j))
  let K := C.erase i
  have hd : D.card = ((embeddingSet f).filter (G.Adj (f i))).card := by
    rw [embeddingSet,Finset.filter_image,Finset.card_image_of_injective _ f.injective]
  have hc : D.card+C.card = b := by
    simpa only [D,C,Finset.card_univ,Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b)))
        (fun j => G.Adj (f i) (f j))
  have hiC : i ∈ C := by simp [C]
  have hpC := Finset.card_pos.mpr ⟨i,hiC⟩
  have hk : K.card = C.card-1 := Finset.card_erase_of_mem hiC
  have hsize : b-5 ≤ K.card := by omega
  obtain ⟨J,hJK,hJ⟩ := Finset.exists_subset_card_eq hsize
  have hsub : J ⊆ Finset.univ.erase i := by
    intro j hj
    have hjK := Finset.mem_erase.mp (hJK hj)
    exact Finset.mem_erase.mpr ⟨hjK.1,Finset.mem_univ _⟩
  refine ⟨⟨J,Finset.mem_powersetCard.mpr ⟨hsub,hJ⟩⟩,?_⟩
  intro j hj
  exact (Finset.mem_filter.mp (Finset.mem_erase.mp (hJK hj)).2).2

/-- The exact second summand b choose(b−1,4) (1-p)^(b−5). -/
theorem minimum_degree_failure_probability_le (G : SimpleGraph V) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hdeg : MinDegreeProportion G p)
    {b : ℕ} (hb5 : 5 ≤ b) (hb : b ≤ Fintype.card V) :
    eventProbability (uniformEmbedding (by simpa only [Fintype.card_fin] using hb))
      {f : Fin b ↪ V | ¬∀ i, 5 ≤ ((embeddingSet f).filter (G.Adj (f i))).card} ≤
      (b : ℝ)*((b-1).choose 4 : ℝ)*(1-p)^(b-5) := by
  let E : (Σ i : Fin b, MissPositions b i) → Set (Fin b ↪ V) :=
    fun s => {f | ∀ j ∈ s.2.val, ¬G.Adj (f s.1) (f j)}
  have hcover : {f : Fin b ↪ V | ¬∀ i, 5 ≤ ((embeddingSet f).filter (G.Adj (f i))).card} ⊆
      ⋃ s, E s := by
    intro f hf
    obtain ⟨i,hi⟩ := not_forall.mp hf
    obtain ⟨J,hJ⟩ := low_degree_miss_positions G hb5 f i (by omega)
    exact Set.mem_iUnion.mpr ⟨⟨i,J⟩,hJ⟩
  calc
    _ ≤ eventProbability (uniformEmbedding (by simpa only [Fintype.card_fin] using hb))
        (⋃ s, E s) := probability_mono _ _ _ hcover
    _ ≤ ∑ s, eventProbability (uniformEmbedding (by simpa only [Fintype.card_fin] using hb))
        (E s) := finite_union_probability_le _ E
    _ ≤ ∑ _s : (Σ i : Fin b, MissPositions b i), (1-p)^(b-5) := by
      apply Finset.sum_le_sum
      intro s _
      exact sampled_misses_probability_le G p hp0 hp1 hdeg hb5 hb s.1 s.2
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_sigma]
      simp_rw [missPositions_card b hb5]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
      norm_cast

end
end HadwigerConstant.IntermediateDensity
