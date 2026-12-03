import HadwigerConstant.Separation.Schedule

/-! # The paper's balanced nonempty blocks, constructed by residues -/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open scoped Classical

noncomputable def residueBlock (a m : ℕ) (c : Fin m) : Finset (Fin a) :=
  Finset.univ.filter fun i => i.val % m = c.val

@[simp] theorem mem_residueBlock {a m : ℕ} (c : Fin m) (i : Fin a) :
    i ∈ residueBlock a m c ↔ i.val % m = c.val := by simp [residueBlock]

theorem residueBlock_nonempty {a m : ℕ} (hma : m ≤ a) (c : Fin m) :
    (residueBlock a m c).Nonempty := by
  refine ⟨⟨c.val, c.isLt.trans_le hma⟩, ?_⟩
  exact (mem_residueBlock c _).mpr (Nat.mod_eq_of_lt c.isLt)

theorem residueBlock_card {a m : ℕ} (hm : 0 < m) (c : Fin m) :
    (residueBlock a m c).card ≤ ⌈(a : ℝ) / m⌉₊ := by
  let q := ⌈(a : ℝ) / m⌉₊
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have haq : a ≤ q * m := by
    have hceil : (a : ℝ) / m ≤ q := Nat.le_ceil _
    exact_mod_cast ((div_le_iff₀ hmR).mp hceil)
  let f : residueBlock a m c → Fin q := fun i =>
    ⟨i.val.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (i.val.isLt.trans_le haq)⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hdiv : i.val.val / m = j.val.val / m := congrArg Fin.val hij
    change i.val.val / m = j.val.val / m at hdiv
    have hi := (mem_residueBlock c i.val).mp i.property
    have hj := (mem_residueBlock c j.val).mp j.property
    have hiEq := Nat.mod_add_div i.val.val m
    have hjEq := Nat.mod_add_div j.val.val m
    rw [hi] at hiEq
    rw [hj, ← hdiv] at hjEq
    apply Subtype.ext
    apply Fin.ext
    omega
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_fin] using hcard

assert_no_sorry mem_residueBlock
assert_no_sorry residueBlock_nonempty
assert_no_sorry residueBlock_card
#print axioms residueBlock_card
end HadwigerConstant.Separation
