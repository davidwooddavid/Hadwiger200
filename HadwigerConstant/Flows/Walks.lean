import HadwigerConstant.Flows.Algebra

/-!
# Unit flows of labelled directed walks

Walks retain arc labels, so parallel and reverse residual arcs remain
distinct. Their unit-flow balances telescope to the two endpoints.
-/

set_option autoImplicit false

namespace HadwigerConstant.Flows.Network

open scoped Classical

universe u v
variable {N : Type u} {E : Type v} (net : Network N E)

inductive Walk : N → N → Type (max u v)
  | nil (x : N) : Walk x x
  | cons (e : E) {z : N} (p : Walk (net.head e) z) : Walk (net.tail e) z

namespace Walk

variable {net}

noncomputable def flow {x y : N} : net.Walk x y → E → ℕ
  | .nil _ => fun _ => 0
  | .cons e p => fun a => unitFlow e a + p.flow a

def arcs {x y : N} : net.Walk x y → List E
  | .nil _ => []
  | .cons e p => e :: p.arcs

def cost {x y : N} : net.Walk x y → ℝ
  | .nil _ => 0
  | .cons e p => net.cost e + p.cost

@[simp] theorem flow_eq_count {x y : N} (p : net.Walk x y) (e : E) :
    p.flow e = p.arcs.count e := by
  induction p with
  | nil => simp [flow, arcs]
  | cons a p ih =>
      simp only [flow, arcs, unitFlow, ih]
      by_cases he : e = a
      · subst a
        simp [Nat.add_comm]
      · simp [he, Ne.symm he]

variable [Fintype E]

/-- Internal visits, including repeated visits, cancel exactly. -/
theorem divergence {x y : N} (p : net.Walk x y) (z : N) :
    net.divergence p.flow z =
      (if x = z then (1 : ℤ) else 0) - (if y = z then 1 else 0) := by
  induction p with
  | nil x => simp [flow]
  | cons e p ih =>
      change net.divergence (fun a => unitFlow e a + p.flow a) z = _
      rw [net.divergence_add, net.divergence_unitFlow, ih]
      ring

theorem totalCost {x y : N} (p : net.Walk x y) : net.totalCost p.flow = p.cost := by
  induction p with
  | nil => exact net.totalCost_zero
  | cons e p ih =>
      change net.totalCost (fun a => unitFlow e a + p.flow a) = net.cost e + p.cost
      rw [net.totalCost_add, net.totalCost_unitFlow, ih]

end Walk

assert_no_sorry Walk.divergence
assert_no_sorry Walk.totalCost
#print axioms Walk.divergence

end HadwigerConstant.Flows.Network
