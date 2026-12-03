import HadwigerConstant.Paths.MinCostPaths

/-!
# Encoding an actual path system by a covering assignment

For each path, cycle its source copy, its original vertices and its sink
copy. The cycles have disjoint supports. Their product gives the exact
successor matching, while unused original vertices are fixed.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.MinCost.PathEncoding

open Menger
open scoped Classical

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A B : Finset V} {q : ℕ}

abbrev Node (V : Type u) (q : ℕ) (B : Finset V) := (V ⊕ Fin q) ⊕ ↥B

def original (v : V) : Node V q B := .inl (.inl v)
def source (i : Fin q) : Node V q B := .inl (.inr i)
def sink (b : B) : Node V q B := .inr b

def nodes (Q : PathSystem G (A : Set V) (B : Set V) q) (i : Fin q) : List (Node V q B) :=
  source i :: ((Q.path i).walk.support.map original ++ [sink ⟨(Q.path i).finish, Q.finish_mem i⟩])

omit [Fintype V] in
@[simp] theorem original_mem_nodes (Q : PathSystem G (A : Set V) (B : Set V) q)
    (i : Fin q) (v : V) : original v ∈ nodes Q i ↔ v ∈ (Q.path i).vertices := by
  simp [nodes, original, source, sink, GraphPath.vertices]

omit [Fintype V] in
@[simp] theorem source_mem_nodes (Q : PathSystem G (A : Set V) (B : Set V) q)
    (i k : Fin q) : source k ∈ nodes Q i ↔ k = i := by
  simp [nodes, original, source, sink]

omit [Fintype V] in
@[simp] theorem sink_mem_nodes (Q : PathSystem G (A : Set V) (B : Set V) q)
    (i : Fin q) (b : B) : sink b ∈ nodes Q i ↔ b.val = (Q.path i).finish := by
  simp [nodes, original, source, sink, Subtype.ext_iff]

omit [Fintype V] in
theorem nodes_nodup (Q : PathSystem G (A : Set V) (B : Set V) q) (i : Fin q) :
    (nodes Q i).Nodup := by
  have hm : ((Q.path i).walk.support.map (original (q := q) (B := B))).Nodup :=
    (Q.path i).simple.support_nodup.map (Sum.inl_injective.comp Sum.inl_injective)
  have hd : List.Disjoint ((Q.path i).walk.support.map (original (q := q) (B := B)))
      [sink ⟨(Q.path i).finish, Q.finish_mem i⟩] := by
    simp [original, sink]
  have hs : source (B := B) i ∉
      ((Q.path i).walk.support.map original ++ [sink ⟨(Q.path i).finish, Q.finish_mem i⟩]) := by
    simp [original, source, sink]
  exact List.nodup_cons.mpr ⟨hs, hm.append (by simp) hd⟩

omit [Fintype V] in
theorem nodes_disjoint (Q : PathSystem G (A : Set V) (B : Set V) q)
    {i k : Fin q} (hik : i ≠ k) : List.Disjoint (nodes Q i) (nodes Q k) := by
  apply List.disjoint_left.mpr
  intro x hxi hxk
  cases x with
  | inl x =>
      cases x with
      | inl v =>
          exact Set.disjoint_left.mp (Q.disjoint hik)
            ((original_mem_nodes Q i v).mp hxi) ((original_mem_nodes Q k v).mp hxk)
      | inr j =>
          have hji := (source_mem_nodes Q i j).mp hxi
          have hjk := (source_mem_nodes Q k j).mp hxk
          exact hik (hji.symm.trans hjk)
  | inr b =>
      have hbi := (sink_mem_nodes Q i b).mp hxi
      have hbk := (sink_mem_nodes Q k b).mp hxk
      exact hik (finishes_injective Q (hbi.symm.trans hbk))

noncomputable def cycle (Q : PathSystem G (A : Set V) (B : Set V) q) (i : Fin q) :
    Equiv.Perm (Node V q B) := (nodes Q i).formPerm

theorem cycle_support (Q : PathSystem G (A : Set V) (B : Set V) q) (i : Fin q) :
    (cycle Q i).support = (nodes Q i).toFinset := by
  apply List.support_formPerm_of_nodup _ (nodes_nodup Q i)
  intro x heq
  have hl := congrArg List.length heq
  simp [nodes] at hl

theorem cycles_disjoint (Q : PathSystem G (A : Set V) (B : Set V) q)
    {i k : Fin q} (hik : i ≠ k) : Equiv.Perm.Disjoint (cycle Q i) (cycle Q k) := by
  rw [Equiv.Perm.disjoint_iff_disjoint_support, cycle_support, cycle_support]
  apply Finset.disjoint_left.mpr
  intro x hxi hxk
  exact List.disjoint_left.mp (nodes_disjoint Q hik)
    (List.mem_toFinset.mp hxi) (List.mem_toFinset.mp hxk)

noncomputable def cycles (Q : PathSystem G (A : Set V) (B : Set V) q) :
    List (Equiv.Perm (Node V q B)) := (List.finRange q).map (cycle Q)

theorem cycles_pairwise (Q : PathSystem G (A : Set V) (B : Set V) q) :
    (cycles Q).Pairwise Equiv.Perm.Disjoint := by
  apply List.pairwise_map.mpr
  exact (List.nodup_finRange q).pairwise_of_forall_ne (fun _ _ _ _ hik => cycles_disjoint Q hik)

noncomputable def permutation (Q : PathSystem G (A : Set V) (B : Set V) q) :
    Equiv.Perm (Node V q B) := (cycles Q).prod

/-- The product acts on each path's support by precisely that path's cycle. -/
theorem permutation_on_nodes (Q : PathSystem G (A : Set V) (B : Set V) q)
    (i : Fin q) {x : Node V q B} (hx : x ∈ nodes Q i) :
    permutation Q x = cycle Q i x := by
  have hmem : cycle Q i ∈ cycles Q := by simp [cycles]
  have hs : x ∈ (cycle Q i).support := by
    rw [cycle_support]
    exact List.mem_toFinset.mpr hx
  exact (Equiv.Perm.eq_on_support_mem_disjoint hmem (cycles_pairwise Q) x hs).symm

theorem perm_prod_fixes {N : Type*} (perms : List (Equiv.Perm N)) (x : N)
    (h : ∀ e ∈ perms, e x = x) : perms.prod x = x := by
  induction perms with
  | nil => rfl
  | cons e perms ih =>
      rw [List.prod_cons, Equiv.Perm.mul_apply, ih (fun p hp => h p (by simp [hp]))]
      exact h e (by simp)

omit [Fintype V] in
/-- Vertices outside the given system use their zero-cost identity match. -/
theorem permutation_unused (Q : PathSystem G (A : Set V) (B : Set V) q)
    {v : V} (hv : v ∉ Q.vertices) : permutation Q (original v) = original v := by
  apply perm_prod_fixes
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  apply List.formPerm_apply_of_notMem
  intro hm
  exact hv ⟨i, (original_mem_nodes Q i v).mp hm⟩

/-- The closure arc out of a sink is used only to form the successor permutation. -/
def EncodingArc : Node V q B → Node V q B → Prop
  | .inl x, .inl (.inl v) => Hall.Allowed G A B q x (.inl v)
  | .inl _, .inl (.inr _) => False
  | .inl x, .inr b => Hall.Allowed G A B q x (.inr b)
  | .inr _, _ => True

omit [Fintype V] in
theorem nodes_chain (Q : PathSystem G (A : Set V) (B : Set V) q) (i : Fin q) :
    (nodes Q i ++ [source i]).IsChain (EncodingArc (G := G) (A := A)) := by
  let p := Q.path i
  have hm : (p.walk.support.map (original (q := q) (B := B))).IsChain
      (EncodingArc (G := G) (A := A) (B := B) (q := q)) := by
    apply List.isChain_map_of_isChain original (fun x y h => Or.inr h)
    exact p.walk.isChain_adj_support
  have hsource : (source i :: p.walk.support.map original).IsChain
      (EncodingArc (G := G) (A := A) (B := B)) := by
    apply hm.cons
    intro y hy
    have hfirst : p.walk.support.head? = some p.start := by
      exact List.head?_eq_some_iff.mpr ⟨p.walk.support.tail, p.walk.cons_tail_support.symm⟩
    simp only [List.head?_map, hfirst, Option.map_some, Option.mem_some_iff] at hy
    subst y
    exact Q.start_mem i
  have hlast : (source (B := B) i :: p.walk.support.map original).getLast? =
      some (original p.finish) := by
    have hmapne : p.walk.support.map (original (q := q) (B := B)) ≠ [] := by
      intro h
      exact p.walk.support_ne_nil (List.map_eq_nil_iff.mp h)
    rw [List.getLast?_cons_of_ne_nil hmapne, List.getLast?_map]
    rw [List.getLast?_eq_some_getLast p.walk.support_ne_nil, p.walk.getLast_support]
    rfl
  have hsink : ((source i :: p.walk.support.map original) ++
      [sink ⟨p.finish, Q.finish_mem i⟩]).IsChain (EncodingArc (G := G) (A := A) (B := B)) :=
    hsource.append (by simp) (by
      intro x hx y hy
      simp only [hlast, Option.mem_some_iff] at hx
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      subst x
      subst y
      rfl)
  have hclose := hsink.append (List.isChain_singleton (source (B := B) i)) (by
    intro x hx y _
    have hlastSink : ((source i :: p.walk.support.map original) ++
        [sink ⟨p.finish, Q.finish_mem i⟩]).getLast? =
          some (sink ⟨p.finish, Q.finish_mem i⟩) := List.getLast?_concat
    rw [hlastSink] at hx
    simp only [Option.mem_some_iff] at hx
    subst x
    trivial)
  simpa [nodes, p, List.cons_append, List.append_assoc] using hclose

def rightNode : (V ⊕ ↥B) → Node V q B
  | .inl v => original v
  | .inr b => sink b

omit [Fintype V] in
theorem rightNode_injective : Function.Injective (rightNode (V := V) (q := q) (B := B)) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [rightNode, original, sink]

omit [Fintype V] in
theorem encodingArc_target {x : V ⊕ Fin q} {z : Node V q B}
    (h : EncodingArc (G := G) (A := A) (.inl x) z) :
    ∃ y : V ⊕ ↥B, z = rightNode y ∧ Hall.Allowed G A B q x y := by
  cases z with
  | inl z =>
      cases z with
      | inl v => exact ⟨.inl v, rfl, h⟩
      | inr i => exact h.elim
  | inr b => exact ⟨.inr b, rfl, h⟩

omit [Fintype V] in
theorem cycle_arc (Q : PathSystem G (A : Set V) (B : Set V) q) (i : Fin q)
    {x : Node V q B} (hx : x ∈ nodes Q i) :
    EncodingArc (G := G) (A := A) x (cycle Q i x) := by
  exact formPerm_cycle_arc (source i) _ (nodes_nodup Q i) (nodes_chain Q i) hx

/-- Every original or source node has a valid successor in the right assignment type. -/
theorem exists_assigned_right (Q : PathSystem G (A : Set V) (B : Set V) q) (x : V ⊕ Fin q) :
    ∃ y : V ⊕ ↥B, permutation Q (.inl x) = rightNode y ∧ Hall.Allowed G A B q x y := by
  cases x with
  | inl v =>
      by_cases hv : v ∈ Q.vertices
      · obtain ⟨i, hi⟩ := hv
        have hx : original v ∈ nodes Q i := (original_mem_nodes Q i v).mpr hi
        change ∃ y, permutation Q (original v) = rightNode y ∧ Hall.Allowed G A B q (.inl v) y
        rw [permutation_on_nodes Q i hx]
        exact encodingArc_target (cycle_arc Q i hx)
      · exact ⟨.inl v, permutation_unused Q hv, Or.inl rfl⟩
  | inr i =>
      have hx : source i ∈ nodes Q i := by simp
      change ∃ y, permutation Q (source i) = rightNode y ∧ Hall.Allowed G A B q (.inr i) y
      rw [permutation_on_nodes Q i hx]
      exact encodingArc_target (cycle_arc Q i hx)

/-- The actual covering injection associated with the given path system. -/
noncomputable def assignment (Q : PathSystem G (A : Set V) (B : Set V) q) :
    Assignment (Hall.Allowed G A B q) where
  map x := (exists_assigned_right Q x).choose
  injective := by
    intro x y hxy
    change (exists_assigned_right Q x).choose = (exists_assigned_right Q y).choose at hxy
    apply Sum.inl.inj
    apply (permutation Q).injective
    rw [(exists_assigned_right Q x).choose_spec.1,
      (exists_assigned_right Q y).choose_spec.1, hxy]
  admissible x := (exists_assigned_right Q x).choose_spec.2

theorem assignment_map (Q : PathSystem G (A : Set V) (B : Set V) q) (x : V ⊕ Fin q) :
    permutation Q (.inl x) = rightNode ((assignment Q).map x) :=
  (exists_assigned_right Q x).choose_spec.1

/-- A vertex is fixed exactly when it was absent from the given path system. -/
theorem permutation_fixed_iff (Q : PathSystem G (A : Set V) (B : Set V) q) (v : V) :
    permutation Q (original v) = original v ↔ v ∉ Q.vertices := by
  constructor
  · intro hfixed hv
    obtain ⟨i, hi⟩ := hv
    have hm : original v ∈ nodes Q i := (original_mem_nodes Q i v).mpr hi
    have hs : original v ∈ (cycle Q i).support := by
      rw [cycle_support]
      exact List.mem_toFinset.mpr hm
    have hne := Equiv.Perm.mem_support.mp hs
    rw [permutation_on_nodes Q i hm] at hfixed
    exact hne hfixed
  · exact permutation_unused Q

theorem assignment_fixed_iff (Q : PathSystem G (A : Set V) (B : Set V) q) (v : V) :
    (assignment Q).map (.inl v) = .inl v ↔ v ∉ Q.vertices := by
  have he := assignment_map Q (.inl v)
  constructor
  · intro hf
    apply (permutation_fixed_iff Q v).mp
    calc
      permutation Q (original v) = rightNode ((assignment Q).map (.inl v)) := he
      _ = original v := by rw [hf]; rfl
  · intro hv
    apply rightNode_injective
    calc
      rightNode ((assignment Q).map (.inl v)) = permutation Q (original v) := he.symm
      _ = rightNode (.inl v) := permutation_unused Q hv

/-- No graph vertex is inserted or omitted by the encoding, including endpoints. -/
theorem active_eq_systemVertices (Q : PathSystem G (A : Set V) (B : Set V) q) :
    activeVertices (assignment Q).map = systemVertices Q := by
  ext v
  simp [assignment_fixed_iff]

/-- Exact objective preservation for arbitrary real vertex weights. -/
theorem assignment_cost (weight : V → ℝ) (Q : PathSystem G (A : Set V) (B : Set V) q) :
    (assignment Q).totalCost (vertexCost weight) = systemWeight weight Q := by
  rw [assignment_cost_eq_active, active_eq_systemVertices]
  rfl

/-- The minimum-length path system is itself a minimum-cost unit-weight assignment. -/
theorem minimum_assignment_of_minimum_system (Q : PathSystem G (A : Set V) (B : Set V) q)
    (hQ : Q.IsMinimum) : (assignment Q).IsMinimum (vertexCost (fun _ => (1 : ℝ))) := by
  intro f
  obtain ⟨P, hP⟩ := exists_system_length_le_assignment f
  have hlength : (Q.length : ℝ) ≤ P.length := by exact_mod_cast hQ P
  rw [assignment_cost, systemWeight_one]
  linarith

omit [Fintype V] in
/-- The successor permutation retains the precise order on each recorded graph path. -/
theorem nodes_getVert (Q : PathSystem G (A : Set V) (B : Set V) q) (i : Fin q)
    (n : ℕ) (hn : n ≤ (Q.path i).length) :
    (nodes Q i)[n + 1]'(by simp [nodes, GraphPath.length] at hn ⊢; omega) =
      original ((Q.path i).walk.getVert n) := by
  have hsupport : n < (Q.path i).walk.support.length := by
    simpa [GraphPath.length] using Nat.lt_succ_of_le hn
  have hm : n < ((Q.path i).walk.support.map (original (q := q) (B := B))).length := by
    simpa only [List.length_map] using hsupport
  change (((Q.path i).walk.support.map original ++
    [sink ⟨(Q.path i).finish, Q.finish_mem i⟩])[n]'(by
      simpa only [List.length_append, List.length_singleton] using Nat.lt_succ_of_lt hm)) = _
  rw [List.getElem_append_left hm, List.getElem_map, (Q.path i).walk.support_getElem_eq_getVert]

theorem assignment_successor (Q : PathSystem G (A : Set V) (B : Set V) q) (i : Fin q)
    (n : ℕ) (hn : n < (Q.path i).length) :
    (assignment Q).map (.inl ((Q.path i).walk.getVert n)) =
      .inl ((Q.path i).walk.getVert (n + 1)) := by
  have hform := List.formPerm_apply_lt_getElem (nodes Q i) (nodes_nodup Q i) (n + 1)
    (by simp [nodes, GraphPath.length] at hn ⊢; omega)
  rw [nodes_getVert Q i n hn.le, nodes_getVert Q i (n + 1) (by omega)] at hform
  have hm : original ((Q.path i).walk.getVert n) ∈ nodes Q i :=
    (original_mem_nodes Q i _).mpr ((Q.path i).walk.getVert_mem_support n)
  apply rightNode_injective
  calc
    rightNode ((assignment Q).map (.inl ((Q.path i).walk.getVert n))) =
        permutation Q (original ((Q.path i).walk.getVert n)) := (assignment_map Q _).symm
    _ = cycle Q i (original ((Q.path i).walk.getVert n)) := permutation_on_nodes Q i hm
    _ = original ((Q.path i).walk.getVert (n + 1)) := hform

theorem assignment_start (Q : PathSystem G (A : Set V) (B : Set V) q) (i : Fin q) :
    (assignment Q).map (.inr i) = .inl (Q.path i).start := by
  have hform := List.formPerm_apply_lt_getElem (nodes Q i) (nodes_nodup Q i) 0
    (by simp [nodes])
  have hfirst : (nodes Q i)[0]'(by simp [nodes]) = source i := by simp [nodes]
  rw [hfirst, nodes_getVert Q i 0 (by omega)] at hform
  simp only [SimpleGraph.Walk.getVert_zero] at hform
  apply rightNode_injective
  calc
    rightNode ((assignment Q).map (.inr i)) = permutation Q (source i) := (assignment_map Q _).symm
    _ = cycle Q i (source i) := permutation_on_nodes Q i (by simp)
    _ = original (Q.path i).start := hform

assert_no_sorry permutation_on_nodes
assert_no_sorry nodes_chain
assert_no_sorry assignment_cost
assert_no_sorry minimum_assignment_of_minimum_system
assert_no_sorry assignment_successor
#print axioms minimum_assignment_of_minimum_system

end HadwigerConstant.Paths.MinCost.PathEncoding
