import HadwigerConstant.Paths.MengerHall

/-!
# Extracting vertex-disjoint paths from the finite Hall certificate

An allowed injection determines forward transitions on original vertices.
Sources have no incoming transition. Injectivity makes distinct source
orbits disjoint. Finiteness forces each source orbit to reach a sink.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.Menger.Extraction

universe u v
variable {V : Type u} {W : Type v} {j : ℕ}

/-- Only transitions to original vertices are followed. Sink matches stop the chain. -/
def Step (f : (V ⊕ Fin j) → (V ⊕ W)) (x : V ⊕ Fin j) : (V ⊕ Fin j) → Prop
  | .inl y => f x = .inl y
  | .inr _ => False

def Reach (f : (V ⊕ Fin j) → (V ⊕ W)) : (V ⊕ Fin j) → (V ⊕ Fin j) → Prop :=
  Relation.ReflTransGen (Step f)

theorem predecessor_unique {f : (V ⊕ Fin j) → (V ⊕ W)} (hf : Function.Injective f)
    {x y z : V ⊕ Fin j} (hx : Step f x z) (hy : Step f y z) : x = y := by
  cases z with
  | inl z => exact hf (hx.trans hy.symm)
  | inr i => exact hx.elim

/-- Backward cancellation proves that distinct sources have disjoint forward orbits. -/
theorem sources_eq_of_reachable {f : (V ⊕ Fin j) → (V ⊕ W)}
    (hf : Function.Injective f) {i k : Fin j} {x : V ⊕ Fin j}
    (hi : Reach f (.inr i) x) (hk : Reach f (.inr k) x) : i = k := by
  revert k
  induction hi with
  | refl =>
      intro k hk
      rcases hk.cases_tail with heq | ⟨y, hy, hedge⟩
      · exact Sum.inr.inj heq
      · exact hedge.elim
  | @tail y z hi hedge ih =>
      intro k hk
      rcases hk.cases_tail with heq | ⟨w, hw, hlast⟩
      · subst z
        exact hedge.elim
      · have heq := predecessor_unique hf hedge hlast
        subst w
        exact ih hw

variable [Fintype V]

/-- A finite source orbit cannot avoid all sinks, by finite injectivity/surjectivity. -/
theorem exists_reachable_sink {f : (V ⊕ Fin j) → (V ⊕ W)}
    (hf : Function.Injective f) (i : Fin j) :
    ∃ x b, Reach f (.inr i) x ∧ f x = .inr b := by
  classical
  by_contra hnone
  push Not at hnone
  let S : Set (V ⊕ Fin j) := {x | Reach f (.inr i) x}
  letI : Fintype S := Fintype.ofFinite _
  have hnext : ∀ x : S, ∃ y : V, f x.val = .inl y := by
    intro x
    cases he : f x.val with
    | inl y => exact ⟨y, rfl⟩
    | inr b => exact (hnone x.val b x.property he).elim
  choose next hnext using hnext
  let g : S → S := fun x => ⟨.inl (next x), x.property.tail (hnext x)⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply hf
    have hval := congrArg Subtype.val hxy
    have heq : next x = next y := Sum.inl.inj hval
    rw [hnext x, hnext y, heq]
  have hsurj := Finite.surjective_of_injective hg
  obtain ⟨x, hx⟩ := hsurj ⟨.inr i, Relation.ReflTransGen.refl⟩
  have hval := congrArg Subtype.val hx
  cases hval

variable {G : SimpleGraph V} {A B : Finset V}

omit [Fintype V] in
/-- Along one source orbit, identity matches may be omitted to give an input-graph walk. -/
theorem reachable_walk {f : (V ⊕ Fin j) → (V ⊕ ↥B)}
    (hallow : ∀ x, Hall.Allowed G A B j x (f x)) (i : Fin j)
    {a : V} (hstart : f (.inr i) = .inl a) {x : V ⊕ Fin j}
    (hx : Reach f (.inr i) x) :
    x = .inr i ∨ ∃ v, x = .inl v ∧ ∃ p : G.Walk a v,
      ∀ z ∈ p.support, Reach f (.inr i) (.inl z) := by
  induction hx with
  | refl => exact Or.inl rfl
  | @tail y x hy hedge ih =>
      cases x with
      | inr k => exact hedge.elim
      | inl v =>
          have hv : Reach f (.inr i) (.inl v) := hy.tail hedge
          refine Or.inr ⟨v, rfl, ?_⟩
          rcases ih with heq | ⟨w, heq, p, hp⟩
          · subst y
            have hav : a = v := Sum.inl.inj (hstart.symm.trans hedge)
            subst v
            refine ⟨.nil, ?_⟩
            intro z hz
            have hza : z = a := by simpa using hz
            subst z
            exact hv
          · subst y
            have he : w = v ∨ G.Adj w v := by
              have h := hallow (.inl w)
              rw [hedge] at h
              exact h
            rcases he with heq | hadj
            · subst v
              exact ⟨p, hp⟩
            · refine ⟨p.concat hadj, ?_⟩
              intro z hz
              simp only [SimpleGraph.Walk.support_concat, List.mem_append,
                List.mem_singleton] at hz
              rcases hz with hz | rfl
              · exact hp z hz
              · exact hv

omit [Fintype V] in
/-- Every source is matched to an A vertex, including possible A∩B endpoints. -/
theorem source_start {f : (V ⊕ Fin j) → (V ⊕ ↥B)}
    (hallow : ∀ x, Hall.Allowed G A B j x (f x)) (i : Fin j) :
    ∃ a, a ∈ A ∧ f (.inr i) = .inl a := by
  have h := hallow (.inr i)
  cases he : f (.inr i) with
  | inl a => exact ⟨a, by simpa [he, Hall.Allowed] using h, rfl⟩
  | inr b => simp [he, Hall.Allowed] at h

/-- Each source yields an endpoint-only path whose vertices remain in its own orbit. -/
theorem exists_path_in_orbit {f : (V ⊕ Fin j) → (V ⊕ ↥B)}
    (hf : Function.Injective f) (hallow : ∀ x, Hall.Allowed G A B j x (f x)) (i : Fin j) :
    ∃ p : GraphPath G, p.start ∈ A ∧ p.finish ∈ B ∧
      ∀ z ∈ p.vertices, Reach f (.inr i) (.inl z) := by
  classical
  obtain ⟨a, ha, hstart⟩ := source_start hallow i
  obtain ⟨x, b, hx, hlast⟩ := exists_reachable_sink hf i
  have hxb : x = .inl b.val := by
    cases x with
    | inl v =>
        have h := hallow (.inl v)
        rw [hlast] at h
        exact congrArg Sum.inl h
    | inr k =>
        have h := hallow (.inr k)
        simp [hlast, Hall.Allowed] at h
  rw [hxb] at hx
  rcases reachable_walk hallow i hstart hx with heq | ⟨v, heq, p, hp⟩
  · cases heq
  · have hvb : b.val = v := Sum.inl.inj heq
    subst v
    refine ⟨GraphPath.ofWalk p, ha, b.property, ?_⟩
    intro z hz
    exact hp z (GraphPath.ofWalk_vertices_subset p hz)

/-- Actual path extraction from the proved Hall certificate, without a Menger assumption. -/
theorem packing_of_allowed_injection {f : (V ⊕ Fin j) → (V ⊕ ↥B)}
    (hf : Function.Injective f) (hallow : ∀ x, Hall.Allowed G A B j x (f x)) :
    HasABPaths G (A : Set V) (B : Set V) j := by
  classical
  choose path hstart hfinish horbit using exists_path_in_orbit hf hallow
  apply hasABPaths_of_endpoint_system
  refine ⟨⟨path, hstart, hfinish, ?_⟩⟩
  intro i k hne
  apply Set.disjoint_left.mpr
  intro z hzi hzk
  exact hne (sources_eq_of_reachable hf (horbit i z hzi) (horbit k z hzk))

/-- Paper `pre:menger`, first for finite endpoint sets. The proof uses finite Hall. -/
theorem vertex_menger_finset [DecidableEq V]
    (h : NoSmallSeparator G (A : Set V) (B : Set V) j) :
    HasABPaths G (A : Set V) (B : Set V) j := by
  obtain ⟨f, hf, hallow⟩ := Hall.exists_hall_injection h
  exact packing_of_allowed_injection hf hallow

/-- The full finite vertex-Menger theorem in the paper's exact A--B path convention. -/
theorem vertex_menger {A B : Set V} (h : NoSmallSeparator G A B j) :
    HasABPaths G A B j := by
  classical
  letI : Fintype A := Fintype.ofFinite _
  letI : Fintype B := Fintype.ofFinite _
  have h' : NoSmallSeparator G (A.toFinset : Set V) (B.toFinset : Set V) j := by
    simpa using h
  simpa using vertex_menger_finset h'

assert_no_sorry sources_eq_of_reachable
assert_no_sorry exists_reachable_sink
#print axioms exists_reachable_sink
assert_no_sorry packing_of_allowed_injection
assert_no_sorry vertex_menger
#print axioms vertex_menger

end HadwigerConstant.Paths.Menger.Extraction
