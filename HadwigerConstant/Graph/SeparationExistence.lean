import HadwigerConstant.Graph.SeparationInduce

/-!
# Small separations from failed vertex connectivity

Paper `sg:localisation` splits an induced graph of order greater than `k`
whenever it is not `k`-connected. This file proves that the deletion-based
vertex-connectivity definition supplies an actual nontrivial separation of
order less than `k`. The sides are one reachable component together with
the deleted set, and its complement together with the deleted set.
-/

namespace HadwigerConstant.Graph

open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The actual small nontrivial split required by paper `sg:localisation`. -/
theorem exists_separation_of_not_vertexConnected (k : ℕ)
    (hcard : k < Fintype.card V) (hnot : ¬ VertexConnected G k) :
    ∃ T : Separation G, T.Nontrivial ∧ T.order < k := by
  have hdelete : ∃ Z : Finset V, Z.card < k ∧
      ¬ (G.induce {x | x ∉ Z}).Connected := by
    by_contra h
    apply hnot
    refine ⟨hcard, ?_⟩
    intro Z hZ
    by_contra hdisconnected
    exact h ⟨Z, hZ, hdisconnected⟩
  obtain ⟨Z, hZ, hdisconnected⟩ := hdelete
  let H := G.induce {x | x ∉ Z}
  have hZcard : Z.card < (Finset.univ : Finset V).card := by
    simpa only [Finset.card_univ] using hZ.trans hcard
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hZcard
  have hnonempty : Nonempty {x : V | x ∉ Z} := ⟨⟨v, hv⟩⟩
  have hnotpre : ¬ H.Preconnected := fun h =>
    hdisconnected { preconnected := h, nonempty := hnonempty }
  change ¬ ∀ x y, H.Reachable x y at hnotpre
  push Not at hnotpre
  obtain ⟨x, y, hxy⟩ := hnotpre
  let P (a : V) : Prop := ∃ ha : a ∉ Z, H.Reachable x ⟨a, ha⟩
  let L := Finset.univ.filter (fun a : V => a ∈ Z ∨ P a)
  let R := Finset.univ.filter (fun a : V => a ∈ Z ∨ ¬ P a)
  let T : Separation G :=
    { left := L
      right := R
      cover := by
        ext a
        simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        tauto
      no_cross := by
        intro a ha har b hb hbl hab
        have haout : a ∉ Z := by
          intro haZ
          exact har (by simp [R, haZ])
        have hbout : b ∉ Z := by
          intro hbZ
          exact hbl (by simp [L, hbZ])
        have hPa : P a := by simpa [L, haout] using ha
        have hPb : ¬ P b := by simpa [R, hbout] using hb
        obtain ⟨ha', hreach⟩ := hPa
        have hedge : H.Adj ⟨a, ha'⟩ ⟨b, hbout⟩ := hab
        exact hPb ⟨hbout, hreach.trans hedge.reachable⟩ }
  have hPx : P x.val := ⟨x.property, SimpleGraph.Reachable.refl x⟩
  have hPy : ¬ P y.val := by
    rintro ⟨hy, hreach⟩
    exact hxy hreach
  have hnontrivial : T.Nontrivial := by
    constructor
    · refine ⟨x.val, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · simp [T, L, hPx]
      · intro hxR
        have h : x.val ∈ Z ∨ ¬ P x.val := (Finset.mem_filter.mp hxR).2
        exact h.elim x.property (fun h => h hPx)
    · refine ⟨y.val, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · simp [T, R, hPy]
      · intro hyL
        have h : y.val ∈ Z ∨ P y.val := (Finset.mem_filter.mp hyL).2
        exact h.elim y.property hPy
  have hseparator : T.separator = Z := by
    ext a
    simp only [Separation.separator, T, L, R, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  exact ⟨T, hnontrivial, by simpa only [Separation.order, hseparator] using hZ⟩

end

end HadwigerConstant.Graph
