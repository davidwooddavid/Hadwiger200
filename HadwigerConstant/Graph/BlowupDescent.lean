import HadwigerConstant.Graph.BlowupSeparation

/-!
# Descent to a restricted leaf

This implements the final tree step in paper `sg:localisation`. A highly
connected subgraph of the sampled clique blow-up cannot cross any restricted
separator whose blown-up order is smaller than its connectivity. At every
split the entire subgraph therefore lies on one side. Induction on the actual
finite decomposition tree places the subgraph inside one restricted leaf.
Concentration estimates and the Nguyen extraction are explicit upstream inputs.
-/

namespace HadwigerConstant.Graph

open scoped Classical

noncomputable section

universe u v

variable {V : Type u} {U : Type v} [Fintype U]
  [DecidableEq V] [DecidableEq U] {G : SimpleGraph V} {H : SimpleGraph U}

/-- Embed the sampled induced blow-up in the original blow-up in `sg:localisation`. -/
def induceBlowupHom (G : SimpleGraph V) (W : Finset V) (m : ℕ) :
    cliqueBlowup (G.induce (W : Set V)) m →g cliqueBlowup G m where
  toFun x := (x.1.val, x.2)
  map_rel' h := by
    rcases h with h | ⟨hv, hi⟩
    · exact Or.inl h
    · exact Or.inr ⟨congrArg Subtype.val hv, hi⟩

omit [Fintype U] [DecidableEq V] [DecidableEq U] in
/-- The sampled blow-up inclusion preserves distinct vertices in `sg:localisation`. -/
theorem induceBlowupHom_injective (G : SimpleGraph V) (W : Finset V) (m : ℕ) :
    Function.Injective (induceBlowupHom G W m) := by
  intro x y hxy
  have hfirst := congrArg Prod.fst hxy
  have hsecond := congrArg Prod.snd hxy
  exact Prod.ext (Subtype.ext hfirst) hsecond

/-- Restrict a subgraph inclusion to the induced parent node in `sg:localisation`. -/
def restrictBlowupHom {m : ℕ} (f : H →g cliqueBlowup G m) (S : Finset V)
    (hS : ∀ x, (f x).1 ∈ S) : H →g cliqueBlowup (G.induce (S : Set V)) m where
  toFun x := (⟨(f x).1, hS x⟩, (f x).2)
  map_rel' h := by
    rcases f.map_rel h with h | ⟨hv, hi⟩
    · exact Or.inl h
    · exact Or.inr ⟨Subtype.ext hv, hi⟩

omit [Fintype U] [DecidableEq V] [DecidableEq U] in
/-- Restricting the parent graph preserves injectivity of the actual subgraph
inclusion used in paper `sg:localisation`. -/
theorem restrictBlowupHom_injective {m : ℕ} (f : H →g cliqueBlowup G m)
    (hf : Function.Injective f) (S : Finset V) (hS : ∀ x, (f x).1 ∈ S) :
    Function.Injective (restrictBlowupHom f S hS) := by
  intro x y hxy
  have hsecond := congrArg Prod.snd hxy
  apply hf
  apply Prod.ext
  · exact congrArg (fun z => z.1.val) hxy
  · exact hsecond

/-- The restricted separator cardinality is unchanged when its induced-node
subtype is embedded in the original graph in paper `sg:localisation`. -/
theorem restricted_separator_card {S : Finset V}
    (T : Separation (G.induce (S : Set V))) (W : Finset V) :
    (T.separator.filter (fun x => x.val ∈ W)).card =
      (T.separator.image Subtype.val ∩ W).card := by
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hyT, hyW⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨y, hyT, rfl⟩, hyW⟩
  · intro hx
    obtain ⟨hxT, hxW⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxT
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxW⟩, rfl⟩

/-- The actual extracted subgraph sees at most `m` copies per surviving separator
vertex, as used in paper `sg:localisation`. -/
theorem restricted_blowup_separator_order_le {m : ℕ} (f : H →g cliqueBlowup G m)
    (hf : Function.Injective f) (S W : Finset V)
    (hS : ∀ x, (f x).1 ∈ S) (hW : ∀ x, (f x).1 ∈ W)
    (T : Separation (G.induce (S : Set V))) :
    ((T.blowup m).comapHom (restrictBlowupHom f S hS)).order ≤
      (T.separator.image Subtype.val ∩ W).card * m := by
  let Q := T.separator.filter (fun x => x.val ∈ W)
  have hbound := (T.blowup m).comapHom_order_le_card (restrictBlowupHom f S hS)
    (restrictBlowupHom_injective f hf S hS) (Q ×ˢ Finset.univ) (by
      intro x hx
      rw [T.blowup_separator m] at hx
      have hxT := (Finset.mem_product.mp hx).1
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxT, hW x⟩, Finset.mem_univ _⟩)
  simpa only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Q,
    restricted_separator_card T W] using hbound

/-- One descent step for the actual highly connected extracted subgraph in
paper `sg:localisation`. The subgraph need not be induced. -/
theorem image_in_child_of_small_restricted_separator {m κ : ℕ}
    (f : H →g cliqueBlowup G m) (hf : Function.Injective f)
    (hH : VertexConnected H κ) (S W : Finset V)
    (hS : ∀ x, (f x).1 ∈ S) (hW : ∀ x, (f x).1 ∈ W)
    (T : Separation (G.induce (S : Set V)))
    (hsmall : (T.separator.image Subtype.val ∩ W).card * m < κ) :
    (∀ x, (f x).1 ∈ T.left.image Subtype.val) ∨
      (∀ x, (f x).1 ∈ T.right.image Subtype.val) := by
  have horder := restricted_blowup_separator_order_le f hf S W hS hW T
  have hside := ((T.blowup m).comapHom (restrictBlowupHom f S hS)).one_side_of_order_lt
    κ hH (horder.trans_lt hsmall)
  rcases hside with hleft | hright
  · left
    intro x
    have hmem := (Finset.mem_filter.mp (hleft x)).2
    exact Finset.mem_image.mpr ⟨⟨(f x).1, hS x⟩, (Finset.mem_product.mp hmem).1, rfl⟩
  · right
    intro x
    have hmem := (Finset.mem_filter.mp (hright x)).2
    exact Finset.mem_image.mpr ⟨⟨(f x).1, hS x⟩, (Finset.mem_product.mp hmem).1, rfl⟩

/-- Paper `sg:localisation`: a sufficiently connected subgraph of the sampled
blow-up lies inside one restricted leaf of the original fixed decomposition tree. -/
theorem SeparationDecomposition.exists_leaf_containing_blowup_subgraph
    {k m κ : ℕ} {S : Finset V} (D : SeparationDecomposition G k S)
    (f : H →g cliqueBlowup G m) (hf : Function.Injective f)
    (hH : VertexConnected H κ) (W : Finset V) (hW : ∀ x, (f x).1 ∈ W) :
    (∀ x, (f x).1 ∈ S) →
    (∀ Z ∈ D.separatorSets, (Z ∩ W).card * m < κ) →
    ∃ L ∈ D.leafSets, ∀ x, (f x).1 ∈ L := by
  induction D with
  | leaf S hstop =>
      intro hS _
      exact ⟨S, List.mem_singleton.mpr rfl, hS⟩
  | split hlarge T hT hsmall left right ihleft ihright =>
      intro hS hcuts
      have hcurrent : (T.separator.image Subtype.val ∩ W).card * m < κ :=
        hcuts _ List.mem_cons_self
      rcases image_in_child_of_small_restricted_separator f hf hH _ W hS hW T hcurrent with
        hleft | hright
      · obtain ⟨L, hL, hcontain⟩ := ihleft hleft (by
          intro Z hZ
          exact hcuts Z (List.mem_cons_of_mem _ (List.mem_append_left _ hZ)))
        exact ⟨L, List.mem_append_left _ hL, hcontain⟩
      · obtain ⟨L, hL, hcontain⟩ := ihright hright (by
          intro Z hZ
          exact hcuts Z (List.mem_cons_of_mem _ (List.mem_append_right _ hZ)))
        exact ⟨L, List.mem_append_right _ hL, hcontain⟩

/-- The contained extracted graph inherits a proper colouring of its restricted
leaf blow-up, completing the contradiction step of paper `sg:localisation`. -/
theorem SeparationDecomposition.exists_leaf_chromaticNumber_ge
    {k m κ : ℕ} {S : Finset V} (D : SeparationDecomposition G k S)
    (f : H →g cliqueBlowup G m) (hf : Function.Injective f)
    (hH : VertexConnected H κ) (W : Finset V) (hW : ∀ x, (f x).1 ∈ W)
    (hS : ∀ x, (f x).1 ∈ S)
    (hcuts : ∀ Z ∈ D.separatorSets, (Z ∩ W).card * m < κ) :
    ∃ L ∈ D.leafSets,
      chromaticNumberNat H ≤ chromaticNumberNat (cliqueBlowup (G.induce ((L ∩ W : Finset V) : Set V)) m) := by
  obtain ⟨L, hL, hcontain⟩ := D.exists_leaf_containing_blowup_subgraph f hf hH W hW hS hcuts
  refine ⟨L, hL, chromaticNumberNat_le_iff_colorable.mpr ?_⟩
  obtain ⟨c⟩ := colorable_chromaticNumberNat (cliqueBlowup (G.induce ((L ∩ W : Finset V) : Set V)) m)
  exact ⟨c.comap (restrictBlowupHom f (L ∩ W)
    (fun x => Finset.mem_inter.mpr ⟨hcontain x, hW x⟩))⟩

/-- Paper `sg:localisation`: a connected extraction with chromatic number above
every restricted leaf bound is impossible when every restricted separator is small. -/
theorem SeparationDecomposition.chromaticNumber_le_leaf_bound
    {k m κ : ℕ} {S : Finset V} (D : SeparationDecomposition G k S)
    (f : H →g cliqueBlowup G m) (hf : Function.Injective f)
    (hH : VertexConnected H κ) (W : Finset V) (hW : ∀ x, (f x).1 ∈ W)
    (hS : ∀ x, (f x).1 ∈ S)
    (hcuts : ∀ Z ∈ D.separatorSets, (Z ∩ W).card * m < κ)
    (B : ℝ) (hleaves : ∀ L ∈ D.leafSets,
      (chromaticNumberNat (cliqueBlowup (G.induce ((L ∩ W : Finset V) : Set V)) m) : ℝ) < B) :
    (chromaticNumberNat H : ℝ) < B := by
  obtain ⟨L, hL, hχ⟩ := D.exists_leaf_chromaticNumber_ge f hf hH W hW hS hcuts
  have hχR : (chromaticNumberNat H : ℝ) ≤
      (chromaticNumberNat (cliqueBlowup (G.induce ((L ∩ W : Finset V) : Set V)) m) : ℝ) := by
    exact_mod_cast hχ
  exact hχR.trans_lt (hleaves L hL)

/-- The literal arbitrary-subgraph form of the descent step in paper `sg:localisation`.
The extracted graph is a subgraph of the sampled blow-up and need not be induced. -/
theorem SeparationDecomposition.exists_leaf_containing_actual_subgraph
    {k m κ : ℕ} {S : Finset V} (D : SeparationDecomposition G k S) (W : Finset V)
    (J : (cliqueBlowup (G.induce (W : Set V)) m).Subgraph)
    (hJ : VertexConnected J.coe κ) (hS : ∀ x : J.verts, x.val.1.val ∈ S)
    (hcuts : ∀ Z ∈ D.separatorSets, (Z ∩ W).card * m < κ) :
    ∃ L ∈ D.leafSets, ∀ x : J.verts, x.val.1.val ∈ L := by
  let f : J.coe →g cliqueBlowup G m := (induceBlowupHom G W m).comp J.hom
  have hf : Function.Injective f :=
    (induceBlowupHom_injective G W m).comp Subtype.val_injective
  exact D.exists_leaf_containing_blowup_subgraph f hf hJ W (fun x => x.val.1.property) hS hcuts

end

end HadwigerConstant.Graph
