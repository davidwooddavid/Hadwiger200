import HadwigerConstant.CriticalConnectivity.ClassContractionCounts
import HadwigerConstant.Graph.ColouringGluing

/-! # Proper-minor shore colourings and their actual palette alignment -/
set_option autoImplicit false
namespace HadwigerConstant.CriticalConnectivity
open Graph RootedHosts Knitting
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

structure ShoreColouring (S : Separation G) {n : ℕ}
    (c : (G.induce (S.separator : Set V)).Coloring (Fin n)) (r : ℕ) where
  colouring : (G.induce (S.left : Set V)).Coloring (Fin r)
  rootColour : Fin n → Fin r
  rootColour_injective : Function.Injective rootColour
  agrees : ∀ x (hxL : x ∈ S.left) (hxR : x ∈ S.right),
    colouring ⟨x, hxL⟩ = rootColour (c ⟨x, Finset.mem_inter.mpr ⟨hxL, hxR⟩⟩)

/-- Criticality colours the actual proper quotient minor. Pulling its
colouring back keeps every cut vertex in its named independent class. -/
theorem exists_shore_colouring {R : ℕ} (hG : ContractionCritical G R)
    (S : Separation G) (hS : S.Nontrivial) {n : ℕ}
    (c : (G.induce (S.separator : Set V)).Coloring (Fin n)) (hc : Function.Surjective c)
    (htouch : ∀ i j, i ≠ j → AdjacentSets G
      (colourPart S.separator c i : Set V) (colourPart S.separator c j : Set V))
    (B : ContainedRealisation G (S.right : Set V) (colourPart S.separator c)) :
    Nonempty (ShoreColouring S c (R-1)) := by
  obtain ⟨q⟩ := hG.colourable_of_order_lt (ClassContraction.minor S c B)
    (ClassContraction.minor_order_lt S c B hc hS)
  refine ⟨
    { colouring := q.comp (ClassContraction.originalHom S c B)
      rootColour := fun i => q (.inl i)
      rootColour_injective := ClassContraction.root_colours_injective S c B q htouch
      agrees := ?_ }⟩
  intro x hxL hxR
  change q (ClassContraction.originalMap S c ⟨x, hxL⟩) = _
  simp only [ClassContraction.originalMap, dif_pos hxR]

def flipColouring (S : Separation G) {n : ℕ}
    (c : (G.induce (S.separator : Set V)).Coloring (Fin n)) :
    (G.induce (S.flip.separator : Set V)).Coloring (Fin n) :=
  SimpleGraph.Coloring.mk
    (fun x => c ⟨x.val, Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp x.property).2, (Finset.mem_inter.mp x.property).1⟩⟩)
    (by intro x y hxy; exact c.valid hxy)

lemma flipColouring_surjective (S : Separation G) {n : ℕ}
    (c : (G.induce (S.separator : Set V)).Coloring (Fin n)) (hc : Function.Surjective c) :
    Function.Surjective (flipColouring S c) := by
  intro i
  obtain ⟨x, hx⟩ := hc i
  refine ⟨⟨x.val, Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp x.property).2, (Finset.mem_inter.mp x.property).1⟩⟩, hx⟩

lemma colourPart_flip (S : Separation G) {n : ℕ}
    (c : (G.induce (S.separator : Set V)).Coloring (Fin n)) (i : Fin n) :
    colourPart S.flip.separator (flipColouring S c) i = colourPart S.separator c i := by
  ext x
  simp only [mem_colourPart]
  constructor
  · rintro ⟨hx, hc⟩
    exact ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩, hc⟩
  · rintro ⟨hx, hc⟩
    exact ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩, hc⟩

/-- The quotient clique makes the two class palettes injective. An
actual permutation aligns them before the original shore colourings glue. -/
theorem colourable_of_shore_colourings (S : Separation G) {n r : ℕ}
    (c : (G.induce (S.separator : Set V)).Coloring (Fin n))
    (L : ShoreColouring S c r) (R : ShoreColouring S.flip (flipColouring S c) r) :
    G.Colorable r := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair R.rootColour L.rootColour
    R.rootColour_injective L.rootColour_injective
  let d := (G.induce (S.right : Set V)).recolorOfEquiv π R.colouring
  apply S.colourable_of_agreeing L.colouring d
  intro x hxL hxR
  change L.colouring ⟨x, hxL⟩ = π (R.colouring ⟨x, hxR⟩)
  rw [L.agrees x hxL hxR, R.agrees x hxR hxL]
  exact (hπ _).symm

end HadwigerConstant.CriticalConnectivity
