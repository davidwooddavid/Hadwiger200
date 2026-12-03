import HadwigerConstant.NorinPostle.Result
import HadwigerConstant.Deletion.SmallGraphVerified
import HadwigerConstant.Deletion.Ordinary

/-!
# Unconditional incidence and deletion bounds

The original proofs are applied to the exact proved Norin--Postle6400 theorem
and Proposition sg:small. Every graph, density, size and exterior-neighbour
hypothesis in the paper is retained. There are no named external inputs.
-/

set_option autoImplicit false
namespace HadwigerConstant.Deletion
open Graph Extraction Arithmetic.SmallGraphCoefficient
open scoped Classical
universe u

theorem incidence_bound_verified {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ)
    (ht : 3 ≤ t) (hno : ¬ HasCliqueMinor G t) (η : ℝ) (hη : 0 < η)
    (A T : Finset V) (hAT : Disjoint A T)
    (hmany : (1 + η) * (t : ℝ) * T.card ≤ crossEdges G A T) :
    (T.card : ℝ) ≤ incidenceCoefficient t η * A.card :=
  incidence_bound norinPostle_verified G t ht hno η hη A T hAT hmany

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem strong_deletion_verified {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ)
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (X Y : Finset V) (hXY : Disjoint X Y) (d dY lam : ℝ)
    (_hdY : 0 ≤ dY) (hd : 0 ≤ d) (hd7 : d ≤ 7)
    (hlam : smallGraphL ≤ lam) (hlam30 : lam ≤ 30)
    (hthreshold : 2 * dY + 1 + 1 / 1000 + 1 / 10000 ≤ lam) (hlamd : 1 + d ≤ lam)
    (hsize : (1 + incidenceCoefficient t (1 / 1000)) * X.card ≤ (t : ℝ) ^ (6 / 5 : ℝ))
    (hdensity : ∀ Q ⊆ Y, (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ dY * (t : ℝ) * Q.card)
    (hout : ∀ v ∉ X ∪ Y, ((Y.filter (fun w => G.Adj v w)).card : ℝ) ≤ d * t) :
    (listChromaticNumber G : ℝ) - (lam + 1 / 1000) * t ≤
      (listChromaticNumber (G.induce (((X ∪ Y)ᶜ : Finset V) : Set V)) : ℝ) :=
  strong_deletion norinPostle_verified smallGraphChoosable_verified G t ht hno X Y hXY d dY lam
    _hdY hd hd7 hlam hlam30 hthreshold hlamd hsize hdensity hout

theorem ordinary_deletion_verified (G : SimpleGraph V) (t : ℕ) (ht : Real.exp 740 ≤ (t : ℝ))
    (hno : ¬ HasCliqueMinor G t) (X Y : Finset V) (hXY : Disjoint X Y) (dY lam : ℝ)
    (_hdY : 0 ≤ dY) (hlam : smallGraphL ≤ lam)
    (hthreshold : 2 * dY + 1 + 1 / 1000 + 1 / 10000 ≤ lam)
    (hsize : (1 + incidenceCoefficient t (1 / 1000)) * X.card ≤ (t : ℝ) ^ (6 / 5 : ℝ))
    (hdensity : ∀ Q ⊆ Y, (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ dY * (t : ℝ) * Q.card) :
    chromaticNumberNat (G.induce ((X ∪ Y : Finset V) : Set V)) ≤ ⌈lam * (t : ℝ)⌉₊ ∧
      (chromaticNumberNat G : ℝ) - ⌈lam * (t : ℝ)⌉₊ ≤
        (chromaticNumberNat (G.induce (((X ∪ Y)ᶜ : Finset V) : Set V)) : ℝ) :=
  ordinary_deletion norinPostle_verified smallGraphChoosable_verified G t ht hno X Y hXY dY lam
    _hdY hlam hthreshold hsize hdensity

theorem ordinary_deletion_standard_loss_verified (G : SimpleGraph V) (t : ℕ)
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (X Y : Finset V) (hXY : Disjoint X Y) (dY : ℝ) (hdY : 0 ≤ dY)
    (hdYupper : dY ≤ 7511 / 1000)
    (hsize : (1 + incidenceCoefficient t (1 / 1000)) * X.card ≤ (t : ℝ) ^ (6 / 5 : ℝ))
    (hdensity : ∀ Q ⊆ Y, (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ dY * (t : ℝ) * Q.card) :
    (chromaticNumberNat (G.induce ((X ∪ Y : Finset V) : Set V)) : ℝ) ≤ (18628 / 1000 : ℝ) * t ∧
      (chromaticNumberNat G : ℝ) -
        (chromaticNumberNat (G.induce (((X ∪ Y)ᶜ : Finset V) : Set V)) : ℝ) ≤ (18628 / 1000 : ℝ) * t :=
  ordinary_deletion_standard_loss norinPostle_verified smallGraphChoosable_verified G t ht hno
    X Y hXY dY hdY hdYupper hsize hdensity

end HadwigerConstant.Deletion
