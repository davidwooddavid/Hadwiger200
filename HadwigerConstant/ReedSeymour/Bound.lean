import HadwigerConstant.ReedSeymour.AllEggDecomposition

/-! # The exact Reed--Seymour fractional Hadwiger bound

The proof follows the source's actual maximum-support egg decomposition,
its two explicit refinements, odd-cycle transversal argument, stable yolks,
pattern colouring and the verified finite fractional LP duality.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Reed and Seymour, Fractional Colouring and Hadwiger's Conjecture,
JCTB74(1998),147--152. This is the exact input pre:fractional. -/
theorem fractionalChromaticNumber_le_two_mul_hadwigerNumber (G : SimpleGraph V) :
    fractionalChromaticNumber G ≤ 2 * (hadwigerNumber G : ℝ) :=
  ReedSeymour.fractional_bound_of_all_egg_decompositions
    (ReedSeymour.all_egg_decomposition G)

end HadwigerConstant.Graph
