import HadwigerConstant.RootedHosts.CriticalDegree

/-! # Exact integer margins of the75a rooted ordinary-host construction -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical

lemma ordinary_host_margins {a R n δ : ℕ} (ha : 2 ≤ a) (hR : 75*a ≤ R)
    (hδ : R-1 ≤ δ) (hδn : δ < n) :
    1 ≤ n-δ ∧ (n-δ)+3*a/2 ≤ n ∧
      3*a/2 ≤ (2*R+26)/27 ∧
      4*a ≤ (2*R+26)/27-3*a/2 ∧
      4*a ≤ (n-3*a/2)-(n-δ) ∧ 4*a < n-3*a/2 := by
  omega

assert_no_sorry ordinary_host_margins
#print axioms ordinary_host_margins
end HadwigerConstant.RootedHosts
