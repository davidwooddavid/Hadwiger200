import HadwigerConstant.Knitting.SingletonExtension
import HadwigerConstant.Graph.Massed

/-! The final paragraph of the proof of `next:partition-knitting`.
The difficult assertion that every massed pair is good remains an explicit
hypothesis here. Its minimal-counterexample proof is a separate obligation. -/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The integer mass coefficient fixed in Section4. -/
def massCoefficient (m a s : ℕ) : ℕ := 3 * m + 2 * a + 3 * s + 10

lemma twice_massCoefficient (m a s : ℕ) :
    2 * massCoefficient m a s = 6 * m + 4 * a + 6 * s + 20 := by
  unfold massCoefficient
  omega

/-- Conditional final mass-to-universality assembly, with exactly the paper's
minimum-degree threshold. It does not assert the missing massed-pair theorem. -/
theorem universal_of_massed_good {m a s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hG : VertexConnected G m)
    (hdegree : ∀ v, 6 * m + 4 * a + 6 * s + 20 ≤ G.degree v)
    (hgood : ∀ roots : Finset V, roots.card ≤ m →
      Massed G roots (massCoefficient m a s : ℝ) → Good G roots a s) :
    Universal G m a s := by
  apply universal_of_exact_size hG.1.le hs
  intro roots hsize
  apply hgood roots hsize.le
  apply massed_of_vertexConnected G hG roots
    (Finset.card_pos.mp (by omega)) hsize.le (massCoefficient m a s : ℝ)
  intro v
  have h := hdegree v
  rw [← twice_massCoefficient] at h
  exact_mod_cast h

end HadwigerConstant.Knitting
