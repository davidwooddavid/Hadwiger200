import HadwigerConstant.Knitting.PartitionKnitting
import HadwigerConstant.Graph.RealParameters
import HadwigerConstant.Knitting.ExtractionTransfer

/-!
# Knitting prescribed groups in a list-chromatic connected graph

This completes Lemma10.3 and its four-terminal specialization. The
now-proved bounded-part knitting theorem supplies the extracted host's
universal property. The previously checked Menger transport returns every
prescribed group to its original vertices in the ambient graph.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Paper10.3, with no unproved knitting or extraction hypothesis. -/
theorem knitting_transfer {m a s : ℕ} (hm : 5 ≤ m) (_ha : 1 ≤ a) (hs : 2 ≤ s)
    (hG : VertexConnected G m)
    (hchi : 4 * (6 * m + 4 * a + 6 * s + 20) ≤ listChromaticNumber G)
    (roots : Finset V) (hroots : roots.card ≤ m) : Good G roots a s := by
  have hs1 : 1 ≤ s := by omega
  exact knitting_transfer_of_dense_universal (dense_universal m a s hm hs1)
    (by omega) hs1 hG hchi roots hroots

/-- The exact four-terminal consequence following10.3. -/
theorem four_terminal_realisable {n : ℕ} (hn : 2 ≤ n)
    (hG : VertexConnected G (4 * n))
    (hchi : 112 * n + 176 ≤ listChromaticNumber G) :
    GroupAssembly.FourTerminalRealisable G n :=
  four_terminal_of_dense_universal (dense_universal (4 * n) n 4 (by omega) (by omega)) hn hG hchi

/-- The same four-terminal conclusion under the ordinary chromatic bound,
using the paper's elementary inequality chi<=chi_l. -/
theorem four_terminal_realisable_of_chromatic {n : ℕ} (hn : 2 ≤ n)
    (hG : VertexConnected G (4 * n))
    (hchi : 112 * n + 176 ≤ chromaticNumberNat G) :
    GroupAssembly.FourTerminalRealisable G n :=
  four_terminal_realisable hn hG (hchi.trans (chromaticNumberNat_le_listChromaticNumber G))

end HadwigerConstant.Knitting
