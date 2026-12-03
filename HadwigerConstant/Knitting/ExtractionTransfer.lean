import HadwigerConstant.Knitting.MassedCore
import HadwigerConstant.Graph.GroupAssembly
import HadwigerConstant.Extraction.Basic
import HadwigerConstant.Knitting.UniversalTransport

/-!
# Transferring knitting from an extracted connected host

This follows Lemma10.3: extract a highly connected induced host, apply
Section4 there, and transport the prescribed terminals into that host.
The remaining dense-universal implication is an explicit conditional
input until its forest proof and the exact Liu–Rolek–Yu theorem are proved.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The complete extraction and Menger transport of10.3, conditional only
on the remaining named Section4 implication. All terminal sets and
partitions are the actual prescribed vertices of the original graph. -/
theorem knitting_transfer_of_dense_universal {m a s : ℕ}
    (hdense : DenseUniversalStatement.{u} m a s) (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hG : VertexConnected G m)
    (hchi : 4 * (6 * m + 4 * a + 6 * s + 20) ≤ listChromaticNumber G)
    (roots : Finset V) (hroots : roots.card ≤ m) : Good G roots a s := by
  let k := 6 * m + 4 * a + 6 * s + 20
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hmk : m ≤ k := by dsimp [k]; omega
  obtain ⟨K, hK, _, _⟩ := Extraction.basic_extraction G k hk hchi
  have huni : Universal (G.induce (K : Set V)) m a s := by
    apply universal_of_dense_universal hdense hm hs _ (hK.mono _ hmk)
    intro v
    exact hK.le_degree _ v
  exact good_of_universal_piece hG (K : Set V) huni.change_fintype roots hroots

end HadwigerConstant.Knitting

namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The four-terminal specialization immediately after10.3, conditional
on the same explicit remaining Section4 implication. Its groups are
nonempty and disjoint and retain all original named terminals. -/
theorem four_terminal_of_dense_universal {n : ℕ}
    (hdense : DenseUniversalStatement.{u} (4 * n) n 4) (hn : 2 ≤ n)
    (hG : VertexConnected G (4 * n))
    (hchi : 112 * n + 176 ≤ listChromaticNumber G) :
    GroupAssembly.FourTerminalRealisable G n := by
  intro T hT
  let roots := Finset.univ.biUnion T.terminals
  have hsize : roots.card ≤ 4 * n := (T.card_union).trans_le hT
  have hbound : 4 * (6 * (4 * n) + 4 * n + 6 * 4 + 20) ≤ listChromaticNumber G := by
    omega
  have hgood := knitting_transfer_of_dense_universal hdense (by omega) (by omega)
    hG hbound roots hsize
  have had : AdmissibleFamily T.terminals n 4 := by
    refine ⟨T.size_le_four, ?_⟩
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have hrealises := hgood (familyPartition T.terminals T.nonempty T.disjoint)
    (familyPartition_admissible T.terminals T.nonempty T.disjoint had)
  obtain ⟨R⟩ := realises_family_of_partition T.terminals T.nonempty T.disjoint hrealises
  exact ⟨{ branch := R.model.branch
           contains := R.contains
           connected := R.model.connected
           disjoint := R.model.disjoint
           adjacent := by intro i hi; exact (Finset.notMem_empty i hi).elim }⟩

end HadwigerConstant.Knitting
