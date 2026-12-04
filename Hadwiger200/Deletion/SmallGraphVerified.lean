import Hadwiger200.SmallGraphs.SmallGraph
import Hadwiger200.Deletion.Strong

/-! # Discharging the exact small-graph input to the deletion lemmas -/

namespace HadwigerConstant.Deletion
open Graph

theorem smallGraphChoosable_verified : SmallGraphChoosableStatement.{u} := by
  intro V _ _ G t ht hno hcard
  exact SmallGraphs.small_graph_choosable G ht
    ((noCliqueMinor_iff_hadwigerNumber_lt G).mp hno) hcard

end HadwigerConstant.Deletion
