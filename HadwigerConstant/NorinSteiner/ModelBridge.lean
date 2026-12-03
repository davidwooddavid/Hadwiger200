import HadwigerConstant.NorinSteiner.Vendor.Graph.MinorFree
import HadwigerConstant.NorinSteiner.Vendor.Graph.DensityBasic
import HadwigerConstant.Graph.IncidentEdges
import HadwigerConstant.Graph.CliqueModel

/-! # Exact model and edge-count correspondence for the cited upstream library -/

namespace HadwigerConstant.Graph
universe u
variable {V : Type u} {G : SimpleGraph V} {s : ℕ}

/-- Both complete-minor predicates use the same literal branch sets. -/
theorem norinSteinerHasCliqueMinor_iff : HadwigerLean.HasCliqueMinor G s ↔ HasCliqueMinor G s := by
  constructor
  · intro h
    obtain ⟨B, hconn, hdisj, hadj⟩ := (HadwigerLean.hasCliqueMinor_iff_branchSets G s).mp h
    exact ⟨⟨B, hconn, hdisj, hadj⟩⟩
  · rintro ⟨M⟩
    exact (HadwigerLean.hasCliqueMinor_iff_branchSets G s).mpr
      ⟨M.branch, M.connected, M.disjoint, M.adjacent⟩

/-- Both finite edge counts are the actual cardinality of the graph's edge set. -/
theorem norinSteiner_edgeCount_eq [Fintype V] (G : SimpleGraph V) :
    HadwigerLean.edgeCount G = edgeCount G := by
  rw [edgeCount_eq_nat_card_edgeSet]
  rfl

end HadwigerConstant.Graph
