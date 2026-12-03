import HadwigerConstant.WoodExtremal.Vendor.Basic
import HadwigerConstant.Graph.WoodExtremalInput

/-!
# Exact graph-model correspondence for Wood's supplied formalisation

The source model has literal nonempty, disjoint, induced-connected branch
sets joined by edges. Our clique model uses exactly these sets. This file
proves both directions without replacing graph minors by a numerical surrogate.
-/

namespace HadwigerConstant.Graph
universe u
variable {V : Type u} {G : SimpleGraph V} {s : ℕ}

theorem woodHasKMinor_iff_hasCliqueMinor : KtMinor45.HasKMinor G s ↔ HasCliqueMinor G s := by
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨⟨X, hX.connected, hX.disjoint, hX.adj⟩⟩
  · rintro ⟨M⟩
    refine ⟨M.branch, ?_⟩
    refine ⟨?_, M.disjoint, M.connected, M.adjacent⟩
    intro i
    obtain ⟨x⟩ := (M.connected i).nonempty
    exact ⟨x.val, x.property⟩

end HadwigerConstant.Graph
