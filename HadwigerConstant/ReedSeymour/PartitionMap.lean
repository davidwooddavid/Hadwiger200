import HadwigerConstant.ReedSeymour.Touching

/-!
# Literal images of finite partitions under an embedding

Reed--Seymour's residual connected components live first on an induced
vertex type. This construction maps their actual parts back into the
original vertex set, retaining coverage, disjointness and nonemptiness.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]

noncomputable def mapPartition {S : Finset V} (P : Finpartition S) (f : V ↪ W) :
    Finpartition (S.map f) :=
  Finpartition.ofExistsUnique (P.parts.image (fun X => X.map f))
    (by
      intro X hX
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
      exact Finset.map_subset_map.mpr (P.subset hY))
    (by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨X, ⟨hX, hvX⟩, huniq⟩ := P.existsUnique_mem hv
      refine ⟨X.map f, ⟨Finset.mem_image.mpr ⟨X, hX, rfl⟩,
        Finset.mem_map.mpr ⟨v, hvX, rfl⟩⟩, ?_⟩
      intro Y hY
      obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.mp hY.1
      obtain ⟨z, hz, he⟩ := Finset.mem_map.mp hY.2
      have hzv : z = v := f.injective he
      subst z
      exact congrArg (fun X => X.map f) (huniq Z ⟨hZ, hz⟩))
    (by
      intro h
      obtain ⟨X, hX, he⟩ := Finset.mem_image.mp h
      have hempty : X = ∅ := Finset.map_eq_empty.mp he
      exact P.empty_notMem_parts (hempty ▸ hX))

theorem mapPartition_parts {S : Finset V} (P : Finpartition S) (f : V ↪ W) :
    (mapPartition P f).parts = P.parts.image (fun X => X.map f) := rfl

end HadwigerConstant.ReedSeymour
