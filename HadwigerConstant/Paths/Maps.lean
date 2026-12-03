import HadwigerConstant.Paths.Systems

/-! Injective path transport used by the knitting transfers in Section4.
Mathlib's walk map preserves vertex simplicity under an injective homomorphism. -/

set_option autoImplicit false
namespace HadwigerConstant.Paths

universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

namespace GraphPath

/-- Map the recorded path, preserving all endpoints and all its vertices. -/
def mapInjective (p : GraphPath G) (f : G →g H) (hf : Function.Injective f) : GraphPath H where
  start := f p.start
  finish := f p.finish
  walk := p.walk.map f
  simple := p.simple.map hf

lemma vertices_mapInjective (p : GraphPath G) (f : G →g H) (hf : Function.Injective f) :
    (p.mapInjective f hf).vertices = f '' p.vertices := by
  ext x
  simp [vertices, mapInjective, SimpleGraph.Walk.support_map]

lemma length_mapInjective (p : GraphPath G) (f : G →g H) (hf : Function.Injective f) :
    (p.mapInjective f hf).length = p.length := by
  simp [length, mapInjective]

end GraphPath
end HadwigerConstant.Paths
