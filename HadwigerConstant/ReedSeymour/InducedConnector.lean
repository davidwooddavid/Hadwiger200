import HadwigerConstant.Paths.Systems
import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

/-!
# The exact induced connectors in Reed--Seymour Claim(1)

The first and last vertices are the unique contacts with the respective
end sets. The path is simple and chordless in the ambient graph.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Paths
universe u v
variable {V : Type u} {I : Type v}

structure IsInducedConnector (G : SimpleGraph V) (X A B : Finset V)
    (p : GraphPath G) : Prop where
  within : p.vertices ⊆ (X : Set V)
  start_mem : p.start ∈ A
  finish_mem : p.finish ∈ B
  start_unique : ∀ x ∈ p.vertices, x ∈ A → x = p.start
  finish_unique : ∀ x ∈ p.vertices, x ∈ B → x = p.finish
  chordless : p.walk.IsChordless

def EvenConnectors (G : SimpleGraph V) (X : Finset V) (N : I → Finset V) : Prop :=
  ∀ i j, i ≠ j → ∀ p : GraphPath G, IsInducedConnector G X (N i) (N j) p → Even p.length

end HadwigerConstant.ReedSeymour
