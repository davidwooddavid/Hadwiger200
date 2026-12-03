import HadwigerConstant.IntermediateDensity.ComponentCount
import HadwigerConstant.Combinatorics.GreedyRepresentatives

/-! # One connector index for every component other than its branch's root component -/
set_option autoImplicit false
namespace HadwigerConstant.IntermediateDensity
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

noncomputable def rootComponent (B : Finset V) (r : (B : Set V)) :
    (G.induce (B : Set V)).ConnectedComponent := (G.induce (B : Set V)).connectedComponentMk r

abbrev OtherComponent (B : Finset V) (r : (B : Set V)) :=
  {C : (G.induce (B : Set V)).ConnectedComponent // C ≠ rootComponent G B r}

abbrev ConnectorIndex {t : ℕ} (B : Fin t→Finset V) (r : ∀ i,(B i : Set V)) :=
  Σ i : Fin t,OtherComponent G (B i) (r i)

lemma other_component_card (B : Finset V) (r : (B : Set V))
    (hn : B.card ≤ 35) (hd : ∀ v,5 ≤ (G.induce (B : Set V)).degree v) :
    Nat.card (OtherComponent G B r) ≤ 4 := by
  let C := (G.induce (B : Set V)).ConnectedComponent
  letI : Fintype C := Fintype.ofFinite _
  have hc := component_count_le_five (G.induce (B : Set V))
    (by simpa only [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_coe_finset] using hn) hd
  have he : Fintype.card (OtherComponent G B r)=Fintype.card C-1 := by
    simpa only [OtherComponent,Fintype.card_subtype_eq] using
      (Fintype.card_subtype_compl (fun c : C => c=rootComponent G B r))
  have heNat : Nat.card (OtherComponent G B r)=Nat.card C-1 := by
    simpa only [←Nat.card_eq_fintype_card] using he
  dsimp only [C] at heNat
  rw [heNat]
  omega

lemma connector_index_card {t : ℕ} (B : Fin t→Finset V) (r : ∀ i,(B i : Set V))
    (hn : ∀ i,(B i).card ≤ 35) (hd : ∀ i v,5 ≤ (G.induce (B i : Set V)).degree v) :
    Nat.card (ConnectorIndex G B r) ≤ 4*t := by
  rw [ConnectorIndex,Nat.card_sigma]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => other_component_card G (B i) (r i) (hn i) (hd i))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm] using hsum

noncomputable def componentRepresentative (B : Finset V)
    (C : (G.induce (B : Set V)).ConnectedComponent) : (B : Set V) :=
  C.nonempty_supp.choose

lemma componentRepresentative_mem (B : Finset V)
    (C : (G.induce (B : Set V)).ConnectedComponent) : componentRepresentative G B C ∈ C.supp :=
  C.nonempty_supp.choose_spec

lemma root_ne_componentRepresentative (B : Finset V) (r : (B : Set V))
    (C : OtherComponent G B r) : r.val ≠ (componentRepresentative G B C.val).val := by
  intro heq
  have hr : r=componentRepresentative G B C.val := Subtype.ext heq
  have hc := (C.val.mem_supp_iff _).mp (componentRepresentative_mem G B C.val)
  apply C.property
  change C.val=(G.induce (B : Set V)).connectedComponentMk r
  exact hc.symm.trans (congrArg (G.induce (B : Set V)).connectedComponentMk hr).symm

end HadwigerConstant.IntermediateDensity
