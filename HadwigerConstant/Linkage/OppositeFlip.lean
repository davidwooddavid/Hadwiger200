import HadwigerConstant.Linkage.ProperStepSides
import HadwigerConstant.Linkage.FlipRouteTransport

/-! # Commutation of actual proper flips on opposite sides -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L K J : Partial G ends bound} {i : Fin k}

lemma IsMinimum.opposite_nonadjacent (hL : L.IsMinimum) (hbound : 5 ≤ bound)
    (hi : L.route i = none) {b c : Bool} (hcb : c ≠ b) {v w : V}
    (hv : v ∈ L.side i b) (hw : w ∈ L.side i c) : ¬ G.Adj v w := by
  have hanti := (hL.sides_disjoint_anticomplete hbound i hi).2
  cases b <;> cases c
  · exact (hcb rfl).elim
  · exact hanti v hv w hw
  · exact fun hadj => hanti w hw v hv hadj.symm
  · exact (hcb rfl).elim

/-- Full TW Claim4.8. The resulting two steps are actual flips in the
opposite order and have exactly the same final path data. -/
theorem ProperStep.opposite_diamond {b c : Bool}
    (hD : ProperStep i b L K) (hE : ProperStep i c K J) (hcb : c ≠ b)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    ∃ K' : Partial G ends bound, ProperStep i c L K' ∧ ProperStep i b K' J := by
  cases hD with
  | intro hL hi j p hp v hv a ha hl hm hr hvS hproper =>
    let K := flip hL j p hp v hv a ha hl hr
    have hD : ProperStep i b L K := ProperStep.intro L hL hi j p hp v hv a ha hl hm hr hvS hproper
    have hside : K.side i c = L.side i c := hD.opposite_side_eq hbound hinj horder hdegree c hcb
    cases hE with
    | intro hK hiK l q hq w hw d hd ql qm qr hwS hproperE =>
      have hwSL : w ∈ L.side i c := hside ▸ hwS
      have hwL : w ∉ L.vertices := L.side_outside i c hwSL
      have hvw : ¬ G.Adj v w := hL.opposite_nonadjacent hbound hi hcb hvS hwSL
      obtain ⟨r, hrL, hlen, hget⟩ := route_before_flip hL j p hp v hv a ha hl hr l q hq
      have hbase (n : ℕ) (hn : G.Adj w (q.walk.getVert n)) :
          q.walk.getVert n = r.walk.getVert n := by
        have hne : q.walk.getVert n ≠ v := fun he => hvw (he ▸ hn).symm
        rw [hget n]
        split_ifs with h
        · exact (hne (hget n |>.trans (if_pos h))).elim
        · rfl
      have hlr : G.Adj w (r.walk.getVert d) := hbase d ql ▸ ql
      have hmr : G.Adj w (r.walk.getVert (d + 1)) := hbase (d + 1) qm ▸ qm
      have hrr : G.Adj w (r.walk.getVert (d + 2)) := hbase (d + 2) qr ▸ qr
      have hdr : d + 2 ≤ r.length := by omega
      have hproperR : ∃ y ∈ (L.side i c).erase w, G.Adj (r.walk.getVert (d + 1)) y := by
        obtain ⟨y, hy, hadj⟩ := hproperE
        refine ⟨y, ?_, hbase (d + 1) qm ▸ hadj⟩
        exact hside ▸ hy
      let K' := flip hL l r hrL w hwL d hdr hlr hrr
      have hE' : ProperStep i c L K' :=
        ProperStep.intro L hL hi l r hrL w hwL d hdr hlr hmr hrr hwSL hproperR
      have hsideB : K'.side i b = L.side i b :=
        hE'.opposite_side_eq hbound hinj horder hdegree b (fun he => hcb he.symm)
      have hK' : K'.IsMinimum := hE'.target_minimum
      have hiK' : K'.route i = none := hE'.target_unresolved
      have hvK' : v ∈ K'.side i b := hsideB.symm ▸ hvS
      have hvOut : v ∉ K'.vertices := K'.side_outside i b hvK'
      have huC : r.walk.getVert (d + 1) ∈ K'.side i c :=
        (hL.flip_sides hbound hinj horder hdegree i hi l r hrL w hwL d hdr hlr hmr hrr c).2.mpr hproperR
      have hvu : ¬ G.Adj v (r.walk.getVert (d + 1)) :=
        hK'.opposite_nonadjacent hbound hiK' hcb hvK' huC
      obtain ⟨s, hs, hlenS, hgetS⟩ := route_after_flip hL l r hrL w hwL d hdr hlr hrr j p hp
      have hbaseS (n : ℕ) (hn : G.Adj v (p.walk.getVert n)) :
          s.walk.getVert n = p.walk.getVert n := by
        have hnot : ¬ (j = l ∧ n = d + 1) := by
          rintro ⟨hjl, hnd⟩
          subst j
          have hpr : p = r := Option.some.inj (hp.symm.trans hrL)
          have hpu : p.walk.getVert n = r.walk.getVert (d + 1) := by rw [hpr, hnd]
          exact hvu (hpu ▸ hn)
        rw [hgetS n, if_neg hnot]
      have hls : G.Adj v (s.walk.getVert a) := hbaseS a hl ▸ hl
      have hms : G.Adj v (s.walk.getVert (a + 1)) := hbaseS (a + 1) hm ▸ hm
      have hrs : G.Adj v (s.walk.getVert (a + 2)) := hbaseS (a + 2) hr ▸ hr
      have has : a + 2 ≤ s.length := by omega
      have hproperS : ∃ y ∈ (K'.side i b).erase v, G.Adj (s.walk.getVert (a + 1)) y := by
        obtain ⟨y, hy, hadj⟩ := hproper
        refine ⟨y, ?_, ?_⟩
        · exact hsideB.symm ▸ hy
        · exact (hbaseS (a + 1) hm).symm ▸ hadj
      let J' := flip hK' j s hs v hvOut a has hls hrs
      have hD' : ProperStep i b K' J' :=
        ProperStep.intro K' hK' hiK' j s hs v hvOut a has hls hms hrs hvK' hproperS
      have hdiff : j ≠ l ∨ a + 1 ≠ d + 1 := by
        by_cases hjl : j = l
        · right
          intro heq
          have hh := hget (d + 1)
          have hqn : q.walk.getVert (d + 1) = v := by
            rw [hh, if_pos ⟨hjl.symm, heq.symm⟩]
          exact hvw (hqn ▸ qm).symm
        · exact Or.inl hjl
      have hfinal : flip hK l q hq w hw d hd ql qr = J' :=
        Patches.commute (flip_patches hL j p hp v hv a ha hl hr)
          (flip_patches hK l q hq w hw d hd ql qr)
          (flip_patches hL l r hrL w hwL d hdr hlr hrr)
          (flip_patches hK' j s hs v hvOut a has hls hrs) hdiff
      refine ⟨K', hE', ?_⟩
      rw [hfinal]
      exact hD'

end HadwigerConstant.Linkage.ThomasWollan.Partial
