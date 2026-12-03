import HadwigerConstant.History.PhaseDensity

/-!
# The literal first-entry phase of each retained vertex

The phase is the first snapshot that contains the vertex. Membership
in an earlier phase therefore implies membership in the snapshot
immediately before a later phase. This supplies the connection between
the snapshot exception bounds and the edge charging argument.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open scoped Classical
universe u
variable {V : Type u}

noncomputable def firstEntry (snapshot : ℕ → Finset V) (v : V) : ℕ :=
  if h : ∃ k, v ∈ snapshot k then Nat.find h else 0

theorem firstEntry_mem (snapshot : ℕ → Finset V) (v : V) (hex : ∃ k, v ∈ snapshot k) :
    v ∈ snapshot (firstEntry snapshot v) := by
  simp only [firstEntry, dif_pos hex]
  exact Nat.find_spec hex

theorem firstEntry_le (snapshot : ℕ → Finset V) (v : V) (k : ℕ) (hv : v ∈ snapshot k) :
    firstEntry snapshot v ≤ k := by
  have hex : ∃ j, v ∈ snapshot j := ⟨k, hv⟩
  simp only [firstEntry, dif_pos hex]
  exact Nat.find_min' hex hv

theorem firstEntry_not_mem (snapshot : ℕ → Finset V) (v : V) (k : ℕ)
    (hk : k < firstEntry snapshot v) : v ∉ snapshot k := by
  exact fun hv => (not_le_of_gt hk) (firstEntry_le snapshot v k hv)

theorem firstEntry_mem_iff (snapshot : ℕ → Finset V) (hs : Monotone snapshot)
    (v : V) (hex : ∃ k, v ∈ snapshot k) (k : ℕ) :
    firstEntry snapshot v ≤ k ↔ v ∈ snapshot k := by
  constructor
  · intro h
    exact hs h (firstEntry_mem snapshot v hex)
  · exact firstEntry_le snapshot v k

theorem firstEntry_preceding (snapshot : ℕ → Finset V) (hs : Monotone snapshot)
    (v w : V) (hw : ∃ k, w ∈ snapshot k)
    (hphase : firstEntry snapshot w < firstEntry snapshot v) :
    w ∈ snapshot (firstEntry snapshot v - 1) := by
  exact hs (by omega) (firstEntry_mem snapshot w hw)

theorem firstEntry_phase_subset (snapshot : ℕ → Finset V) (Y : Set V)
    (hY : ∀ v ∈ Y, ∃ k, v ∈ snapshot k) (k : ℕ) :
    {v ∈ Y | firstEntry snapshot v = k} ⊆
      (snapshot k : Set V) \ (if k = 0 then ∅ else (snapshot (k - 1) : Set V)) := by
  intro v hv
  have hm := firstEntry_mem snapshot v (hY v hv.1)
  rw [hv.2] at hm
  refine ⟨hm, ?_⟩
  split_ifs with hk
  · exact Set.notMem_empty v
  · have hlt : k - 1 < firstEntry snapshot v := by
      have he := hv.2
      omega
    exact firstEntry_not_mem snapshot v _ hlt

assert_no_sorry firstEntry_mem
assert_no_sorry firstEntry_le
assert_no_sorry firstEntry_not_mem
assert_no_sorry firstEntry_mem_iff
assert_no_sorry firstEntry_preceding
assert_no_sorry firstEntry_phase_subset
#print axioms firstEntry_preceding
end HadwigerConstant.History
