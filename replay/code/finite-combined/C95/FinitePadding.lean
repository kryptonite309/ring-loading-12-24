module

public import C95.RoutingFinite

/-!
# Restricting a sequence bound to a smaller length

Insert a zero pair before the first coordinate. Its only legal signed
value is zero. Every old cut is then the successor of its old index.
-/

@[expose] public section
noncomputable section
namespace C95.Ring

private theorem drop_zero {m : ℕ} {c : ℝ} (h : SequenceBoundAt (m + 1) c) :
    SequenceBoundAt m c := by
  intro u v hu hv hcap
  let u' : Fin (m + 1) → ℝ := Fin.cases 0 u
  let v' : Fin (m + 1) → ℝ := Fin.cases 0 v
  have hu' : ∀ i, 0 ≤ u' i := by
    intro i
    cases i using Fin.cases
    · simp [u']
    · simpa [u'] using hu _
  have hv' : ∀ i, 0 ≤ v' i := by
    intro i
    cases i using Fin.cases
    · simp [v']
    · simpa [v'] using hv _
  have cap' : ∀ i, u' i + v' i ≤ 1 := by
    intro i
    cases i using Fin.cases
    · simp [u', v']
    · simpa [u', v'] using hcap _
  obtain ⟨z, legal, bound⟩ := h u' v' hu' hv' cap'
  have hz : z 0 = 0 := by simpa [u', v'] using legal 0
  refine ⟨fun i => z i.succ, ?_, ?_⟩
  · intro i
    simpa [u', v'] using legal i.succ
  · intro k
    simpa only [Finset.sum_filter, Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero,
      Nat.succ_lt_succ_iff, Nat.succ_le_succ_iff, hz, ite_self, zero_add] using bound k.succ

/-- A bound at one length implies the same bound at each smaller length,
including the empty sequence. -/
theorem SequenceBoundAt.shorten {m n : ℕ} {c : ℝ}
    (h : SequenceBoundAt n c) (hm : m ≤ n) : SequenceBoundAt m c := by
  induction n, hm using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih (drop_zero h)

end C95.Ring
