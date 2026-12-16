module

public import C95.FiniteNetwork
public import C95.Finite6
public import C95.Finite7

/-!
# The six- and seven-coordinate bounds on cycles

The number of demands is arbitrary. The upper estimates hold for every
given fractional routing, including those with zero entries or coincident
demand endpoints. For the lower estimates, a peak guarantee alone suffices.
-/

@[expose] public section
noncomputable section
namespace C95.Ring

variable {n : ℕ} {c : ℝ}

theorem edges_through_thirteen (hn : n ≤ 13) : EdgeBoundAt n 1 :=
  SequenceBoundAt.edges Cert.sequenceSix (by omega)

theorem edges_through_fifteen (hn : n ≤ 15) : EdgeBoundAt n (19 / 18) :=
  SequenceBoundAt.edges Cert.sequenceSeven (by omega)

theorem peak_four_to_thirteen (lo : 4 ≤ n) (hi : n ≤ 13) :
    PeakBoundAt n c ↔ 1 ≤ c := by
  refine ⟨fun h => h.unit lo, fun hc => ?_⟩
  exact EdgeBoundAt.peak (SequenceBoundAt.edges (Cert.sequenceSix.raise hc) (by omega))

theorem peak_fourteen_to_fifteen (lo : 14 ≤ n) (hi : n ≤ 15) :
    PeakBoundAt n c ↔ 19 / 18 ≤ c := by
  refine ⟨fun h => h.fourteen lo, fun hc => ?_⟩
  exact EdgeBoundAt.peak (SequenceBoundAt.edges (Cert.sequenceSeven.raise hc) (by omega))

theorem sequence_six_iff : SequenceBoundAt 6 c ↔ 1 ≤ c := by
  refine ⟨fun h => ?_, Cert.sequenceSix.raise⟩
  exact (peak_four_to_thirteen (n := 13) (by decide) le_rfl).mp
    (EdgeBoundAt.peak (h.edges (by decide)))

theorem sequence_seven_iff : SequenceBoundAt 7 c ↔ 19 / 18 ≤ c := by
  refine ⟨fun h => ?_, Cert.sequenceSeven.raise⟩
  exact (peak_fourteen_to_fifteen (n := 14) le_rfl (by decide)).mp
    (EdgeBoundAt.peak (h.edges (by decide)))

/-- The sharp threshold for exceeding one is fourteen vertices. -/
theorem peak_boundary (c : ℝ) :
    (PeakBoundAt 13 c ↔ 1 ≤ c) ∧ (PeakBoundAt 14 c ↔ 19 / 18 ≤ c) :=
  ⟨peak_four_to_thirteen (by decide) le_rfl,
   peak_fourteen_to_fifteen le_rfl (by decide)⟩

theorem edge_boundary (c : ℝ) :
    (EdgeBoundAt 13 c ↔ 1 ≤ c) ∧ (EdgeBoundAt 14 c ↔ 19 / 18 ≤ c) := by
  constructor
  · exact ⟨fun h => (peak_boundary c).1.mp h.peak,
      fun hc => SequenceBoundAt.edges (Cert.sequenceSix.raise hc) (by decide)⟩
  · exact ⟨fun h => (peak_boundary c).2.mp h.peak,
      fun hc => SequenceBoundAt.edges (Cert.sequenceSeven.raise hc) (by decide)⟩

end C95.Ring
