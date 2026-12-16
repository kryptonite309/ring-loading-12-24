import C95

open C95.Ring

/-- Restatement without the named network predicates. -/
example (c : ℝ) :
    (∀ {m : ℕ} (s t : Fin m → Fin 14) (u v : Fin m → ℝ) (D F : ℝ),
      0 ≤ D → (∀ i, s i < t i) → (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
      (∀ i, u i + v i ≤ D) → (∀ e, load s t u v e ≤ F) →
      ∃ a b : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
        (∀ i, a i + b i = u i + v i) ∧ (∀ i, a i = 0 ∨ b i = 0) ∧
        ∀ e, load s t a b e ≤ F + c * D) ↔ 19 / 18 ≤ c :=
  (peak_boundary c).2

example {m : ℕ} (s t : Fin m → Fin 13) (u v : Fin m → ℝ) (D : ℝ)
    (hd : 0 ≤ D) (hst : ∀ i, s i < t i) (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, 0 ≤ v i) (hcap : ∀ i, u i + v i ≤ D) :
    ∃ a b : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (∀ i, a i + b i = u i + v i) ∧ (∀ i, a i = 0 ∨ b i = 0) ∧
      ∀ e, load s t a b e ≤ load s t u v e + D := by
  simpa only [one_mul] using
    (edges_through_thirteen le_rfl s t u v D hd hst hu hv hcap)

#print axioms C95.Ring.Lower.Tree.sound
#print axioms C95.Ring.Lower.Tree.tally_sound
#print axioms C95.Ring.Lower.Signed.reject_sound
#print axioms C95.Ring.Lower.Signed.real_lower
#print axioms C95.Ring.Lower.normalized_flows
#print axioms C95.Ring.Lower.Graph24.split_normalization
#print axioms C95.Ring.Lower.Graph24.every_signing
#print axioms C95.Ring.Lower.Graph24.integral_minimum
#print axioms C95.Ring.Lower.Graph24.fractional_minimum
#print axioms C95.Ring.Lower.Graph24.uniform
#print axioms C95.Ring.Lower.Graph24.achieved
#print axioms C95.Ring.Lower.Graph24.maximum
#print axioms C95.Ring.Lower.realization24
#print axioms C95.Ring.Lower.rounding_lower_bound
#print axioms C95.Ring.Lower.sequence_lower_bound
#print axioms C95.Ring.Lower.both_lower_bounds
#print axioms C95.Ring.Lower.Graph14.every_choice
#print axioms C95.Ring.Lower.Graph14.valid
#print axioms C95.Ring.Lower.Graph14.fractional
#print axioms C95.Ring.Lower.Graph14.tight_pair
#print axioms C95.Ring.Lower.Graph14.witness
#print axioms C95.Ring.Lower.Graph14.recorded
#print axioms C95.Ring.Lower.Graph14.aligned
#print axioms C95.Ring.Lower.Graph14.denied
#print axioms C95.Ring.Lower.Graph14.attained
#print axioms C95.Ring.Lower.Graph14.sequence
#print axioms C95.Ring.Lower.Graph14.exact_peaks
#print axioms C95.Ring.Lower.Graph14.optimal_count
#print axioms C95.Ring.Lower.Graph14.gap
#print axioms C95.Ring.Lower.Graph16.every_choice
#print axioms C95.Ring.Lower.Graph16.valid
#print axioms C95.Ring.Lower.Graph16.fractional
#print axioms C95.Ring.Lower.Graph16.tight_pair
#print axioms C95.Ring.Lower.Graph16.witness
#print axioms C95.Ring.Lower.Graph16.recorded
#print axioms C95.Ring.Lower.Graph16.aligned
#print axioms C95.Ring.Lower.Graph16.denied
#print axioms C95.Ring.Lower.Graph16.attained
#print axioms C95.Ring.Lower.Graph16.sequence
#print axioms C95.Ring.Lower.Graph16.exact_peaks
#print axioms C95.Ring.Lower.Graph16.optimal_count
#print axioms C95.Ring.Lower.Graph16.gap
#print axioms C95.Ring.Lower.Graph24.every_choice
#print axioms C95.Ring.Lower.Graph24.valid
#print axioms C95.Ring.Lower.Graph24.fractional
#print axioms C95.Ring.Lower.Graph24.tight_pair
#print axioms C95.Ring.Lower.Graph24.witness
#print axioms C95.Ring.Lower.Graph24.recorded
#print axioms C95.Ring.Lower.Graph24.aligned
#print axioms C95.Ring.Lower.Graph24.denied
#print axioms C95.Ring.Lower.Graph24.attained
#print axioms C95.Ring.Lower.Graph24.sequence
#print axioms C95.Ring.Lower.Graph24.exact_peaks
#print axioms C95.Ring.Lower.Graph24.optimal_count
#print axioms C95.Ring.Lower.Graph24.gap
#print axioms C95.Cert.normalize
#print axioms C95.Cert.bad_turn
#print axioms C95.Cert.cover
#print axioms C95.Cert.Test.single
#print axioms C95.Cert.Test.several
#print axioms C95.Cert.sequence_of_test
#print axioms C95.Cert.Size6.instantiate
#print axioms C95.Cert.Size6.impossible
#print axioms C95.Cert.Size7.instantiate
#print axioms C95.Cert.Size7.impossible
#print axioms C95.Cert.sequenceSix
#print axioms C95.Cert.sequenceSeven
#print axioms C95.Ring.roundRouting
#print axioms C95.Ring.roundRoutingOfLength
#print axioms C95.Ring.SequenceBoundAt.shorten
#print axioms C95.Ring.SequenceBoundAt.edges
#print axioms C95.Ring.EdgeBoundAt.peak
#print axioms C95.Ring.PeakBoundAt.shorten
#print axioms C95.Ring.PeakBoundAt.lower
#print axioms C95.Ring.PeakBoundAt.unit
#print axioms C95.Ring.PeakBoundAt.fourteen
#print axioms C95.Ring.PeakBoundAt.sixteen
#print axioms C95.Ring.PeakBoundAt.twentyFour
#print axioms C95.Ring.edges_through_thirteen
#print axioms C95.Ring.edges_through_fifteen
#print axioms C95.Ring.peak_four_to_thirteen
#print axioms C95.Ring.peak_fourteen_to_fifteen
#print axioms C95.Ring.sequence_six_iff
#print axioms C95.Ring.sequence_seven_iff
#print axioms C95.Ring.peak_boundary
#print axioms C95.Ring.edge_boundary
