module

public import C95.Instantiate8
public import C95.Replay8
public import C95.FiniteNetwork

/-! Sharp simultaneous cut bounds at eight positions and sharp routing
    bounds on cycles of orders sixteen and seventeen. -/
@[expose] public section
noncomputable section
namespace C95.Cert

theorem sequenceEight : C95.Ring.SequenceBoundAt 8 (11 / 10) := by
  have result := sequence_of_test (m := 8) (p := 11) (q := 10) (by decide) (by decide)
    (fun _ _ h => Size8.impossible (Size8.instantiate h))
  norm_num at result ⊢
  exact result

end C95.Cert

namespace C95.Ring
variable {n : ℕ} {c : ℝ}

theorem edge_sixteen_to_seventeen (lo : 16 ≤ n) (hi : n ≤ 17) :
    EdgeBoundAt n c ↔ 11 / 10 ≤ c := by
  refine ⟨fun h => PeakBoundAt.sixteen (EdgeBoundAt.peak h) lo, fun hc => ?_⟩
  exact SequenceBoundAt.edges (Cert.sequenceEight.raise hc) (by omega)

theorem peak_sixteen_to_seventeen (lo : 16 ≤ n) (hi : n ≤ 17) :
    PeakBoundAt n c ↔ 11 / 10 ≤ c := by
  exact ⟨fun h => PeakBoundAt.sixteen h lo,
    fun h => EdgeBoundAt.peak ((edge_sixteen_to_seventeen lo hi).mpr h)⟩

theorem sequence_eight_iff : SequenceBoundAt 8 c ↔ 11 / 10 ≤ c := by
  refine ⟨fun h => ?_, Cert.sequenceEight.raise⟩
  exact (edge_sixteen_to_seventeen (n := 16) le_rfl (by decide)).mp (h.edges (by decide))

/-- Direct prefix formulation including the first and last cuts. -/
theorem prefix_eight (u v : Fin 8 → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hcap : ∀ i, u i + v i ≤ 1) :
    ∃ z : Fin 8 → ℝ, (∀ i, z i = -u i ∨ z i = v i) ∧
      ∀ k : Fin 9, |2 * (∑ i : Fin 8 with i.val < k.val, z i) - ∑ i : Fin 8, z i| ≤
          (11 : ℝ) / 10 := by
  obtain ⟨z,h,c⟩ := Cert.sequenceEight u v hu hv hcap
  refine ⟨z, fun i => (h i).symm, ?_⟩
  intro k
  have e := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 8)) (fun (i : Fin 8) => i.val < k.val) z
  simp only [not_lt] at e
  have p := abs_le.mp (c k)
  rw [abs_le]
  constructor <;> linarith

end C95.Ring
