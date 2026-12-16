module

public import C95.Graph14
public import C95.Graph16
public import C95.Graph24
public import C95.RealLoads

/-! Exact real routing optima and the resulting lower bound. -/
@[expose] public section
noncomputable section
namespace C95.Ring.Lower

namespace Graph14
theorem exact_peaks : Optima rows chosen 9 (67/2) 43 := by
  simpa only [Nat.cast_ofNat] using
    optima_of_checks rows valid chosen fractional tight_pair witness every_choice

theorem gap : ((43:ℝ) - 67/2) / 9 = 19/18 := by norm_num
end Graph14

namespace Graph16
theorem exact_peaks : Optima rows chosen 5 (39/2) 25 := by
  simpa only [Nat.cast_ofNat] using
    optima_of_checks rows valid chosen fractional tight_pair witness every_choice

theorem gap : ((25:ℝ) - 39/2) / 5 = 11/10 := by norm_num
end Graph16

namespace Graph24
theorem exact_peaks : Optima rows chosen 8 50 59 := by
  have h := optima_of_checks rows valid chosen fractional tight_pair witness every_choice
  norm_num at h
  exact h

theorem gap : ((59:ℝ) - 50) / 8 = 9/8 := by norm_num

theorem integral_minimum (x y : Fin 21 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hw : ∀ i, x i + y i = U rows i + V rows i) (hp : ∀ i, x i = 0 ∨ y i = 0) :
    ∃ e : Fin 24, 59 ≤ load (src rows) (dst rows) x y e :=
  exact_peaks.integral_min x y
    ⟨⟨hx,hy,fun i => (hw i).trans (exact_peaks.split.2.2 i)⟩,hp⟩

theorem fractional_minimum (x y : Fin 21 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hw : ∀ i, x i + y i = U rows i + V rows i) :
    ∃ e : Fin 24, 50 ≤ load (src rows) (dst rows) x y e :=
  exact_peaks.fractional_min x y ⟨hx,hy,fun i => (hw i).trans (exact_peaks.split.2.2 i)⟩

theorem uniform : ∀ e : Fin 24, load (src rows) (dst rows) (U rows) (V rows) e = 50 :=
  exact_peaks.flat

theorem achieved :
    ∀ e : Fin 24, load (src rows) (dst rows) (left rows chosen) (right rows chosen) e ≤ 59 :=
  exact_peaks.integral_max

theorem maximum :
    (∀ i : Fin 21, U rows i + V rows i ≤ 8) ∧ (∃ i : Fin 21, U rows i + V rows i = 8) := by
  obtain ⟨i,eq⟩ := exact_peaks.maximum
  exact ⟨fun j => (exact_peaks.split.2.2 j).trans_le (exact_peaks.cap j),
    i, (exact_peaks.split.2.2 i).trans eq⟩
end Graph24

/-- Any universal edgewise rounding constant is at least nine eighths. -/
theorem rounding_lower_bound {c : ℝ} (hr : Rounds c) : 9 / 8 ≤ c := by
  linarith only [Graph24.exact_peaks.implies hr]

end C95.Ring.Lower
