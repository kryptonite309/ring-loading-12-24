module

public import C95.GraphOptima
public import C95.Diameters
public import C95.Count14
public import C95.Count16
public import C95.Count24

/-! Standalone lower bounds expressed in the shared real cycle model. -/
@[expose] public section
noncomputable section
namespace C95.Ring.Lower

/-- No concrete names or coding conventions are needed to use this theorem.
There are 21 nonzero demands with distinct unordered endpoint pairs. -/
theorem realization24 :
    ∃ (s t : Fin 21 → Fin 24) (u v a b : Fin 21 → ℝ),
      (∀ i, s i < t i) ∧ Function.Injective (fun i => (s i,t i)) ∧
      (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧ (∀ i, 0 < u i + v i) ∧
      (∀ i, u i + v i ≤ 8) ∧ (∃ i, u i + v i = 8) ∧
      (∀ e, load s t u v e = 50) ∧
      (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, a i + b i = u i + v i) ∧
      (∀ i, a i = 0 ∨ b i = 0) ∧ (∀ e, load s t a b e ≤ 59) ∧
      (∀ x y : Fin 21 → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
          (∀ i, x i + y i = u i + v i) → ∃ e, 50 ≤ load s t x y e) ∧
      (∀ x y : Fin 21 → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
          (∀ i, x i + y i = u i + v i) → (∀ i, x i = 0 ∨ y i = 0) →
          ∃ e, 59 ≤ load s t x y e) := by
  have h := Graph24.exact_peaks
  have z := h.integral_witness
  exact ⟨src Graph24.rows, dst Graph24.rows, U Graph24.rows, V Graph24.rows,
    left Graph24.rows Graph24.chosen, right Graph24.rows Graph24.chosen,
    h.ordered, h.distinct, h.split.1, h.split.2.1,
    fun i => (h.positive i).trans_eq (h.split.2.2 i).symm,
    Graph24.maximum.1, Graph24.maximum.2, Graph24.uniform,
    z.1.1, z.1.2.1, fun i => (z.1.2.2 i).trans (h.split.2.2 i).symm,
    z.2, Graph24.achieved, Graph24.fractional_minimum, Graph24.integral_minimum⟩

/-- The sequence and network arguments are independent implications. -/
theorem both_lower_bounds {c : ℝ} (h : SequenceBound c ∨ Rounds c) : 9/8 ≤ c :=
  h.elim sequence_lower_bound rounding_lower_bound

end C95.Ring.Lower
