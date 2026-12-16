module

public import C95.StrictCover
public import C95.FiniteNetwork

/-!
# Conditional consequences for the two thresholds

This is the inference around the large tree runs. No term of type
Certified at lengths nine to twelve is constructed in this project.
The length-eight premise is supplied separately by a full replay.
-/

@[expose] public section
noncomputable section
namespace C95.Cert.Strict
open C95.Ring

/-- The three uses of contraction without slack. -/
theorem through_eleven (eight : SequenceBoundAt 8 (11/10))
    (nine : Certified 7 (by decide) (11/10) 0)
    (ten : Certified 8 (by decide) (11/10) 0)
    (eleven : Certified 9 (by decide) (11/10) 0) :
    SequenceBoundAt 11 (11/10) := by
  have h₉ := from_short eight le_rfl (by norm_num) nine
  have h₁₀ := from_short h₉ le_rfl (by norm_num) ten
  exact from_short h₁₀ le_rfl (by norm_num) eleven

/-- This is the first use of positive slack. Multiplication by forty
gives a threshold of 45, a side cutoff of 1 and a neighbor cutoff of 42. -/
theorem through_twelve (eleven : SequenceBoundAt 11 (11/10))
    (twelve : Certified 10 (by decide) (45/40) (1/40)) :
    SequenceBoundAt 12 (9/8) := by
  have h := from_short eleven (by norm_num) (by norm_num) twelve
  rwa [show (9:ℝ)/8=45/40 by norm_num]

/-- The size obstruction requires no upper bound at length twelve. -/
theorem obstruction (e : SequenceBoundAt 11 (11/10)) :
    (∀ m, m < 12 → SequenceBoundAt m (11/10)) ∧
    (∀ n, n < 24 → EdgeBoundAt n (11/10)) ∧
    (∀ c : ℝ, c < 9/8 → ¬ SequenceBoundAt 12 c) ∧
    (∀ c : ℝ, c < 9/8 → ¬ PeakBoundAt 24 c) ∧
    (11:ℝ)/10 < 9/8 := by
  have low (c : ℝ) (hc : c < 9/8) (h : PeakBoundAt 24 c) : False :=
    (not_le.mpr hc) (PeakBoundAt.twentyFour h le_rfl)
  refine ⟨fun m hm => e.shorten (by omega),fun n hn => e.edges (by omega),?_,low,by norm_num⟩
  intro c hc h
  exact low c hc (EdgeBoundAt.peak (h.edges (by decide)))

theorem first_plateau (e : SequenceBoundAt 11 (11/10)) (c : ℝ) :
    (∀ m, 8 ≤ m → m ≤ 11 → (SequenceBoundAt m c ↔ 11/10 ≤ c)) ∧
    (∀ n, 16 ≤ n → n ≤ 23 → (EdgeBoundAt n c ↔ 11/10 ≤ c)) ∧
    (∀ n, 16 ≤ n → n ≤ 23 → (PeakBoundAt n c ↔ 11/10 ≤ c)) := by
  have upper (n : ℕ) (hn : n ≤ 23) (h : 11/10 ≤ c) : EdgeBoundAt n c :=
    SequenceBoundAt.edges (e.raise h) (by omega)
  refine ⟨?_,?_,?_⟩
  · intro m lo hi
    refine ⟨fun h => ?_,fun h => (e.shorten hi).raise h⟩
    exact PeakBoundAt.sixteen (n := 16) (EdgeBoundAt.peak (h.edges (by omega))) le_rfl
  · exact fun n lo hi => ⟨fun h => PeakBoundAt.sixteen (EdgeBoundAt.peak h) lo,upper n hi⟩
  · exact fun n lo hi =>
      ⟨fun h => PeakBoundAt.sixteen h lo,fun h => EdgeBoundAt.peak (upper n hi h)⟩

theorem second_plateau (t : SequenceBoundAt 12 (9/8)) (c : ℝ) :
    (SequenceBoundAt 12 c ↔ 9/8 ≤ c) ∧
    (∀ n, 24 ≤ n → n ≤ 25 → (EdgeBoundAt n c ↔ 9/8 ≤ c)) ∧
    (∀ n, 24 ≤ n → n ≤ 25 → (PeakBoundAt n c ↔ 9/8 ≤ c)) := by
  have upper (n : ℕ) (hn : n ≤ 25) (h : 9/8 ≤ c) : EdgeBoundAt n c :=
    SequenceBoundAt.edges (t.raise h) (by omega)
  refine ⟨⟨fun h => ?_,t.raise⟩,?_,?_⟩
  · exact PeakBoundAt.twentyFour (n := 24) (EdgeBoundAt.peak (h.edges (by decide))) le_rfl
  · exact fun n lo hi => ⟨fun h => PeakBoundAt.twentyFour (EdgeBoundAt.peak h) lo,upper n hi⟩
  · exact fun n lo hi =>
      ⟨fun h => PeakBoundAt.twentyFour h lo,fun h => EdgeBoundAt.peak (upper n hi h)⟩

end C95.Cert.Strict
