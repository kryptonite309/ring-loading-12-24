module

public import C95.Routing

/-!
A finite certificate for one prescribed list of signed steps.
For integer steps the discrepancy at the empty cut is an integer p.
At each row the discrepancy changes by twice the selected step, and the
last discrepancy is -p. The certificate tests only starts inside the
target open interval and discards a branch as soon as it reaches the target.
-/
@[expose] public section
namespace C95.Ring.Lower.Signed

abbrev Pairs := List (ℕ × ℕ)

/-- Each row permits the positive second entry or the negative first one. -/
def Allowed (r : Pairs) (z : Fin r.length → ℤ) : Prop :=
  ∀ i, z i = ((r.get i).2 : ℤ) ∨ z i = -((r.get i).1 : ℤ)

def prefixSum {m : ℕ} (z : Fin m → ℤ) (k : Fin (m+1)) : ℤ :=
  ∑ i, if i.val < k.val then z i else 0

theorem prefix_zero {m : ℕ} (z : Fin m → ℤ) : prefixSum z 0 = 0 := by
  simp [prefixSum]

theorem prefix_succ {m : ℕ} (z : Fin (m+1) → ℤ) (k : Fin (m+1)) :
    prefixSum z k.succ = z 0 + prefixSum (fun i : Fin m => z i.succ) k := by
  rw [prefixSum, Fin.sum_univ_succ, prefixSum]
  simp

def reject (B : ℕ) (goal : ℤ) : Pairs → ℤ → Bool
  | [], p => decide ((B : ℤ) ≤ |p| ∨ p ≠ goal)
  | (a,b)::r, p =>
      decide ((B : ℤ) ≤ |p|) ||
        (reject B goal r (p + 2 * (b : ℤ)) &&
         reject B goal r (p - 2 * (a : ℤ)))

theorem reject_sound {B : ℕ} {goal p : ℤ} (r : Pairs)
    (ok : reject B goal r p = true)
    (z : Fin r.length → ℤ) (hz : Allowed r z)
    (last : p + 2 * (∑ i, z i) = goal) :
    ∃ k, (B : ℤ) ≤ |p + 2 * prefixSum z k| := by
  induction r generalizing p with
  | nil =>
    have h : p = goal := by simpa using last
    rw [reject, decide_eq_true_eq] at ok
    exact ⟨0, by simpa only [prefix_zero, mul_zero, add_zero] using ok.resolve_right (not_not.mpr h)⟩
  | cons ab r ih =>
    obtain ⟨a,b⟩ := ab
    rw [reject, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at ok
    rcases ok with ok | ⟨u,v⟩
    · exact ⟨0, by simpa only [prefix_zero, mul_zero, add_zero] using ok⟩
    let y := fun i : Fin r.length => z i.succ
    have hy : Allowed r y := fun i => hz i.succ
    have first : z 0 = (b : ℤ) ∨ z 0 = -(a : ℤ) := hz 0
    have checked : reject B goal r (p + 2 * z 0) = true := by
      rcases first with h | h
      · rwa [h]
      · rwa [h, mul_neg, ← sub_eq_add_neg]
    have tail : p + 2 * z 0 + 2 * (∑ i, y i) = goal := by
      have h : (∑ i, z i) = z 0 + ∑ i, y i :=
        Fin.sum_univ_succ (n:=r.length) z
      linarith only [last,h]
    obtain ⟨k,h⟩ := ih checked y hy tail
    refine ⟨k.succ, ?_⟩
    have e : prefixSum z k.succ = z 0 + prefixSum y k :=
      prefix_succ (m:=r.length) z k
    rw [e, mul_add, ← add_assoc]
    exact h

abbrev Checked (B : ℕ) (r : Pairs) : Prop :=
  ∀ j : Fin (2 * B - 1),
    let p : ℤ := (j.val : ℤ) + 1 - (B : ℤ)
    reject B (-p) r p = true

theorem integer_lower {B : ℕ} {r : Pairs} (h : Checked B r)
    (z : Fin r.length → ℤ) (hz : Allowed r z) :
    ∃ k, (B : ℤ) ≤ |-(∑ i, z i) + 2 * prefixSum z k| := by
  let p := -(∑ i, z i)
  by_cases high : (B : ℤ) ≤ |p|
  · exact ⟨0, by simpa only [prefix_zero, mul_zero, add_zero] using high⟩
  have mid := abs_lt.mp (lt_of_not_ge high)
  let j : Fin (2 * B - 1) := ⟨(p + B - 1).toNat, by omega⟩
  have hidx : (j.val : ℤ) + 1 - (B : ℤ) = p := by unfold j; simp; omega
  have ok := h j
  dsimp only at ok
  rw [hidx] at ok
  exact reject_sound r ok z hz (by unfold p; ring)

def select (r : Pairs) (bits : Fin r.length → Bool) (i : Fin r.length) : ℤ :=
  if bits i then -((r.get i).1 : ℤ) else ((r.get i).2 : ℤ)

abbrev Fits (B : ℕ) (r : Pairs) (bits : Fin r.length → Bool) : Prop :=
  ∀ k, |-(∑ i, select r bits i) + 2 * prefixSum (select r bits) k| ≤ (B : ℤ)

noncomputable section
def cut {m : ℕ} (z : Fin m → ℝ) (k : Fin (m+1)) : ℝ :=
  (∑ i : Fin m with i.val < k.val, z i) - (∑ i : Fin m with k.val ≤ i.val, z i)

def u (r : Pairs) (t : ℝ) (i : Fin r.length) : ℝ := (r.get i).1 / t
def v (r : Pairs) (t : ℝ) (i : Fin r.length) : ℝ := (r.get i).2 / t

def Legal (r : Pairs) (t : ℝ) (z : Fin r.length → ℝ) : Prop :=
  ∀ i, z i = v r t i ∨ z i = -u r t i

theorem scale_cut {m : ℕ} {t : ℝ} (h : 0 < t)
    {z : Fin m → ℝ} {w : Fin m → ℤ} (hw : ∀ i, t * z i = (w i : ℝ)) (k : Fin (m+1)) :
    |cut z k| = ((|-(∑ i, w i) + 2 * prefixSum w k| : ℤ) : ℝ) / t := by
  have a : t * cut z k = ((-(∑ i, w i) + 2 * prefixSum w k : ℤ) : ℝ) := by
    rw [cut, mul_sub, Finset.mul_sum, Finset.mul_sum]
    simp_rw [hw]
    rw [prefixSum, ← Finset.sum_filter, Int.cast_add, Int.cast_neg, Int.cast_mul,
        Int.cast_ofNat, Int.cast_sum, Int.cast_sum]
    have b := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin m => i.val < k.val) (fun i => (w i:ℝ))
    simp only [not_lt] at b
    linarith only [b]
  rw [Int.cast_abs, ← a, abs_mul, abs_of_pos h, mul_div_cancel_left₀ _ h.ne']

theorem real_lower {B : ℕ} {r : Pairs} {t : ℝ} (ht : 0 < t) (h : Checked B r)
    (z : Fin r.length → ℝ) (hz : Legal r t z) :
    ∃ k, (B:ℝ) / t ≤ |cut z k| := by
  classical
  let w := fun i => if z i = v r t i then ((r.get i).2 : ℤ) else -((r.get i).1 : ℤ)
  have sel : Allowed r w := by
    intro i
    unfold w
    split
    · exact .inl rfl
    · exact .inr rfl
  have hw (i) : t * z i = (w i : ℝ) := by
    unfold w
    split
    next e => rw [e, v, mul_div_cancel₀ _ ht.ne', Int.cast_natCast]
    next e =>
      rw [(hz i).resolve_left e,u,mul_neg,mul_div_cancel₀ _ ht.ne',
          Int.cast_neg,Int.cast_natCast]
  obtain ⟨k,hk⟩ := integer_lower h w sel
  refine ⟨k,?_⟩
  rw [scale_cut ht hw, div_le_div_iff_of_pos_right ht]
  exact_mod_cast hk

theorem real_upper {B : ℕ} {r : Pairs} {t : ℝ} (ht : 0 < t)
    {bits : Fin r.length → Bool} (h : Fits B r bits) :
    ∃ z, Legal r t z ∧ ∀ k, |cut z k| ≤ (B:ℝ)/t := by
  let z := fun i => (select r bits i : ℝ) / t
  refine ⟨z, ?_, ?_⟩
  · intro i
    unfold z select
    cases bits i
    · exact .inl (by simp only [Bool.false_eq_true, ite_false, Int.cast_natCast, v])
    · exact .inr (by simp only [ite_true, Int.cast_neg, Int.cast_natCast, neg_div, u])
  · intro k
    have eq (i) : t * z i = (select r bits i : ℝ) := mul_div_cancel₀ _ ht.ne'
    rw [scale_cut ht eq, div_le_div_iff_of_pos_right ht]
    exact_mod_cast h k

structure Optimal (r : Pairs) (t score : ℝ) : Prop where
  nonneg_u : ∀ i, 0 ≤ u r t i
  nonneg_v : ∀ i, 0 ≤ v r t i
  unit : ∀ i, u r t i + v r t i ≤ 1
  lower : ∀ z, Legal r t z → ∃ k, score ≤ |cut z k|
  upper : ∃ z, Legal r t z ∧ ∀ k, |cut z k| ≤ score

theorem optimal_of_checks {r : Pairs} {B T : ℕ} {b : Fin r.length → Bool}
    (ht : 0 < T) (bound : ∀ i : Fin r.length, (r.get i).1 + (r.get i).2 ≤ T)
    (lo : Checked B r) (hi : Fits B r b) : Optimal r T ((B:ℝ)/T) := by
  have pos : 0 < (T:ℝ) := Nat.cast_pos.mpr ht
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) pos.le,
          fun i => div_nonneg (Nat.cast_nonneg _) pos.le, ?_,
          real_lower pos lo, real_upper pos hi⟩
  intro i
  rw [u,v,← add_div,div_le_iff₀ pos,one_mul]
  exact_mod_cast bound i

theorem Optimal.implies {r : Pairs} {t score c : ℝ} (h : Optimal r t score)
    (upper : C95.Ring.SequenceBound c) : score ≤ c := by
  obtain ⟨z,hz,hc⟩ := upper r.length (u r t) (v r t) h.nonneg_u h.nonneg_v h.unit
  obtain ⟨k,hk⟩ := h.lower z hz
  exact hk.trans (hc k)

end
end C95.Ring.Lower.Signed
