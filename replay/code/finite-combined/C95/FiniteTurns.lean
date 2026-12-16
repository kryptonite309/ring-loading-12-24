module

public import C95.FiniteNormalize

/-!
# Turning cuts of a signed word

The last sign is compared to the opposite of the first sign. Zero
entries may be assigned either sign.
-/

@[expose] public section
noncomputable section
namespace C95.Cert

variable {m : ℕ}

def signed (w : Fin m → Bool) (u v : Fin m → ℝ) (i : Fin m) : ℝ :=
  if w i then v i else -u i

def turn (hm : 0 < m) (w : Fin m → Bool) (i : Fin m) : Bool :=
  w i != (if hi : i.val + 1 < m then w ⟨i.val + 1, hi⟩ else !(w ⟨0, hm⟩))

def peak (w : Fin m → Bool) (u v : Fin m → ℝ) (i : Fin m) : ℝ :=
  let y := (∑ j : Fin m with j.val ≤ i.val, signed w u v j) -
    (∑ j : Fin m with i.val < j.val, signed w u v j)
  if w i then y else -y

private def walk (z : Fin m → ℝ) (k : ℕ) : ℝ :=
  (∑ j : Fin m with j.val < k, z j) - (∑ j : Fin m with k ≤ j.val, z j)

private theorem walk_ends (z : Fin m → ℝ) : walk z m = -walk z 0 := by
  simp [walk, show ∀ j : Fin m, j.val < m from fun j => j.isLt,
    show ∀ j : Fin m, ¬ m ≤ j.val from fun j => not_le.mpr j.isLt]

private theorem walk_sum (z : Fin m → ℝ) (k : ℕ) :
    walk z k = ∑ j : Fin m, if j.val < k then z j else -z j := by
  unfold walk
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val < k
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

private theorem step (z : Fin m → ℝ) (i : Fin m) :
    walk z (i.val + 1) - walk z i.val = 2 * z i := by
  rw [walk_sum, walk_sum, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin m, if j = i then 2 * z j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp
        ring
      · have hiff : j.val < i.val + 1 ↔ j.val < i.val := by omega
        simp [hiff, hj]
    _ = _ := by simp

private def orient (s : Bool) (x : ℝ) : ℝ := if s then x else -x

private theorem orient_neg (s : Bool) (x : ℝ) : orient (!s) (-x) = orient s x := by
  cases s <;> simp [orient]

variable {u v : Fin m → ℝ} {w : Fin m → Bool} {c : ℝ}

private theorem peak_eq (w : Fin m → Bool) (u v : Fin m → ℝ) (i : Fin m) :
    peak w u v i = orient (w i) (walk (signed w u v) (i.val + 1)) := by
  simp only [peak, orient, walk, Nat.lt_succ_iff, Nat.succ_le_iff]

private theorem along (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (w : Fin m → Bool) (i : Fin m) :
    orient (w i) (walk (signed w u v) i.val) ≤ peak w u v i := by
  rw [peak_eq]
  have h := step (signed w u v) i
  change _ = 2 * (if w i then v i else -u i) at h
  cases hs : w i <;> simp only [hs, orient, Bool.false_eq_true, ite_false, ite_true] at h ⊢
  · linarith [hu i]
  · linarith [hv i]

private theorem against (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (w : Fin m → Bool) (i : Fin m) (s : Bool) (hs : w i ≠ s) :
    orient s (walk (signed w u v) (i.val + 1)) ≤ orient s (walk (signed w u v) i.val) := by
  have h := along hu hv w i
  rw [peak_eq, Bool.eq_not_of_ne hs] at h
  cases s <;> simp [orient] at h ⊢ <;> exact h

/-- If no oriented peak is too high, a violation can only propagate
backward, and each sign it passes must disagree with its direction. -/
private theorem to_start (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (bound : ∀ i, peak w u v i ≤ c) (s : Bool) (k : ℕ) (hk : k ≤ m)
    (bad : c < orient s (walk (signed w u v) k)) :
    c < orient s (walk (signed w u v) 0) ∧ ∀ i : Fin m, i.val < k → w i ≠ s := by
  induction k with
  | zero => exact ⟨bad, fun i hi => by omega⟩
  | succ k ih =>
    let j : Fin m := ⟨k, hk⟩
    have ne : w j ≠ s := by
      intro h
      have hj := bound j
      rw [peak_eq, h] at hj
      exact not_lt.mpr hj bad
    have prev := lt_of_lt_of_le bad (against hu hv w j s ne)
    obtain ⟨h0, hs⟩ := ih (by omega) prev
    refine ⟨h0, ?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · exact hs i h
    · exact (show i = j from Fin.ext h) ▸ ne

private theorem bad_peak (hm : 0 < m) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (bad : Hard c u v) (w : Fin m → Bool) : ∃ i, c < peak w u v i := by
  by_contra! bound
  obtain ⟨k, hk⟩ := bad (signed w u v) (by
    intro i
    unfold signed
    split
    · exact Or.inl rfl
    · exact Or.inr rfl)
  change c < |walk (signed w u v) k.val| at hk
  obtain ⟨s, hs⟩ : ∃ s : Bool, c < orient s (walk (signed w u v) k.val) := by
    rcases lt_abs.mp hk with hp | hn
    · exact ⟨true, hp⟩
    · exact ⟨false, hn⟩
  have h0 := (to_start hu hv bound s k.val (by omega) hs).1
  have h1 : c < orient (!s) (walk (signed w u v) m) := by
    rw [walk_ends, orient_neg]
    exact h0
  obtain ⟨h2, hs'⟩ := to_start hu hv bound (!s) m le_rfl h1
  have h3 : c < orient s (walk (signed w u v) m) := by
    rw [walk_ends, ← Bool.not_not s, orient_neg]
    exact h2
  have hs'' := (to_start hu hv bound s m le_rfl h3).2
  have a := Bool.eq_not_of_ne (hs' ⟨0, hm⟩ hm)
  have b := hs'' ⟨0, hm⟩ hm
  exact b (a.trans (Bool.not_not _))

private theorem to_end (hm : 0 < m)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (same : ∀ i, c < peak w u v i → w i =
      if hi : i.val + 1 < m then w ⟨i.val + 1, hi⟩ else !(w ⟨0, hm⟩))
    (i : Fin m) (hi : c < peak w u v i)
    (n : ℕ) (hin : i.val ≤ n) (hn : n < m) :
    w i = w ⟨n, hn⟩ ∧ c < peak w u v ⟨n, hn⟩ := by
  induction n, hin using Nat.le_induction with
  | base => exact ⟨rfl, hi⟩
  | succ n _ ih =>
    obtain ⟨he, hb⟩ := ih (by omega)
    have h := same _ hb
    rw [dite_eq_left hn] at h
    refine ⟨he.trans h, ?_⟩
    rw [peak_eq, h] at hb
    exact lt_of_lt_of_le hb (along hu hv w ⟨n + 1, hn⟩)

/-- It suffices to test strict violations at the turns of the sign word,
with no assumption that the step at a turn is nonzero. -/
theorem bad_turn (hm : 0 < m) {c : ℝ} {u v : Fin m → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (bad : Hard c u v) (w : Fin m → Bool) :
    ∃ i, turn hm w i = true ∧ c < peak w u v i := by
  by_contra no
  have same (i : Fin m) (h : c < peak w u v i) :
      w i = if hi : i.val + 1 < m then w ⟨i.val + 1, hi⟩ else !(w ⟨0, hm⟩) := by
    by_contra ne
    exact no ⟨i, bne_iff_ne.mpr ne, h⟩
  obtain ⟨i, hi⟩ := bad_peak hm hu hv bad w
  let last : Fin m := ⟨m - 1, by omega⟩
  have hl : c < peak w u v last :=
    (to_end hm hu hv same i hi last.val (by dsimp [last]; omega) last.isLt).2
  have e := same last hl
  have end_val : last.val + 1 = m := by dsimp [last]; omega
  rw [dite_eq_right (show ¬last.val + 1 < m by omega)] at e
  rw [peak_eq, e, end_val, walk_ends, orient_neg] at hl
  have start := lt_of_lt_of_le hl (along hu hv w ⟨0, hm⟩)
  have toLast := (to_end hm hu hv same ⟨0, hm⟩ start last.val (Nat.zero_le _) last.isLt).1
  exact (Bool.not_eq_self _).mp (e.symm.trans toLast.symm)

end C95.Cert
