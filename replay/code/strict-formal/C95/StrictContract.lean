module

public import C95.StrictOpen

/-!
# Quantitative contraction

A short bound B permits deletion of any entry with one side at most δ.
It also permits contraction of a consecutive pair with total width at
most 1 + 2δ, using the two sums of sides minus δ. The lifted steps have
the same sign, so their intervening cut is between the exterior cuts.
-/

@[expose] public section
noncomputable section
namespace C95.Cert.Strict

variable {n m : ℕ} {B δ : ℝ}

private def put (a : ℝ) (z : Fin m → ℝ) : Fin (m+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) a z

private def tail (z : Fin (m+1) → ℝ) (j : Fin m) : ℝ := z j.succ

@[simp] private theorem put_zero (a : ℝ) (z : Fin m → ℝ) :
    put a z 0 = a := by simp [put]

@[simp] private theorem put_succ (a : ℝ) (z : Fin m → ℝ) (i : Fin m) :
    put a z i.succ = z i := by simp [put]

private theorem put_tail (z : Fin (m+1) → ℝ) : put (z 0) (tail z) = z := by
  funext i
  cases i using Fin.cases <;> simp [tail]

private def bal (z : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin m, if i.val < k then z i else -z i

private theorem bal_eq (z : Fin m → ℝ) (k : ℕ) :
    bal z k = (∑ i : Fin m with i.val < k, z i) - (∑ i : Fin m with k ≤ i.val, z i) := by
  unfold bal
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < k
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h]

private theorem begin_bal (a : ℝ) (z : Fin m → ℝ) :
    bal (put a z) 0 = -a + bal z 0 := by
  unfold bal
  rw [Fin.sum_univ_succ]
  simp

private theorem after_bal (a : ℝ) (z : Fin m → ℝ) (k : ℕ) :
    bal (put a z) (k+1) = a + bal z k := by
  unfold bal
  rw [Fin.sum_univ_succ]
  simp

private def Fits (z : Fin m → ℝ) (B : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ m → |bal z k| ≤ B

private def Legal (z u v : Fin m → ℝ) : Prop :=
  ∀ i, z i = v i ∨ z i = -u i

private theorem use_bound (h : Ring.SequenceBoundAt m B) {u v : Fin m → ℝ}
    (a : ∀ i, 0 ≤ u i) (b : ∀ i, 0 ≤ v i) (cap : ∀ i, u i+v i ≤ 1) :
    ∃ z, Legal z u v ∧ Fits z B := by
  obtain ⟨z,hz,ok⟩ := h u v a b cap
  refine ⟨z,hz,fun k hk => ?_⟩
  rw [bal_eq]
  exact ok ⟨k,by omega⟩

private theorem impossible {u v z : Fin m → ℝ} (h : Hard B u v) (a : Legal z u v)
    (b : Fits z B) : False := by
  obtain ⟨k,hk⟩ := h z a
  rw [← bal_eq] at hk
  exact (not_lt.mpr (b k.val (by omega))) hk

private theorem insert_one {z : Fin m → ℝ} (ok : Fits z B) {a : ℝ} (ha : |a| ≤ δ) :
    Fits (put a z) (B+δ) := by
  have ab := abs_le.mp ha
  intro k hk
  cases k with
  | zero =>
    rw [begin_bal,abs_le]
    have h := abs_le.mp (ok 0 (by omega))
    constructor <;> linarith
  | succ j =>
    rw [after_bal,abs_le]
    have h := abs_le.mp (ok j (by omega))
    constructor <;> linarith

private theorem insert_same {z : Fin (n+1) → ℝ} (ok : Fits z B) {a b : ℝ}
    (same : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0))
    (near : |a+b-z 0| ≤ δ) :
    Fits (put a (put b (tail z))) (B+δ) := by
  have close := abs_le.mp near
  have h0 := ok 0 (by omega)
  have h1 := ok 1 (by omega)
  rw [← put_tail z, begin_bal,abs_le] at h0
  rw [← put_tail z, after_bal _ _ 0,abs_le] at h1
  intro k hk
  match k with
  | 0 =>
    rw [begin_bal,begin_bal,abs_le]
    constructor <;> linarith
  | 1 =>
    rw [after_bal _ _ 0,begin_bal,abs_le]
    rcases same with h | h <;> constructor <;> linarith
  | j+2 =>
    have h := ok (j+1) (by omega)
    rw [← put_tail z,after_bal,abs_le] at h
    rw [after_bal,after_bal,abs_le]
    constructor <;> linarith

private theorem large_first {u v : Fin (n+2) → ℝ}
    (short : Ring.SequenceBoundAt (n+1) B)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (cap : ∀ i, u i+v i ≤ 1)
    (bad : Hard (B+δ) u v) :
    δ < u 0 ∧ δ < v 0 := by
  obtain ⟨z,hz,ok⟩ := use_bound short (u := tail u) (v := tail v)
    (fun i => hu _) (fun i => hv _) (fun i => cap _)
  have gt (a : ℝ) (ha : a = v 0 ∨ a = -u 0) : δ < |a| := by
    by_contra! small
    refine impossible bad ?_ (insert_one ok small)
    intro i
    cases i using Fin.cases with
    | zero => simpa using ha
    | succ j => simpa [tail] using hz j
  constructor
  · simpa [abs_of_nonneg (hu 0)] using gt (-u 0) (Or.inr rfl)
  · simpa [abs_of_nonneg (hv 0)] using gt (v 0) (Or.inl rfl)

private theorem neighbors_front {u v : Fin (n+2) → ℝ}
    (short : Ring.SequenceBoundAt (n+1) B) (δ0 : 0 ≤ δ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (cap : ∀ i, u i+v i ≤ 1)
    (bad : Hard (B+δ) u v) :
    1+2*δ < (u 0 + v 0) + (u (Fin.succ 0) + v (Fin.succ 0)) := by
  by_contra! small
  obtain ⟨a,b⟩ := large_first short hu hv cap bad
  let i : Fin (n+2) := Fin.succ 0
  let U := put (u 0 + u i - δ) (tail (tail u))
  let V := put (v 0 + v i - δ) (tail (tail v))
  have ulo (j) : 0 ≤ U j := by
    cases j using Fin.cases
    · simp only [U,put_zero]
      linarith [hu i]
    · simp only [U,put_succ,tail]
      apply hu
  have vlo (j) : 0 ≤ V j := by
    cases j using Fin.cases
    · simp only [V,put_zero]
      linarith [hv i]
    · simp only [V,put_succ,tail]
      apply hv
  have sumlo (j) : U j + V j ≤ 1 := by
    cases j using Fin.cases
    · simp only [U,V,put_zero,i]
      linarith
    · simp only [U,V,put_succ,tail]
      apply cap
  obtain ⟨z,hz,ok⟩ := use_bound short ulo vlo sumlo
  have expand (p q : ℝ) (p0 : p = v 0 ∨ p = -u 0) (q0 : q = v i ∨ q = -u i)
      (same : (0 ≤ p ∧ 0 ≤ q) ∨ (p ≤ 0 ∧ q ≤ 0)) (near : |p+q-z 0| ≤ δ) : False := by
    refine impossible bad ?_ (insert_same ok same near)
    intro k
    cases k using Fin.cases with
    | zero => simpa using p0
    | succ j =>
      cases j using Fin.cases with
      | zero => rw [put_succ,put_zero]; exact q0
      | succ k => simpa [tail,U,V] using hz k.succ
  rcases hz 0 with choice | choice
  · refine expand (v 0) (v i) (Or.inl rfl) (Or.inl rfl) (Or.inl ⟨hv _,hv _⟩) ?_
    simp only [V,put_zero] at choice
    rw [abs_le]
    constructor <;> linarith
  · refine expand (-u 0) (-u i) (Or.inr rfl) (Or.inr rfl)
      (Or.inr ⟨neg_nonpos.mpr (hu _),neg_nonpos.mpr (hu _)⟩) ?_
    simp only [U,put_zero] at choice
    rw [abs_le]
    constructor <;> linarith

/-- No side can be small and no adjacent pair of widths can be too
short. No normalization or generic position is needed for contraction. -/
theorem contraction {u v : Fin (n+2) → ℝ}
    (short : Ring.SequenceBoundAt (n+1) B) (δ0 : 0 ≤ δ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (cap : ∀ i, u i+v i ≤ 1)
    (bad : Hard (B+δ) u v) (a b : Fin (n+2))
    (adj : b.val = if a.val+1 < n+2 then a.val+1 else 0) :
    δ < u a ∧ δ < v a ∧ 1+2*δ < u a+v a+(u b+v b) := by
  obtain ⟨x,y,l,r,s,h,ex,ey,p⟩ := to_front hu hv cap bad a b adj
  have q := large_first short l r s h
  have t := neighbors_front short δ0 l r s h
  rw [p,ex,ey] at t
  rw [ex,ey] at q
  exact ⟨q.1,q.2,t⟩

/-- The extra rows used when a shorter bound is available. -/
def Tight (δ : ℝ) (x : Point (n+2)) : Prop :=
  δ < x.1 0 ∧ ∀ a b : Fin (n+2),
    b.val = (if a.val+1 < n+2 then a.val+1 else 0) →
    1+2*δ < x.1 a+x.2 a+(x.1 b+x.2 b)

/-- Entire reduction to one open root and a strictly largest turn per word. -/
theorem strict_witness (hm : 3 ≤ n+2) (short : Ring.SequenceBoundAt (n+1) B)
    (δ0 : 0 ≤ δ) (bad : ¬ Ring.SequenceBoundAt (n+2) (B+δ)) :
    ∃ x : Point (n+2), Inside hm x ∧ Tight δ x ∧ Wins hm (B+δ) x := by
  obtain ⟨x,hin,bad',top⟩ := open_witness hm bad
  have h0 : 0 < x.1 0 := hin.1
  have lo (i) : 0 ≤ x.1 i := by
    by_cases h : i.val = 0
    · rw [show i = 0 from Fin.ext h]
      exact h0.le
    · exact (h0.trans (hin.2.1 ⟨i,h⟩)).le
  have hi (i) : 0 ≤ x.2 i := (h0.trans (hin.2.2.1 i)).le
  have cap (i) := (hin.2.2.2.1 i).le
  refine ⟨x,hin,⟨(large_first short lo hi cap bad').1,?_⟩,top⟩
  exact fun a b adj => (contraction short δ0 lo hi cap bad' a b adj).2.2

end C95.Cert.Strict
