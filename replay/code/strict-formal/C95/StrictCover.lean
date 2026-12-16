module

public import C95.StrictContract

/-!
# Soundness of strict covering trees

This file proves a theorem about all finite trees satisfying the stated
premises. Instantiating a large tree is a separate computational task.
The branch quantifier ranges over the actual turns of a chosen word.
-/

@[expose] public section
noncomputable section
namespace C95.Cert.Strict

variable {m k d n : ℕ} {T B δ : ℝ}

/-- An integer row is a strict affine inequality with zero on the right. -/
structure Row (d : ℕ) where
  a : Fin d → ℤ
  b : ℤ

def value (r : Row d) (x : Fin d → ℝ) : ℝ :=
  (∑ j, (r.a j : ℝ)*x j) + (r.b : ℝ)

/-- The conditions used at a leaf, apart from binding the rows
to the corresponding branch: a nonempty support, positive weights,
one zero sum per coordinate and a nonnegative constant sum. -/
structure Dual (r : Fin k → Row d) (w : Fin k → ℤ) : Prop where
  nonempty : 0 < k
  positive : ∀ i, 0 < w i
  cancel : ∀ j, ∑ i, w i * (r i).a j = 0
  constant : 0 ≤ ∑ i, w i * (r i).b

theorem dual_sound {r : Fin k → Row d} {w : Fin k → ℤ} (cert : Dual r w)
    (x : Fin d → ℝ) (h : ∀ i, value (r i) x < 0) : False := by
  have cols (j : Fin d) : ∑ i, (w i:ℝ) * ((r i).a j:ℝ) = 0 := by
    exact_mod_cast cert.cancel j
  have b : 0 ≤ ∑ i, (w i:ℝ) * ((r i).b:ℝ) := by
    exact_mod_cast cert.constant
  have neg : ∑ i, (w i:ℝ) * value (r i) x < 0 := by
    apply Finset.sum_neg
    · exact fun i _ => mul_neg_of_pos_of_neg (by exact_mod_cast cert.positive i) (h i)
    · exact ⟨⟨0,cert.nonempty⟩,Finset.mem_univ _⟩
  have e (j : Fin d) : ∑ i, (w i:ℝ)*(((r i).a j:ℝ)*x j) = 0 := by
    simp only [← mul_assoc,← Finset.sum_mul,cols,zero_mul]
  simp only [value,mul_add,Finset.mul_sum,Finset.sum_add_distrib] at neg
  rw [Finset.sum_comm] at neg
  simp only [e,Finset.sum_const_zero,zero_add] at neg
  exact (not_lt.mpr b) neg

def Enter (hm : 3 ≤ m) (T : ℝ) (x : Point m) : Prop :=
  ∀ (w : Fin m → Bool) (i : Fin m), turn (by omega) w i = true →
    (∀ j, turn (by omega) w j = true → j=i) → T < peak w x.1 x.2 i

def Child (hm : 3 ≤ m) (T : ℝ) (w : Fin m → Bool) (i : Fin m) (x : Point m) : Prop :=
  T < peak w x.1 x.2 i ∧ ∀ j, turn (by omega) w j = true → j ≠ i →
    peak w x.1 x.2 j < peak w x.1 x.2 i

theorem Wins.enter {hm : 3 ≤ m} {x : Point m} (h : Wins hm T x) :
    Enter hm T x := by
  intro w i _ single
  obtain ⟨j,hj,hi,_⟩ := h w
  rwa [single j hj] at hi

/-- Coordinates may be scaled or reordered. The binding must imply
every row used in a leaf, on the entire domain of the current path. -/
inductive Cover (hm : 3 ≤ m) (T : ℝ) : (Point m → Prop) → Prop where
  | leaf {P : Point m → Prop} {d k : ℕ} (r : Fin k → Row d) (w : Fin k → ℤ)
      (coord : Point m → Fin d → ℝ)
      (bind : ∀ x, P x → ∀ i, value (r i) (coord x) < 0)
      (cert : Dual r w) : Cover hm T P
  | branch {P : Point m → Prop} (w : Fin m → Bool)
      (next : ∀ i, turn (by omega) w i = true →
        Cover hm T (fun x => P x ∧ Child hm T w i x)) : Cover hm T P

theorem cover_sound {hm : 3 ≤ m} {P : Point m → Prop} (h : Cover hm T P) :
    ∀ x, P x → Wins hm T x → False := by
  induction h with
  | leaf r w coord bind cert =>
    exact fun x hx _ => dual_sound cert (coord x) (bind x hx)
  | branch w _ ih =>
    intro x hx win
    obtain ⟨i,hi,rest⟩ := win w
    exact ih i hi x ⟨hx,rest⟩ win

/-- No previous length is required for a tree without contraction. -/
theorem from_plain {hm : 3 ≤ m}
    (h : Cover hm T (fun x => Inside hm x ∧ Enter hm T x)) :
    Ring.SequenceBoundAt m T := by
  by_contra bad
  obtain ⟨x,hx,_,hw⟩ := open_witness hm bad
  exact cover_sound h x ⟨hx,hw.enter⟩ hw

def Certified (n : ℕ) (hm : 3 ≤ n+2) (T δ : ℝ) : Prop :=
  Cover hm T (fun x => Inside hm x ∧ Tight δ x ∧ Enter hm T x)

/-- The shorter proof is required exactly when the extra rows are used. -/
theorem from_short {hm : 3 ≤ n+2} (short : Ring.SequenceBoundAt (n+1) B)
    (δ0 : 0 ≤ δ) (step : T = B+δ) (h : Certified n hm T δ) :
    Ring.SequenceBoundAt (n+2) T := by
  subst T
  by_contra bad
  obtain ⟨x,hx,hs,hw⟩ := strict_witness hm short δ0 bad
  exact cover_sound h x ⟨hx,hs,hw.enter⟩ hw

end C95.Cert.Strict
