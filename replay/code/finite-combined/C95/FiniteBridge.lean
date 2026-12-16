module

public import C95.FiniteCore
public import C95.FiniteTurns

/-!
# From real signed choices to packed affine rows

The constant comes first. Each input contributes two coordinates in the
order u, v. All coordinates are left in the original real units.
-/
@[expose] public section
noncomputable section
namespace C95.Cert

variable {m d : ℕ}

def coords (u v : Fin m → ℝ) : Fin (2*m + 1) → ℝ :=
  Fin.cases 1 fun i =>
    if h : i.val / 2 < m then
      if i.val % 2 = 0 then u ⟨i.val / 2, h⟩ else v ⟨i.val / 2, h⟩
    else 0

theorem coords_one (u v : Fin m → ℝ) : coords u v 0 = 1 := by simp [coords]

def iu (i : Fin m) : Fin (2*m + 1) := ⟨2*i.val + 1, by omega⟩
def iv (i : Fin m) : Fin (2*m + 1) := ⟨2*i.val + 2, by omega⟩

theorem coords_u (u v : Fin m → ℝ) (i : Fin m) : coords u v (iu i) = u i := by
  have he : iu i = (⟨2*i.val, by omega⟩ : Fin (2*m)).succ := rfl
  rw [he, coords, Fin.cases_succ]
  simp [show 2*i.val / 2 = i.val by omega, show 2*i.val % 2 = 0 by omega]

theorem coords_v (u v : Fin m → ℝ) (i : Fin m) : coords u v (iv i) = v i := by
  have he : iv i = (⟨2*i.val + 1, by omega⟩ : Fin (2*m)).succ := rfl
  rw [he, coords, Fin.cases_succ]
  simp [show (2*i.val+1) / 2 = i.val by omega, show (2*i.val+1) % 2 = 1 by omega]

def formSum : {m : ℕ} → (Fin m → Form) → Form
  | 0, _ => Form.zero
  | _ + 1, f => (f 0).plus (formSum (fun i => f i.succ))

theorem rep_sum {x : Fin d → ℝ} (f : Fin m → Form) (g : Fin m → ℝ)
    (h : ∀ i, Represents x (f i) (g i)) :
    Represents x (formSum f) (∑ i, g i) := by
  induction m with
  | zero => simpa [formSum] using Represents.zero x
  | succ m ih =>
    rw [Fin.sum_univ_succ, formSum]
    exact (h 0).plus (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

def uf (q : ℕ) (i : Fin m) := Form.scale q (Form.atom (iu i).val)
def vf (q : ℕ) (i : Fin m) := Form.scale q (Form.atom (iv i).val)

theorem rep_const (u v : Fin m → ℝ) (q : ℕ) :
    Represents (coords u v) (Form.scale q (Form.atom 0)) (q : ℝ) := by
  simpa [coords_one] using ((Represents.atom (coords u v) 0).scale q)

theorem rep_u (u v : Fin m → ℝ) (q : ℕ) (i : Fin m) :
    Represents (coords u v) (uf q i) (q * u i) := by
  simpa only [coords_u, uf] using ((Represents.atom (coords u v) (iu i)).scale q)

theorem rep_v (u v : Fin m → ℝ) (q : ℕ) (i : Fin m) :
    Represents (coords u v) (vf q i) (q * v i) := by
  simpa only [coords_v, vf] using ((Represents.atom (coords u v) (iv i)).scale q)

def choiceForm (q : ℕ) (w : Fin m → Bool) (i : Fin m) :=
  if w i then vf q i else (uf q i).flip

theorem rep_choice (u v : Fin m → ℝ) (q : ℕ) (w : Fin m → Bool) (i : Fin m) :
    Represents (coords u v) (choiceForm q w i) (q * signed w u v i) := by
  by_cases h : w i = true
  · simpa only [choiceForm, signed, h, ite_true] using rep_v u v q i
  · simpa only [choiceForm, signed, h, Bool.false_eq_true, ite_false, mul_neg] using (rep_u u v q i).flip

def cutForm (q : ℕ) (w : Fin m → Bool) (i : Fin m) :=
  formSum fun j : Fin m =>
    if j.val ≤ i.val then choiceForm q w j else (choiceForm q w j).flip

def peakForm (p q : ℕ) (w : Fin m → Bool) (i : Fin m) :=
  (Form.scale p (Form.atom 0)).minus
    (if w i then cutForm q w i else (cutForm q w i).flip)

theorem rep_peak (u v : Fin m → ℝ) (p q : ℕ) (w : Fin m → Bool) (i : Fin m) :
    Represents (coords u v) (peakForm p q w i) (p - q * peak w u v i) := by
  let g (j : Fin m) := if j.val ≤ i.val then (q : ℝ) * signed w u v j
                       else -((q : ℝ) * signed w u v j)
  have rc : Represents (coords u v) (cutForm q w i) (∑ j, g j) := by
    apply rep_sum
    intro j
    by_cases h : j.val ≤ i.val
    · simpa only [g, h, ite_true] using rep_choice u v q w j
    · simpa only [g, h, ite_false] using (rep_choice u v q w j).flip
  unfold g at rc
  rw [Finset.sum_ite, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← sub_eq_add_neg, ← mul_sub] at rc
  simp only [not_le] at rc
  by_cases h : w i = true
  · simpa only [peakForm, peak, h, ite_true] using (rep_const u v p).minus rc
  · simpa only [peakForm, peak, h, Bool.false_eq_true, ite_false, mul_neg] using (rep_const u v p).minus rc.flip

def word (m a : ℕ) (i : Fin m) := a.testBit i.val

/-- Preconditions after normalization and the turn lemma. The inequalities
describing the real input are weak, including ties at the distinguished entry. -/
structure Test (p q : ℕ) (u v : Fin m → ℝ) : Prop where
  long : 3 ≤ m
  denom : 0 < q
  hu : ∀ i, 0 ≤ u i
  hv : ∀ i, 0 ≤ v i
  cap : ∀ i, u i + v i ≤ 1
  left : ∀ i, u ⟨0, by omega⟩ ≤ u i
  right : ∀ i, u ⟨0, by omega⟩ ≤ v i
  ends : u ⟨m-1, by omega⟩ + v ⟨m-1, by omega⟩ ≤ u ⟨1, by omega⟩ + v ⟨1, by omega⟩
  bad : ∀ w : Fin m → Bool, ∃ i, turn (by omega) w i = true ∧
    (p : ℝ) / q < peak w u v i

namespace Test
variable {p q : ℕ} {u v : Fin m → ℝ} (h : Test p q u v)

theorem nonnegative : 0 ≤ (q : ℝ) := Nat.cast_nonneg _

include h

theorem root0 : Holds (coords u v) ⟨(Form.scale q (Form.atom 0)).flip, false⟩ :=
  Holds.weak (rep_const u v q).flip (neg_nonpos.mpr (by exact_mod_cast h.denom.le))

theorem root1 : Holds (coords u v) ⟨(uf q (⟨0, by have := h.long; omega⟩ : Fin m)).flip, false⟩ :=
  Holds.weak (rep_u u v q _).flip (neg_nonpos.mpr (mul_nonneg nonnegative (h.hu _)))

theorem rootU (i : Fin m) : Holds (coords u v)
    ⟨(uf q (⟨0, by have := h.long; omega⟩ : Fin m)).minus (uf q i), false⟩ :=
  Holds.weak ((rep_u u v q _).minus (rep_u u v q i))
    (sub_nonpos.mpr (mul_le_mul_of_nonneg_left (h.left i) nonnegative))

theorem rootV (i : Fin m) : Holds (coords u v)
    ⟨(uf q (⟨0, by have := h.long; omega⟩ : Fin m)).minus (vf q i), false⟩ :=
  Holds.weak ((rep_u u v q _).minus (rep_v u v q i))
    (sub_nonpos.mpr (mul_le_mul_of_nonneg_left (h.right i) nonnegative))

theorem rootCap (i : Fin m) : Holds (coords u v)
    ⟨((uf q i).plus (vf q i)).minus (Form.scale q (Form.atom 0)), false⟩ := by
  apply Holds.weak (((rep_u u v q i).plus (rep_v u v q i)).minus (rep_const u v q))
  rw [← mul_add]
  exact sub_nonpos.mpr (by simpa using mul_le_mul_of_nonneg_left (h.cap i) (nonnegative (q := q)))

theorem rootEnds :
    let a : Fin m := ⟨m-1, by have := h.long; omega⟩
    let b : Fin m := ⟨1, by have := h.long; omega⟩
    Holds (coords u v)
      ⟨((uf q a).plus (vf q a)).minus ((uf q b).plus (vf q b)), false⟩ := by
  intro a b
  apply Holds.weak (((rep_u u v q a).plus (rep_v u v q a)).minus
    ((rep_u u v q b).plus (rep_v u v q b)))
  rw [← mul_add, ← mul_add]
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left h.ends nonnegative)

theorem threshold (w : Fin m → Bool) :
    ∃ i, turn (by have := h.long; omega) w i = true ∧
      Holds (coords u v) ⟨peakForm p q w i, true⟩ := by
  obtain ⟨i, ti, high⟩ := h.bad w
  refine ⟨i, ti, Holds.strict (rep_peak u v p q w i) ?_⟩
  have hq : 0 < (q : ℝ) := by exact_mod_cast h.denom
  rw [mul_comm]
  exact sub_neg.mpr ((div_lt_iff₀ hq).mp high)

theorem single (w : Fin m → Bool) (i : Fin m)
    (test : ∀ j, turn (by have := h.long; omega) w j = true → j = i) :
    Holds (coords u v) ⟨peakForm p q w i, true⟩ := by
  obtain ⟨j, hj, high⟩ := h.threshold w
  exact test j hj ▸ high

theorem several (w : Fin m → Bool) (positions : List (Fin m))
    (test : ∀ j, turn (by have := h.long; omega) w j = true → j ∈ positions) :
    Alternatives (coords u v) (groups [] (positions.map (peakForm p q w))) := by
  apply cover
  · intro f hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact ⟨_, rep_peak u v p q w i⟩
  · obtain ⟨i, hi, high⟩ := h.threshold w
    exact ⟨_, List.mem_map.mpr ⟨i, test i hi, rfl⟩, high⟩

end Test

/-- Discharging the normalized test on real inputs suffices for the full
signed-sequence bound, including the zero and terminal cuts. -/
theorem sequence_of_test {p q m : ℕ} (hm : 3 ≤ m) (hq : 0 < q)
    (close : ∀ u v : Fin m → ℝ, Test p q u v → False) :
    Ring.SequenceBoundAt m ((p : ℝ) / q) := by
  by_contra bad
  obtain ⟨u, v, hu, hv, cap, left, right, ends, hard⟩ := normalize hm bad
  exact close u v ⟨hm, hq, hu, hv, cap, left, right, ends,
    bad_turn (by omega) hu hv hard⟩

end C95.Cert

