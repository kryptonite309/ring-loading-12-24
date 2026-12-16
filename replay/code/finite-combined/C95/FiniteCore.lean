module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Small certificates for strict and weak affine inequalities

Coefficient vectors are packed as integers, with the constant in the units
place. A bound on every coefficient makes the final packing test injective.
-/

@[expose] public section
noncomputable section
namespace C95.Cert

def radix : ℕ := 16777216

def pack {d : ℕ} (a : Fin d → ℤ) : ℤ :=
  ∑ i, a i * (radix : ℤ) ^ i.val

def dot {d : ℕ} (x : Fin d → ℝ) (a : Fin d → ℤ) : ℝ :=
  ∑ i, (a i : ℝ) * x i

variable {d : ℕ}

theorem pack_zero (a : Fin d → ℤ) (bound : ∀ i, |a i| < (radix : ℤ))
    (hz : pack a = 0) : ∀ i, a i = 0 := by
  induction d with
  | zero => intro i; exact Fin.elim0 i
  | succ d ih =>
    let b (i : Fin d) := a i.succ
    have eq : a 0 + (radix : ℤ) * pack b = 0 := by
      unfold pack at hz ⊢
      rw [Fin.sum_univ_succ] at hz
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at hz
      rw [Finset.mul_sum]
      convert hz using 2
      apply Finset.sum_congr rfl
      intro i _
      unfold b
      ring
    have hdvd : (radix : ℤ) ∣ a 0 := ⟨-pack b, by linarith⟩
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (bound 0)
    have hb : pack b = 0 := by
      have hrad : (radix : ℤ) ≠ 0 := by decide
      rw [h0, zero_add] at eq
      exact (mul_eq_zero.mp eq).resolve_left hrad
    exact Fin.cases h0 (ih b (fun i => bound i.succ) hb)

/-- The first two entries encode the positive and negative parts of a vector.
The last bounds the absolute value of each coefficient. -/
structure Form where
  pos : ℕ
  neg : ℕ
  cap : ℕ
  deriving DecidableEq, Repr

def Form.zero : Form := ⟨0, 0, 0⟩
def Form.atom (i : ℕ) : Form := ⟨radix ^ i, 0, 1⟩
def Form.plus (a b : Form) : Form := ⟨a.pos + b.pos, a.neg + b.neg, a.cap + b.cap⟩
def Form.flip (a : Form) : Form := ⟨a.neg, a.pos, a.cap⟩
def Form.minus (a b : Form) : Form := a.plus b.flip
def Form.scale (k : ℕ) (a : Form) : Form := ⟨k * a.pos, k * a.neg, k * a.cap⟩

/-- The real evaluation is independent of how the two natural parts are split. -/
def Represents (x : Fin d → ℝ) (r : Form) (y : ℝ) : Prop :=
  ∃ a : Fin d → ℤ, (∀ i, |a i| ≤ (r.cap : ℤ)) ∧
    (r.pos : ℤ) - r.neg = pack a ∧ y = dot x a

namespace Represents
variable {x : Fin d → ℝ} {r s : Form} {y z : ℝ}

theorem zero (x : Fin d → ℝ) : Represents x Form.zero 0 := by
  refine ⟨fun _ => 0, ?_, ?_, ?_⟩ <;> simp [Form.zero, pack, dot]

theorem atom (x : Fin d → ℝ) (i : Fin d) : Represents x (Form.atom i.val) (x i) := by
  refine ⟨fun j => if i = j then 1 else 0, ?_, ?_, ?_⟩
  · intro j
    by_cases eq : i = j <;> simp [eq, Form.atom]
  · simp [pack, Form.atom, ite_mul]
  · simp [dot, ite_mul]

theorem plus (h : Represents x r y) (k : Represents x s z) :
    Represents x (r.plus s) (y + z) := by
  obtain ⟨a, ha, ea, rfl⟩ := h
  obtain ⟨b, hb, eb, rfl⟩ := k
  refine ⟨fun i => a i + b i, ?_, ?_, ?_⟩
  · intro i
    simp only [Form.plus, Nat.cast_add]
    exact le_trans (abs_add_le _ _) (add_le_add (ha i) (hb i))
  · simp only [Form.plus, Nat.cast_add, pack, add_mul, Finset.sum_add_distrib]
    unfold pack at ea eb
    linarith
  · simp only [dot, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem flip (h : Represents x r y) : Represents x r.flip (-y) := by
  obtain ⟨a, ha, ea, rfl⟩ := h
  refine ⟨fun i => -a i, ?_, ?_, ?_⟩
  · intro i
    rw [abs_neg]
    exact ha i
  · simp only [Form.flip, pack, neg_mul, Finset.sum_neg_distrib]
    unfold pack at ea
    linarith
  · simp only [dot, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

theorem minus (h : Represents x r y) (k : Represents x s z) :
    Represents x (r.minus s) (y - z) := by
  rw [sub_eq_add_neg]
  exact h.plus k.flip

theorem scale (k : ℕ) (h : Represents x r y) :
    Represents x (Form.scale k r) (k * y) := by
  obtain ⟨a, ha, ea, rfl⟩ := h
  refine ⟨fun i => (k : ℤ) * a i, ?_, ?_, ?_⟩
  · intro i
    simp only [abs_mul, abs_of_nonneg (Int.natCast_nonneg k), Form.scale, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (ha i) (Int.natCast_nonneg k)
  · simp only [Form.scale, Nat.cast_mul, ← mul_sub, ea, pack, Finset.mul_sum, mul_assoc]
  · simp only [dot, Int.cast_mul, Int.cast_natCast, Finset.mul_sum, mul_assoc]

theorem eval_zero (h : Represents x r y) (he : r.pos = r.neg) (hb : r.cap < radix) : y = 0 := by
  obtain ⟨a, ha, ea, rfl⟩ := h
  rw [he, sub_self] at ea
  have zero := pack_zero a (fun i => lt_of_le_of_lt (ha i) (by exact_mod_cast hb)) ea.symm
  simp [dot, zero]

end Represents

/-- Strict rows use <; all others use ≤. -/
structure Row where
  form : Form
  strict : Bool
  deriving DecidableEq, Repr

def Row.zero : Row := ⟨Form.zero, false⟩

def Row.addScaled (k : ℕ) (r s : Row) : Row :=
  ⟨(Form.scale (k + 1) r.form).plus s.form, r.strict || s.strict⟩

def Row.rejects (r : Row) : Bool :=
  r.strict && decide (r.form.neg ≤ r.form.pos) &&
    decide (r.form.cap + (r.form.pos - r.form.neg) < radix)

/-- A weak or strict inequality evaluated at the same real point x. -/
def Holds (x : Fin d → ℝ) (r : Row) : Prop :=
  ∃ y, Represents x r.form y ∧ y ≤ 0 ∧ (r.strict = true → y < 0)

namespace Holds
variable {x : Fin d → ℝ} {r s : Row} {f : Form} {y : ℝ}

theorem weak (h : Represents x f y) (hn : y ≤ 0) : Holds x ⟨f, false⟩ :=
  ⟨y, h, hn, by simp⟩

theorem strict (h : Represents x f y) (hn : y < 0) : Holds x ⟨f, true⟩ :=
  ⟨y, h, hn.le, fun _ => hn⟩

theorem zero (x : Fin d → ℝ) : Holds x Row.zero :=
  weak (Represents.zero x) le_rfl

/-- Every natural multiplier parameter stands for one more than its value. -/
theorem combine (h : Holds x r) (k : ℕ) (hs : Holds x s) : Holds x (Row.addScaled k r s) := by
  obtain ⟨y, hy, hle, hlt⟩ := h
  obtain ⟨z, hz, zle, zlt⟩ := hs
  have pos : 0 < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have le := mul_nonpos_of_nonneg_of_nonpos pos.le hle
  refine ⟨_, ((hy.scale (k + 1)).plus hz), add_nonpos le zle, ?_⟩
  intro hard
  rcases Bool.or_eq_true_iff.mp hard with hr | hs
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg pos (hlt hr)) zle
  · exact add_neg_of_nonpos_of_neg le (zlt hs)

/-- The certificate constant is the difference of the two packed values.
Subtract it and apply injectivity at zero to the remaining bounded coefficients. -/
theorem contradiction {n : ℕ} {x : Fin (n + 1) → ℝ} (h : Holds x r)
    (one : x 0 = 1) (ok : r.rejects = true) : False := by
  simp only [Row.rejects, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hard, nonneg⟩, small⟩ := ok
  obtain ⟨y, hy, _, hlt⟩ := h
  let t := r.form.pos - r.form.neg
  have he := hy.minus ((Represents.atom x 0).scale t)
  have eq : (r.form.minus (Form.scale t (Form.atom 0))).pos =
      (r.form.minus (Form.scale t (Form.atom 0))).neg := by
    simp [Form.minus, Form.flip, Form.scale, Form.plus, Form.atom, t]
    omega
  have bound : (r.form.minus (Form.scale t (Form.atom 0))).cap < radix := by
    simpa only [Form.minus, Form.flip, Form.scale, Form.plus, Form.atom, mul_one] using small
  have hh := he.eval_zero eq bound
  rw [one, mul_one] at hh
  have hpos : 0 ≤ (t : ℝ) := by exact_mod_cast Nat.zero_le t
  linarith [hlt hard]

end Holds

/-! ## A finite cover with deterministic tie handling -/

def Valid (x : Fin d → ℝ) : List Row → Prop
  | [] => True
  | r :: rs => Holds x r ∧ Valid x rs

def Alternatives (x : Fin d → ℝ) : List (List Row) → Prop
  | [] => False
  | g :: gs => Valid x g ∨ Alternatives x gs

def group (prior : List Form) (f : Form) (rest : List Form) : List Row :=
  ⟨f, true⟩ :: (prior.map (fun g => ⟨f.minus g, true⟩) ++
    rest.map (fun g => ⟨f.minus g, false⟩))

/-- Earlier tied forms take priority. Prior forms are stored newest first. -/
def groups (prior : List Form) : List Form → List (List Row)
  | [] => []
  | f :: rest => group prior f rest :: groups (f :: prior) rest

def Available (x : Fin d → ℝ) (fs : List Form) : Prop :=
  ∀ f ∈ fs, ∃ y, Represents x f y

def Hit (x : Fin d → ℝ) (fs : List Form) : Prop :=
  ∃ f ∈ fs, Holds x ⟨f, true⟩

private def Beats (x : Fin d → ℝ) (prior : List Form) (y : ℝ) : Prop :=
  ∀ f ∈ prior, ∃ z, Represents x f z ∧ y < z

private def Eligible (x : Fin d → ℝ) (prior : List Form) (f : Form) : Prop :=
  ∃ y, Represents x f y ∧ y < 0 ∧ Beats x prior y

private theorem valid_of_forall {x : Fin d → ℝ} {rs : List Row}
    (h : ∀ r ∈ rs, Holds x r) : Valid x rs := by
  induction rs with
  | nil => exact True.intro
  | cons r rs ih =>
    exact ⟨h r (by simp), ih (fun t ht => h t (List.mem_cons_of_mem r ht))⟩

private theorem beats_lower {x : Fin d → ℝ} {prior : List Form} {y z : ℝ}
    (beats : Beats x prior y) (lt : z < y) : Beats x prior z := by
  intro f hf
  obtain ⟨t, ht, hlt⟩ := beats f hf
  exact ⟨t, ht, lt.trans hlt⟩

private theorem beats_cons {x : Fin d → ℝ} {prior : List Form} {y z : ℝ} {f : Form}
    (beats : Beats x prior y) (hz : Represents x f z) (lt : y < z) : Beats x (f :: prior) y := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact ⟨z, hz, lt⟩
  · exact beats g hg

private theorem cover_aux {x : Fin d → ℝ} (prior fs : List Form)
    (available : Available x fs) (hit : ∃ f ∈ fs, Eligible x prior f) :
    Alternatives x (groups prior fs) := by
  induction fs generalizing prior with
  | nil => simp at hit
  | cons f fs ih =>
    have tail : Available x fs := fun g hg => available g (List.mem_cons_of_mem f hg)
    rw [groups, Alternatives]
    by_cases wins : Eligible x prior f
    · obtain ⟨y, hy, hneg, hb⟩ := wins
      by_cases better : ∃ g ∈ fs, ∃ z, Represents x g z ∧ z < y
      · obtain ⟨g, hg, z, hz, hzy⟩ := better
        exact Or.inr (ih (f :: prior) tail
          ⟨g, hg, z, hz, hzy.trans hneg, beats_cons (beats_lower hb hzy) hy hzy⟩)
      · left
        apply valid_of_forall
        intro r hr
        simp only [group, List.mem_cons, List.mem_append, List.mem_map] at hr
        rcases hr with rfl | ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
        · exact Holds.strict hy hneg
        · obtain ⟨z, hz, hyz⟩ := hb g hg
          exact Holds.strict (hy.minus hz) (sub_neg.mpr hyz)
        · obtain ⟨z, hz⟩ := tail g hg
          have le : y ≤ z := le_of_not_gt (fun lt => better ⟨g, hg, z, hz, lt⟩)
          exact Holds.weak (hy.minus hz) (sub_nonpos.mpr le)
    · obtain ⟨g, hg, ok⟩ := hit
      rcases List.mem_cons.mp hg with rfl | hg
      · exact (wins ok).elim
      obtain ⟨z, hz, neg, hb⟩ := ok
      obtain ⟨y, hy⟩ := available f (by simp)
      have lt : z < y := by
        rcases lt_trichotomy y z with lt | eq | gt
        · exact (wins ⟨y, hy, lt.trans neg, beats_lower hb lt⟩).elim
        · exact (wins ⟨y, hy, eq.symm ▸ neg, eq.symm ▸ hb⟩).elim
        · exact gt
      exact Or.inr (ih (f :: prior) tail ⟨g, hg, z, hz, neg, beats_cons hb hy lt⟩)

/-- For any order on the forms, the earliest minimum among negative
evaluations is negative, strictly below every predecessor and weakly
below each successor. No generic position assumption is needed. -/
theorem cover {x : Fin d → ℝ} {fs : List Form} (available : Available x fs)
    (hit : Hit x fs) : Alternatives x (groups [] fs) := by
  obtain ⟨f, hf, y, hy, _, hneg⟩ := hit
  exact cover_aux [] fs available ⟨f, hf, y, hy, hneg rfl, by simp [Beats]⟩

end C95.Cert

