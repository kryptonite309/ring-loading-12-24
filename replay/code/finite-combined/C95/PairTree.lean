module

public import C95.Routing

/-!
A demand with sorted endpoints has one arc on the half-open interval
and one arc on its complement. The last two entries record twice the
flows of one proposed fractional routing.

A leaf of a lower-bound proof names two edges, possibly equal. It uses
their exact load from the already chosen bits. For each remaining demand
it adds the smaller of the two possible contributions to their sum.
-/
@[expose] public section
namespace C95.Ring.Lower

structure Demand (n : ℕ) where
  s : Fin n
  t : Fin n
  w : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq

abbrev Table (n : ℕ) := List (Demand n)

variable {n : ℕ}

/-- False chooses the interval from s up to t, true its complement. -/
def part (d : Demand n) (bit : Bool) (e : Fin n) : ℕ :=
  if d.s ≤ e ∧ e < d.t then (if bit then 0 else d.w)
  else (if bit then d.w else 0)

/-- Contribution to two edges that cannot be avoided by changing a bit. -/
def pairMin (d : Demand n) (e f : Fin n) : ℕ :=
  min (part d false e + part d false f) (part d true e + part d true f)

def unavoidable (r : Table n) (e f : Fin n) : ℕ :=
  (r.map fun d => pairMin d e f).sum

def integral (r : Table n) (bits : Fin r.length → Bool) (e : Fin n) : ℕ :=
  ∑ i, part (r.get i) (bits i) e

theorem integral_cons (d : Demand n) (r : Table n)
    (bits : Fin (d::r).length → Bool) (e : Fin n) :
    integral (d::r) bits e =
      part d (bits 0) e + integral r (fun i => bits i.succ) e := by
  exact Fin.sum_univ_succ (n := r.length) (fun i => part ((d::r).get i) (bits i) e)

theorem unavoidable_le (r : Table n) (bits : Fin r.length → Bool) (e f : Fin n) :
    unavoidable r e f ≤ integral r bits e + integral r bits f := by
  induction r with
  | nil => simp [unavoidable, integral]
  | cons d r ih =>
    have h := ih (fun i => bits i.succ)
    have hmin : pairMin d e f ≤ part d (bits 0) e + part d (bits 0) f := by
      cases bits 0
      · exact min_le_left _ _
      · exact min_le_right _ _
    rw [integral_cons, integral_cons]
    change pairMin d e f + unavoidable r e f ≤ _
    omega

inductive Tree (n : ℕ) where
  | leaf (e f : Fin n)
  | fork (interval complement : Tree n)

/-- A valid leaf proves the two-edge total exceeds twice the alleged cap. -/
def Tree.accept (peak : ℕ) : Tree n → Table n → (Fin n → ℕ) → Bool
  | .leaf e f, r, p => decide (2 * peak ≤ p e + p f + unavoidable r e f + 1)
  | .fork _ _, [], _ => false
  | .fork l u, d::r, p =>
      l.accept peak r (fun e => p e + part d false e) &&
      u.accept peak r (fun e => p e + part d true e)

/-- Every assignment of the remaining independent demand bits is covered. -/
theorem Tree.sound {peak : ℕ} (t : Tree n) (r : Table n) (p : Fin n → ℕ)
    (ok : t.accept peak r p = true) (bits : Fin r.length → Bool) :
    ∃ e, peak ≤ p e + integral r bits e := by
  induction t generalizing r p with
  | leaf e f =>
    rw [Tree.accept, decide_eq_true_eq] at ok
    have h := unavoidable_le r bits e f
    by_cases he : peak ≤ p e + integral r bits e
    · exact ⟨e, he⟩
    · exact ⟨f, by omega⟩
  | fork l u ihl ihu =>
    cases r with
    | nil => simp [Tree.accept] at ok
    | cons d r =>
      rw [Tree.accept, Bool.and_eq_true] at ok
      cases b : bits 0
      · obtain ⟨e, h⟩ := ihl _ _ ok.1 (fun i => bits i.succ)
        exact ⟨e, by rw [integral_cons, b, ← Nat.add_assoc]; exact h⟩
      · obtain ⟨e, h⟩ := ihu _ _ ok.2 (fun i => bits i.succ)
        exact ⟨e, by rw [integral_cons, b, ← Nat.add_assoc]; exact h⟩

theorem integral_lower {peak : ℕ} {r : Table n} (t : Tree n)
    (ok : t.accept peak r (fun _ => 0) = true) (bits : Fin r.length → Bool) :
    ∃ e, peak ≤ integral r bits e := by
  simpa using t.sound r _ ok bits

/-- The displayed routing is stored in half-units. -/
def twice (r : Table n) (e : Fin n) : ℕ :=
  (r.map fun d => if d.s ≤ e ∧ e < d.t then d.a else d.b).sum

abbrev Valid (r : Table n) (D : ℕ) : Prop :=
  (∀ i : Fin r.length, (r.get i).s < (r.get i).t ∧
       0 < (r.get i).w ∧ (r.get i).w ≤ D ∧
       (r.get i).a + (r.get i).b = 2 * (r.get i).w) ∧
  (∃ i : Fin r.length, (r.get i).w = D) ∧
  (r.map (fun d => (d.s,d.t))).Nodup

end C95.Ring.Lower
