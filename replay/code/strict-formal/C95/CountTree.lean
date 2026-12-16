module

public import C95.PairTree

/-! Count feasible assignments, as a finite set of functions on all demands. -/
@[expose] public section
namespace C95.Ring.Lower

variable {n : ℕ}

def routes (cap : ℕ) (r : Table n) (p : Fin n → ℕ) : Finset (Fin r.length → Bool) :=
  Finset.univ.filter (fun b => ∀ e, p e + integral r b e ≤ cap)

/-- Expose a single bit by an equivalence, not an assumption on the
enumeration order of a finite function space. -/
theorem routes_cons (cap : ℕ) (d : Demand n) (r : Table n) (p : Fin n → ℕ) :
    (routes cap (d::r) p).card =
    (routes cap r (fun e => p e + part d false e)).card +
    (routes cap r (fun e => p e + part d true e)).card := by
  let equiv := Fin.consEquiv (n:=r.length) (fun _ => Bool)
  let good := fun b : Fin (r.length+1) → Bool =>
    if ∀ e, p e + integral (d::r) b e ≤ cap then (1:ℕ) else 0
  have term (w : Bool) (b : Fin r.length → Bool) :
      good (equiv (w,b)) =
      if ∀ e, (p e + part d w e) + integral r b e ≤ cap then (1:ℕ) else 0 := by
    change (if ∀ e, p e + integral (d::r) (Fin.cons w b) e ≤ cap then (1:ℕ) else 0) = _
    simp only [integral_cons, Fin.cons_zero, Fin.cons_succ, Nat.add_assoc]
  rw [routes, Finset.card_filter]
  change (∑ b, good b) = _
  rw [← equiv.sum_comp good, Fintype.sum_prod_type, Fintype.sum_bool, Nat.add_comm]
  simp only [term, routes, Finset.card_filter]

def Tree.tally (cap : ℕ) : Tree n → Table n → (Fin n → ℕ) → Option ℕ
  | .leaf e f, r, p =>
      if 2 * cap < p e + p f + unavoidable r e f then some 0
      else if r = [] ∧ ∀ e, p e ≤ cap then some 1 else none
  | .fork _ _, [], _ => none
  | .fork l u, d::r, p => do
      let v ← l.tally cap r (fun e => p e + part d false e)
      let w ← u.tally cap r (fun e => p e + part d true e)
      return v+w

theorem Tree.tally_sound {cap total : ℕ} (t : Tree n) (r : Table n) (p : Fin n → ℕ)
    (ok : t.tally cap r p = some total) : (routes cap r p).card = total := by
  induction t generalizing r p total with
  | leaf e f =>
    rw [Tree.tally] at ok
    split at ok
    next bad =>
      have h : total = 0 := (Option.some.inj ok).symm
      rw [h, routes, Finset.card_filter_eq_zero_iff]
      intro b _ can
      have q := unavoidable_le r b e f
      have x := can e
      have y := can f
      omega
    next =>
      split at ok
      next keep =>
        obtain ⟨rfl,h⟩ := keep
        have t : total = 1 := (Option.some.inj ok).symm
        rw [t, routes, Finset.filter_true_of_mem]
        · simp
        · intro b _ i
          simpa [integral] using h i
      next => contradiction
  | fork l u ihl ihu =>
    cases r with
    | nil => simp [Tree.tally] at ok
    | cons d r =>
      rw [Tree.tally] at ok
      cases a : l.tally cap r (fun e => p e + part d false e) with
      | none => simp [a] at ok
      | some x =>
        cases b : u.tally cap r (fun e => p e + part d true e) with
        | none => simp [a,b] at ok
        | some y =>
          rw [a,b] at ok
          rw [routes_cons, ihl _ _ a, ihu _ _ b]
          exact Option.some.inj ok

theorem count_of_tally {cap total : ℕ} {r : Table n} (t : Tree n)
    (ok : t.tally cap r (fun _ => 0) = some total) :
    (Finset.univ.filter (fun b : Fin r.length → Bool => ∀ e, integral r b e ≤ cap)).card = total := by
  simpa [routes] using t.tally_sound r _ ok

end C95.Ring.Lower
