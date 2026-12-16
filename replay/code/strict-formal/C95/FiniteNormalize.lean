module

public import C95.RoutingFinite

/-!
# Normalization of finite strict counterexamples

Moving the origin past a coordinate exchanges its two sides. Reversing
the cyclic order while fixing the first coordinate exchanges all other
sides. The proofs track the sign of every summand at every cut, including
the two endpoint cuts.
-/

@[expose] public section
noncomputable section
namespace C95.Cert

/-- Every legal choice has a cut strictly over the specified bound. -/
def Hard {m : ℕ} (c : ℝ) (u v : Fin m → ℝ) : Prop :=
  ∀ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) →
    ∃ k : Fin (m + 1),
      c < |(∑ i : Fin m with i.1 < k.1, z i) - (∑ i : Fin m with k.1 ≤ i.1, z i)|

variable {m : ℕ} {c : ℝ} {u v : Fin m → ℝ}

private def cut (z : Fin m → ℝ) (k : Fin (m + 1)) : ℝ :=
  ∑ i : Fin m, if i.val < k.val then z i else -z i

private theorem cut_eq (z : Fin m → ℝ) (k : Fin (m + 1)) :
    (∑ i : Fin m with i.1 < k.1, z i) - (∑ i : Fin m with k.1 ≤ i.1, z i) = cut z k := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < k.val
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

private structure Failure (c : ℝ) (u v : Fin m → ℝ) : Prop where
  left : ∀ i, 0 ≤ u i
  right : ∀ i, 0 ≤ v i
  cap : ∀ i, u i + v i ≤ 1
  hard : Hard c u v

private theorem failure_of_not_bound (bad : ¬ Ring.SequenceBoundAt m c) :
    ∃ u v : Fin m → ℝ, Failure c u v := by
  unfold Ring.SequenceBoundAt at bad
  push Not at bad
  obtain ⟨u, v, hu, hv, hcap, h⟩ := bad
  exact ⟨u, v, hu, hv, hcap, h⟩

private theorem Failure.swap (h : Failure c u v) : Failure c v u := by
  refine ⟨h.right, h.left, fun i => by rw [add_comm]; exact h.cap i, ?_⟩
  intro z hz
  obtain ⟨k, hk⟩ := h.hard (fun i => -z i) (by
    intro i
    rcases hz i with hi | hi
    · exact Or.inr (congrArg Neg.neg hi)
    · exact Or.inl (by rw [hi, neg_neg]))
  refine ⟨k, ?_⟩
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, neg_sub_neg,
    abs_sub_comm] at hk
  exact hk

private def side (e : Fin m ≃ Fin m) (sw : Fin m → Prop) [DecidablePred sw]
    (u v : Fin m → ℝ) (j : Fin m) : ℝ :=
  if sw (e.symm j) then v (e.symm j) else u (e.symm j)

private theorem side_apply (e : Fin m ≃ Fin m) (sw : Fin m → Prop) [DecidablePred sw]
    (u v : Fin m → ℝ) (i : Fin m) :
    side e sw u v (e i) = if sw i then v i else u i := by
  simp [side]

private theorem side_lower (e : Fin m ≃ Fin m) (sw : Fin m → Prop) [DecidablePred sw]
    {x : ℝ} (hu : ∀ i, x ≤ u i) (hv : ∀ i, x ≤ v i) (j : Fin m) :
    x ≤ side e sw u v j := by
  unfold side
  split
  · apply hv
  · apply hu

private theorem sides_add (e : Fin m ≃ Fin m) (sw : Fin m → Prop) [DecidablePred sw]
    (u v : Fin m → ℝ) (i : Fin m) :
    side e sw u v (e i) + side e sw v u (e i) = u i + v i := by
  rw [side_apply, side_apply]
  split
  · apply add_comm
  · rfl

private def pull (e : Fin m ≃ Fin m) (sw : Fin m → Prop) [DecidablePred sw]
    (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  if sw i then -z (e i) else z (e i)

private theorem Failure.reindex (h : Failure c u v)
    (e : Fin m ≃ Fin m) (sw : Fin m → Prop) [DecidablePred sw]
    (hc : ∀ (z : Fin m → ℝ) (k : Fin (m + 1)), ∃ j, |cut (pull e sw z) k| = |cut z j|) :
    Failure c (side e sw u v) (side e sw v u) := by
  refine ⟨side_lower e sw h.left h.right, side_lower e sw h.right h.left, ?_, ?_⟩
  · intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [sides_add]
    apply h.cap
  · intro z hz
    have legal (i : Fin m) : pull e sw z i = v i ∨ pull e sw z i = -u i := by
      have hi := hz (e i)
      rw [side_apply, side_apply] at hi
      unfold pull
      by_cases hs : sw i
      · simp only [hs, ite_true] at hi ⊢
        rcases hi with hi | hi
        · exact Or.inr (congrArg Neg.neg hi)
        · exact Or.inl (by rw [hi, neg_neg])
      · simpa only [hs, ite_false] using hi
    obtain ⟨k, hk⟩ := h.hard _ legal
    obtain ⟨j, hj⟩ := hc z k
    refine ⟨j, ?_⟩
    rw [cut_eq, hj] at hk
    rw [cut_eq]
    exact hk

private theorem cut_transport (e : Fin m ≃ Fin m) (z' z : Fin m → ℝ)
    (k j : Fin (m + 1)) (neg : Prop) [Decidable neg]
    (h : ∀ i : Fin m, (if i.val < k.val then z' i else -z' i) =
      let y := if (e i).val < j.val then z (e i) else -z (e i)
      if neg then -y else y) :
    |cut z' k| = |cut z j| := by
  unfold cut
  rw [← e.sum_comp (fun t => if t.val < j.val then z t else -z t)]
  by_cases hn : neg
  · simp only [hn, ite_true] at h
    rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_neg_distrib, abs_neg]
  · simp only [hn, ite_false] at h
    rw [Finset.sum_congr rfl (fun i _ => h i)]

/-- Old coordinate to new coordinate when the new origin is at a. -/
private def atOrigin (a : Fin m) : Fin m ≃ Fin m where
  toFun i := ⟨if i.val < a.val then i.val + m - a.val else i.val - a.val,
    by split <;> omega⟩
  invFun j := ⟨if j.val + a.val < m then j.val + a.val else j.val + a.val - m,
    by split <;> omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    split_ifs <;> omega
  right_inv j := by
    apply Fin.ext
    dsimp only
    split_ifs <;> omega

private theorem Failure.rotate (h : Failure c u v) (a : Fin m) :
    Failure c (side (atOrigin a) (fun i => i.val < a.val) u v)
      (side (atOrigin a) (fun i => i.val < a.val) v u) := by
  apply h.reindex
  intro z k
  let j : Fin (m + 1) :=
    ⟨if k.val < a.val then k.val + m - a.val else k.val - a.val,
      by split <;> omega⟩
  refine ⟨j, cut_transport (atOrigin a) _ _ _ _ (k.val < a.val) ?_⟩
  intro i
  have hi : (atOrigin a i).val =
      if i.val < a.val then i.val + m - a.val else i.val - a.val := rfl
  dsimp only [pull, j]
  rw [hi]
  split_ifs <;> first | rfl | exact neg_neg _ | exact (neg_neg _).symm | omega

private def mirrorIndex (i : Fin m) : Fin m :=
  ⟨if i.val = 0 then 0 else m - i.val, by split <;> omega⟩

private theorem mirrorIndex_twice (i : Fin m) : mirrorIndex (mirrorIndex i) = i := by
  apply Fin.ext
  dsimp only [mirrorIndex]
  split_ifs <;> omega

/-- Reflection about the fixed first coordinate. -/
private def mirror (m : ℕ) : Fin m ≃ Fin m :=
  ⟨mirrorIndex, mirrorIndex, mirrorIndex_twice, mirrorIndex_twice⟩

private theorem Failure.reflect (h : Failure c u v) (hm : 3 ≤ m) :
    Failure c (side (mirror m) (fun i => i.val ≠ 0) u v)
      (side (mirror m) (fun i => i.val ≠ 0) v u) := by
  apply h.reindex
  intro z k
  let j : Fin (m + 1) := ⟨if k.val = 0 then 1 else m + 1 - k.val, by split <;> omega⟩
  refine ⟨j, cut_transport (mirror m) _ _ _ _ (k.val = 0) ?_⟩
  intro i
  have hi : (mirror m i).val = if i.val = 0 then 0 else m - i.val := rfl
  dsimp only [pull, j]
  rw [hi]
  split_ifs <;> first | rfl | exact neg_neg _ | exact (neg_neg _).symm | omega

private theorem least_side (h : Failure c u v) (hm : 3 ≤ m) :
    ∃ (x y : Fin m → ℝ) (a : Fin m),
      Failure c x y ∧ (∀ i, x a ≤ x i) ∧ (∀ i, x a ≤ y i) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ (fun i => min (u i) (v i))
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hu (i : Fin m) : min (u a) (v a) ≤ u i :=
    le_trans (ha i (Finset.mem_univ _)) (min_le_left _ _)
  have hv (i : Fin m) : min (u a) (v a) ≤ v i :=
    le_trans (ha i (Finset.mem_univ _)) (min_le_right _ _)
  rcases le_total (u a) (v a) with hab | hab
  · rw [min_eq_left hab] at hu hv
    exact ⟨u, v, a, h, hu, hv⟩
  · rw [min_eq_right hab] at hu hv
    exact ⟨v, u, a, h.swap, hv, hu⟩

private theorem least_origin (h : Failure c u v) (hm : 3 ≤ m) :
    ∃ x y : Fin m → ℝ, Failure c x y ∧
      (∀ i, x ⟨0, by omega⟩ ≤ x i) ∧ (∀ i, x ⟨0, by omega⟩ ≤ y i) := by
  obtain ⟨x, y, a, hxy, hx, hy⟩ := least_side h hm
  have ha : atOrigin a a = ⟨0, by omega⟩ := by
    apply Fin.ext
    change (if a.val < a.val then a.val + m - a.val else a.val - a.val) = 0
    simp
  refine ⟨_, _, hxy.rotate a, ?_, ?_⟩
  · rw [← ha, side_apply, ite_eq_right (lt_irrefl a.val)]
    exact side_lower _ _ hx hy
  · rw [← ha, side_apply, ite_eq_right (lt_irrefl a.val)]
    exact side_lower _ _ hy hx

/-- Weak normalization suffices, including ties both at the minimum and
between the two neighbors. No perturbation or positivity is required. -/
theorem normalize (hm : 3 ≤ m) (bad : ¬ Ring.SequenceBoundAt m c) :
    ∃ u v : Fin m → ℝ,
      (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧ (∀ i, u i + v i ≤ 1) ∧
      (∀ i, u ⟨0, by omega⟩ ≤ u i) ∧ (∀ i, u ⟨0, by omega⟩ ≤ v i) ∧
      (u ⟨m - 1, by omega⟩ + v ⟨m - 1, by omega⟩ ≤
        u ⟨1, by omega⟩ + v ⟨1, by omega⟩) ∧
      Hard c u v := by
  obtain ⟨x, y, hxy⟩ := failure_of_not_bound bad
  obtain ⟨u, v, h, hu, hv⟩ := least_origin hxy hm
  let first : Fin m := ⟨0, by omega⟩
  let next : Fin m := ⟨1, by omega⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  rcases le_total (u last + v last) (u next + v next) with hl | hl
  · exact ⟨u, v, h.left, h.right, h.cap, hu, hv, hl, h.hard⟩
  · have hf : mirror m first = ⟨0, by omega⟩ := rfl
    have hn : mirror m next = ⟨m - 1, by omega⟩ := rfl
    have he : mirror m last = ⟨1, by omega⟩ := by
      apply Fin.ext
      change (if m - 1 = 0 then 0 else m - (m - 1)) = 1
      split <;> omega
    have h' := h.reflect hm
    refine ⟨_, _, h'.left, h'.right, h'.cap, ?_, ?_, ?_, h'.hard⟩
    · rw [← hf, side_apply, ite_eq_right (not_not.mpr (show first.val = 0 from rfl))]
      exact side_lower _ _ hu hv
    · rw [← hf, side_apply, ite_eq_right (not_not.mpr (show first.val = 0 from rfl))]
      exact side_lower _ _ hv hu
    · rw [← hn, sides_add, ← he, sides_add]
      exact hl

end C95.Cert

namespace C95.Cert.Strict

/-- Put the two specified consecutive pairs first. The first pair is not
interchanged. Only the width of the second is needed at a wraparound. -/
theorem to_front {n : ℕ} {c : ℝ} {u v : Fin (n+2) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (cap : ∀ i, u i + v i ≤ 1)
    (bad : Hard c u v) (a b : Fin (n+2))
    (adj : b.val = if a.val+1 < n+2 then a.val+1 else 0) :
    ∃ x y : Fin (n+2) → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧
      (∀ i, x i + y i ≤ 1) ∧ Hard c x y ∧ x 0 = u a ∧ y 0 = v a ∧
      x (Fin.succ 0) + y (Fin.succ 0) = u b + v b := by
  have h : Failure c u v := ⟨hu,hv,cap,bad⟩
  have zero : atOrigin a a = 0 := by
    apply Fin.ext
    change (if a.val < a.val then a.val+(n+2)-a.val else a.val-a.val) = 0
    simp
  have one : atOrigin a b = Fin.succ 0 := by
    apply Fin.ext
    change (if b.val < a.val then b.val+(n+2)-a.val else b.val-a.val) = 1
    split_ifs at * <;> omega
  have z := h.rotate a
  refine ⟨_,_,z.left,z.right,z.cap,z.hard,?_,?_,?_⟩
  · rw [← zero, side_apply, ite_eq_right (lt_irrefl a.val)]
  · rw [← zero, side_apply, ite_eq_right (lt_irrefl a.val)]
  · rw [← one, sides_add]

end C95.Cert.Strict
