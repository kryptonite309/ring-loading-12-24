module

public import C95.PairTree

/-!
Conversion from the natural-number tree to real single-arc routings.
A second use of the same pair of edges proves a fractional lower bound.
-/
@[expose] public section
noncomputable section
namespace C95.Ring.Lower

variable {n : ℕ} (r : Table n)

abbrev src (i : Fin r.length) := (r.get i).s
abbrev dst (i : Fin r.length) := (r.get i).t
abbrev size (i : Fin r.length) : ℝ := (r.get i).w
def U (i : Fin r.length) : ℝ := (r.get i).a / (2:ℝ)
def V (i : Fin r.length) : ℝ := (r.get i).b / (2:ℝ)
def left (bits : Fin r.length → Bool) (i : Fin r.length) : ℝ :=
  if bits i then 0 else size r i
def right (bits : Fin r.length → Bool) (i : Fin r.length) : ℝ :=
  if bits i then size r i else 0

def Feasible (x y : Fin r.length → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧ ∀ i, x i + y i = size r i

def Single (x y : Fin r.length → ℝ) : Prop :=
  Feasible r x y ∧ ∀ i, x i = 0 ∨ y i = 0

private theorem sum_get (f : Demand n → ℕ) :
    (r.map f).sum = ∑ i, f (r.get i) := by
  have h := List.map_ofFn (f := r.get) (g := f)
  rw [List.ofFn_get] at h
  rw [h, List.sum_ofFn]
  rfl

private theorem le_sum {m : ℕ} {f g : Fin m → ℝ} (h : ∀ i, f i ≤ g i) :
    ∑ i, f i ≤ ∑ i, g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact add_le_add (h 0) (ih (fun i => h i.succ))

theorem split_of_valid {D : ℕ} (hv : Valid r D) : Feasible r (U r) (V r) := by
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) (by norm_num),
          fun i => div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_⟩
  intro i
  have h : ((r.get i).a : ℝ) + (r.get i).b = 2 * ((r.get i).w : ℝ) := by
    exact_mod_cast (hv.1 i).2.2.2
  unfold U V size
  linarith only [h]

theorem split_load (e : Fin n) :
    2 * load (src r) (dst r) (U r) (V r) e = (twice r e : ℝ) := by
  rw [load, twice, sum_get, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold src dst U V
  rw [Nat.cast_ite]
  split <;> ring

theorem single_bits (bits : Fin r.length → Bool) :
    Single r (left r bits) (right r bits) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  all_goals
    intro i
    cases e : bits i <;> simp [left, right, e, size]

theorem realize_bits {x y : Fin r.length → ℝ} (h : Single r x y) :
    ∃ bits, x = left r bits ∧ y = right r bits := by
  classical
  let bits := fun i => decide (x i = 0)
  have v (i) : x i = left r bits i ∧ y i = right r bits i := by
    have a := h.1.2.2 i
    by_cases b : x i = 0
    · simp [left, right, bits, b]
      linarith only [a,b]
    · have c := (h.2 i).resolve_left b
      simp [left, right, bits, b, c]
      linarith only [a,c]
  exact ⟨bits, funext fun i => (v i).1, funext fun i => (v i).2⟩

theorem bits_load (bits : Fin r.length → Bool) (e : Fin n) :
    load (src r) (dst r) (left r bits) (right r bits) e = (integral r bits e : ℝ) := by
  rw [load, integral, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [part, src, dst, left, right, size, Nat.cast_ite, Nat.cast_zero]

private theorem pair_contribution (d : Demand n) (e f : Fin n)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : x+y = d.w) :
    (pairMin d e f : ℝ) ≤
      (if d.s ≤ e ∧ e < d.t then x else y) +
      (if d.s ≤ f ∧ f < d.t then x else y) := by
  by_cases q : d.s ≤ e ∧ e < d.t <;>
    by_cases s : d.s ≤ f ∧ f < d.t <;>
    simp [pairMin, part, q, s] <;> linarith

theorem pair_load (e f : Fin n) {x y : Fin r.length → ℝ}
    (h : Feasible r x y) :
    (unavoidable r e f : ℝ) ≤
      load (src r) (dst r) x y e + load (src r) (dst r) x y f := by
  rw [unavoidable, sum_get, Nat.cast_sum, load, load, ← Finset.sum_add_distrib]
  exact le_sum (fun i => pair_contribution (r.get i) e f (h.1 i) (h.2.1 i) (h.2.2 i))

theorem endpoints_distinct {D : ℕ} (hv : Valid r D) :
    Function.Injective (fun i => (src r i, dst r i)) := by
  intro i j h
  let ps := r.map (fun d => (d.s, d.t))
  let u : Fin ps.length := ⟨i.val, by simp [ps]⟩
  let v : Fin ps.length := ⟨j.val, by simp [ps]⟩
  have eq : ps.get u = ps.get v := by
    simp only [ps, List.get_eq_getElem, List.getElem_map, u, v]
    exact h
  have hEq : u = v := (List.nodup_iff_injective_get.mp hv.2.2) eq
  exact Fin.ext (show u.val = v.val from congrArg Fin.val hEq)

/-- Both peaks are certified by an explicit feasible routing and universal
quantification over the corresponding competing real-valued routings. -/
structure Optima (bits : Fin r.length → Bool) (D F M : ℝ) : Prop where
  ordered : ∀ i, src r i < dst r i
  distinct : Function.Injective (fun i => (src r i, dst r i))
  positive : ∀ i, 0 < size r i
  cap : ∀ i, size r i ≤ D
  maximum : ∃ i, size r i = D
  split : Feasible r (U r) (V r)
  flat : ∀ e, load (src r) (dst r) (U r) (V r) e = F
  fractional_min : ∀ x y, Feasible r x y → ∃ e, F ≤ load (src r) (dst r) x y e
  integral_witness : Single r (left r bits) (right r bits)
  integral_max : ∀ e, load (src r) (dst r) (left r bits) (right r bits) e ≤ M
  integral_min : ∀ x y, Single r x y → ∃ e, M ≤ load (src r) (dst r) x y e

theorem optima_of_checks {D F M : ℕ} (hv : Valid r D) (chosen : Fin r.length → Bool)
    (hf : ∀ e, twice r e = F) {e f : Fin n} (hm : unavoidable r e f = F)
    (hi : ∀ e, integral r chosen e ≤ M)
    (hl : ∀ b, ∃ e, M ≤ integral r b e) :
    Optima r chosen (D:ℝ) ((F:ℝ) / 2) (M:ℝ) := by
  refine ⟨fun i => (hv.1 i).1, endpoints_distinct r hv,
    fun i => Nat.cast_pos.mpr (hv.1 i).2.1, fun i => Nat.cast_le.mpr (hv.1 i).2.2.1,
    ?_, split_of_valid r hv, ?_, ?_, single_bits r chosen, ?_, ?_⟩
  · obtain ⟨i, h⟩ := hv.2.1
    exact ⟨i,congrArg Nat.cast h⟩
  · intro g
    have h := split_load r g
    rw [hf] at h
    linarith only [h]
  · intro x y h
    have a := pair_load r e f h
    rw [hm] at a
    by_cases b : (F:ℝ)/2 ≤ load (src r) (dst r) x y e
    · exact ⟨e,b⟩
    exact ⟨f,by linarith only [a,b]⟩
  · intro g
    rw [bits_load]
    exact Nat.cast_le.mpr (hi g)
  · intro x y h
    obtain ⟨b,rfl,rfl⟩ := realize_bits r h
    obtain ⟨g, hg⟩ := hl b
    exact ⟨g, by rw [bits_load]; exact Nat.cast_le.mpr hg⟩

/-- This is precisely the edgewise rounding assertion for all finite
cycles, without any hypothesis on the provenance of its constant. -/
def Rounds (c : ℝ) : Prop :=
  ∀ {m n : ℕ} (s t : Fin m → Fin n) (u v : Fin m → ℝ) (D : ℝ),
  0 ≤ D → (∀ i, s i < t i) → (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
    (∀ i, u i + v i ≤ D) →
      ∃ a b : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
        (∀ i, a i + b i = u i + v i) ∧ (∀ i, a i = 0 ∨ b i = 0) ∧
        ∀ e, load s t a b e ≤ load s t u v e + c * D

theorem Optima.implies {r : Table n} {b : Fin r.length → Bool} {D F M c : ℝ}
    (h : Optima r b D F M) (hr : Rounds c) : M ≤ F + c * D := by
  obtain ⟨i,hi⟩ := h.maximum
  have hd := (h.positive i).le.trans_eq hi
  obtain ⟨x,y,hx,hy,hs,hp,g⟩ := hr (src r) (dst r) (U r) (V r) D hd
    h.ordered h.split.1 h.split.2.1 (fun i => (h.split.2.2 i).trans_le (h.cap i))
  obtain ⟨e,he⟩ := h.integral_min x y ⟨⟨hx,hy,fun j => (hs j).trans (h.split.2.2 j)⟩,hp⟩
  exact he.trans (by rw [← h.flat e]; exact g e)

end C95.Ring.Lower
