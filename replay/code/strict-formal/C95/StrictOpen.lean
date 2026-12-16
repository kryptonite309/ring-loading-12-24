module

public import C95.FiniteTurns
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Removing ties in a strict counterexample

First normalize weakly. Move a short distance towards a strictly normalized
interior point. In the resulting open set avoid equalities between distinct
signed cuts, simultaneously for every word. No claim is made about a
maximizer at the threshold.
-/

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped Topology
namespace C95.Cert.Strict

variable {m : ℕ}

abbrev Point (m : ℕ) := (Fin m → ℝ) × (Fin m → ℝ)

private def mix (x y : Point m) (t : ℝ) : Point m :=
  (fun i => (1-t)*x.1 i + t*y.1 i, fun i => (1-t)*x.2 i + t*y.2 i)

private theorem mix_limit (x y : Point m) :
    Tendsto (mix x y) (𝓝[>] (0:ℝ)) (𝓝 x) := by
  have h : Continuous (mix x y) := by
    unfold mix
    apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;>
      exact ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa [mix] using h.tendsto 0

private theorem small {U : Set (Point m)} (op : IsOpen U) {x : Point m}
    (hx : x ∈ U) (y : Point m) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ mix x y t ∈ U := by
  have A : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have B : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have C : ∀ᶠ t : ℝ in 𝓝[>] 0, mix x y t ∈ U :=
    (mix_limit x y).eventually (op.mem_nhds hx)
  exact (A.and (B.and C)).exists

private def score (w : Fin m → Bool) (i : Fin m) (x : Point m) :=
  peak w x.1 x.2 i

private theorem score_cont (w : Fin m → Bool) (i : Fin m) : Continuous (score w i) := by
  have f (j : Fin m) : Continuous (fun p : Point m => signed w p.1 p.2 j) := by
    by_cases h : w j = true
    · simp only [signed,h,↓reduceIte]
      exact ((continuous_apply j).comp
        (continuous_snd : Continuous (fun p : Point m => p.2)))
    · simp only [signed,h]
      exact ((continuous_apply j).comp
        (continuous_fst : Continuous (fun p : Point m => p.1))).neg
  have s (a : Finset (Fin m)) :
      Continuous (fun p : Point m => ∑ j ∈ a, signed w p.1 p.2 j) :=
    continuous_finsetSum _ (fun j _ => f j)
  unfold score peak
  by_cases hi : w i = true
  · simp only [hi, ↓reduceIte]
    exact (s _).sub (s _)
  · simp only [hi]
    exact ((s _).sub (s _)).neg

private theorem mix_score (x y : Point m) (t : ℝ) (w : Fin m → Bool) (i : Fin m) :
    score w i (mix x y t) = (1-t)*score w i x + t*score w i y := by
  have sw (j : Fin m) : signed w (mix x y t).1 (mix x y t).2 j =
      (1-t)*signed w x.1 x.2 j + t*signed w y.1 y.2 j := by
    unfold signed mix
    by_cases h : w j = true <;> simp [h]
    ring
  unfold score peak
  by_cases hi : w i = true <;>
    simp [hi, sw, Finset.sum_add_distrib, ← Finset.mul_sum] <;> ring

private def spike (r : Fin m) : Point m :=
  (fun j => if j=r then -1 else 0, fun j => if j=r then 1 else 0)

private theorem spike_score (w : Fin m → Bool) (i r : Fin m) :
    score w i (spike r) =
      (if w i then (1:ℝ) else -1) * (if r.val ≤ i.val then 1 else -1) := by
  have sw (j : Fin m) : signed w (spike r).1 (spike r).2 j =
      if j=r then (1:ℝ) else 0 := by
    by_cases h : j=r <;> simp [signed,spike,h]
  unfold score peak
  rcases le_or_gt r i with h | h
  · by_cases hi : w i = true <;> simp [sw,hi,h,not_lt.mpr h]
  · by_cases hi : w i = true <;> simp [sw,hi,h,not_le.mpr h]

private theorem separate (w : Fin m → Bool) {i j : Fin m} (hij : i < j) :
    ∃ y : Point m, score w i y ≠ score w j y := by
  by_cases e : w i = w j
  · refine ⟨spike j, ?_⟩
    rw [spike_score, spike_score, e]
    cases w j <;> norm_num [not_le.mpr hij]
  · refine ⟨spike i, ?_⟩
    rw [spike_score, spike_score]
    cases a : w i <;> cases b : w j <;> first | exact (e (a.trans b.symm)).elim | norm_num [le_of_lt hij]

private theorem avoid_one {U : Set (Point m)} (op : IsOpen U) (ok : U.Nonempty)
    (w : Fin m → Bool) {i j : Fin m} (hij : i < j) :
    (U ∩ {x | score w i x ≠ score w j x}).Nonempty := by
  obtain ⟨x,hx⟩ := ok
  by_cases e : score w i x = score w j x
  · obtain ⟨y,hy⟩ := separate w hij
    obtain ⟨t,ht,_,hin⟩ := small op hx y
    refine ⟨mix x y t,hin,?_⟩
    change score w i (mix x y t) ≠ score w j (mix x y t)
    rw [mix_score,mix_score,e]
    exact fun he => hy (mul_left_cancel₀ ht.ne' (add_left_cancel he))
  · exact ⟨x,hx,e⟩

private abbrev Label (m : ℕ) :=
  {p : (Fin m → Bool) × Fin m × Fin m // p.2.1 < p.2.2}

private def clear (p : Label m) : Set (Point m) :=
  {x | score p.val.1 p.val.2.1 x ≠ score p.val.1 p.val.2.2 x}

private theorem avoid_list (s : Finset (Label m)) (U : Set (Point m))
    (op : IsOpen U) (ok : U.Nonempty) :
    ∃ x ∈ U, ∀ p ∈ s, x ∈ clear p := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x,hx⟩ := ok
    exact ⟨x,hx,by simp⟩
  | @insert a s _ ih =>
    have hop : IsOpen (clear a) := isOpen_ne_fun (score_cont _ _) (score_cont _ _)
    have hok : (U ∩ clear a).Nonempty := avoid_one op ok _ a.property
    obtain ⟨x,⟨hx,ha⟩,rest⟩ := ih _ (op.inter hop) hok
    refine ⟨x,hx,fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact ha
    · exact rest _ h

private theorem avoid (U : Set (Point m)) (op : IsOpen U) (ok : U.Nonempty) :
    ∃ x ∈ U, ∀ w : Fin m → Bool, Function.Injective (peak w x.1 x.2) := by
  classical
  obtain ⟨x,hx,none⟩ := avoid_list Finset.univ U op ok
  refine ⟨x,hx,?_⟩
  intro w i j eq
  by_contra h
  rcases lt_or_gt_of_ne h with hij | hij
  · exact none ⟨(w,i,j),hij⟩ (Finset.mem_univ _) eq
  · exact none ⟨(w,j,i),hij⟩ (Finset.mem_univ _) eq.symm

def Inside (hm : 3 ≤ m) (x : Point m) : Prop :=
  0 < x.1 ⟨0, by omega⟩ ∧
  (∀ i : {i : Fin m // i.val ≠ 0}, x.1 ⟨0, by omega⟩ < x.1 i.val) ∧
  (∀ i, x.1 ⟨0, by omega⟩ < x.2 i) ∧
  (∀ i, x.1 i + x.2 i < 1) ∧
  x.1 ⟨m-1, by omega⟩ + x.2 ⟨m-1, by omega⟩ <
    x.1 ⟨1, by omega⟩ + x.2 ⟨1, by omega⟩

private def High (hm : 3 ≤ m) (c : ℝ) (x : Point m) : Prop :=
  ∀ w : Fin m → Bool, ∃ i : {i : Fin m // turn (by omega) w i = true},
    c < score w i.val x

private theorem op_all {ι : Type} [Finite ι] {f : Point m → ι → Prop}
    (h : ∀ i, IsOpen {x | f x i}) : IsOpen {x | ∀ i, f x i} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite h

private theorem inside_open (hm : 3 ≤ m) : IsOpen {p | Inside hm p} := by
  have a (j : Fin m) : Continuous (fun x : Point m => x.1 j) :=
    (continuous_apply j).comp continuous_fst
  have b (j : Fin m) : Continuous (fun x : Point m => x.2 j) :=
    (continuous_apply j).comp continuous_snd
  simp only [Inside, Set.ofPred_and]
  exact (isOpen_lt continuous_const (a _)).inter
    ((op_all (fun i : {i : Fin m // i.val ≠ 0} => isOpen_lt (a _) (a i.val))).inter
    ((op_all (fun i => isOpen_lt (a _) (b i))).inter
    ((op_all (fun i => isOpen_lt ((a i).add (b i)) continuous_const)).inter
    (isOpen_lt ((a _).add (b _)) ((a _).add (b _))))))

private theorem high_open (hm : 3 ≤ m) (c : ℝ) : IsOpen {p | High hm c p} := by
  unfold High
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro w
  rw [Set.ofPred_exists]
  exact isOpen_iUnion (fun i => isOpen_lt continuous_const (score_cont _ i.val))

private def interior (m : ℕ) : Point m :=
  (fun i => if i.val=0 then 1/8 else if i.val=1 then 1/2 else 1/4,
   fun _ => 1/4)

private theorem inside_example (hm : 3 ≤ m) : Inside hm (interior m) := by
  refine ⟨by norm_num [interior],?_,?_,?_,?_⟩
  · intro i
    simp only [interior, i.property, ↓reduceIte]
    split <;> norm_num
  · intro i
    norm_num [interior]
  · intro i
    simp only [interior]
    split_ifs <;> norm_num
  · have a : m-1 ≠ 0 := by omega
    have b : m-1 ≠ 1 := by omega
    norm_num [interior,a,b]

private theorem lerp_lt {a b c d t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (h : a ≤ b) (h' : c < d) :
    (1-t)*a+t*c < (1-t)*b+t*d :=
  add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h (by linarith))
    (mul_lt_mul_of_pos_left h' ht)

private theorem hit_inside {c : ℝ} (hm : 3 ≤ m)
    (bad : ¬ Ring.SequenceBoundAt m c) :
    ({p | Inside hm p} ∩ {p | High hm c p}).Nonempty := by
  obtain ⟨u,v,hu,hv,hcap,l,r,ends,h⟩ := normalize hm bad
  have high : (u,v) ∈ {p | High hm c p} := by
    intro w
    obtain ⟨i,hi,hp⟩ := bad_turn (by omega) hu hv h w
    exact ⟨⟨i,hi⟩,hp⟩
  let y := interior m
  obtain ⟨t,ht,ht',hkeep⟩ := small (high_open hm c) high y
  have hy : Inside hm y := inside_example hm
  refine ⟨mix (u,v) y t, ?_, hkeep⟩
  obtain ⟨a,b,d,e,f⟩ := hy
  refine ⟨?_,fun i => lerp_lt ht ht' (l i.val) (b i),
    fun i => lerp_lt ht ht' (r i) (d i),?_,?_⟩
  · simpa [mix] using lerp_lt ht ht' (hu ⟨0,by omega⟩) a
  · intro i
    have hh := lerp_lt ht ht' (hcap i) (e i)
    dsimp only [mix]
    linarith
  · have hh := lerp_lt ht ht' ends f
    dsimp only [mix]
    linarith

private theorem hard_of_high {hm : 3 ≤ m} {c : ℝ} {x : Point m} (h : High hm c x) :
    Hard c x.1 x.2 := by
  classical
  intro z hz
  let w (i : Fin m) : Bool := decide (z i = x.2 i)
  have eq : signed w x.1 x.2 = z := by
    funext i
    unfold signed w
    by_cases e : z i = x.2 i
    · simp [e]
    · simp only [decide_eq_true_eq, e, ↓reduceIte]
      exact ((hz i).resolve_left e).symm
  obtain ⟨⟨i,_⟩,hi⟩ := h w
  refine ⟨i.succ, ?_⟩
  change c < peak w x.1 x.2 i at hi
  unfold peak at hi
  simp only [eq] at hi
  simp only [Fin.val_succ,Nat.lt_succ_iff,Nat.succ_le_iff]
  split at hi
  · exact lt_of_lt_of_le hi (le_abs_self _)
  · exact lt_of_lt_of_le hi (neg_le_abs _)

/-- Exactly the strict turn choice used by the external integer verifier. -/
def Wins (hm : 3 ≤ m) (c : ℝ) (x : Point m) : Prop :=
  ∀ w : Fin m → Bool, ∃ i, turn (by omega) w i = true ∧ c < peak w x.1 x.2 i ∧
    ∀ j, turn (by omega) w j = true → j ≠ i → peak w x.1 x.2 j < peak w x.1 x.2 i

private theorem wins {hm : 3 ≤ m} {c : ℝ} {x : Point m} (h : High hm c x)
    (nt : ∀ w : Fin m → Bool, Function.Injective (peak w x.1 x.2)) :
    Wins hm c x := by
  classical
  intro w
  let turns := Finset.univ.filter (fun j : Fin m => turn (by omega) w j = true)
  have mem (i : Fin m) : i ∈ turns ↔ turn (by omega) w i = true := by simp [turns]
  obtain ⟨i,hi⟩ := h w
  have ok := (mem i.val).mpr i.property
  obtain ⟨j,hj,top⟩ := turns.exists_max_image (peak w x.1 x.2) ⟨i.val,ok⟩
  refine ⟨j,(mem j).mp hj,lt_of_lt_of_le hi (top _ ok),?_⟩
  intro k hturn hk
  exact lt_of_le_of_ne (top _ ((mem k).mpr hturn)) (fun e => hk (nt w e))

/-- A strict failure has a representative satisfying the strict base rows
and every split into competing turns. This includes all endpoint cuts. -/
theorem open_witness {c : ℝ} (hm : 3 ≤ m) (bad : ¬ Ring.SequenceBoundAt m c) :
    ∃ x : Point m, Inside hm x ∧ Hard c x.1 x.2 ∧ Wins hm c x := by
  obtain ⟨x,⟨inside,high⟩,nt⟩ := avoid _
    ((inside_open hm).inter (high_open hm c)) (hit_inside hm bad)
  exact ⟨x,inside,hard_of_high (hm := hm) high,wins (hm := hm) high nt⟩

end C95.Cert.Strict
