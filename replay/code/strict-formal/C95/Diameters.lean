module

public import C95.Signed
public import C95.RealLoads
public import C95.Graph14
public import C95.Graph16
public import C95.Graph24

/-!
The numerators in the publicly recorded splits are doubled. Dividing by
twice the largest demand gives the normalized signed sequence. Each list
is matched against the corresponding graph inside the kernel.
-/
@[expose] public section
namespace C95.Ring.Lower
open Signed

/-- The rows used by the signed problem really are the antipodal demands,
with endpoints at their consecutive indices and the same doubled flows. -/
abbrev Aligned {n : ℕ} (r : Table n) (p : Pairs) (h : p.length ≤ r.length) : Prop :=
  n = 2 * p.length ∧ ∀ i : Fin p.length,
    let d := r.get ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
    d.s.val = i.val ∧ d.t.val = i.val + p.length ∧ (d.a,d.b) = p.get i

theorem normalized_flows {n : ℕ} {r : Table n} {p : Pairs} {h : p.length ≤ r.length}
    (ok : Aligned r p h) (D : ℝ) (i : Fin p.length) :
    let j : Fin r.length := ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩
    u p (2*D) i = U r j / D ∧ v p (2*D) i = V r j / D := by
  obtain ⟨_,_,eq⟩ := ok.2 i
  dsimp only [u,v,U,V]
  rw [← eq, div_div, div_div]
  exact ⟨rfl,rfl⟩

namespace Graph14
def pairs : Pairs := [(13,5),(2,12),(13,5),(10,2),(4,4),(8,10),(7,3)]
def bits (i : Fin pairs.length) := chosen ⟨i.val,Nat.lt_of_lt_of_le i.isLt (by decide)⟩
theorem recorded : (rows.take 7).map (fun d => (d.a,d.b)) = pairs := by decide +kernel
theorem aligned : Aligned rows pairs (by decide) := by decide +kernel
theorem denied : Checked 19 pairs := by decide +kernel
theorem attained : Fits 19 pairs bits := by decide +kernel
theorem sequence : Optimal pairs 18 (19 / 18) := by
  simpa only [Nat.cast_ofNat] using
    optimal_of_checks (T:=18) (by decide) (by decide +kernel) denied attained
end Graph14

namespace Graph16
def pairs : Pairs := [(6,4),(4,4),(4,6),(2,2),(3,7),(7,1),(3,7),(2,2)]
def bits (i : Fin pairs.length) := chosen ⟨i.val,Nat.lt_of_lt_of_le i.isLt (by decide)⟩
theorem recorded : (rows.take 8).map (fun d => (d.a,d.b)) = pairs := by decide +kernel
theorem aligned : Aligned rows pairs (by decide) := by decide +kernel
theorem denied : Checked 11 pairs := by decide +kernel
theorem attained : Fits 11 pairs bits := by decide +kernel
theorem sequence : Optimal pairs 10 (11 / 10) := by
  simpa only [Nat.cast_ofNat] using
    optimal_of_checks (T:=10) (by decide) (by decide +kernel) denied attained
end Graph16

namespace Graph24
def block : Pairs := [(4,4),(5,11),(12,2),(8,8),(2,12),(11,5)]
def pairs : Pairs := block ++ block
def bits (i : Fin pairs.length) := chosen ⟨i.val,Nat.lt_of_lt_of_le i.isLt (by decide)⟩
theorem recorded : (rows.take 12).map (fun d => (d.a,d.b)) = pairs := by decide +kernel
theorem aligned : Aligned rows pairs (by decide) := by decide +kernel
theorem denied : Checked 18 pairs := by decide +kernel
theorem attained : Fits 18 pairs bits := by decide +kernel
theorem sequence : Optimal pairs 16 (9 / 8) := by
  simpa only [Nat.cast_ofNat,show (18:ℝ)/16 = 9/8 by norm_num] using
    optimal_of_checks (T:=16) (by decide) (by decide +kernel) denied attained

theorem split_normalization (i : Fin 12) :
    let j : Fin 21 := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by decide)⟩
    (src rows j).val = i.val ∧ (dst rows j).val = i.val + 12 ∧
    u pairs 16 i = U rows j / 8 ∧ v pairs 16 i = V rows j / 8 := by
  have h := normalized_flows aligned 8 i
  rw [show (2:ℝ) * 8 = 16 by norm_num] at h
  exact ⟨(aligned.2 i).1, (aligned.2 i).2.1, h⟩

theorem every_signing (z : Fin 12 → ℝ)
    (hz : ∀ i, z i = v pairs 16 i ∨ z i = -u pairs 16 i) :
    ∃ k : Fin 13, 9/8 ≤
      |(∑ i : Fin 12 with i.val < k.val, z i) -
        (∑ i : Fin 12 with k.val ≤ i.val, z i)| :=
  sequence.lower z hz
end Graph24

/-- Any universal sequence constant has this lower bound, by the
particular pair of repeated blocks. No network-reduction theorem is used. -/
theorem sequence_lower_bound {c : ℝ} (h : C95.Ring.SequenceBound c) : 9/8 ≤ c :=
  Graph24.sequence.implies h

end C95.Ring.Lower
