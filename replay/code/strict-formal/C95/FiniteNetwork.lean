module

public import C95.FinitePadding
public import C95.GraphLower

/-!
# Finite cycle and sequence estimates

The first statement controls the increase at each edge separately. The
second controls the worst load from an arbitrary feasible fractional cap.
The edgewise guarantee implies the peak guarantee.
-/

@[expose] public section
noncomputable section
namespace C95.Ring

def EdgeBoundAt (n : ℕ) (c : ℝ) : Prop :=
  ∀ {m : ℕ} (s t : Fin m → Fin n) (u v : Fin m → ℝ) (D : ℝ),
    0 ≤ D → (∀ i, s i < t i) → (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
    (∀ i, u i + v i ≤ D) →
      ∃ a b : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
        (∀ i, a i + b i = u i + v i) ∧ (∀ i, a i = 0 ∨ b i = 0) ∧
        ∀ e, load s t a b e ≤ load s t u v e + c * D

def PeakBoundAt (n : ℕ) (c : ℝ) : Prop :=
  ∀ {m : ℕ} (s t : Fin m → Fin n) (u v : Fin m → ℝ) (D F : ℝ),
    0 ≤ D → (∀ i, s i < t i) → (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
    (∀ i, u i + v i ≤ D) → (∀ e, load s t u v e ≤ F) →
      ∃ a b : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
        (∀ i, a i + b i = u i + v i) ∧ (∀ i, a i = 0 ∨ b i = 0) ∧
        ∀ e, load s t a b e ≤ F + c * D

variable {m n : ℕ} {c d : ℝ}

theorem SequenceBoundAt.nonnegative (h : SequenceBoundAt m c) : 0 ≤ c := by
  obtain ⟨_, _, hk⟩ := h (fun _ => 0) (fun _ => 0)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => by norm_num)
  exact (abs_nonneg _).trans (hk ⟨0, by omega⟩)

theorem SequenceBoundAt.raise (h : SequenceBoundAt m c) (le : c ≤ d) :
    SequenceBoundAt m d := by
  intro u v hu hv cap
  obtain ⟨z, hz, hk⟩ := h u v hu hv cap
  exact ⟨z, hz, fun k => (hk k).trans le⟩

theorem SequenceBoundAt.edges (h : SequenceBoundAt m c) (size : n / 2 ≤ m) :
    EdgeBoundAt n c :=
  fun {_} s t u v D hD hst hu hv hcap =>
    roundRoutingOfLength size h.nonnegative h s t u v D hD hst hu hv hcap

theorem EdgeBoundAt.peak (h : EdgeBoundAt n c) : PeakBoundAt n c := by
  intro m s t u v D F hD hst hu hv hcap hf
  obtain ⟨a, b, ha, hb, hw, hs, he⟩ := h s t u v D hD hst hu hv hcap
  exact ⟨a, b, ha, hb, hw, hs, fun e => (he e).trans (add_le_add_left (hf e) _)⟩

/-- Subdivide the last edge without moving any demand endpoint. -/
theorem PeakBoundAt.shorten (h : PeakBoundAt n c) (hm : 0 < m) (size : m ≤ n) :
    PeakBoundAt m c := by
  intro l s t u v D F hd hst hu hv hc hf
  let S := fun i => (s i).castLE size
  let T := fun i => (t i).castLE size
  have ordered : ∀ i, S i < T i := fun i => hst i
  have flat : ∀ e, load S T u v e ≤ F := by
    intro e
    let j : Fin m := ⟨min e.val (m - 1), by omega⟩
    refine le_trans ?_ (hf j)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    have eq : S i ≤ e ∧ e < T i ↔ s i ≤ j ∧ j < t i := by
      change (s i).val ≤ e.val ∧ e.val < (t i).val ↔
        (s i).val ≤ min e.val (m-1) ∧ min e.val (m-1) < (t i).val
      omega
    simp only [eq]
  obtain ⟨a,b,ha,hb,hw,hs,he⟩ := h S T u v D F hd ordered hu hv hc flat
  exact ⟨a,b,ha,hb,hw,hs,fun e => he (e.castLE size)⟩

theorem PeakBoundAt.lower {r : Lower.Table n} {b : Fin r.length → Bool} {D F M : ℝ}
    (h : PeakBoundAt n c) (opt : Lower.Optima r b D F M) : M ≤ F + c * D := by
  obtain ⟨i,hi⟩ := opt.maximum
  have hd := (opt.positive i).le.trans_eq hi
  obtain ⟨x,y,hx,hy,hs,hp,he⟩ := h (Lower.src r) (Lower.dst r) (Lower.U r) (Lower.V r)
    D F hd opt.ordered opt.split.1 opt.split.2.1
    (fun i => (opt.split.2.2 i).trans_le (opt.cap i)) (fun e => (opt.flat e).le)
  obtain ⟨e,hle⟩ := opt.integral_min x y ⟨⟨hx,hy,fun j => (hs j).trans (opt.split.2.2 j)⟩,hp⟩
  exact hle.trans (he e)

private def crossing : Lower.Table 4 := [⟨0,2,1,1,1⟩, ⟨1,3,1,1,1⟩]

private theorem four : Lower.Optima crossing (fun _ => false) 1 1 2 := by
  have opt := Lower.optima_of_checks (D := 1) (F := 2) (M := 2) (e := 0) (f := 2)
    crossing (by decide +kernel) (fun _ => false) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at opt
  exact opt

theorem PeakBoundAt.unit (h : PeakBoundAt n c) (hn : 4 ≤ n) : 1 ≤ c := by
  linarith only [PeakBoundAt.lower (h.shorten (by decide) hn) four]

theorem PeakBoundAt.fourteen (h : PeakBoundAt n c) (hn : 14 ≤ n) : 19 / 18 ≤ c := by
  linarith only [PeakBoundAt.lower (h.shorten (by decide) hn) Lower.Graph14.exact_peaks]

theorem PeakBoundAt.sixteen (h : PeakBoundAt n c) (hn : 16 ≤ n) : 11 / 10 ≤ c := by
  linarith only [PeakBoundAt.lower (h.shorten (by decide) hn) Lower.Graph16.exact_peaks]

theorem PeakBoundAt.twentyFour (h : PeakBoundAt n c) (hn : 24 ≤ n) : 9 / 8 ≤ c := by
  linarith only [PeakBoundAt.lower (h.shorten (by decide) hn) Lower.Graph24.exact_peaks]

end C95.Ring
