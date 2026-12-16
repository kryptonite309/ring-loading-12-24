module

public import C95.Instantiate6
public import C95.Replay6

/-! Full signed-sequence bound for six items over the reals. -/
@[expose] public section
noncomputable section
namespace C95.Cert

/-- Every admissible sequence of length 6 admits a choice satisfying all cuts. -/
theorem sequenceSix : C95.Ring.SequenceBoundAt 6 1 := by
  have result := sequence_of_test (m := 6) (p := 1) (q := 1) (by decide) (by decide)
    (fun _ _ h => Size6.impossible (Size6.instantiate h))
  norm_num at result ⊢
  exact result

end C95.Cert

