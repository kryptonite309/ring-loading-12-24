module

public import C95.Instantiate7
public import C95.Replay7

/-! Full signed-sequence bound for seven items over the reals. -/
@[expose] public section
noncomputable section
namespace C95.Cert

/-- Every admissible sequence of length 7 admits a choice satisfying all cuts. -/
theorem sequenceSeven : C95.Ring.SequenceBoundAt 7 (19 / 18) := by
  have result := sequence_of_test (m := 7) (p := 19) (q := 18) (by decide) (by decide)
    (fun _ _ h => Size7.impossible (Size7.instantiate h))
  norm_num at result ⊢
  exact result

end C95.Cert

