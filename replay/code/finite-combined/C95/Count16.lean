module

public import C95.Graph16
public import C95.CountTree

/-! The count tree preserves the full assignments at the optimal peak. -/
@[expose] public section
namespace C95.Ring.Lower.Graph16

def countTree : Tree 16 :=
  (.fork
    (.fork
      (.fork
        (.leaf 2 7)
        (.fork
          (.fork
            (.leaf 4 7)
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.fork (.fork (.fork (.leaf 7 7) (.leaf 1 12)) (.leaf 7 12)) (.leaf 7 12))
                    (.leaf 7 12))
                  (.fork
                    (.fork (.fork (.fork (.leaf 6 6) (.leaf 1 1)) (.leaf 1 6)) (.leaf 1 6))
                    (.leaf 3 6)))
                (.fork (.fork (.leaf 1 1) (.fork (.leaf 3 3) (.leaf 1 1))) (.leaf 1 3)))
              (.leaf 1 13)))
          (.fork
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.leaf 7 7)
                          (.fork (.fork (.fork (.leaf 7 7) (.leaf 0 0)) (.leaf 7 7)) (.leaf 7 7)))
                        (.leaf 7 7))
                      (.leaf 7 7))
                    (.leaf 7 7))
                  (.leaf 5 6))
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 5 5) (.leaf 0 0)) (.leaf 5 5)) (.leaf 5 5))
                          (.leaf 5 5))
                        (.leaf 1 7))
                      (.leaf 5 7))
                    (.leaf 5 7))
                  (.leaf 1 5)))
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 7 7) (.leaf 0 0)) (.leaf 7 7)) (.leaf 7 7))
                          (.leaf 4 4))
                        (.leaf 7 13))
                      (.leaf 7 13))
                    (.leaf 4 7))
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 4 4) (.leaf 0 0)) (.leaf 4 4)) (.leaf 4 4))
                          (.leaf 4 4))
                        (.leaf 1 6))
                      (.leaf 1 6))
                    (.leaf 4 6)))
                (.leaf 1 4)))
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 12 12) (.leaf 0 0)) (.leaf 7 7)) (.leaf 7 12))
                          (.leaf 1 12))
                        (.leaf 7 12))
                      (.leaf 7 12))
                    (.leaf 7 12))
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 1 1) (.leaf 0 0)) (.leaf 1 1)) (.leaf 1 1))
                          (.leaf 1 1))
                        (.leaf 1 1))
                      (.leaf 1 1))
                    (.leaf 6 12)))
                (.leaf 1 1))
              (.leaf 1 13)))))
      (.fork
        (.fork
          (.fork
            (.leaf 4 7)
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork (.leaf 7 7) (.fork (.fork (.leaf 12 12) (.leaf 3 3)) (.leaf 3 12)))
                        (.leaf 7 12))
                      (.leaf 7 12))
                    (.leaf 7 12))
                  (.fork
                    (.fork (.fork (.fork (.leaf 6 6) (.leaf 3 3)) (.leaf 3 6)) (.leaf 5 6))
                    (.leaf 3 6)))
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 3 3) (.leaf 0 0)) (.leaf 3 3)) (.leaf 3 3))
                          (.leaf 3 3))
                        (.leaf 3 3))
                      (.leaf 5 7))
                    (.leaf 3 5))
                  (.leaf 3 5)))
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 3 3) (.leaf 0 0)) (.leaf 3 3)) (.leaf 3 13))
                          (.leaf 3 13))
                        (.leaf 3 13))
                      (.leaf 7 13))
                    (.leaf 3 13))
                  (.fork (.fork (.leaf 3 3) (.leaf 6 13)) (.leaf 3 6)))
                (.leaf 0 3))))
          (.fork
            (.fork
              (.leaf 5 7)
              (.fork
                (.fork
                  (.fork
                    (.fork (.fork (.fork (.leaf 7 7) (.leaf 4 4)) (.leaf 7 13)) (.leaf 7 13))
                    (.leaf 4 7))
                  (.leaf 4 6))
                (.leaf 0 4)))
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 7 7) (.leaf 0 0)) (.leaf 7 7)) (.leaf 7 7))
                          (.leaf 2 12))
                        (.leaf 7 12))
                      (.leaf 7 12))
                    (.leaf 7 12))
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 6 6) (.leaf 0 0)) (.leaf 6 6)) (.leaf 6 6))
                          (.leaf 2 2))
                        (.leaf 2 6))
                      (.leaf 6 12))
                    (.leaf 2 6)))
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 2 2) (.leaf 0 0)) (.leaf 2 2)) (.leaf 2 2))
                          (.leaf 2 2))
                        (.leaf 2 2))
                      (.leaf 0 0))
                    (.fork (.leaf 2 2) (.leaf 5 14)))
                  (.leaf 0 2)))
              (.leaf 2 13))))
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork
                  (.leaf 10 10)
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.leaf 10 10)
                          (.fork (.fork (.fork (.leaf 10 10) (.leaf 0 0)) (.leaf 10 10)) (.leaf 10 10)))
                        (.leaf 10 10))
                      (.leaf 10 10))
                    (.leaf 10 10)))
                (.fork
                  (.fork
                    (.fork (.fork (.fork (.leaf 10 10) (.leaf 5 5)) (.leaf 0 10)) (.leaf 5 10))
                    (.leaf 5 10))
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 5 5) (.leaf 0 0)) (.leaf 5 5)) (.leaf 5 5))
                          (.leaf 5 5))
                        (.leaf 0 10))
                      (.leaf 5 10))
                    (.leaf 5 10))))
              (.fork
                (.fork
                  (.leaf 10 13)
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 10 10) (.leaf 0 0)) (.leaf 10 10)) (.leaf 10 10))
                          (.leaf 4 4))
                        (.leaf 10 13))
                      (.leaf 10 13))
                    (.leaf 4 10)))
                (.leaf 0 4)))
            (.fork
              (.fork
                (.fork
                  (.leaf 10 12)
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 12 12) (.leaf 0 0)) (.leaf 10 10)) (.leaf 10 12))
                          (.leaf 0 12))
                        (.leaf 10 12))
                      (.leaf 10 12))
                    (.leaf 10 12)))
                (.fork
                  (.fork
                    (.leaf 0 0)
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 0 0) (.leaf 14 14)) (.leaf 0 14)) (.leaf 0 14))
                          (.leaf 0 14))
                        (.leaf 0 14))
                      (.leaf 0 14)))
                  (.leaf 0 0)))
              (.leaf 0 13)))
          (.fork
            (.fork
              (.fork
                (.leaf 11 12)
                (.fork
                  (.fork
                    (.fork (.fork (.fork (.leaf 11 11) (.leaf 0 0)) (.leaf 0 11)) (.leaf 0 11))
                    (.leaf 5 11))
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 0 0) (.leaf 0 0)) (.leaf 0 0)) (.leaf 0 0))
                          (.leaf 0 0))
                        (.leaf 0 0))
                      (.leaf 0 0))
                    (.leaf 5 11))))
              (.fork
                (.fork
                  (.leaf 11 13)
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 11 11) (.leaf 0 0)) (.leaf 11 11)) (.leaf 11 11))
                          (.leaf 0 13))
                        (.leaf 11 13))
                      (.leaf 11 13))
                    (.leaf 11 13)))
                (.leaf 0 14)))
            (.leaf 0 12)))))
    (.fork
      (.fork
        (.fork
          (.leaf 3 8)
          (.fork
            (.leaf 4 8)
            (.fork
              (.fork
                (.leaf 8 12)
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork (.fork (.leaf 8 8) (.leaf 0 0)) (.leaf 8 8))
                            (.fork (.fork (.leaf 2 2) (.leaf 0 0)) (.leaf 2 2)))
                          (.leaf 2 2))
                        (.leaf 2 8))
                      (.leaf 8 14))
                    (.leaf 2 8))
                  (.fork (.fork (.leaf 2 2) (.leaf 5 8)) (.leaf 2 8))))
              (.leaf 2 13))))
        (.fork
          (.fork
            (.fork
              (.fork
                (.leaf 8 10)
                (.fork
                  (.fork
                    (.fork (.fork (.fork (.leaf 8 10) (.leaf 5 5)) (.leaf 8 14)) (.leaf 5 8))
                    (.leaf 5 8))
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 8 8) (.leaf 0 0)) (.leaf 8 8)) (.leaf 10 10))
                          (.leaf 5 5))
                        (.fork (.leaf 8 10) (.leaf 5 5)))
                      (.leaf 5 8))
                    (.leaf 5 8))))
              (.fork
                (.fork
                  (.leaf 8 13)
                  (.fork
                    (.fork (.fork (.fork (.leaf 8 10) (.leaf 4 13)) (.leaf 8 13)) (.leaf 8 13))
                    (.leaf 8 13)))
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 4 4) (.leaf 0 0)) (.leaf 4 4)) (.leaf 4 4))
                          (.leaf 4 4))
                        (.leaf 8 14))
                      (.leaf 8 14))
                    (.leaf 4 14))
                  (.leaf 4 15))))
            (.fork
              (.fork
                (.leaf 8 12)
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork (.fork (.leaf 12 12) (.leaf 0 0)) (.leaf 8 14))
                            (.fork (.fork (.leaf 12 12) (.leaf 14 14)) (.leaf 10 14)))
                          (.leaf 12 14))
                        (.leaf 12 14))
                      (.leaf 12 14))
                    (.leaf 12 14))
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork (.fork (.leaf 1 1) (.leaf 0 0)) (.leaf 1 15))
                            (.fork (.fork (.leaf 1 1) (.leaf 15 15)) (.leaf 1 15)))
                          (.leaf 1 15))
                        (.leaf 1 15))
                      (.leaf 1 15))
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 3 3) (.leaf 15 15)) (.leaf 3 15)) (.leaf 3 15))
                          (.leaf 3 15))
                        (.leaf 3 15))
                      (.leaf 12 15)))))
              (.leaf 1 13)))
          (.fork
            (.fork
              (.fork
                (.leaf 11 12)
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.leaf 11 11)
                          (.fork (.fork (.fork (.leaf 5 5) (.leaf 14 14)) (.leaf 5 14)) (.leaf 5 14)))
                        (.leaf 11 14))
                      (.leaf 11 14))
                    (.leaf 11 14))
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 11 11) (.leaf 0 0)) (.leaf 11 11)) (.leaf 11 11))
                          (.leaf 5 5))
                        (.leaf 11 15))
                      (.leaf 5 11))
                    (.leaf 5 11))))
              (.fork
                (.leaf 11 13)
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork (.fork (.fork (.leaf 4 4) (.leaf 14 14)) (.leaf 4 14)) (.leaf 4 14))
                          (.leaf 4 14))
                        (.leaf 11 14))
                      (.leaf 11 14))
                    (.leaf 4 14))
                  (.leaf 4 15))))
            (.fork (.fork (.leaf 11 12) (.fork (.leaf 12 14) (.leaf 1 15))) (.leaf 1 13)))))
      (.fork
        (.fork
          (.fork
            (.leaf 4 9)
            (.fork
              (.fork
                (.leaf 9 12)
                (.fork
                  (.leaf 9 14)
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork (.fork (.leaf 9 9) (.leaf 0 0)) (.leaf 9 9))
                            (.fork (.fork (.leaf 9 9) (.leaf 0 0)) (.leaf 9 15)))
                          (.leaf 3 15))
                        (.leaf 9 15))
                      (.leaf 9 15))
                    (.leaf 9 15))))
              (.fork (.leaf 9 13) (.leaf 3 14))))
          (.fork
            (.fork (.leaf 5 9) (.fork (.leaf 9 13) (.fork (.leaf 9 14) (.leaf 4 15))))
            (.fork
              (.fork
                (.leaf 9 12)
                (.fork
                  (.leaf 9 14)
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork (.fork (.leaf 9 9) (.leaf 15 15)) (.leaf 9 15))
                            (.fork (.fork (.leaf 2 2) (.leaf 15 15)) (.leaf 2 15)))
                          (.leaf 2 15))
                        (.leaf 9 15))
                      (.leaf 9 15))
                    (.leaf 9 15))))
              (.leaf 2 13))))
        (.leaf 10 15))))

set_option maxHeartbeats 5000000 in
theorem tally : countTree.tally 25 rows (fun _ => 0) = some 26 := by decide +kernel

set_option maxRecDepth 4096 in
theorem optimal_count :
    (Finset.univ.filter (fun b : Fin rows.length → Bool => ∀ e, integral rows b e ≤ 25)).card = 26 :=
  count_of_tally (r := rows) countTree tally

end C95.Ring.Lower.Graph16
