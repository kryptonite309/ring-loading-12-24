module

public import C95.Graph14
public import C95.CountTree

/-! The count tree preserves the full assignments at the optimal peak. -/
@[expose] public section
namespace C95.Ring.Lower.Graph14

def countTree : Tree 14 :=
  (.fork
    (.fork
      (.fork
        (.leaf 2 6)
        (.fork
          (.fork
            (.fork (.leaf 5 6) (.leaf 1 4))
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 1 6) (.fork (.leaf 6 6) (.leaf 0 0))) (.leaf 1 6))
                                (.leaf 1 6))
                              (.leaf 1 6))
                            (.leaf 1 6))
                          (.leaf 1 11))
                        (.leaf 1 6))
                      (.leaf 1 6))
                    (.leaf 1 6))
                  (.leaf 6 11))
                (.leaf 1 5))
              (.leaf 1 3)))
          (.leaf 1 10)))
      (.fork
        (.fork
          (.fork
            (.fork
              (.leaf 5 6)
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 4 4) (.fork (.leaf 4 4) (.leaf 0 0))) (.leaf 4 4))
                                (.leaf 4 4))
                              (.leaf 4 4))
                            (.leaf 4 4))
                          (.leaf 4 4))
                        (.leaf 4 4))
                      (.leaf 2 6))
                    (.leaf 4 6))
                  (.leaf 4 6))
                (.leaf 2 4)))
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 6 6) (.fork (.leaf 6 6) (.leaf 0 0))) (.leaf 6 6))
                                (.leaf 6 6))
                              (.leaf 6 6))
                            (.leaf 6 6))
                          (.leaf 5 5))
                        (.leaf 6 8))
                      (.leaf 5 6))
                    (.leaf 5 6))
                  (.leaf 5 6))
                (.fork
                  (.fork (.fork (.fork (.leaf 5 5) (.leaf 3 3)) (.leaf 5 6)) (.leaf 3 5))
                  (.leaf 3 5)))
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 3 3) (.fork (.leaf 3 3) (.leaf 0 0))) (.leaf 3 3))
                                (.leaf 3 3))
                              (.leaf 3 3))
                            (.leaf 3 3))
                          (.leaf 3 3))
                        (.leaf 3 3))
                      (.leaf 2 2))
                    (.leaf 0 3))
                  (.leaf 0 3))
                (.leaf 2 3))))
          (.fork
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 10 10) (.fork (.leaf 10 10) (.leaf 0 0))) (.leaf 6 6))
                                (.leaf 6 6))
                              (.leaf 6 10))
                            (.leaf 6 10))
                          (.leaf 5 10))
                        (.leaf 6 10))
                      (.leaf 6 10))
                    (.leaf 6 10))
                  (.leaf 6 10))
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 5 5) (.fork (.leaf 5 5) (.leaf 0 0))) (.leaf 5 5))
                                (.leaf 5 5))
                              (.leaf 5 5))
                            (.leaf 5 5))
                          (.leaf 5 5))
                        (.leaf 2 2))
                      (.leaf 2 5))
                    (.leaf 5 10))
                  (.leaf 5 10)))
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 2 2) (.fork (.leaf 2 2) (.leaf 0 0))) (.leaf 2 2))
                                (.leaf 2 2))
                              (.leaf 2 2))
                            (.leaf 2 2))
                          (.leaf 2 2))
                        (.leaf 2 2))
                      (.leaf 2 2))
                    (.leaf 0 12))
                  (.leaf 0 12))
                (.leaf 0 2)))
            (.fork
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 11 11) (.fork (.leaf 11 11) (.leaf 0 0))) (.leaf 2 2))
                                (.fork (.fork (.leaf 2 2) (.fork (.leaf 2 2) (.leaf 0 0))) (.leaf 2 2)))
                              (.leaf 2 11))
                            (.leaf 2 11))
                          (.leaf 2 11))
                        (.leaf 2 11))
                      (.leaf 2 11))
                    (.leaf 6 11))
                  (.leaf 6 11))
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 2 2) (.fork (.leaf 2 2) (.leaf 0 0))) (.leaf 2 2))
                                (.leaf 2 2))
                              (.leaf 2 2))
                            (.leaf 2 2))
                          (.leaf 2 2))
                        (.leaf 2 2))
                      (.leaf 2 2))
                    (.leaf 0 5))
                  (.leaf 0 5)))
              (.leaf 0 2))))
        (.fork
          (.fork
            (.fork
              (.fork
                (.leaf 9 10)
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 9 9) (.fork (.leaf 9 9) (.leaf 0 0))) (.leaf 9 9))
                                (.leaf 9 9))
                              (.leaf 5 10))
                            (.leaf 5 10))
                          (.leaf 9 10))
                        (.leaf 9 10))
                      (.leaf 9 10))
                    (.leaf 9 10))
                  (.leaf 9 10)))
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 0 9) (.fork (.leaf 12 12) (.leaf 0 0))) (.leaf 0 9))
                                (.leaf 0 12))
                              (.leaf 0 12))
                            (.leaf 0 12))
                          (.leaf 0 12))
                        (.leaf 0 12))
                      (.leaf 0 12))
                    (.leaf 0 12))
                  (.leaf 0 12))
                (.leaf 0 4)))
            (.fork
              (.fork
                (.leaf 9 11)
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 0 11) (.fork (.leaf 11 11) (.leaf 0 0))) (.leaf 0 9))
                                (.leaf 0 9))
                              (.leaf 0 11))
                            (.leaf 0 11))
                          (.leaf 0 11))
                        (.leaf 0 11))
                      (.leaf 0 11))
                    (.leaf 0 11))
                  (.leaf 0 11)))
              (.leaf 0 12)))
          (.leaf 0 10))))
    (.fork
      (.fork
        (.fork
          (.fork
            (.leaf 4 7)
            (.fork
              (.leaf 5 7)
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork (.fork (.fork (.leaf 7 7) (.leaf 3 3)) (.leaf 3 3)) (.leaf 3 7))
                      (.leaf 2 7))
                    (.leaf 3 7))
                  (.leaf 3 7))
                (.leaf 2 3))))
          (.fork
            (.fork
              (.leaf 5 7)
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 7 7) (.fork (.leaf 7 7) (.leaf 0 0))) (.leaf 7 7))
                                (.leaf 7 7))
                              (.leaf 7 7))
                            (.leaf 2 2))
                          (.leaf 2 2))
                        (.leaf 2 7))
                      (.leaf 2 7))
                    (.leaf 7 12))
                  (.leaf 7 12))
                (.leaf 2 13)))
            (.fork
              (.fork
                (.leaf 7 11)
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 7 7) (.fork (.leaf 7 7) (.leaf 0 0))) (.leaf 7 7))
                                (.leaf 7 7))
                              (.leaf 7 7))
                            (.leaf 2 2))
                          (.leaf 2 2))
                        (.leaf 2 7))
                      (.leaf 2 7))
                    (.leaf 7 11))
                  (.leaf 7 11)))
              (.leaf 2 12))))
        (.fork
          (.fork
            (.fork
              (.leaf 9 10)
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 9 9) (.fork (.leaf 12 12) (.leaf 0 0))) (.leaf 9 9))
                                (.leaf 9 12))
                              (.leaf 7 12))
                            (.leaf 1 12))
                          (.leaf 9 12))
                        (.leaf 9 12))
                      (.leaf 9 12))
                    (.leaf 9 12))
                  (.leaf 9 12))
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 1 4) (.fork (.leaf 12 12) (.leaf 13 13))) (.leaf 4 13))
                                (.leaf 1 12))
                              (.leaf 1 12))
                            (.leaf 1 12))
                          (.leaf 1 12))
                        (.leaf 1 12))
                      (.leaf 1 12))
                    (.leaf 1 12))
                  (.leaf 4 13))))
            (.fork
              (.fork
                (.leaf 9 11)
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 11 11) (.fork (.leaf 11 11) (.leaf 0 0))) (.leaf 9 9))
                                (.leaf 9 9))
                              (.leaf 7 11))
                            (.leaf 11 13))
                          (.leaf 9 11))
                        (.leaf 9 11))
                      (.leaf 9 11))
                    (.leaf 9 11))
                  (.leaf 9 11)))
              (.leaf 1 12)))
          (.leaf 10 13)))
      (.fork
        (.fork
          (.fork
            (.fork
              (.leaf 8 10)
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.leaf 8 8)
                            (.fork
                              (.fork (.fork (.fork (.leaf 10 10) (.leaf 12 12)) (.leaf 8 13)) (.leaf 8 12))
                              (.leaf 8 12)))
                          (.leaf 8 12))
                        (.leaf 8 12))
                      (.leaf 8 12))
                    (.leaf 8 12))
                  (.leaf 8 12))
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork (.fork (.leaf 4 4) (.leaf 0 0)) (.fork (.leaf 4 4) (.leaf 0 0)))
                                  (.leaf 4 13))
                                (.leaf 4 13))
                              (.leaf 4 13))
                            (.leaf 4 13))
                          (.leaf 4 13))
                        (.leaf 4 13))
                      (.leaf 8 13))
                    (.leaf 4 13))
                  (.leaf 4 13))))
            (.fork
              (.fork
                (.leaf 8 11)
                (.fork
                  (.fork
                    (.fork
                      (.fork (.fork (.fork (.leaf 8 8) (.leaf 11 13)) (.leaf 8 11)) (.leaf 8 11))
                      (.leaf 8 11))
                    (.leaf 8 11))
                  (.leaf 8 11)))
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork (.fork (.fork (.leaf 8 8) (.leaf 12 12)) (.leaf 8 13)) (.leaf 8 12))
                              (.leaf 8 12))
                            (.leaf 3 12))
                          (.leaf 8 12))
                        (.leaf 8 12))
                      (.leaf 8 12))
                    (.leaf 8 12))
                  (.leaf 8 12))
                (.fork
                  (.fork
                    (.fork
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.fork (.leaf 3 3) (.leaf 0 0)) (.leaf 12 13)) (.leaf 3 13))
                                (.leaf 3 13))
                              (.leaf 3 13))
                            (.leaf 3 13))
                          (.leaf 3 13))
                        (.leaf 3 13))
                      (.leaf 2 13))
                    (.leaf 3 13))
                  (.leaf 3 13)))))
          (.leaf 10 13))
        (.leaf 9 13))))

set_option maxHeartbeats 5000000 in
theorem tally : countTree.tally 43 rows (fun _ => 0) = some 20 := by decide +kernel

set_option maxRecDepth 4096 in
theorem optimal_count :
    (Finset.univ.filter (fun b : Fin rows.length → Bool => ∀ e, integral rows b e ≤ 43)).card = 20 :=
  count_of_tally (r := rows) countTree tally

end C95.Ring.Lower.Graph14
