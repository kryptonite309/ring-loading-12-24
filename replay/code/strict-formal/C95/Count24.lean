module

public import C95.Graph24
public import C95.CountTree

/-! The count tree preserves the full assignments at the optimal peak. -/
@[expose] public section
namespace C95.Ring.Lower.Graph24

def countTree : Tree 24 :=
  (.fork
    (.fork
      (.fork
        (.fork
          (.leaf 3 11)
          (.fork
            (.leaf 4 11)
            (.fork
              (.fork
                (.fork
                  (.leaf 7 11)
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 16)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.leaf 9 11)
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 11 11) (.fork (.leaf 11 11) (.leaf 0 0))) (.leaf 11 11))
                                      (.leaf 11 11))
                                    (.leaf 2 16)))
                                (.leaf 2 11))
                              (.leaf 2 11))
                            (.leaf 11 16))
                          (.leaf 2 9)))
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork (.leaf 11 11) (.leaf 2 21))
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 2 6) (.fork (.leaf 21 21) (.leaf 0 0))) (.leaf 2 21))
                                      (.leaf 2 6))
                                    (.leaf 2 21)))
                                (.leaf 2 11))
                              (.leaf 2 11))
                            (.leaf 11 21))
                          (.leaf 2 10))
                        (.leaf 2 6)))
                    (.fork (.fork (.leaf 10 20) (.leaf 2 6)) (.leaf 2 21))))
                (.fork
                  (.leaf 7 11)
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 2 11) (.fork (.leaf 11 11) (.leaf 0 0))) (.leaf 2 11))
                                      (.leaf 2 11))
                                    (.leaf 2 9))
                                  (.leaf 2 19))
                                (.leaf 2 11))
                              (.leaf 2 11))
                            (.leaf 11 19))
                          (.leaf 2 9)))
                      (.leaf 2 21))
                    (.leaf 2 20))))
              (.leaf 2 17))))
        (.fork
          (.fork
            (.leaf 4 11)
            (.fork
              (.fork
                (.fork
                  (.leaf 7 11)
                  (.fork
                    (.fork
                      (.leaf 9 14)
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork (.fork (.fork (.leaf 11 11) (.leaf 6 6)) (.leaf 6 14)) (.leaf 6 11))
                              (.leaf 11 21))
                            (.leaf 6 11))
                          (.leaf 6 10))
                        (.leaf 1 6)))
                    (.fork (.fork (.leaf 10 20) (.leaf 1 6)) (.leaf 6 21))))
                (.fork
                  (.leaf 7 11)
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 11 11) (.fork (.leaf 11 11) (.leaf 0 0))) (.leaf 11 11))
                                      (.leaf 11 11))
                                    (.leaf 1 9))
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 14 14) (.fork (.leaf 14 14) (.leaf 0 0))) (.leaf 1 14))
                                      (.leaf 1 5))
                                    (.leaf 1 5)))
                                (.leaf 1 11))
                              (.leaf 1 11))
                            (.leaf 5 11))
                          (.leaf 1 9)))
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 11 11) (.fork (.leaf 21 21) (.leaf 0 0))) (.leaf 11 21))
                                      (.leaf 11 11))
                                    (.leaf 5 21))
                                  (.leaf 5 21))
                                (.leaf 11 21))
                              (.leaf 11 21))
                            (.leaf 11 21))
                          (.leaf 1 5))
                        (.leaf 1 5)))
                    (.leaf 5 20))))
              (.fork
                (.fork
                  (.fork
                    (.fork (.leaf 9 17) (.fork (.leaf 10 17) (.leaf 1 8)))
                    (.fork
                      (.fork
                        (.leaf 10 17)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 17 17) (.fork (.leaf 17 17) (.leaf 0 0))) (.leaf 1 7))
                                      (.leaf 1 7))
                                    (.leaf 1 17))
                                  (.leaf 1 17))
                                (.leaf 1 17))
                              (.leaf 1 17))
                            (.leaf 7 17))
                          (.leaf 1 7)))
                      (.leaf 7 21)))
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 19 19) (.fork (.leaf 19 19) (.leaf 1 1))) (.leaf 1 19))
                                      (.leaf 1 11))
                                    (.leaf 1 19))
                                  (.leaf 1 19))
                                (.leaf 1 19))
                              (.leaf 1 19))
                            (.leaf 11 19))
                          (.leaf 1 9)))
                      (.leaf 3 21))
                    (.leaf 3 20)))
                (.leaf 1 18))))
          (.leaf 1 15)))
      (.fork
        (.fork
          (.fork
            (.leaf 4 13)
            (.fork
              (.fork
                (.fork
                  (.leaf 7 13)
                  (.fork
                    (.fork
                      (.leaf 9 13)
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 13 13) (.leaf 6 21)) (.leaf 13 21))
                                (.leaf 13 21))
                              (.leaf 13 21))
                            (.leaf 13 21))
                          (.leaf 6 10))
                        (.leaf 6 8)))
                    (.fork
                      (.fork
                        (.leaf 10 20)
                        (.fork (.fork (.fork (.leaf 6 6) (.leaf 13 20)) (.leaf 6 13)) (.leaf 3 6)))
                      (.leaf 6 21))))
                (.fork
                  (.leaf 7 13)
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 13 13) (.fork (.leaf 13 13) (.leaf 0 0))) (.leaf 13 13))
                                      (.leaf 13 13))
                                    (.leaf 9 9))
                                  (.leaf 13 19))
                                (.leaf 13 19))
                              (.leaf 9 13))
                            (.leaf 9 13))
                          (.leaf 5 9)))
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 13 13) (.leaf 21 21)) (.leaf 13 21))
                                      (.leaf 13 13))
                                    (.leaf 5 21))
                                  (.leaf 13 21))
                                (.leaf 13 21))
                              (.leaf 13 21))
                            (.leaf 13 21))
                          (.leaf 3 5))
                        (.leaf 3 5)))
                    (.leaf 5 20))))
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.leaf 9 17)
                      (.fork
                        (.leaf 10 17)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 8 8) (.fork (.leaf 8 8) (.leaf 0 0))) (.leaf 8 8))
                                      (.leaf 8 8))
                                    (.leaf 8 8))
                                  (.leaf 7 17))
                                (.leaf 3 17))
                              (.leaf 8 17))
                            (.leaf 8 17))
                          (.leaf 3 8))))
                    (.fork
                      (.fork
                        (.leaf 10 17)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork
                                        (.fork (.leaf 17 17) (.fork (.leaf 17 17) (.leaf 0 0)))
                                        (.fork (.leaf 7 7) (.fork (.leaf 7 7) (.leaf 0 0))))
                                      (.leaf 7 7))
                                    (.leaf 7 17))
                                  (.leaf 7 17))
                                (.leaf 13 17))
                              (.leaf 13 17))
                            (.leaf 7 17))
                          (.leaf 3 7)))
                      (.leaf 7 21)))
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 19 19) (.fork (.leaf 19 19) (.leaf 0 0))) (.leaf 19 19))
                                      (.leaf 3 13))
                                    (.leaf 3 19))
                                  (.leaf 3 19))
                                (.leaf 3 19))
                              (.leaf 3 19))
                            (.leaf 13 19))
                          (.leaf 3 9)))
                      (.leaf 3 21))
                    (.leaf 3 20)))
                (.fork
                  (.fork
                    (.fork
                      (.leaf 9 18)
                      (.fork
                        (.fork (.leaf 13 18) (.leaf 3 10))
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 3 18) (.fork (.leaf 18 18) (.leaf 0 0))) (.leaf 3 4))
                                      (.leaf 3 4))
                                    (.leaf 3 18))
                                  (.leaf 3 18))
                                (.leaf 3 18))
                              (.leaf 3 18))
                            (.leaf 8 18))
                          (.leaf 3 8))))
                    (.fork
                      (.fork
                        (.leaf 10 20)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.fork (.leaf 18 20) (.leaf 3 4)) (.leaf 3 20)) (.leaf 3 20))
                                (.leaf 3 20))
                              (.leaf 3 20))
                            (.leaf 18 22))
                          (.leaf 3 7)))
                      (.leaf 3 21)))
                  (.leaf 3 19)))))
          (.fork
            (.fork
              (.fork
                (.leaf 6 15)
                (.fork
                  (.leaf 7 15)
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.fork
                            (.fork
                              (.fork (.fork (.fork (.leaf 13 15) (.leaf 9 19)) (.leaf 5 15)) (.leaf 5 15))
                              (.leaf 9 15))
                            (.leaf 9 15))
                          (.leaf 5 9)))
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 13 15) (.leaf 5 21)) (.leaf 13 21))
                                (.leaf 13 21))
                              (.leaf 13 21))
                            (.leaf 13 21))
                          (.leaf 5 10))
                        (.fork (.fork (.fork (.leaf 5 5) (.leaf 15 22)) (.leaf 5 15)) (.leaf 0 5))))
                    (.leaf 5 20))))
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.leaf 9 15)
                      (.fork
                        (.leaf 10 17)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.fork (.leaf 15 15) (.leaf 8 8)) (.leaf 8 17)) (.leaf 7 15))
                                (.leaf 13 17))
                              (.leaf 8 15))
                            (.leaf 8 15))
                          (.leaf 4 8))))
                    (.fork
                      (.fork
                        (.leaf 10 17)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.fork (.leaf 15 15) (.leaf 7 7)) (.leaf 7 17)) (.leaf 7 15))
                                (.leaf 13 17))
                              (.leaf 13 17))
                            (.leaf 7 15))
                          (.leaf 0 7)))
                      (.leaf 7 21)))
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.leaf 15 15)
                                      (.fork (.fork (.leaf 13 13) (.fork (.leaf 13 13) (.leaf 0 0))) (.leaf 13 13)))
                                    (.leaf 4 19))
                                  (.leaf 13 19))
                                (.leaf 13 19))
                              (.leaf 13 19))
                            (.leaf 13 19))
                          (.leaf 0 4)))
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork (.leaf 15 21) (.fork (.fork (.leaf 4 4) (.leaf 21 21)) (.leaf 4 21)))
                                    (.leaf 4 21))
                                  (.leaf 4 21))
                                (.leaf 4 21))
                              (.leaf 13 21))
                            (.leaf 13 21))
                          (.leaf 0 4))
                        (.leaf 4 22)))
                    (.leaf 4 20)))
                (.fork
                  (.fork
                    (.fork
                      (.leaf 9 18)
                      (.fork
                        (.fork
                          (.leaf 13 18)
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 10 10) (.fork (.leaf 10 10) (.leaf 0 0))) (.leaf 10 10))
                                      (.leaf 10 10))
                                    (.leaf 4 18))
                                  (.leaf 4 18))
                                (.leaf 4 18))
                              (.leaf 10 18))
                            (.leaf 10 18)))
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork
                                        (.fork (.leaf 18 18) (.fork (.leaf 18 18) (.leaf 0 0)))
                                        (.fork (.leaf 4 4) (.fork (.leaf 4 4) (.leaf 0 0))))
                                      (.leaf 4 4))
                                    (.leaf 4 18))
                                  (.leaf 4 18))
                                (.leaf 4 18))
                              (.leaf 18 22))
                            (.leaf 18 22))
                          (.leaf 0 4))))
                    (.fork
                      (.fork
                        (.leaf 10 20)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.fork (.leaf 18 20) (.leaf 4 4)) (.leaf 4 20)) (.leaf 4 20))
                                (.leaf 4 20))
                              (.leaf 18 22))
                            (.leaf 18 22))
                          (.leaf 0 4)))
                      (.leaf 4 21)))
                  (.leaf 4 19))))
            (.fork
              (.fork
                (.fork
                  (.leaf 7 16)
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 16)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork (.fork (.leaf 16 16) (.leaf 13 13)) (.leaf 16 16))
                                  (.leaf 13 16))
                                (.leaf 13 16))
                              (.leaf 13 16))
                            (.leaf 13 16))
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 9 9) (.fork (.leaf 9 9) (.leaf 0 0))) (.leaf 9 9))
                                      (.leaf 9 9))
                                    (.leaf 9 9))
                                  (.leaf 0 16))
                                (.leaf 0 16))
                              (.leaf 0 9))
                            (.leaf 0 9))))
                      (.fork
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.leaf 16 21)
                                      (.fork (.fork (.leaf 13 13) (.fork (.leaf 13 13) (.leaf 0 0))) (.leaf 13 13)))
                                    (.leaf 16 21))
                                  (.leaf 13 21))
                                (.leaf 13 21))
                              (.leaf 13 21))
                            (.leaf 13 21))
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 2 10) (.fork (.leaf 0 0) (.leaf 0 0))) (.leaf 0 10))
                                      (.leaf 0 10))
                                    (.leaf 0 6))
                                  (.leaf 0 6))
                                (.leaf 0 6))
                              (.leaf 0 10))
                            (.leaf 0 10)))
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 2 16) (.fork (.leaf 22 22) (.leaf 0 0))) (.leaf 2 22))
                                      (.leaf 2 22))
                                    (.leaf 2 22))
                                  (.leaf 2 22))
                                (.leaf 2 22))
                              (.leaf 2 22))
                            (.leaf 16 22))
                          (.leaf 0 6))))
                    (.fork
                      (.fork
                        (.leaf 10 20)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.fork (.leaf 16 20) (.leaf 2 22)) (.leaf 2 20)) (.leaf 2 20))
                                (.leaf 2 20))
                              (.leaf 2 20))
                            (.leaf 6 20))
                          (.leaf 0 6)))
                      (.leaf 2 21))))
                (.fork
                  (.fork
                    (.fork
                      (.leaf 9 16)
                      (.fork
                        (.fork
                          (.leaf 13 16)
                          (.fork
                            (.fork
                              (.fork (.fork (.fork (.leaf 10 10) (.leaf 8 16)) (.leaf 0 16)) (.leaf 0 16))
                              (.leaf 10 16))
                            (.leaf 10 16)))
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 16 16) (.fork (.leaf 16 16) (.leaf 0 0))) (.leaf 16 16))
                                      (.leaf 8 8))
                                    (.leaf 8 16))
                                  (.leaf 16 22))
                                (.leaf 16 22))
                              (.leaf 8 16))
                            (.leaf 8 16))
                          (.leaf 0 8))))
                    (.fork
                      (.fork
                        (.leaf 10 16)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.leaf 16 16)
                                      (.fork (.fork (.leaf 7 7) (.fork (.leaf 22 22) (.leaf 0 0))) (.leaf 7 22)))
                                    (.leaf 16 22))
                                  (.leaf 16 22))
                                (.leaf 16 22))
                              (.leaf 16 22))
                            (.leaf 16 22))
                          (.leaf 0 7)))
                      (.leaf 7 21)))
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.leaf 19 19)
                                      (.fork (.fork (.leaf 19 19) (.leaf 22 22)) (.leaf 19 22)))
                                    (.leaf 19 22))
                                  (.leaf 19 22))
                                (.leaf 19 22))
                              (.leaf 19 22))
                            (.leaf 19 22))
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 2 9) (.fork (.leaf 0 0) (.leaf 0 0))) (.leaf 0 9))
                                      (.leaf 0 9))
                                    (.leaf 0 9))
                                  (.leaf 0 19))
                                (.leaf 0 19))
                              (.leaf 0 9))
                            (.leaf 0 9))))
                      (.leaf 2 21))
                    (.leaf 2 20))))
              (.leaf 0 17))))
        (.fork
          (.fork
            (.leaf 4 14)
            (.fork
              (.fork
                (.fork
                  (.leaf 7 14)
                  (.fork
                    (.fork
                      (.leaf 9 14)
                      (.fork
                        (.fork
                          (.leaf 14 21)
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 14 14) (.fork (.leaf 14 14) (.leaf 0 0))) (.leaf 14 14))
                                      (.leaf 0 10))
                                    (.leaf 0 6))
                                  (.leaf 0 14))
                                (.leaf 0 14))
                              (.leaf 0 14))
                            (.leaf 0 14)))
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.fork (.leaf 14 14) (.leaf 6 22)) (.leaf 6 22)) (.leaf 14 22))
                                (.leaf 14 22))
                              (.leaf 14 22))
                            (.leaf 14 22))
                          (.leaf 0 6))))
                    (.fork
                      (.fork
                        (.leaf 10 20)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.fork (.leaf 14 20) (.leaf 6 22)) (.leaf 6 20)) (.leaf 14 22))
                                (.leaf 14 22))
                              (.leaf 14 22))
                            (.leaf 14 22))
                          (.leaf 0 6)))
                      (.leaf 6 21))))
                (.fork
                  (.fork
                    (.leaf 8 14)
                    (.fork
                      (.fork
                        (.leaf 10 16)
                        (.fork
                          (.fork
                            (.fork
                              (.fork (.fork (.fork (.leaf 14 14) (.leaf 7 16)) (.leaf 7 14)) (.leaf 14 22))
                              (.leaf 14 22))
                            (.leaf 7 14))
                          (.leaf 0 7)))
                      (.leaf 7 21)))
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.leaf 14 14)
                                      (.fork (.fork (.leaf 14 14) (.fork (.leaf 14 14) (.leaf 0 0))) (.leaf 14 14)))
                                    (.leaf 19 22))
                                  (.leaf 14 22))
                                (.leaf 14 22))
                              (.leaf 14 22))
                            (.leaf 14 22))
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 9 9) (.fork (.leaf 0 0) (.leaf 0 0))) (.leaf 0 9))
                                      (.leaf 0 9))
                                    (.leaf 0 9))
                                  (.leaf 0 14))
                                (.leaf 0 14))
                              (.leaf 0 9))
                            (.leaf 0 9))))
                      (.fork
                        (.fork
                          (.leaf 14 21)
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork (.fork (.fork (.leaf 5 5) (.leaf 0 21)) (.leaf 0 5)) (.leaf 0 5))
                                    (.leaf 0 5))
                                  (.leaf 0 5))
                                (.leaf 0 5))
                              (.leaf 0 14))
                            (.leaf 0 5)))
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 14 14) (.leaf 22 22)) (.leaf 14 22))
                                      (.leaf 5 22))
                                    (.leaf 5 22))
                                  (.leaf 14 22))
                                (.leaf 14 22))
                              (.leaf 14 22))
                            (.leaf 14 22))
                          (.leaf 0 5))))
                    (.leaf 5 20))))
              (.leaf 0 17)))
          (.leaf 0 15))))
    (.fork
      (.fork
        (.fork
          (.leaf 3 12)
          (.fork
            (.fork
              (.leaf 5 12)
              (.fork
                (.fork
                  (.leaf 7 12)
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork (.leaf 12 12) (.leaf 4 4))
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 4 4) (.fork (.leaf 4 4) (.leaf 0 0))) (.leaf 4 4))
                                      (.leaf 4 4))
                                    (.leaf 4 4)))
                                (.leaf 4 12))
                              (.leaf 12 19))
                            (.leaf 12 19))
                          (.leaf 4 9)))
                      (.fork (.fork (.leaf 12 21) (.leaf 4 10)) (.leaf 4 22)))
                    (.leaf 4 20)))
                (.fork
                  (.fork
                    (.fork
                      (.leaf 9 18)
                      (.fork
                        (.fork (.leaf 12 18) (.leaf 4 10))
                        (.fork (.fork (.fork (.leaf 4 4) (.leaf 2 8)) (.leaf 7 12)) (.leaf 4 8))))
                    (.fork
                      (.fork
                        (.leaf 10 20)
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
                              (.leaf 12 20))
                            (.leaf 12 20))
                          (.leaf 2 7)))
                      (.leaf 4 21)))
                  (.leaf 4 19))))
            (.fork
              (.fork
                (.fork
                  (.leaf 7 12)
                  (.fork
                    (.fork
                      (.fork (.leaf 10 16) (.fork (.leaf 12 16) (.leaf 2 9)))
                      (.fork
                        (.fork (.leaf 12 21) (.leaf 2 10))
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 2 6) (.fork (.leaf 6 6) (.leaf 0 0))) (.leaf 2 6))
                                      (.leaf 2 6))
                                    (.leaf 2 6))
                                  (.leaf 2 6))
                                (.leaf 2 6))
                              (.leaf 2 8))
                            (.leaf 6 8))
                          (.leaf 2 6))))
                    (.fork
                      (.fork
                        (.leaf 10 20)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork (.fork (.fork (.leaf 2 6) (.leaf 20 20)) (.leaf 2 20)) (.leaf 2 6))
                                    (.leaf 2 20))
                                  (.leaf 2 20))
                                (.leaf 2 20))
                              (.leaf 2 20))
                            (.leaf 6 20))
                          (.leaf 2 6)))
                      (.leaf 2 21))))
                (.fork
                  (.fork
                    (.fork
                      (.leaf 9 16)
                      (.fork
                        (.fork (.leaf 12 16) (.leaf 2 10))
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 8 8) (.fork (.leaf 8 8) (.leaf 0 0))) (.leaf 8 8))
                                      (.leaf 8 8))
                                    (.leaf 8 8))
                                  (.leaf 7 7))
                                (.leaf 2 12))
                              (.leaf 2 8))
                            (.leaf 7 12))
                          (.leaf 2 8))))
                    (.fork
                      (.fork
                        (.leaf 10 16)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 12 12) (.fork (.leaf 12 12) (.leaf 0 0))) (.leaf 12 12))
                                      (.leaf 12 12))
                                    (.leaf 7 7))
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 7 7) (.fork (.leaf 7 7) (.leaf 0 0))) (.leaf 7 7))
                                      (.leaf 7 7))
                                    (.leaf 7 7)))
                                (.leaf 12 16))
                              (.leaf 12 16))
                            (.leaf 7 12))
                          (.leaf 2 7)))
                      (.leaf 7 21)))
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 19 19) (.fork (.leaf 19 19) (.leaf 0 0))) (.leaf 19 19))
                                      (.leaf 12 12))
                                    (.leaf 2 19))
                                  (.leaf 2 19))
                                (.leaf 12 19))
                              (.leaf 12 19))
                            (.leaf 12 19))
                          (.leaf 2 9)))
                      (.leaf 2 21))
                    (.leaf 2 20))))
              (.leaf 2 17))))
        (.fork
          (.fork
            (.leaf 4 14)
            (.fork
              (.fork
                (.fork
                  (.leaf 7 14)
                  (.fork
                    (.fork
                      (.leaf 9 14)
                      (.fork
                        (.fork (.leaf 12 21) (.leaf 6 10))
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
                                (.leaf 6 6))
                              (.leaf 1 8))
                            (.leaf 6 8))
                          (.leaf 1 6))))
                    (.fork
                      (.fork
                        (.leaf 10 20)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 6 6) (.fork (.leaf 20 20) (.leaf 0 0))) (.leaf 6 20))
                                      (.leaf 6 6))
                                    (.leaf 6 20))
                                  (.leaf 6 20))
                                (.leaf 6 20))
                              (.leaf 12 20))
                            (.leaf 6 20))
                          (.leaf 1 6)))
                      (.leaf 6 21))))
                (.fork
                  (.fork
                    (.leaf 8 14)
                    (.fork
                      (.fork
                        (.leaf 10 16)
                        (.fork
                          (.fork
                            (.fork
                              (.fork (.fork (.fork (.leaf 12 14) (.leaf 7 7)) (.leaf 7 14)) (.leaf 12 16))
                              (.leaf 12 16))
                            (.leaf 7 14))
                          (.leaf 1 7)))
                      (.leaf 7 21)))
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.leaf 12 14) (.leaf 1 19)) (.fork (.leaf 12 14) (.leaf 1 19)))
                                (.leaf 12 19))
                              (.leaf 12 19))
                            (.leaf 12 19))
                          (.leaf 1 9)))
                      (.fork (.fork (.leaf 12 21) (.leaf 1 5)) (.leaf 1 5)))
                    (.leaf 5 20))))
              (.fork
                (.fork
                  (.fork
                    (.fork
                      (.leaf 9 17)
                      (.fork
                        (.leaf 10 17)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.leaf 17 17) (.fork (.leaf 8 8) (.fork (.leaf 8 8) (.leaf 0 0))))
                                      (.leaf 1 8))
                                    (.leaf 1 17))
                                  (.leaf 1 17))
                                (.leaf 1 17))
                              (.leaf 1 17))
                            (.leaf 8 17))
                          (.leaf 1 8))))
                    (.fork
                      (.fork
                        (.leaf 10 17)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.fork (.leaf 17 20) (.leaf 12 12)) (.leaf 1 17)) (.leaf 1 17))
                                (.leaf 12 17))
                              (.leaf 12 17))
                            (.leaf 12 17))
                          (.leaf 1 7)))
                      (.leaf 7 21)))
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.fork (.leaf 19 19) (.leaf 1 12)) (.leaf 1 19)) (.leaf 1 19))
                                (.leaf 1 19))
                              (.leaf 1 19))
                            (.leaf 12 19))
                          (.leaf 1 9)))
                      (.leaf 3 21))
                    (.leaf 3 20)))
                (.leaf 1 18))))
          (.leaf 1 15)))
      (.fork
        (.fork
          (.fork
            (.leaf 4 13)
            (.fork
              (.fork
                (.fork
                  (.leaf 7 13)
                  (.fork
                    (.fork
                      (.leaf 9 13)
                      (.fork
                        (.fork (.leaf 13 21) (.leaf 6 10))
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 13 13) (.fork (.leaf 13 13) (.leaf 0 0))) (.leaf 13 13))
                                      (.leaf 13 13))
                                    (.leaf 6 6))
                                  (.leaf 6 13))
                                (.leaf 6 13))
                              (.leaf 8 13))
                            (.leaf 6 13))
                          (.leaf 6 8))))
                    (.fork (.fork (.leaf 10 20) (.fork (.leaf 13 20) (.leaf 3 6))) (.leaf 6 21))))
                (.fork
                  (.leaf 7 13)
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.leaf 13 19)
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 9 9) (.fork (.leaf 9 9) (.leaf 0 0))) (.leaf 9 9))
                                      (.leaf 9 9))
                                    (.leaf 9 9))
                                  (.leaf 5 5))
                                (.leaf 5 5))
                              (.leaf 3 9))
                            (.leaf 5 9))))
                      (.fork
                        (.fork
                          (.leaf 13 21)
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
                              (.leaf 3 10))
                            (.leaf 5 10)))
                        (.fork
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 5 5) (.fork (.leaf 22 22) (.leaf 0 0))) (.leaf 5 22))
                                      (.leaf 5 22))
                                    (.leaf 5 22))
                                  (.leaf 5 22))
                                (.leaf 5 22))
                              (.leaf 3 22))
                            (.leaf 5 22))
                          (.leaf 3 5))))
                    (.leaf 5 20))))
              (.fork
                (.fork
                  (.fork
                    (.fork (.leaf 9 17) (.fork (.leaf 10 17) (.fork (.leaf 13 17) (.leaf 3 8))))
                    (.fork
                      (.fork
                        (.leaf 10 17)
                        (.fork
                          (.leaf 13 17)
                          (.fork (.fork (.fork (.leaf 7 7) (.leaf 3 4)) (.leaf 3 9)) (.leaf 7 23))))
                      (.leaf 7 21)))
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.leaf 13 19)
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 3 4) (.fork (.leaf 4 4) (.leaf 0 0))) (.leaf 3 4))
                                      (.leaf 3 4))
                                    (.leaf 3 4))
                                  (.leaf 3 4))
                                (.leaf 3 4))
                              (.leaf 3 9))
                            (.leaf 9 23))))
                      (.leaf 3 21))
                    (.leaf 3 20)))
                (.fork
                  (.fork
                    (.fork
                      (.leaf 9 18)
                      (.fork
                        (.fork
                          (.leaf 13 18)
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.leaf 18 18) (.fork (.leaf 3 10) (.fork (.leaf 10 10) (.leaf 0 0))))
                                      (.leaf 3 10))
                                    (.leaf 3 18))
                                  (.leaf 3 18))
                                (.leaf 3 18))
                              (.leaf 3 18))
                            (.leaf 10 18)))
                        (.fork (.leaf 18 22) (.leaf 4 23))))
                    (.fork (.fork (.leaf 10 20) (.fork (.leaf 18 22) (.leaf 4 23))) (.leaf 3 21)))
                  (.leaf 3 19)))))
          (.fork
            (.fork
              (.fork
                (.leaf 6 15)
                (.fork
                  (.leaf 7 15)
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.leaf 13 19)
                          (.fork
                            (.fork
                              (.fork
                                (.fork (.fork (.fork (.leaf 15 15) (.leaf 9 9)) (.leaf 9 9)) (.leaf 5 15))
                                (.leaf 5 15))
                              (.leaf 9 15))
                            (.leaf 9 15))))
                      (.fork
                        (.fork
                          (.leaf 13 21)
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 15 15) (.fork (.leaf 15 15) (.leaf 0 0))) (.leaf 15 15))
                                      (.leaf 5 5))
                                    (.leaf 5 5))
                                  (.leaf 5 15))
                                (.leaf 5 15))
                              (.leaf 15 23))
                            (.leaf 5 15)))
                        (.fork (.leaf 15 22) (.leaf 5 23))))
                    (.leaf 5 20))))
              (.fork
                (.fork
                  (.fork
                    (.fork (.leaf 9 15) (.fork (.leaf 10 17) (.fork (.leaf 13 17) (.leaf 8 23))))
                    (.fork
                      (.fork
                        (.leaf 10 17)
                        (.fork
                          (.leaf 13 17)
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 7 7) (.fork (.leaf 7 7) (.leaf 0 0))) (.leaf 7 7))
                                      (.leaf 7 7))
                                    (.leaf 7 7))
                                  (.leaf 7 7))
                                (.leaf 15 23))
                              (.leaf 15 23))
                            (.leaf 7 23))))
                      (.leaf 7 21)))
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 19)
                        (.fork
                          (.leaf 13 19)
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 4 4) (.fork (.leaf 0 0) (.leaf 0 0))) (.leaf 4 23))
                                      (.leaf 4 23))
                                    (.leaf 4 23))
                                  (.leaf 4 23))
                                (.leaf 4 23))
                              (.leaf 15 23))
                            (.leaf 15 23))))
                      (.fork
                        (.fork
                          (.leaf 13 21)
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork (.fork (.fork (.leaf 4 4) (.leaf 21 21)) (.leaf 4 21)) (.leaf 4 23))
                                    (.leaf 4 21))
                                  (.leaf 4 21))
                                (.leaf 4 21))
                              (.leaf 15 23))
                            (.leaf 15 23)))
                        (.leaf 4 22)))
                    (.leaf 4 20)))
                (.fork
                  (.fork
                    (.fork
                      (.leaf 9 18)
                      (.fork
                        (.fork
                          (.leaf 13 18)
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork (.fork (.leaf 15 18) (.leaf 10 23)) (.leaf 18 23))
                                  (.leaf 18 23))
                                (.leaf 18 23))
                              (.leaf 18 23))
                            (.leaf 18 23)))
                        (.fork (.leaf 18 22) (.leaf 4 23))))
                    (.fork (.fork (.leaf 10 20) (.fork (.leaf 18 22) (.leaf 4 23))) (.leaf 4 21)))
                  (.leaf 19 23))))
            (.fork
              (.fork
                (.fork
                  (.leaf 7 16)
                  (.fork
                    (.fork
                      (.fork
                        (.leaf 10 16)
                        (.fork
                          (.leaf 13 16)
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 16 16) (.fork (.leaf 16 16) (.leaf 0 0))) (.leaf 16 16))
                                      (.leaf 9 23))
                                    (.leaf 16 23))
                                  (.leaf 16 23))
                                (.leaf 16 23))
                              (.leaf 16 23))
                            (.leaf 16 23))))
                      (.fork
                        (.fork
                          (.leaf 13 21)
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 16 16) (.leaf 21 21)) (.leaf 16 21))
                                      (.leaf 10 23))
                                    (.leaf 16 23))
                                  (.leaf 16 23))
                                (.leaf 16 23))
                              (.leaf 16 23))
                            (.leaf 16 23)))
                        (.fork (.leaf 16 22) (.leaf 6 23))))
                    (.fork (.fork (.leaf 10 20) (.fork (.leaf 16 22) (.leaf 6 23))) (.leaf 2 21))))
                (.fork
                  (.fork
                    (.fork
                      (.leaf 9 16)
                      (.fork
                        (.fork
                          (.leaf 13 16)
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork (.fork (.leaf 16 16) (.leaf 10 10)) (.leaf 16 23))
                                  (.leaf 16 23))
                                (.leaf 16 23))
                              (.leaf 10 16))
                            (.leaf 10 16)))
                        (.fork (.leaf 16 22) (.leaf 8 23))))
                    (.fork
                      (.fork
                        (.leaf 10 16)
                        (.fork
                          (.leaf 16 22)
                          (.fork
                            (.fork
                              (.fork
                                (.fork
                                  (.fork
                                    (.fork
                                      (.fork (.fork (.leaf 7 7) (.fork (.leaf 0 0) (.leaf 23 23))) (.leaf 7 23))
                                      (.leaf 7 23))
                                    (.leaf 7 23))
                                  (.leaf 7 23))
                                (.leaf 16 23))
                              (.leaf 16 23))
                            (.leaf 7 23))))
                      (.leaf 7 21)))
                  (.leaf 19 23)))
              (.leaf 17 23))))
        (.leaf 14 23))))

set_option maxHeartbeats 5000000 in
theorem tally : countTree.tally 59 rows (fun _ => 0) = some 50 := by decide +kernel

set_option maxRecDepth 4096 in
theorem optimal_count :
    (Finset.univ.filter (fun b : Fin rows.length → Bool => ∀ e, integral rows b e ≤ 59)).card = 50 :=
  count_of_tally (r := rows) countTree tally

end C95.Ring.Lower.Graph24
