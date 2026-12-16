module

public import C95.Cases6

@[expose] public section
noncomputable section
namespace C95.Cert.Size6

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false

private theorem node134 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_0_0 : Holds x ⟨⟨497323236409786642155382248153097941835842831561183506863671643309261852456997426823169,105312291668557186697918027684999660393908173787717255908135272448,7⟩,true⟩)
    (r1_0_1 : Holds x ⟨⟨497323236409786642155487560451043600757927430352702966719277432983279021350309316263937,497323236409786642155487560438489397287154068825034046328853669982820118075501807927297,14⟩,false⟩)
    (r1_0_2 : Holds x ⟨⟨994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,210624583337114373395836055369999320708588185061170174222726594561,14⟩,false⟩)
    (r1_0_3 : Holds x ⟨⟨994646472819573284310764496306195883671685663122368342955339071534396608721055133990913,210624583337114373395836055368670092792031431702530704755990200321,14⟩,false⟩)
    (r1_0_4 : Holds x ⟨⟨994646472819573284310869808591587339122996900386216223964450300213694802387845410455553,105312297945658922084598791520789083680802752404337037965713735681,14⟩,false⟩)
    (r133_0_0 : Holds x ⟨⟨29642774844752946028434172162598248829593827221464127711276509959057679918825473,1766847064778384329583297500765219261026014520017159398760737432460591104,7⟩,true⟩)
    (r133_0_1 : Holds x ⟨⟨29642776611600010806818501746269893991669054196008167904075558900178669604438017,29642776611600010806818501745521605197957122298949127552796258539411555154395137,14⟩,false⟩)
    (r133_0_2 : Holds x ⟨⟨59285549689505892056868344325196497659187654442928255422557742284598229499641857,3533694129556768659166595001530438522052029040034314075154991995259191297,14⟩,false⟩)
    (r133_0_3 : Holds x ⟨⟨59285549689505892056868344325196497681488399641458878564088738190763721343631361,3533694129556768659166595001508137776853498416892783079248826503415201793,14⟩,false⟩)
    (r133_0_4 : Holds x ⟨⟨59285551456352956835252673908119854005250204321882632122532327859338003905249281,1766847064778384329583671645184375972173074663334339489580252220853583873,14⟩,false⟩) : False :=
  split5 h.w26
  (fun r134_0_0 r134_0_1 r134_0_2 r134_0_3 r134_0_4 =>
    Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 3 (Holds.combine r134_0_0 1 (Holds.combine r133_0_0 1 (Holds.combine h.h7 1 (Holds.combine h.h8 1 (Holds.combine h.h15 1 (Holds.zero x)))))))) h.one rfl)
  (fun r134_1_0 r134_1_1 r134_1_2 r134_1_3 r134_1_4 =>
    split5 h.w18
  (fun r142_0_0 r142_0_1 r142_0_2 r142_0_3 r142_0_4 =>
    Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r142_0_0 15 (Holds.combine r133_0_0 15 (Holds.combine h.h15 15 (Holds.zero x))))) h.one rfl)
  (fun r142_1_0 r142_1_1 r142_1_2 r142_1_3 r142_1_4 =>
    split3 h.w8
    (fun r145_0_0 r145_0_1 r145_0_2 =>
      split3 h.w36
      (fun r146_0_0 r146_0_1 r146_0_2 =>
        Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine h.h17 1 (Holds.combine r1_0_0 1 (Holds.combine r146_0_0 1 (Holds.combine r142_1_0 1 (Holds.combine h.h7 3 (Holds.combine h.h9 3 (Holds.combine h.h15 1 (Holds.combine r145_0_0 1 (Holds.zero x))))))))))) h.one rfl)
      (fun r146_1_0 r146_1_1 r146_1_2 =>
        Holds.contradiction (Holds.combine h.h14 5 (Holds.combine h.h1 7 (Holds.combine h.h17 5 (Holds.combine r1_0_0 1 (Holds.combine r133_0_0 1 (Holds.combine r142_1_0 3 (Holds.combine h.h7 3 (Holds.combine h.h9 3 (Holds.combine r146_1_0 1 (Holds.combine r145_0_0 1 (Holds.zero x))))))))))) h.one rfl)
      (fun r146_2_0 r146_2_1 r146_2_2 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 23 (Holds.combine h.h17 3 (Holds.combine r1_0_0 3 (Holds.combine r142_1_0 3 (Holds.combine r146_2_0 3 (Holds.combine h.h15 3 (Holds.combine r145_0_0 3 (Holds.combine h.h3 7 (Holds.combine h.h12 7 (Holds.zero x))))))))))) h.one rfl))
    (fun r145_1_0 r145_1_1 r145_1_2 =>
      split3 h.w16
      (fun r147_0_0 r147_0_1 r147_0_2 =>
        split3 h.w36
        (fun r148_0_0 r148_0_1 r148_0_2 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h1 31 (Holds.combine r1_0_0 15 (Holds.combine r148_0_0 15 (Holds.combine h.h7 15 (Holds.combine h.h8 15 (Holds.combine h.h15 15 (Holds.zero x)))))))) h.one rfl)
        (fun r148_1_0 r148_1_1 r148_1_2 =>
          Holds.contradiction (Holds.combine h.h14 31 (Holds.combine h.h1 31 (Holds.combine h.h17 31 (Holds.combine r1_0_0 15 (Holds.combine r133_0_0 15 (Holds.combine r142_1_0 15 (Holds.combine h.h7 15 (Holds.combine h.h8 15 (Holds.combine r148_1_0 15 (Holds.zero x)))))))))) h.one rfl)
        (fun r148_2_0 r148_2_1 r148_2_2 =>
          split3 h.w40
          (fun r149_0_0 r149_0_1 r149_0_2 =>
            Holds.contradiction (Holds.combine h.h14 39 (Holds.combine h.h1 15 (Holds.combine h.h17 23 (Holds.combine r1_0_0 15 (Holds.combine r133_0_4 15 (Holds.combine r142_1_0 23 (Holds.combine r148_2_0 23 (Holds.combine r149_0_0 23 (Holds.combine h.h15 23 (Holds.combine r145_1_0 7 (Holds.combine h.h12 15 (Holds.zero x)))))))))))) h.one rfl)
          (fun r149_1_0 r149_1_1 r149_1_2 =>
            split3 h.w24
            (fun r150_0_0 r150_0_1 r150_0_2 =>
              Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r150_0_0 31 (Holds.combine h.h17 63 (Holds.combine r142_1_0 31 (Holds.combine r148_2_0 31 (Holds.combine h.h15 31 (Holds.combine r149_1_0 31 (Holds.zero x)))))))) h.one rfl)
            (fun r150_1_0 r150_1_1 r150_1_2 =>
              Holds.contradiction (Holds.combine h.h14 35 (Holds.combine h.h1 47 (Holds.combine h.h17 23 (Holds.combine r1_0_0 11 (Holds.combine r133_0_4 11 (Holds.combine r142_1_0 23 (Holds.combine r148_2_0 11 (Holds.combine h.h8 23 (Holds.combine h.h15 11 (Holds.combine r147_0_0 11 (Holds.combine r150_1_0 11 (Holds.combine h.h12 23 (Holds.zero x))))))))))))) h.one rfl)
            (fun r150_2_0 r150_2_1 r150_2_2 =>
              Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r150_2_0 31 (Holds.combine h.h17 31 (Holds.combine r1_0_0 15 (Holds.combine r133_0_4 15 (Holds.combine r149_1_0 15 (Holds.zero x))))))) h.one rfl))
          (fun r149_2_0 r149_2_1 r149_2_2 =>
            Holds.contradiction (Holds.combine h.h14 31 (Holds.combine h.h1 31 (Holds.combine h.h17 47 (Holds.combine r1_0_0 7 (Holds.combine r133_0_4 7 (Holds.combine r142_1_0 23 (Holds.combine r149_2_0 23 (Holds.combine r147_0_0 23 (Holds.combine r145_1_0 15 (Holds.combine h.h12 31 (Holds.zero x))))))))))) h.one rfl)))
      (fun r147_1_0 r147_1_1 r147_1_2 =>
        split3 h.w50
        (fun r151_0_0 r151_0_1 r151_0_2 =>
          Holds.contradiction (Holds.combine h.h14 9 (Holds.combine h.h1 3 (Holds.combine r151_0_0 3 (Holds.combine r133_0_4 3 (Holds.combine r142_1_0 5 (Holds.combine r147_1_0 1 (Holds.combine h.h12 3 (Holds.zero x)))))))) h.one rfl)
        (fun r151_1_0 r151_1_1 r151_1_2 =>
          Holds.contradiction (Holds.combine h.h14 35 (Holds.combine r151_1_0 11 (Holds.combine h.h17 11 (Holds.combine r1_0_0 11 (Holds.combine r133_0_4 11 (Holds.combine r142_1_0 11 (Holds.combine h.h7 11 (Holds.combine h.h8 11 (Holds.combine r147_1_0 11 (Holds.zero x)))))))))) h.one rfl)
        (fun r151_2_0 r151_2_1 r151_2_2 =>
          split3 h.w36
          (fun r152_0_0 r152_0_1 r152_0_2 =>
            Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h1 23 (Holds.combine r1_0_0 11 (Holds.combine r152_0_0 11 (Holds.combine h.h7 11 (Holds.combine h.h8 11 (Holds.combine h.h15 11 (Holds.zero x)))))))) h.one rfl)
          (fun r152_1_0 r152_1_1 r152_1_2 =>
            Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h1 23 (Holds.combine h.h17 23 (Holds.combine r1_0_0 11 (Holds.combine r133_0_0 11 (Holds.combine r142_1_0 11 (Holds.combine h.h7 11 (Holds.combine h.h8 11 (Holds.combine r152_1_0 11 (Holds.zero x)))))))))) h.one rfl)
          (fun r152_2_0 r152_2_1 r152_2_2 =>
            Holds.contradiction (Holds.combine h.h14 17 (Holds.combine h.h1 19 (Holds.combine h.h17 17 (Holds.combine r1_0_0 11 (Holds.combine r133_0_4 11 (Holds.combine r142_1_0 15 (Holds.combine r152_2_0 5 (Holds.combine h.h8 11 (Holds.combine h.h15 5 (Holds.combine r151_2_0 9 (Holds.combine r147_1_1 3 (Holds.combine h.h12 7 (Holds.zero x))))))))))))) h.one rfl)))
      (fun r147_2_0 r147_2_1 r147_2_2 =>
        Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 15 (Holds.combine h.h17 5 (Holds.combine r1_0_0 3 (Holds.combine r133_0_4 3 (Holds.combine r147_2_0 5 (Holds.combine h.h7 5 (Holds.combine h.h8 5 (Holds.combine r145_1_0 1 (Holds.combine h.h12 3 (Holds.zero x))))))))))) h.one rfl))
    (fun r145_2_0 r145_2_1 r145_2_2 =>
      Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 3 (Holds.combine h.h17 1 (Holds.combine r145_2_0 1 (Holds.combine r133_0_4 1 (Holds.combine r142_1_0 1 (Holds.combine h.h7 1 (Holds.combine h.h8 1 (Holds.combine r1_0_1 1 (Holds.zero x)))))))))) h.one rfl))
  (fun r142_2_0 r142_2_1 r142_2_2 r142_2_3 r142_2_4 =>
    Holds.contradiction (Holds.combine r142_2_1 9 (Holds.combine h.h11 19 (Holds.zero x))) h.one rfl)
  (fun r142_3_0 r142_3_1 r142_3_2 r142_3_3 r142_3_4 =>
    split3 h.w36
    (fun r143_0_0 r143_0_1 r143_0_2 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine h.h17 7 (Holds.combine r1_0_0 3 (Holds.combine r143_0_0 3 (Holds.combine r134_1_0 3 (Holds.combine h.h9 7 (Holds.combine h.h15 3 (Holds.combine r142_3_0 3 (Holds.zero x)))))))))) h.one rfl)
    (fun r143_1_0 r143_1_1 r143_1_2 =>
      Holds.contradiction (Holds.combine r133_0_1 7 (Holds.combine h.h14 7 (Holds.combine h.h17 15 (Holds.combine r1_0_0 7 (Holds.combine r143_1_0 7 (Holds.combine r134_1_0 7 (Holds.combine h.h15 7 (Holds.combine r142_3_0 7 (Holds.zero x))))))))) h.one rfl)
    (fun r143_2_0 r143_2_1 r143_2_2 =>
      split3 h.w12
      (fun r144_0_0 r144_0_1 r144_0_2 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h1 31 (Holds.combine r1_0_0 15 (Holds.combine r144_0_0 15 (Holds.combine h.h15 15 (Holds.combine h.h11 15 (Holds.combine h.h12 15 (Holds.zero x)))))))) h.one rfl)
      (fun r144_1_0 r144_1_1 r144_1_2 =>
        Holds.contradiction (Holds.combine r133_0_1 7 (Holds.combine h.h1 23 (Holds.combine h.h17 15 (Holds.combine r1_0_0 7 (Holds.combine r144_1_0 3 (Holds.combine r134_1_0 3 (Holds.combine r143_2_0 3 (Holds.combine h.h8 7 (Holds.combine h.h15 15 (Holds.combine r142_3_0 11 (Holds.combine h.h11 3 (Holds.combine h.h12 11 (Holds.zero x))))))))))))) h.one rfl)
      (fun r144_2_0 r144_2_1 r144_2_2 =>
        Holds.contradiction (Holds.combine r144_2_0 7 (Holds.combine h.h1 15 (Holds.combine h.h17 15 (Holds.combine r1_0_0 7 (Holds.combine r133_0_0 7 (Holds.combine h.h15 15 (Holds.combine r142_3_0 7 (Holds.combine h.h11 7 (Holds.combine h.h12 7 (Holds.zero x)))))))))) h.one rfl)))
  (fun r142_4_0 r142_4_1 r142_4_2 r142_4_3 r142_4_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 15 (Holds.combine h.h17 7 (Holds.combine r1_0_0 7 (Holds.combine r133_0_0 7 (Holds.combine r134_1_0 3 (Holds.combine h.h7 3 (Holds.combine h.h8 3 (Holds.combine h.h15 7 (Holds.combine r142_4_0 3 (Holds.combine h.h12 7 (Holds.zero x)))))))))))) h.one rfl))
  (fun r134_2_0 r134_2_1 r134_2_2 r134_2_3 r134_2_4 =>
    Holds.contradiction (Holds.combine r134_2_1 7 (Holds.combine h.h11 15 (Holds.zero x))) h.one rfl)
  (fun r134_3_0 r134_3_1 r134_3_2 r134_3_3 r134_3_4 =>
    split3 h.w12
  (fun r135_0_0 r135_0_1 r135_0_2 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine r1_0_0 3 (Holds.combine r135_0_0 3 (Holds.combine h.h15 3 (Holds.combine h.h11 3 (Holds.combine h.h12 3 (Holds.zero x)))))))) h.one rfl)
  (fun r135_1_0 r135_1_1 r135_1_2 =>
    split3 h.w38
    (fun r138_0_0 r138_0_1 r138_0_2 =>
      split5 h.w22
      (fun r139_0_0 r139_0_1 r139_0_2 r139_0_3 r139_0_4 =>
        Holds.contradiction (Holds.combine r133_0_0 3 (Holds.combine h.h1 7 (Holds.combine h.h17 3 (Holds.combine h.h14 7 (Holds.combine r135_1_0 3 (Holds.combine r1_0_4 3 (Holds.combine r139_0_0 3 (Holds.combine h.h15 3 (Holds.combine r134_3_0 3 (Holds.combine h.h12 7 (Holds.zero x))))))))))) h.one rfl)
      (fun r139_1_0 r139_1_1 r139_1_2 r139_1_3 r139_1_4 =>
        split3 h.w54
        (fun r140_0_0 r140_0_1 r140_0_2 =>
          Holds.contradiction (Holds.combine r133_0_0 7 (Holds.combine h.h1 31 (Holds.combine h.h17 23 (Holds.combine h.h14 23 (Holds.combine r135_1_0 15 (Holds.combine r1_0_0 7 (Holds.combine r140_0_0 23 (Holds.combine h.h15 31 (Holds.combine r134_3_0 23 (Holds.combine r139_1_0 15 (Holds.combine h.h12 31 (Holds.zero x)))))))))))) h.one rfl)
        (fun r140_1_0 r140_1_1 r140_1_2 =>
          split3 h.w44
          (fun r141_0_0 r141_0_1 r141_0_2 =>
            Holds.contradiction (Holds.combine r141_0_0 159 (Holds.combine h.h14 159 (Holds.combine r1_0_0 159 (Holds.combine h.h15 159 (Holds.zero x))))) h.one rfl)
          (fun r141_1_0 r141_1_1 r141_1_2 =>
            Holds.contradiction (Holds.combine h.h17 127 (Holds.combine h.h14 63 (Holds.combine r141_1_0 63 (Holds.combine r138_0_0 63 (Holds.combine h.h15 63 (Holds.combine r134_3_0 63 (Holds.combine r139_1_0 63 (Holds.zero x)))))))) h.one rfl)
          (fun r141_2_0 r141_2_1 r141_2_2 =>
            Holds.contradiction (Holds.combine r133_0_0 47 (Holds.combine r140_1_0 95 (Holds.combine h.h17 239 (Holds.combine h.h14 79 (Holds.combine r135_1_0 111 (Holds.combine r1_0_0 47 (Holds.combine h.h7 159 (Holds.combine r141_2_0 79 (Holds.combine h.h15 127 (Holds.combine r134_3_0 79 (Holds.combine r139_1_0 15 (Holds.combine h.h12 31 (Holds.zero x))))))))))))) h.one rfl))
        (fun r140_2_0 r140_2_1 r140_2_2 =>
          Holds.contradiction (Holds.combine r133_0_1 7 (Holds.combine h.h1 15 (Holds.combine h.h17 31 (Holds.combine h.h14 7 (Holds.combine r135_1_0 7 (Holds.combine r1_0_0 7 (Holds.combine r140_2_0 7 (Holds.combine r138_0_0 15 (Holds.combine h.h15 23 (Holds.combine r134_3_0 15 (Holds.combine r139_1_0 7 (Holds.combine h.h12 15 (Holds.zero x))))))))))))) h.one rfl))
      (fun r139_2_0 r139_2_1 r139_2_2 r139_2_3 r139_2_4 =>
        Holds.contradiction (Holds.combine r139_2_0 15 (Holds.combine h.h17 31 (Holds.combine h.h14 15 (Holds.combine r135_1_0 15 (Holds.combine r138_0_0 15 (Holds.combine h.h15 15 (Holds.combine r134_3_0 15 (Holds.combine h.h11 15 (Holds.combine h.h12 15 (Holds.zero x)))))))))) h.one rfl)
      (fun r139_3_0 r139_3_1 r139_3_2 r139_3_3 r139_3_4 =>
        Holds.contradiction (Holds.combine r133_0_1 3 (Holds.combine h.h1 15 (Holds.combine h.h17 7 (Holds.combine h.h14 3 (Holds.combine r135_1_0 3 (Holds.combine r1_0_4 3 (Holds.combine r139_3_0 3 (Holds.combine r138_0_0 3 (Holds.combine h.h15 3 (Holds.combine r134_3_0 3 (Holds.combine h.h11 3 (Holds.combine h.h12 11 (Holds.zero x))))))))))))) h.one rfl)
      (fun r139_4_0 r139_4_1 r139_4_2 r139_4_3 r139_4_4 =>
        Holds.contradiction (Holds.combine r133_0_0 7 (Holds.combine h.h1 15 (Holds.combine r139_4_0 7 (Holds.combine h.h14 7 (Holds.combine r1_0_4 7 (Holds.combine h.h12 15 (Holds.zero x))))))) h.one rfl))
    (fun r138_1_0 r138_1_1 r138_1_2 =>
      Holds.contradiction (Holds.combine r133_0_1 3 (Holds.combine h.h1 7 (Holds.combine h.h17 3 (Holds.combine h.h14 3 (Holds.combine r135_1_0 3 (Holds.combine r1_0_0 3 (Holds.combine h.h7 11 (Holds.combine h.h8 3 (Holds.combine h.h15 7 (Holds.combine r134_3_0 3 (Holds.combine r138_1_0 3 (Holds.zero x)))))))))))) h.one rfl)
    (fun r138_2_0 r138_2_1 r138_2_2 =>
      Holds.contradiction (Holds.combine r133_0_0 3 (Holds.combine h.h1 7 (Holds.combine h.h17 3 (Holds.combine h.h14 3 (Holds.combine r1_0_4 3 (Holds.combine r138_2_0 3 (Holds.combine h.h11 3 (Holds.combine h.h12 3 (Holds.zero x))))))))) h.one rfl))
  (fun r135_2_0 r135_2_1 r135_2_2 =>
    split5 h.w22
    (fun r136_0_0 r136_0_1 r136_0_2 r136_0_3 r136_0_4 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 15 (Holds.combine h.h17 7 (Holds.combine r1_0_0 7 (Holds.combine r133_0_0 7 (Holds.combine r136_0_0 7 (Holds.combine h.h15 15 (Holds.combine r134_3_0 7 (Holds.combine h.h11 7 (Holds.combine h.h12 7 (Holds.zero x))))))))))) h.one rfl)
    (fun r136_1_0 r136_1_1 r136_1_2 r136_1_3 r136_1_4 =>
      split3 h.w50
      (fun r137_0_0 r137_0_1 r137_0_2 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h1 47 (Holds.combine r137_0_0 23 (Holds.combine r133_0_0 23 (Holds.combine h.h15 23 (Holds.combine h.h11 23 (Holds.combine h.h12 23 (Holds.zero x)))))))) h.one rfl)
      (fun r137_1_0 r137_1_1 r137_1_2 =>
        Holds.contradiction (Holds.combine h.h1 15 (Holds.combine h.h17 15 (Holds.combine r1_0_0 7 (Holds.combine r133_0_0 7 (Holds.combine r137_1_0 7 (Holds.combine h.h7 15 (Holds.combine r135_2_0 7 (Holds.combine h.h15 15 (Holds.combine h.h11 15 (Holds.combine r134_3_2 7 (Holds.zero x))))))))))) h.one rfl)
      (fun r137_2_0 r137_2_1 r137_2_2 =>
        Holds.contradiction (Holds.combine r137_2_0 47 (Holds.combine h.h17 95 (Holds.combine r1_0_0 47 (Holds.combine r133_0_0 47 (Holds.combine r135_2_0 47 (Holds.combine h.h15 95 (Holds.zero x))))))) h.one rfl))
    (fun r136_2_0 r136_2_1 r136_2_2 r136_2_3 r136_2_4 =>
      Holds.contradiction (Holds.combine r136_2_1 23 (Holds.combine h.h11 47 (Holds.zero x))) h.one rfl)
    (fun r136_3_0 r136_3_1 r136_3_2 r136_3_3 r136_3_4 =>
      Holds.contradiction (Holds.combine h.h1 15 (Holds.combine h.h17 15 (Holds.combine r1_0_0 7 (Holds.combine r133_0_0 7 (Holds.combine r136_3_0 7 (Holds.combine r135_2_0 7 (Holds.combine h.h15 7 (Holds.combine h.h11 7 (Holds.combine h.h12 7 (Holds.zero x)))))))))) h.one rfl)
    (fun r136_4_0 r136_4_1 r136_4_2 r136_4_3 r136_4_4 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 39 (Holds.combine h.h17 27 (Holds.combine r1_0_0 15 (Holds.combine r133_0_0 15 (Holds.combine h.h10 15 (Holds.combine h.h7 7 (Holds.combine r135_2_0 11 (Holds.combine h.h15 19 (Holds.combine r134_3_0 3 (Holds.combine r136_4_0 7 (Holds.combine h.h12 15 (Holds.zero x))))))))))))) h.one rfl)))
  (fun r134_4_0 r134_4_1 r134_4_2 r134_4_3 r134_4_4 =>
    Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 7 (Holds.combine r134_4_0 1 (Holds.combine r133_0_0 1 (Holds.combine r1_0_4 1 (Holds.combine h.h7 1 (Holds.combine h.h8 1 (Holds.combine h.h15 1 (Holds.combine h.h12 3 (Holds.zero x)))))))))) h.one rfl)

private theorem node163 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_0_0 : Holds x ⟨⟨497323236409786642155382248153097941835842831561183506863671643309261852456997426823169,105312291668557186697918027684999660393908173787717255908135272448,7⟩,true⟩)
    (r1_0_1 : Holds x ⟨⟨497323236409786642155487560451043600757927430352702966719277432983279021350309316263937,497323236409786642155487560438489397287154068825034046328853669982820118075501807927297,14⟩,false⟩)
    (r1_0_2 : Holds x ⟨⟨994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,210624583337114373395836055369999320708588185061170174222726594561,14⟩,false⟩)
    (r1_0_3 : Holds x ⟨⟨994646472819573284310764496306195883671685663122368342955339071534396608721055133990913,210624583337114373395836055368670092792031431702530704755990200321,14⟩,false⟩)
    (r1_0_4 : Holds x ⟨⟨994646472819573284310869808591587339122996900386216223964450300213694802387845410455553,105312297945658922084598791520789083680802752404337037965713735681,14⟩,false⟩)
    (r133_1_0 : Holds x ⟨⟨29642774844752946028434172162224104432737861272934607535636859778674122693804033,1766847064778384329583671645162075226974544040192799048941120989685612544,7⟩,true⟩)
    (r133_1_1 : Holds x ⟨⟨29642776611600010806818501745521605197957122298949127552796258539411555154395137,29642776611600010806818501746269893991669054196008167904075558900178669604438017,14⟩,true⟩)
    (r133_1_2 : Holds x ⟨⟨59285549689505892056868344324822353262331688494398735246918092104214672274620417,3533694129556768659166969145927294488000558560209953725335375552484212737,14⟩,false⟩)
    (r133_1_3 : Holds x ⟨⟨59285549689505892056868344324822353284632433692929358388449088010380164118609921,3533694129556768659166969145904993742802027937068422729429210060640223233,14⟩,false⟩)
    (r133_1_4 : Holds x ⟨⟨59285551456352956835252673907745709608394238373353111946892677678954446680227841,1766847064778384329584045789581231938121604183509979139760635778078605313,14⟩,false⟩) : False :=
  split3 h.w54
  (fun r163_0_0 r163_0_1 r163_0_2 =>
    split5 h.w26
  (fun r176_0_0 r176_0_1 r176_0_2 r176_0_3 r176_0_4 =>
    split3 h.w12
    (fun r177_0_0 r177_0_1 r177_0_2 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 15 (Holds.combine r176_0_0 7 (Holds.combine h.h9 7 (Holds.combine r177_0_0 7 (Holds.combine h.h15 7 (Holds.combine r133_1_2 3 (Holds.combine h.h11 7 (Holds.zero x))))))))) h.one rfl)
    (fun r177_1_0 r177_1_1 r177_1_2 =>
      split3 h.w28
      (fun r178_0_0 r178_0_1 r178_0_2 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r178_0_0 15 (Holds.combine r176_0_0 15 (Holds.combine h.h15 15 (Holds.zero x))))) h.one rfl)
      (fun r178_1_0 r178_1_1 r178_1_2 =>
        Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 15 (Holds.combine r178_1_0 3 (Holds.combine h.h16 3 (Holds.combine r163_0_0 3 (Holds.combine h.h8 7 (Holds.combine r133_1_2 3 (Holds.combine h.h11 3 (Holds.combine h.h12 3 (Holds.zero x)))))))))) h.one rfl)
      (fun r178_2_0 r178_2_1 r178_2_2 =>
        split3 h.w44
        (fun r179_0_0 r179_0_1 r179_0_2 =>
          Holds.contradiction (Holds.combine h.h14 5 (Holds.combine h.h1 11 (Holds.combine r176_0_1 5 (Holds.combine r177_1_0 5 (Holds.combine h.h16 5 (Holds.combine r163_0_0 5 (Holds.combine r179_0_0 5 (Holds.combine h.h8 11 (Holds.combine h.h15 11 (Holds.combine r133_1_2 5 (Holds.combine r178_2_0 5 (Holds.zero x)))))))))))) h.one rfl)
        (fun r179_1_0 r179_1_1 r179_1_2 =>
          Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine r177_1_0 3 (Holds.combine h.h16 3 (Holds.combine r163_0_0 3 (Holds.combine h.h17 7 (Holds.combine h.h8 7 (Holds.combine r133_1_2 3 (Holds.combine r178_2_0 3 (Holds.combine r179_1_0 3 (Holds.zero x))))))))))) h.one rfl)
        (fun r179_2_0 r179_2_1 r179_2_2 =>
          Holds.contradiction (Holds.combine h.h1 7 (Holds.combine r177_1_0 11 (Holds.combine h.h17 19 (Holds.combine r179_2_0 7 (Holds.combine r133_1_2 7 (Holds.combine r178_2_0 3 (Holds.combine h.h12 7 (Holds.zero x)))))))) h.one rfl)))
    (fun r177_2_0 r177_2_1 r177_2_2 =>
      Holds.contradiction (Holds.combine h.h17 15 (Holds.combine r177_2_0 15 (Holds.combine h.h16 15 (Holds.combine r133_1_0 15 (Holds.zero x))))) h.one rfl))
  (fun r176_1_0 r176_1_1 r176_1_2 r176_1_3 r176_1_4 =>
    split3 h.w44
    (fun r180_0_0 r180_0_1 r180_0_2 =>
      Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h15 23 (Holds.combine r1_0_0 23 (Holds.combine r180_0_0 23 (Holds.zero x))))) h.one rfl)
    (fun r180_1_0 r180_1_1 r180_1_2 =>
      split3 h.w28
      (fun r181_0_0 r181_0_1 r181_0_2 =>
        Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r1_0_0 15 (Holds.combine h.h17 31 (Holds.combine r180_1_0 15 (Holds.combine r176_1_0 15 (Holds.combine r181_0_0 15 (Holds.zero x))))))) h.one rfl)
      (fun r181_1_0 r181_1_1 r181_1_2 =>
        Holds.contradiction (Holds.combine h.h14 19 (Holds.combine h.h1 23 (Holds.combine h.h17 7 (Holds.combine r1_0_1 3 (Holds.combine h.h16 11 (Holds.combine r163_0_0 11 (Holds.combine r181_1_0 7 (Holds.combine h.h8 23 (Holds.combine r180_1_0 7 (Holds.combine r176_1_0 7 (Holds.combine h.h29 3 (Holds.combine r133_1_2 7 (Holds.zero x))))))))))))) h.one rfl)
      (fun r181_2_0 r181_2_1 r181_2_2 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 15 (Holds.combine h.h17 7 (Holds.combine r181_2_0 7 (Holds.combine h.h16 15 (Holds.combine r163_0_0 7 (Holds.combine r133_1_0 7 (Holds.combine h.h8 15 (Holds.combine r180_1_0 7 (Holds.zero x)))))))))) h.one rfl))
    (fun r180_2_0 r180_2_1 r180_2_2 =>
      Holds.contradiction (Holds.combine h.h1 15 (Holds.combine h.h17 7 (Holds.combine h.h16 7 (Holds.combine r133_1_0 7 (Holds.combine r180_2_0 7 (Holds.combine h.h11 7 (Holds.combine h.h12 7 (Holds.zero x)))))))) h.one rfl))
  (fun r176_2_0 r176_2_1 r176_2_2 r176_2_3 r176_2_4 =>
    Holds.contradiction (Holds.combine r176_2_1 7 (Holds.combine h.h11 15 (Holds.zero x))) h.one rfl)
  (fun r176_3_0 r176_3_1 r176_3_2 r176_3_3 r176_3_4 =>
    Holds.contradiction (Holds.combine h.h1 15 (Holds.combine h.h16 7 (Holds.combine r163_0_0 7 (Holds.combine r176_3_0 7 (Holds.combine h.h15 7 (Holds.combine h.h11 7 (Holds.combine h.h12 7 (Holds.zero x)))))))) h.one rfl)
  (fun r176_4_0 r176_4_1 r176_4_2 r176_4_3 r176_4_4 =>
    Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h30 15 (Holds.combine r176_4_0 15 (Holds.combine h.h16 31 (Holds.combine r163_0_0 15 (Holds.combine r133_1_0 15 (Holds.combine h.h8 31 (Holds.combine h.h15 15 (Holds.zero x))))))))) h.one rfl))
  (fun r163_1_0 r163_1_1 r163_1_2 =>
    split3 h.w12
  (fun r164_0_0 r164_0_1 r164_0_2 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 15 (Holds.combine r1_0_0 7 (Holds.combine r164_0_0 7 (Holds.combine h.h15 7 (Holds.combine h.h11 7 (Holds.combine h.h12 7 (Holds.zero x)))))))) h.one rfl)
  (fun r164_1_0 r164_1_1 r164_1_2 =>
    split3 h.w46
    (fun r165_0_0 r165_0_1 r165_0_2 =>
      split5 h.w26
      (fun r169_0_0 r169_0_1 r169_0_2 r169_0_3 r169_0_4 =>
        split3 h.w44
        (fun r170_0_0 r170_0_1 r170_0_2 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r165_0_0 7 (Holds.combine h.h17 7 (Holds.combine r133_1_2 7 (Holds.combine r164_1_0 7 (Holds.combine r170_0_0 7 (Holds.combine h.h15 7 (Holds.combine r169_0_0 7 (Holds.zero x))))))))) h.one rfl)
        (fun r170_1_0 r170_1_1 r170_1_2 =>
          split3 h.w28
          (fun r171_0_0 r171_0_1 r171_0_2 =>
            Holds.contradiction (Holds.combine h.h14 39 (Holds.combine r171_0_0 39 (Holds.combine h.h15 39 (Holds.combine r169_0_0 39 (Holds.zero x))))) h.one rfl)
          (fun r171_1_0 r171_1_1 r171_1_2 =>
            Holds.contradiction (Holds.combine h.h14 39 (Holds.combine r165_0_0 15 (Holds.combine h.h17 15 (Holds.combine r133_1_2 7 (Holds.combine r171_1_0 23 (Holds.combine h.h6 15 (Holds.combine r133_1_0 15 (Holds.combine h.h8 15 (Holds.combine h.h15 7 (Holds.combine r163_1_0 15 (Holds.combine r169_0_0 7 (Holds.zero x)))))))))))) h.one rfl)
          (fun r171_2_0 r171_2_1 r171_2_2 =>
            Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r165_0_0 15 (Holds.combine h.h17 47 (Holds.combine r133_1_2 15 (Holds.combine r164_1_0 15 (Holds.combine r171_2_0 15 (Holds.combine r170_1_0 15 (Holds.zero x)))))))) h.one rfl))
        (fun r170_2_0 r170_2_1 r170_2_2 =>
          Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r170_2_0 7 (Holds.combine h.h17 19 (Holds.combine r133_1_2 3 (Holds.combine r164_1_0 11 (Holds.combine h.h6 7 (Holds.combine r133_1_0 7 (Holds.combine h.h8 7 (Holds.combine h.h15 3 (Holds.combine r163_1_0 7 (Holds.combine r169_0_0 3 (Holds.zero x)))))))))))) h.one rfl))
      (fun r169_1_0 r169_1_1 r169_1_2 r169_1_3 r169_1_4 =>
        split3 h.w44
        (fun r174_0_0 r174_0_1 r174_0_2 =>
          Holds.contradiction (Holds.combine h.h14 55 (Holds.combine h.h15 55 (Holds.combine r1_0_0 55 (Holds.combine r174_0_0 55 (Holds.zero x))))) h.one rfl)
        (fun r174_1_0 r174_1_1 r174_1_2 =>
          split3 h.w28
          (fun r175_0_0 r175_0_1 r175_0_2 =>
            Holds.contradiction (Holds.combine h.h14 47 (Holds.combine h.h17 47 (Holds.combine r1_0_0 23 (Holds.combine r175_0_0 23 (Holds.combine r169_1_0 23 (Holds.combine r174_1_0 23 (Holds.zero x))))))) h.one rfl)
          (fun r175_1_0 r175_1_1 r175_1_2 =>
            Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r165_0_0 15 (Holds.combine h.h17 31 (Holds.combine r1_0_0 7 (Holds.combine r175_1_0 23 (Holds.combine h.h6 15 (Holds.combine r133_1_0 15 (Holds.combine h.h8 15 (Holds.combine r133_1_2 7 (Holds.combine r163_1_0 15 (Holds.combine r169_1_0 7 (Holds.combine r174_1_0 7 (Holds.zero x))))))))))))) h.one rfl)
          (fun r175_2_0 r175_2_1 r175_2_2 =>
            Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r165_0_0 15 (Holds.combine h.h17 47 (Holds.combine r164_1_0 15 (Holds.combine r175_2_0 15 (Holds.combine r133_1_2 15 (Holds.combine r174_1_0 15 (Holds.zero x)))))))) h.one rfl))
        (fun r174_2_0 r174_2_1 r174_2_2 =>
          Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r174_2_0 15 (Holds.combine h.h17 43 (Holds.combine r1_0_0 3 (Holds.combine r164_1_0 23 (Holds.combine h.h6 7 (Holds.combine r133_1_0 11 (Holds.combine h.h8 7 (Holds.combine r133_1_2 7 (Holds.combine r163_1_0 11 (Holds.combine r169_1_0 3 (Holds.combine h.h12 7 (Holds.zero x))))))))))))) h.one rfl))
      (fun r169_2_0 r169_2_1 r169_2_2 r169_2_3 r169_2_4 =>
        Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r169_2_0 3 (Holds.combine h.h17 11 (Holds.combine r1_0_0 3 (Holds.combine r164_1_0 7 (Holds.combine h.h6 7 (Holds.combine r133_1_0 3 (Holds.combine h.h8 7 (Holds.combine r163_1_0 3 (Holds.zero x)))))))))) h.one rfl)
      (fun r169_3_0 r169_3_1 r169_3_2 r169_3_3 r169_3_4 =>
        split5 h.w22
        (fun r172_0_0 r172_0_1 r172_0_2 r172_0_3 r172_0_4 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r172_0_0 15 (Holds.combine h.h17 31 (Holds.combine r1_0_0 15 (Holds.combine r164_1_0 15 (Holds.combine h.h6 31 (Holds.combine r169_3_0 31 (Holds.combine h.h15 47 (Holds.combine r163_1_0 15 (Holds.zero x)))))))))) h.one rfl)
        (fun r172_1_0 r172_1_1 r172_1_2 r172_1_3 r172_1_4 =>
          split3 h.w44
          (fun r173_0_0 r173_0_1 r173_0_2 =>
            Holds.contradiction (Holds.combine h.h14 111 (Holds.combine r173_0_0 111 (Holds.combine r1_0_0 111 (Holds.combine h.h15 111 (Holds.zero x))))) h.one rfl)
          (fun r173_1_0 r173_1_1 r173_1_2 =>
            Holds.contradiction (Holds.combine h.h14 95 (Holds.combine r165_0_0 47 (Holds.combine h.h17 95 (Holds.combine r173_1_0 47 (Holds.combine r133_1_0 47 (Holds.combine r172_1_0 47 (Holds.zero x))))))) h.one rfl)
          (fun r173_2_0 r173_2_1 r173_2_2 =>
            Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r173_2_0 47 (Holds.combine h.h17 111 (Holds.combine r1_0_0 15 (Holds.combine r164_1_0 47 (Holds.combine h.h6 31 (Holds.combine r133_1_0 47 (Holds.combine r169_3_0 15 (Holds.combine h.h15 31 (Holds.combine r163_1_0 31 (Holds.combine r172_1_0 15 (Holds.combine h.h12 31 (Holds.zero x))))))))))))) h.one rfl))
        (fun r172_2_0 r172_2_1 r172_2_2 r172_2_3 r172_2_4 =>
          Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r165_0_0 15 (Holds.combine h.h17 31 (Holds.combine r172_2_0 15 (Holds.combine r164_1_0 15 (Holds.combine h.h11 15 (Holds.combine r133_1_0 15 (Holds.combine h.h12 15 (Holds.zero x))))))))) h.one rfl)
        (fun r172_3_0 r172_3_1 r172_3_2 r172_3_3 r172_3_4 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r165_0_0 15 (Holds.combine h.h17 39 (Holds.combine r164_1_0 23 (Holds.combine h.h6 15 (Holds.combine r172_3_0 15 (Holds.combine r169_3_0 7 (Holds.combine h.h15 7 (Holds.combine r163_1_0 15 (Holds.combine r1_0_4 7 (Holds.combine h.h12 15 (Holds.zero x)))))))))))) h.one rfl)
        (fun r172_4_0 r172_4_1 r172_4_2 r172_4_3 r172_4_4 =>
          Holds.contradiction (Holds.combine r172_4_0 39 (Holds.combine h.h17 39 (Holds.combine r1_0_0 39 (Holds.combine h.h6 79 (Holds.combine r169_3_0 39 (Holds.combine h.h15 79 (Holds.combine r163_1_0 39 (Holds.zero x)))))))) h.one rfl))
      (fun r169_4_0 r169_4_1 r169_4_2 r169_4_3 r169_4_4 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r165_0_0 3 (Holds.combine h.h17 7 (Holds.combine r1_0_0 3 (Holds.combine r169_4_0 7 (Holds.combine h.h6 7 (Holds.combine r133_1_0 7 (Holds.combine h.h8 7 (Holds.combine h.h15 11 (Holds.combine r163_1_0 7 (Holds.zero x))))))))))) h.one rfl))
    (fun r165_1_0 r165_1_1 r165_1_2 =>
      split3 h.w44
      (fun r166_0_0 r166_0_1 r166_0_2 =>
        Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r1_0_0 11 (Holds.combine r166_0_0 11 (Holds.combine h.h15 11 (Holds.zero x))))) h.one rfl)
      (fun r166_1_0 r166_1_1 r166_1_2 =>
        split3 h.w28
        (fun r167_0_0 r167_0_1 r167_0_2 =>
          split5 h.w26
          (fun r168_0_0 r168_0_1 r168_0_2 r168_0_3 r168_0_4 =>
            Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r167_0_0 23 (Holds.combine r168_0_0 23 (Holds.combine h.h15 23 (Holds.zero x))))) h.one rfl)
          (fun r168_1_0 r168_1_1 r168_1_2 r168_1_3 r168_1_4 =>
            Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r167_0_0 23 (Holds.combine h.h17 47 (Holds.combine r1_0_0 23 (Holds.combine r168_1_0 23 (Holds.combine r166_1_0 23 (Holds.zero x))))))) h.one rfl)
          (fun r168_2_0 r168_2_1 r168_2_2 r168_2_3 r168_2_4 =>
            Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r167_0_0 3 (Holds.combine h.h17 7 (Holds.combine r1_0_4 3 (Holds.combine r164_1_0 7 (Holds.combine h.h6 7 (Holds.combine r165_1_1 3 (Holds.combine h.h8 7 (Holds.combine r168_2_0 3 (Holds.combine r1_0_0 3 (Holds.combine r166_1_0 3 (Holds.zero x)))))))))))) h.one rfl)
          (fun r168_3_0 r168_3_1 r168_3_2 r168_3_3 r168_3_4 =>
            Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r168_3_0 7 (Holds.combine h.h17 7 (Holds.combine r1_0_4 7 (Holds.combine r164_1_0 7 (Holds.combine h.h6 15 (Holds.combine h.h15 7 (Holds.combine r165_1_0 7 (Holds.combine r166_1_0 7 (Holds.zero x)))))))))) h.one rfl)
          (fun r168_4_0 r168_4_1 r168_4_2 r168_4_3 r168_4_4 =>
            Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r167_0_0 7 (Holds.combine r168_4_0 7 (Holds.combine r1_0_4 11 (Holds.combine h.h6 7 (Holds.combine r165_1_1 3 (Holds.combine h.h8 7 (Holds.combine h.h15 7 (Holds.combine r165_1_0 3 (Holds.combine r166_1_0 11 (Holds.zero x))))))))))) h.one rfl))
        (fun r167_1_0 r167_1_1 r167_1_2 =>
          Holds.contradiction (Holds.combine h.h14 19 (Holds.combine h.h19 3 (Holds.combine r167_1_0 7 (Holds.combine r1_0_4 3 (Holds.combine r164_1_0 3 (Holds.combine h.h6 7 (Holds.combine r133_1_2 3 (Holds.combine h.h8 7 (Holds.combine r165_1_0 7 (Holds.combine r166_1_0 3 (Holds.zero x))))))))))) h.one rfl)
        (fun r167_2_0 r167_2_1 r167_2_2 =>
          Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h19 11 (Holds.combine h.h17 11 (Holds.combine r167_2_0 11 (Holds.combine r166_1_0 11 (Holds.zero x)))))) h.one rfl))
      (fun r166_2_0 r166_2_1 r166_2_2 =>
        Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r166_2_0 3 (Holds.combine h.h17 15 (Holds.combine r1_0_0 3 (Holds.combine r164_1_0 15 (Holds.combine h.h6 7 (Holds.combine r133_1_2 7 (Holds.combine h.h8 7 (Holds.combine h.h15 3 (Holds.combine r165_1_0 7 (Holds.zero x))))))))))) h.one rfl))
    (fun r165_2_0 r165_2_1 r165_2_2 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 7 (Holds.combine h.h17 7 (Holds.combine r1_0_4 3 (Holds.combine r164_1_0 3 (Holds.combine h.h6 7 (Holds.combine r133_1_0 3 (Holds.combine h.h8 7 (Holds.combine r163_1_0 3 (Holds.combine r165_2_0 3 (Holds.zero x))))))))))) h.one rfl))
  (fun r164_2_0 r164_2_1 r164_2_2 =>
    Holds.contradiction (Holds.combine r164_2_0 23 (Holds.combine h.h17 23 (Holds.combine h.h16 23 (Holds.combine r133_1_0 23 (Holds.zero x))))) h.one rfl))
  (fun r163_2_0 r163_2_1 r163_2_2 =>
    split3 h.w44
  (fun r182_0_0 r182_0_1 r182_0_2 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r1_0_0 7 (Holds.combine r182_0_0 7 (Holds.combine h.h15 7 (Holds.zero x))))) h.one rfl)
  (fun r182_1_0 r182_1_1 r182_1_2 =>
    split3 h.w46
    (fun r183_0_0 r183_0_1 r183_0_2 =>
      Holds.contradiction (Holds.combine r163_2_0 7 (Holds.combine r183_0_0 7 (Holds.combine h.h17 7 (Holds.combine h.h16 7 (Holds.zero x))))) h.one rfl)
    (fun r183_1_0 r183_1_1 r183_1_2 =>
      split3 h.w12
      (fun r184_0_0 r184_0_1 r184_0_2 =>
        Holds.contradiction (Holds.combine r184_0_0 7 (Holds.combine h.h14 19 (Holds.combine r182_1_0 11 (Holds.combine r1_0_4 7 (Holds.combine h.h11 7 (Holds.combine r183_1_0 3 (Holds.zero x))))))) h.one rfl)
      (fun r184_1_0 r184_1_1 r184_1_2 =>
        split3 h.w28
        (fun r185_0_0 r185_0_1 r185_0_2 =>
          split5 h.w26
          (fun r186_0_0 r186_0_1 r186_0_2 r186_0_3 r186_0_4 =>
            Holds.contradiction (Holds.combine r185_0_0 23 (Holds.combine h.h14 23 (Holds.combine h.h15 23 (Holds.combine r186_0_0 23 (Holds.zero x))))) h.one rfl)
          (fun r186_1_0 r186_1_1 r186_1_2 r186_1_3 r186_1_4 =>
            Holds.contradiction (Holds.combine r185_0_0 23 (Holds.combine h.h17 47 (Holds.combine h.h14 47 (Holds.combine r182_1_0 23 (Holds.combine r186_1_0 23 (Holds.combine r1_0_0 23 (Holds.zero x))))))) h.one rfl)
          (fun r186_2_0 r186_2_1 r186_2_2 r186_2_3 r186_2_4 =>
            Holds.contradiction (Holds.combine r163_2_1 15 (Holds.combine r185_0_0 7 (Holds.combine h.h17 31 (Holds.combine h.h14 39 (Holds.combine h.h16 31 (Holds.combine h.h6 31 (Holds.combine h.h8 31 (Holds.combine r186_2_0 23 (Holds.combine r1_0_0 23 (Holds.combine r184_1_0 31 (Holds.combine r183_1_0 23 (Holds.zero x)))))))))))) h.one rfl)
          (fun r186_3_0 r186_3_1 r186_3_2 r186_3_3 r186_3_4 =>
            Holds.contradiction (Holds.combine r186_3_0 7 (Holds.combine h.h17 7 (Holds.combine h.h14 15 (Holds.combine h.h6 15 (Holds.combine r182_1_0 7 (Holds.combine h.h15 7 (Holds.combine r1_0_4 7 (Holds.combine r184_1_0 7 (Holds.combine r183_1_0 7 (Holds.zero x)))))))))) h.one rfl)
          (fun r186_4_0 r186_4_1 r186_4_2 r186_4_3 r186_4_4 =>
            Holds.contradiction (Holds.combine r163_2_1 3 (Holds.combine r185_0_0 7 (Holds.combine r186_4_0 7 (Holds.combine h.h14 19 (Holds.combine h.h16 7 (Holds.combine h.h6 7 (Holds.combine r182_1_0 11 (Holds.combine h.h8 7 (Holds.combine h.h15 7 (Holds.combine r1_0_4 11 (Holds.combine r183_1_0 11 (Holds.zero x)))))))))))) h.one rfl))
        (fun r185_1_0 r185_1_1 r185_1_2 =>
          Holds.contradiction (Holds.combine r133_1_2 3 (Holds.combine h.h19 3 (Holds.combine r185_1_0 7 (Holds.combine h.h14 19 (Holds.combine h.h6 7 (Holds.combine r182_1_0 3 (Holds.combine h.h8 7 (Holds.combine r1_0_4 3 (Holds.combine r184_1_0 3 (Holds.combine r183_1_0 7 (Holds.zero x))))))))))) h.one rfl)
        (fun r185_2_0 r185_2_1 r185_2_2 =>
          Holds.contradiction (Holds.combine h.h19 11 (Holds.combine h.h17 11 (Holds.combine h.h14 11 (Holds.combine r182_1_0 11 (Holds.combine r185_2_0 11 (Holds.zero x)))))) h.one rfl))
      (fun r184_2_0 r184_2_1 r184_2_2 =>
        Holds.contradiction (Holds.combine r163_2_1 7 (Holds.combine h.h19 7 (Holds.combine h.h16 15 (Holds.combine r184_2_0 7 (Holds.combine r183_1_0 7 (Holds.zero x)))))) h.one rfl))
    (fun r183_2_0 r183_2_1 r183_2_2 =>
      Holds.contradiction (Holds.combine r163_2_0 1 (Holds.combine h.h1 7 (Holds.combine h.h17 1 (Holds.combine r183_2_0 1 (Holds.combine h.h16 1 (Holds.combine h.h6 3 (Holds.combine h.h8 3 (Holds.combine r1_0_4 1 (Holds.zero x))))))))) h.one rfl))
  (fun r182_2_0 r182_2_1 r182_2_2 =>
    Holds.contradiction (Holds.combine r163_2_0 3 (Holds.combine h.h1 11 (Holds.combine h.h17 3 (Holds.combine h.h16 3 (Holds.combine r182_2_0 3 (Holds.combine h.h3 3 (Holds.combine r1_0_4 1 (Holds.combine h.h12 3 (Holds.zero x))))))))) h.one rfl))

private theorem node200 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_0_0 : Holds x ⟨⟨497323236409786642155382248153097941835842831561183506863671643309261852456997426823169,105312291668557186697918027684999660393908173787717255908135272448,7⟩,true⟩)
    (r1_0_1 : Holds x ⟨⟨497323236409786642155487560451043600757927430352702966719277432983279021350309316263937,497323236409786642155487560438489397287154068825034046328853669982820118075501807927297,14⟩,false⟩)
    (r1_0_2 : Holds x ⟨⟨994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,210624583337114373395836055369999320708588185061170174222726594561,14⟩,false⟩)
    (r1_0_3 : Holds x ⟨⟨994646472819573284310764496306195883671685663122368342955339071534396608721055133990913,210624583337114373395836055368670092792031431702530704755990200321,14⟩,false⟩)
    (r1_0_4 : Holds x ⟨⟨994646472819573284310869808591587339122996900386216223964450300213694802387845410455553,105312297945658922084598791520789083680802752404337037965713735681,14⟩,false⟩)
    (r133_2_0 : Holds x ⟨⟨1766847064778384329583297500765219261026014520017154676394254562798600193,29642774844752946028434172162598248829593827221464127711281232325540549580816384,7⟩,true⟩)
    (r133_2_1 : Holds x ⟨⟨3533694129556768659166969145927294488000558560209953725335375552484212737,59285549689505892056868344324822353262331688494398735246918092104214672274620417,14⟩,true⟩)
    (r133_2_2 : Holds x ⟨⟨3533694129556768659166595001530438522052029040034314075154991995259191297,59285549689505892056868344325196497659187654442928255422557742284598229499641857,14⟩,true⟩)
    (r133_2_3 : Holds x ⟨⟨29642776611600010806818501745895749617113833446009270869966904625960604223406081,29642776611600010806818501745895749572512343048948024586904912813629620535427073,14⟩,false⟩)
    (r133_2_4 : Holds x ⟨⟨29642778378447075585202831328819105940875638126433024428410494294534886785024001,29642774844752946028434172162972393248750538368524271028461323145055337973809153,14⟩,false⟩) : False :=
  split3 h.w28
  (fun r200_0_0 r200_0_1 r200_0_2 =>
    split5 h.w26
  (fun r201_0_0 r201_0_1 r201_0_2 r201_0_3 r201_0_4 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine r201_0_0 3 (Holds.combine r200_0_0 3 (Holds.combine h.h15 3 (Holds.zero x))))) h.one rfl)
  (fun r201_1_0 r201_1_1 r201_1_2 r201_1_3 r201_1_4 =>
    split3 h.w58
    (fun r205_0_0 r205_0_1 r205_0_2 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 3 (Holds.combine r205_0_0 3 (Holds.combine r200_0_0 1 (Holds.combine r201_1_0 3 (Holds.combine r133_2_0 1 (Holds.combine r200_0_2 1 (Holds.combine h.h16 1 (Holds.combine h.h12 3 (Holds.zero x)))))))))) h.one rfl)
    (fun r205_1_0 r205_1_1 r205_1_2 =>
      split3 h.w44
      (fun r206_0_0 r206_0_1 r206_0_2 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r1_0_0 23 (Holds.combine r206_0_0 23 (Holds.combine h.h15 23 (Holds.zero x))))) h.one rfl)
      (fun r206_1_0 r206_1_1 r206_1_2 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h17 15 (Holds.combine r1_0_0 7 (Holds.combine r200_0_0 7 (Holds.combine r201_1_0 7 (Holds.combine r206_1_0 7 (Holds.zero x))))))) h.one rfl)
      (fun r206_2_0 r206_2_1 r206_2_2 =>
        split3 h.w52
        (fun r207_0_0 r207_0_1 r207_0_2 =>
          split3 h.w50
          (fun r208_0_0 r208_0_1 r208_0_2 =>
            Holds.contradiction (Holds.combine h.h14 35 (Holds.combine h.h15 35 (Holds.combine r208_0_0 35 (Holds.combine r207_0_0 35 (Holds.zero x))))) h.one rfl)
          (fun r208_1_0 r208_1_1 r208_1_2 =>
            Holds.contradiction (Holds.combine h.h14 9 (Holds.combine r208_1_0 9 (Holds.combine h.h17 15 (Holds.combine h.h15 5 (Holds.combine r1_0_1 7 (Holds.combine r206_2_0 15 (Holds.combine r133_2_0 11 (Holds.combine r200_0_2 5 (Holds.combine h.h10 15 (Holds.combine r207_0_0 1 (Holds.combine h.h12 3 (Holds.zero x)))))))))))) h.one rfl)
          (fun r208_2_0 r208_2_1 r208_2_2 =>
            Holds.contradiction (Holds.combine r208_2_0 55 (Holds.combine h.h17 111 (Holds.combine h.h15 111 (Holds.combine r1_0_0 55 (Holds.combine r206_2_0 55 (Holds.combine r207_0_0 55 (Holds.zero x))))))) h.one rfl))
        (fun r207_1_0 r207_1_1 r207_1_2 =>
          Holds.contradiction (Holds.combine h.h17 15 (Holds.combine r206_2_0 15 (Holds.combine r207_1_0 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl)
        (fun r207_2_0 r207_2_1 r207_2_2 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r205_1_0 7 (Holds.combine h.h17 9 (Holds.combine r207_2_0 1 (Holds.combine r1_0_1 3 (Holds.combine r206_2_0 9 (Holds.combine r133_2_0 7 (Holds.combine r133_2_3 1 (Holds.combine r200_0_2 3 (Holds.combine h.h10 11 (Holds.combine h.h16 9 (Holds.combine h.h12 3 (Holds.zero x))))))))))))) h.one rfl)))
    (fun r205_2_0 r205_2_1 r205_2_2 =>
      split3 h.w54
      (fun r209_0_0 r209_0_1 r209_0_2 =>
        Holds.contradiction (Holds.combine h.h15 19 (Holds.combine r209_0_0 19 (Holds.combine r205_2_0 19 (Holds.combine h.h16 19 (Holds.zero x))))) h.one rfl)
      (fun r209_1_0 r209_1_1 r209_1_2 =>
        split3 h.w44
        (fun r210_0_0 r210_0_1 r210_0_2 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r1_0_0 23 (Holds.combine r210_0_0 23 (Holds.combine h.h15 23 (Holds.zero x))))) h.one rfl)
        (fun r210_1_0 r210_1_1 r210_1_2 =>
          Holds.contradiction (Holds.combine h.h14 31 (Holds.combine h.h17 31 (Holds.combine r1_0_0 15 (Holds.combine r200_0_0 15 (Holds.combine r201_1_0 15 (Holds.combine r210_1_0 15 (Holds.zero x))))))) h.one rfl)
        (fun r210_2_0 r210_2_1 r210_2_2 =>
          split3 h.w52
          (fun r211_0_0 r211_0_1 r211_0_2 =>
            split3 h.w50
            (fun r212_0_0 r212_0_1 r212_0_2 =>
              Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r212_0_0 31 (Holds.combine h.h15 31 (Holds.combine r211_0_0 31 (Holds.zero x))))) h.one rfl)
            (fun r212_1_0 r212_1_1 r212_1_2 =>
              Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r212_1_0 19 (Holds.combine h.h17 31 (Holds.combine r1_0_1 15 (Holds.combine r210_2_0 31 (Holds.combine h.h15 11 (Holds.combine r133_2_0 23 (Holds.combine r200_0_2 11 (Holds.combine h.h10 31 (Holds.combine r211_0_0 3 (Holds.combine h.h12 7 (Holds.zero x)))))))))))) h.one rfl)
            (fun r212_2_0 r212_2_1 r212_2_2 =>
              Holds.contradiction (Holds.combine r212_2_0 71 (Holds.combine h.h17 143 (Holds.combine r1_0_0 71 (Holds.combine r210_2_0 71 (Holds.combine h.h15 143 (Holds.combine r211_0_0 71 (Holds.zero x))))))) h.one rfl))
          (fun r211_1_0 r211_1_1 r211_1_2 =>
            Holds.contradiction (Holds.combine h.h17 15 (Holds.combine r210_2_0 15 (Holds.combine r211_1_0 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl)
          (fun r211_2_0 r211_2_1 r211_2_2 =>
            Holds.contradiction (Holds.combine r211_2_0 9 (Holds.combine r209_1_0 19 (Holds.combine h.h17 13 (Holds.combine r1_0_1 5 (Holds.combine r210_2_0 13 (Holds.combine h.h15 31 (Holds.combine r133_2_0 11 (Holds.combine r205_2_1 9 (Holds.combine r200_0_2 5 (Holds.combine h.h10 15 (Holds.combine h.h16 1 (Holds.combine h.h12 3 (Holds.zero x))))))))))))) h.one rfl)))
      (fun r209_2_0 r209_2_1 r209_2_2 =>
        split3 h.w44
        (fun r213_0_0 r213_0_1 r213_0_2 =>
          Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r1_0_0 11 (Holds.combine r213_0_0 11 (Holds.combine h.h15 11 (Holds.zero x))))) h.one rfl)
        (fun r213_1_0 r213_1_1 r213_1_2 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h17 15 (Holds.combine r1_0_0 7 (Holds.combine r200_0_0 7 (Holds.combine r201_1_0 7 (Holds.combine r213_1_0 7 (Holds.zero x))))))) h.one rfl)
        (fun r213_2_0 r213_2_1 r213_2_2 =>
          Holds.contradiction (Holds.combine r213_2_0 9 (Holds.combine h.h1 3 (Holds.combine h.h17 15 (Holds.combine r1_0_0 5 (Holds.combine r200_0_0 1 (Holds.combine r201_1_0 5 (Holds.combine r133_2_1 1 (Holds.combine r200_0_2 3 (Holds.combine r209_2_0 11 (Holds.combine h.h16 11 (Holds.combine h.h12 3 (Holds.zero x)))))))))))) h.one rfl))))
  (fun r201_2_0 r201_2_1 r201_2_2 r201_2_3 r201_2_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h17 3 (Holds.combine r1_0_0 3 (Holds.combine r200_0_0 3 (Holds.combine r133_2_1 1 (Holds.combine r133_2_0 3 (Holds.combine r201_2_0 3 (Holds.combine h.h10 3 (Holds.combine h.h16 3 (Holds.combine h.h12 3 (Holds.zero x))))))))))) h.one rfl)
  (fun r201_3_0 r201_3_1 r201_3_2 r201_3_3 r201_3_4 =>
    split3 h.w54
    (fun r202_0_0 r202_0_1 r202_0_2 =>
      Holds.contradiction (Holds.combine h.h1 7 (Holds.combine r202_0_0 3 (Holds.combine r133_2_1 1 (Holds.combine r201_3_0 3 (Holds.combine h.h15 3 (Holds.combine h.h10 3 (Holds.combine h.h16 3 (Holds.combine h.h12 3 (Holds.zero x))))))))) h.one rfl)
    (fun r202_1_0 r202_1_1 r202_1_2 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h17 7 (Holds.combine r1_0_0 7 (Holds.combine h.h6 15 (Holds.combine r202_1_0 7 (Holds.combine r133_2_0 7 (Holds.combine r201_3_0 7 (Holds.combine h.h15 15 (Holds.zero x))))))))) h.one rfl)
    (fun r202_2_0 r202_2_1 r202_2_2 =>
      split3 h.w44
      (fun r203_0_0 r203_0_1 r203_0_2 =>
        Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r1_0_0 11 (Holds.combine r203_0_0 11 (Holds.combine h.h15 11 (Holds.zero x))))) h.one rfl)
      (fun r203_1_0 r203_1_1 r203_1_2 =>
        split3 h.w46
        (fun r204_0_0 r204_0_1 r204_0_2 =>
          Holds.contradiction (Holds.combine h.h17 11 (Holds.combine r204_0_0 11 (Holds.combine r202_2_0 11 (Holds.combine h.h16 11 (Holds.zero x))))) h.one rfl)
        (fun r204_1_0 r204_1_1 r204_1_2 =>
          Holds.contradiction (Holds.combine h.h17 3 (Holds.combine h.h1 7 (Holds.combine r1_0_4 7 (Holds.combine h.h14 7 (Holds.combine h.h6 15 (Holds.combine r133_2_1 3 (Holds.combine r203_1_0 7 (Holds.combine r201_3_0 7 (Holds.combine h.h15 7 (Holds.combine r202_2_0 3 (Holds.combine h.h16 3 (Holds.combine r204_1_0 3 (Holds.zero x))))))))))))) h.one rfl)
        (fun r204_2_0 r204_2_1 r204_2_2 =>
          Holds.contradiction (Holds.combine h.h17 1 (Holds.combine h.h1 11 (Holds.combine r1_0_4 3 (Holds.combine r204_2_0 1 (Holds.combine h.h6 7 (Holds.combine r133_2_1 1 (Holds.combine r201_3_0 3 (Holds.combine h.h15 3 (Holds.combine r202_2_0 1 (Holds.combine h.h16 1 (Holds.combine h.h12 3 (Holds.zero x)))))))))))) h.one rfl))
      (fun r203_2_0 r203_2_1 r203_2_2 =>
        Holds.contradiction (Holds.combine h.h17 11 (Holds.combine h.h1 7 (Holds.combine r1_0_4 3 (Holds.combine r1_0_0 3 (Holds.combine r203_2_0 7 (Holds.combine r133_2_1 3 (Holds.combine r200_0_0 7 (Holds.combine h.h15 3 (Holds.combine r202_2_0 11 (Holds.combine h.h16 11 (Holds.combine h.h12 7 (Holds.zero x)))))))))))) h.one rfl)))
  (fun r201_4_0 r201_4_1 r201_4_2 r201_4_3 r201_4_4 =>
    Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 3 (Holds.combine r1_0_4 1 (Holds.combine r200_0_0 1 (Holds.combine r201_4_0 1 (Holds.combine h.h15 1 (Holds.combine h.h12 3 (Holds.zero x)))))))) h.one rfl))
  (fun r200_1_0 r200_1_1 r200_1_2 =>
    split3 h.w46
  (fun r219_0_0 r219_0_1 r219_0_2 =>
    split3 h.w54
    (fun r220_0_0 r220_0_1 r220_0_2 =>
      split3 h.w58
      (fun r221_0_0 r221_0_1 r221_0_2 =>
        Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r221_0_0 19 (Holds.combine h.h29 19 (Holds.combine h.h15 19 (Holds.zero x))))) h.one rfl)
      (fun r221_1_0 r221_1_1 r221_1_2 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r1_0_1 5 (Holds.combine h.h19 11 (Holds.combine h.h6 11 (Holds.combine r200_1_0 11 (Holds.combine h.h8 11 (Holds.combine r221_1_0 11 (Holds.zero x)))))))) h.one rfl)
      (fun r221_2_0 r221_2_1 r221_2_2 =>
        Holds.contradiction (Holds.combine r221_2_0 31 (Holds.combine r220_0_0 31 (Holds.combine h.h15 31 (Holds.combine h.h16 31 (Holds.zero x))))) h.one rfl))
    (fun r220_1_0 r220_1_1 r220_1_2 =>
      Holds.contradiction (Holds.combine h.h14 19 (Holds.combine h.h7 9 (Holds.combine h.h19 9 (Holds.combine r200_1_0 9 (Holds.combine h.h8 9 (Holds.combine r220_1_0 9 (Holds.zero x))))))) h.one rfl)
    (fun r220_2_0 r220_2_1 r220_2_2 =>
      Holds.contradiction (Holds.combine h.h17 31 (Holds.combine r219_0_0 31 (Holds.combine r220_2_0 31 (Holds.combine h.h16 31 (Holds.zero x))))) h.one rfl))
  (fun r219_1_0 r219_1_1 r219_1_2 =>
    Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h9 11 (Holds.combine r219_1_0 11 (Holds.combine h.h19 11 (Holds.combine r200_1_0 11 (Holds.combine h.h10 11 (Holds.zero x))))))) h.one rfl)
  (fun r219_2_0 r219_2_1 r219_2_2 =>
    Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h30 11 (Holds.combine r1_0_4 3 (Holds.combine r219_2_0 7 (Holds.combine h.h19 11 (Holds.combine h.h6 7 (Holds.combine r200_1_0 11 (Holds.combine h.h8 7 (Holds.combine h.h10 7 (Holds.combine h.h17 7 (Holds.zero x))))))))))) h.one rfl))
  (fun r200_2_0 r200_2_1 r200_2_2 =>
    split3 h.w44
  (fun r214_0_0 r214_0_1 r214_0_2 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r214_0_0 7 (Holds.combine r1_0_0 7 (Holds.combine h.h15 7 (Holds.zero x))))) h.one rfl)
  (fun r214_1_0 r214_1_1 r214_1_2 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r214_1_0 7 (Holds.combine h.h17 7 (Holds.combine h.h19 7 (Holds.combine r200_2_0 7 (Holds.zero x)))))) h.one rfl)
  (fun r214_2_0 r214_2_1 r214_2_2 =>
    split3 h.w52
    (fun r215_0_0 r215_0_1 r215_0_2 =>
      split3 h.w58
      (fun r216_0_0 r216_0_1 r216_0_2 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 15 (Holds.combine h.h17 3 (Holds.combine r216_0_0 3 (Holds.combine h.h19 3 (Holds.combine r214_2_0 3 (Holds.combine r133_2_0 3 (Holds.combine h.h15 3 (Holds.combine h.h10 7 (Holds.combine r215_0_0 3 (Holds.combine h.h12 7 (Holds.zero x)))))))))))) h.one rfl)
      (fun r216_1_0 r216_1_1 r216_1_2 =>
        split3 h.w50
        (fun r217_0_0 r217_0_1 r217_0_2 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r217_0_0 23 (Holds.combine h.h15 23 (Holds.combine r215_0_0 23 (Holds.zero x))))) h.one rfl)
        (fun r217_1_0 r217_1_1 r217_1_2 =>
          Holds.contradiction (Holds.combine h.h14 39 (Holds.combine h.h17 15 (Holds.combine r1_0_1 7 (Holds.combine h.h19 23 (Holds.combine r214_2_0 15 (Holds.combine r133_2_0 23 (Holds.combine r217_1_0 15 (Holds.combine h.h10 15 (Holds.combine r215_0_0 7 (Holds.combine h.h12 15 (Holds.zero x))))))))))) h.one rfl)
        (fun r217_2_0 r217_2_1 r217_2_2 =>
          Holds.contradiction (Holds.combine r217_2_0 63 (Holds.combine h.h17 127 (Holds.combine r1_0_0 63 (Holds.combine r214_2_0 63 (Holds.combine h.h15 127 (Holds.combine r215_0_0 63 (Holds.zero x))))))) h.one rfl))
      (fun r216_2_0 r216_2_1 r216_2_2 =>
        split3 h.w50
        (fun r218_0_0 r218_0_1 r218_0_2 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h15 15 (Holds.combine r218_0_0 15 (Holds.combine r215_0_0 15 (Holds.zero x))))) h.one rfl)
        (fun r218_1_0 r218_1_1 r218_1_2 =>
          Holds.contradiction (Holds.combine h.h7 15 (Holds.combine h.h14 7 (Holds.combine h.h17 23 (Holds.combine r1_0_1 15 (Holds.combine h.h19 7 (Holds.combine r214_2_0 23 (Holds.combine r133_2_0 7 (Holds.combine r216_2_0 7 (Holds.combine h.h15 31 (Holds.combine r218_1_0 7 (Holds.combine r215_0_0 15 (Holds.zero x)))))))))))) h.one rfl)
        (fun r218_2_0 r218_2_1 r218_2_2 =>
          Holds.contradiction (Holds.combine r218_2_0 15 (Holds.combine r1_0_0 15 (Holds.combine h.h17 31 (Holds.combine r214_2_0 15 (Holds.combine h.h15 31 (Holds.combine r215_0_0 15 (Holds.zero x))))))) h.one rfl)))
    (fun r215_1_0 r215_1_1 r215_1_2 =>
      Holds.contradiction (Holds.combine r215_1_0 7 (Holds.combine h.h17 7 (Holds.combine r214_2_0 7 (Holds.combine h.h16 7 (Holds.zero x))))) h.one rfl)
    (fun r215_2_0 r215_2_1 r215_2_2 =>
      Holds.contradiction (Holds.combine r215_2_0 1 (Holds.combine h.h1 7 (Holds.combine h.h17 1 (Holds.combine r214_2_0 1 (Holds.combine r133_2_3 1 (Holds.combine h.h10 3 (Holds.combine h.h16 1 (Holds.combine h.h12 3 (Holds.zero x))))))))) h.one rfl)))

private theorem node133 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_0_0 : Holds x ⟨⟨497323236409786642155382248153097941835842831561183506863671643309261852456997426823169,105312291668557186697918027684999660393908173787717255908135272448,7⟩,true⟩)
    (r1_0_1 : Holds x ⟨⟨497323236409786642155487560451043600757927430352702966719277432983279021350309316263937,497323236409786642155487560438489397287154068825034046328853669982820118075501807927297,14⟩,false⟩)
    (r1_0_2 : Holds x ⟨⟨994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,210624583337114373395836055369999320708588185061170174222726594561,14⟩,false⟩)
    (r1_0_3 : Holds x ⟨⟨994646472819573284310764496306195883671685663122368342955339071534396608721055133990913,210624583337114373395836055368670092792031431702530704755990200321,14⟩,false⟩)
    (r1_0_4 : Holds x ⟨⟨994646472819573284310869808591587339122996900386216223964450300213694802387845410455553,105312297945658922084598791520789083680802752404337037965713735681,14⟩,false⟩) : False :=
  split5 h.w20
    (fun r133_0_0 r133_0_1 r133_0_2 r133_0_3 r133_0_4 =>
      node134 h r1_0_0 r1_0_1 r1_0_2 r1_0_3 r1_0_4 r133_0_0 r133_0_1 r133_0_2 r133_0_3 r133_0_4)
    (fun r133_1_0 r133_1_1 r133_1_2 r133_1_3 r133_1_4 =>
      node163 h r1_0_0 r1_0_1 r1_0_2 r1_0_3 r1_0_4 r133_1_0 r133_1_1 r133_1_2 r133_1_3 r133_1_4)
    (fun r133_2_0 r133_2_1 r133_2_2 r133_2_3 r133_2_4 =>
      node200 h r1_0_0 r1_0_1 r1_0_2 r1_0_3 r1_0_4 r133_2_0 r133_2_1 r133_2_2 r133_2_3 r133_2_4)
    (fun r133_3_0 r133_3_1 r133_3_2 r133_3_3 r133_3_4 =>
      split3 h.w24
  (fun r153_0_0 r153_0_1 r153_0_2 =>
    Holds.contradiction (Holds.combine r153_0_0 19 (Holds.combine r133_3_0 19 (Holds.combine h.h15 19 (Holds.combine h.h16 19 (Holds.zero x))))) h.one rfl)
  (fun r153_1_0 r153_1_1 r153_1_2 =>
    split3 h.w44
    (fun r157_0_0 r157_0_1 r157_0_2 =>
      Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r157_0_0 11 (Holds.combine r1_0_0 11 (Holds.combine h.h15 11 (Holds.zero x))))) h.one rfl)
    (fun r157_1_0 r157_1_1 r157_1_2 =>
      split3 h.w28
      (fun r160_0_0 r160_0_1 r160_0_2 =>
        split3 h.w58
        (fun r161_0_0 r161_0_1 r161_0_2 =>
          Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 15 (Holds.combine h.h17 3 (Holds.combine r161_0_0 3 (Holds.combine r153_1_0 3 (Holds.combine r160_0_0 3 (Holds.combine r133_3_1 3 (Holds.combine h.h8 7 (Holds.combine h.h15 7 (Holds.combine h.h10 7 (Holds.combine r157_1_0 3 (Holds.zero x)))))))))))) h.one rfl)
        (fun r161_1_0 r161_1_1 r161_1_2 =>
          split5 h.w26
          (fun r162_0_0 r162_0_1 r162_0_2 r162_0_3 r162_0_4 =>
            Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r162_0_0 23 (Holds.combine r160_0_0 23 (Holds.combine h.h15 23 (Holds.zero x))))) h.one rfl)
          (fun r162_1_0 r162_1_1 r162_1_2 r162_1_3 r162_1_4 =>
            Holds.contradiction (Holds.combine h.h14 63 (Holds.combine h.h17 63 (Holds.combine r1_0_0 31 (Holds.combine r160_0_0 31 (Holds.combine r162_1_0 31 (Holds.combine r157_1_0 31 (Holds.zero x))))))) h.one rfl)
          (fun r162_2_0 r162_2_1 r162_2_2 r162_2_3 r162_2_4 =>
            Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r162_2_0 7 (Holds.combine h.h17 7 (Holds.combine r1_0_4 3 (Holds.combine r153_1_0 11 (Holds.combine r160_0_0 3 (Holds.combine r133_3_1 3 (Holds.combine h.h8 7 (Holds.combine h.h15 3 (Holds.combine h.h10 7 (Holds.combine r157_1_0 7 (Holds.zero x)))))))))))) h.one rfl)
          (fun r162_3_0 r162_3_1 r162_3_2 r162_3_3 r162_3_4 =>
            Holds.contradiction (Holds.combine r162_3_0 31 (Holds.combine r161_1_0 7 (Holds.combine h.h17 15 (Holds.combine r1_0_4 11 (Holds.combine r153_1_0 43 (Holds.combine r160_0_0 11 (Holds.combine r133_3_1 35 (Holds.combine h.h8 7 (Holds.combine h.h15 67 (Holds.combine h.h10 7 (Holds.combine r157_1_0 15 (Holds.zero x)))))))))))) h.one rfl)
          (fun r162_4_0 r162_4_1 r162_4_2 r162_4_3 r162_4_4 =>
            Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r161_1_0 7 (Holds.combine h.h17 15 (Holds.combine r1_0_4 11 (Holds.combine r162_4_0 11 (Holds.combine r160_0_0 11 (Holds.combine r133_3_1 3 (Holds.combine h.h8 7 (Holds.combine h.h15 3 (Holds.combine h.h10 7 (Holds.combine r157_1_0 15 (Holds.zero x)))))))))))) h.one rfl))
        (fun r161_2_0 r161_2_1 r161_2_2 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r161_2_0 7 (Holds.combine h.h17 7 (Holds.combine r1_0_4 7 (Holds.combine r153_1_0 7 (Holds.combine r160_0_0 7 (Holds.combine r133_3_1 7 (Holds.combine h.h15 15 (Holds.combine r157_1_0 7 (Holds.zero x)))))))))) h.one rfl))
      (fun r160_1_0 r160_1_1 r160_1_2 =>
        Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 7 (Holds.combine h.h17 1 (Holds.combine r160_1_0 1 (Holds.combine h.h19 1 (Holds.combine r133_3_1 1 (Holds.combine h.h8 3 (Holds.combine h.h10 3 (Holds.combine r157_1_0 1 (Holds.zero x)))))))))) h.one rfl)
      (fun r160_2_0 r160_2_1 r160_2_2 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r160_2_0 7 (Holds.combine h.h17 7 (Holds.combine h.h19 7 (Holds.combine r157_1_0 7 (Holds.zero x)))))) h.one rfl))
    (fun r157_2_0 r157_2_1 r157_2_2 =>
      split3 h.w52
      (fun r158_0_0 r158_0_1 r158_0_2 =>
        split3 h.w50
        (fun r159_0_0 r159_0_1 r159_0_2 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r159_0_0 7 (Holds.combine h.h15 7 (Holds.combine r158_0_0 7 (Holds.zero x))))) h.one rfl)
        (fun r159_1_0 r159_1_1 r159_1_2 =>
          Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r133_3_4 7 (Holds.combine r159_1_0 15 (Holds.combine r153_1_0 15 (Holds.combine h.h19 15 (Holds.combine h.h8 15 (Holds.combine h.h10 15 (Holds.zero x)))))))) h.one rfl)
        (fun r159_2_0 r159_2_1 r159_2_2 =>
          Holds.contradiction (Holds.combine r159_2_0 7 (Holds.combine r1_0_0 7 (Holds.combine h.h17 15 (Holds.combine r157_2_0 7 (Holds.combine h.h15 15 (Holds.combine r158_0_0 7 (Holds.zero x))))))) h.one rfl))
      (fun r158_1_0 r158_1_1 r158_1_2 =>
        Holds.contradiction (Holds.combine r158_1_0 7 (Holds.combine h.h17 7 (Holds.combine r157_2_0 7 (Holds.combine h.h16 7 (Holds.zero x))))) h.one rfl)
      (fun r158_2_0 r158_2_1 r158_2_2 =>
        Holds.contradiction (Holds.combine h.h28 11 (Holds.combine r158_2_0 11 (Holds.combine h.h15 11 (Holds.combine h.h16 11 (Holds.zero x))))) h.one rfl)))
  (fun r153_2_0 r153_2_1 r153_2_2 =>
    split3 h.w40
    (fun r154_0_0 r154_0_1 r154_0_2 =>
      split3 h.w52
      (fun r155_0_0 r155_0_1 r155_0_2 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r155_0_0 11 (Holds.combine r154_0_0 11 (Holds.combine r1_0_0 11 (Holds.combine h.h19 11 (Holds.combine r133_3_4 11 (Holds.combine r153_2_0 11 (Holds.combine h.h15 11 (Holds.combine h.h16 11 (Holds.zero x)))))))))) h.one rfl)
      (fun r155_1_0 r155_1_1 r155_1_2 =>
        split3 h.w36
        (fun r156_0_0 r156_0_1 r156_0_2 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h1 7 (Holds.combine r154_0_0 7 (Holds.combine r1_0_0 3 (Holds.combine r156_0_0 3 (Holds.combine h.h19 11 (Holds.combine r133_3_4 7 (Holds.combine r153_2_0 11 (Holds.combine h.h9 7 (Holds.combine r155_1_0 3 (Holds.combine h.h16 15 (Holds.zero x)))))))))))) h.one rfl)
        (fun r156_1_0 r156_1_1 r156_1_2 =>
          Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r133_3_0 23 (Holds.combine r154_0_0 23 (Holds.combine h.h19 47 (Holds.combine r153_2_0 23 (Holds.combine r156_1_0 23 (Holds.combine h.h16 47 (Holds.zero x)))))))) h.one rfl)
        (fun r156_2_0 r156_2_1 r156_2_2 =>
          Holds.contradiction (Holds.combine r154_0_0 15 (Holds.combine r156_2_0 15 (Holds.combine h.h15 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl))
      (fun r155_2_0 r155_2_1 r155_2_2 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 23 (Holds.combine r154_0_0 3 (Holds.combine r1_0_0 3 (Holds.combine h.h3 7 (Holds.combine h.h19 3 (Holds.combine r155_2_0 3 (Holds.combine r153_2_0 3 (Holds.combine h.h15 3 (Holds.combine h.h16 3 (Holds.combine h.h12 7 (Holds.zero x)))))))))))) h.one rfl))
    (fun r154_1_0 r154_1_1 r154_1_2 =>
      Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r154_1_0 11 (Holds.combine h.h17 11 (Holds.combine h.h19 11 (Holds.combine r153_2_0 11 (Holds.zero x)))))) h.one rfl)
    (fun r154_2_0 r154_2_1 r154_2_2 =>
      Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 11 (Holds.combine h.h17 1 (Holds.combine r154_2_0 1 (Holds.combine h.h3 3 (Holds.combine h.h19 1 (Holds.combine r153_2_0 1 (Holds.combine r1_0_1 1 (Holds.combine h.h12 3 (Holds.zero x)))))))))) h.one rfl)))
    (fun r133_4_0 r133_4_1 r133_4_2 r133_4_3 r133_4_4 =>
      split3 h.w24
  (fun r187_0_0 r187_0_1 r187_0_2 =>
    split3 h.w36
    (fun r188_0_0 r188_0_1 r188_0_2 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 15 (Holds.combine r1_0_0 7 (Holds.combine r188_0_0 7 (Holds.combine h.h7 7 (Holds.combine h.h8 7 (Holds.combine h.h15 7 (Holds.zero x)))))))) h.one rfl)
    (fun r188_1_0 r188_1_1 r188_1_2 =>
      Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r188_1_0 31 (Holds.combine h.h17 31 (Holds.combine h.h19 31 (Holds.combine r133_4_0 31 (Holds.zero x)))))) h.one rfl)
    (fun r188_2_0 r188_2_1 r188_2_2 =>
      split3 h.w40
      (fun r189_0_0 r189_0_1 r189_0_2 =>
        Holds.contradiction (Holds.combine h.h16 23 (Holds.combine r188_2_0 23 (Holds.combine r189_0_0 23 (Holds.combine h.h15 23 (Holds.zero x))))) h.one rfl)
      (fun r189_1_0 r189_1_1 r189_1_2 =>
        Holds.contradiction (Holds.combine r189_1_0 23 (Holds.combine h.h17 47 (Holds.combine r188_2_0 23 (Holds.combine h.h15 47 (Holds.combine r187_0_0 23 (Holds.combine r133_4_0 23 (Holds.zero x))))))) h.one rfl)
      (fun r189_2_0 r189_2_1 r189_2_2 =>
        Holds.contradiction (Holds.combine r1_0_1 3 (Holds.combine h.h1 23 (Holds.combine h.h17 7 (Holds.combine h.h3 7 (Holds.combine r188_2_0 3 (Holds.combine r189_2_0 3 (Holds.combine h.h15 7 (Holds.combine r187_0_0 3 (Holds.combine r133_4_0 3 (Holds.combine h.h12 7 (Holds.zero x))))))))))) h.one rfl)))
  (fun r187_1_0 r187_1_1 r187_1_2 =>
    split3 h.w50
    (fun r194_0_0 r194_0_1 r194_0_2 =>
      split3 h.w36
      (fun r195_0_0 r195_0_1 r195_0_2 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r195_0_0 11 (Holds.combine r194_0_0 11 (Holds.combine h.h26 11 (Holds.combine h.h19 11 (Holds.combine h.h15 23 (Holds.combine r133_4_0 11 (Holds.zero x)))))))) h.one rfl)
      (fun r195_1_0 r195_1_1 r195_1_2 =>
        Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h17 11 (Holds.combine r195_1_0 11 (Holds.combine h.h19 11 (Holds.combine r133_4_0 11 (Holds.zero x)))))) h.one rfl)
      (fun r195_2_0 r195_2_1 r195_2_2 =>
        split3 h.w52
        (fun r196_0_0 r196_0_1 r196_0_2 =>
          Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r196_0_0 11 (Holds.combine r194_0_0 11 (Holds.combine h.h15 11 (Holds.zero x))))) h.one rfl)
        (fun r196_1_0 r196_1_1 r196_1_2 =>
          split3 h.w44
          (fun r197_0_0 r197_0_1 r197_0_2 =>
            Holds.contradiction (Holds.combine h.h14 17 (Holds.combine h.h1 11 (Holds.combine r194_0_2 5 (Holds.combine r195_2_0 5 (Holds.combine h.h19 5 (Holds.combine r197_0_0 5 (Holds.combine r196_1_0 5 (Holds.combine h.h15 5 (Holds.combine r133_4_1 5 (Holds.combine r187_1_0 5 (Holds.combine h.h12 11 (Holds.zero x)))))))))))) h.one rfl)
          (fun r197_1_0 r197_1_1 r197_1_2 =>
            Holds.contradiction (Holds.combine h.h1 7 (Holds.combine r195_2_0 11 (Holds.combine h.h17 19 (Holds.combine r196_1_0 3 (Holds.combine h.h8 7 (Holds.combine r133_4_1 7 (Holds.combine r197_1_0 7 (Holds.zero x)))))))) h.one rfl)
          (fun r197_2_0 r197_2_1 r197_2_2 =>
            Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine r195_2_0 3 (Holds.combine h.h19 3 (Holds.combine h.h17 7 (Holds.combine r196_1_0 3 (Holds.combine r197_2_0 3 (Holds.combine h.h15 3 (Holds.combine r133_4_1 3 (Holds.combine r187_1_0 3 (Holds.combine h.h12 7 (Holds.zero x)))))))))))) h.one rfl))
        (fun r196_2_0 r196_2_1 r196_2_2 =>
          Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 11 (Holds.combine r194_0_0 1 (Holds.combine r196_2_0 1 (Holds.combine h.h3 3 (Holds.combine h.h15 1 (Holds.combine r133_4_1 1 (Holds.combine h.h12 3 (Holds.zero x))))))))) h.one rfl)))
    (fun r194_1_0 r194_1_1 r194_1_2 =>
      Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r194_1_0 15 (Holds.combine r187_1_0 15 (Holds.combine h.h19 15 (Holds.combine h.h7 15 (Holds.combine h.h8 15 (Holds.zero x))))))) h.one rfl)
    (fun r194_2_0 r194_2_1 r194_2_2 =>
      split3 h.w36
      (fun r198_0_0 r198_0_1 r198_0_2 =>
        Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h1 23 (Holds.combine r1_0_0 11 (Holds.combine r198_0_0 11 (Holds.combine h.h7 11 (Holds.combine h.h8 11 (Holds.combine h.h15 11 (Holds.zero x)))))))) h.one rfl)
      (fun r198_1_0 r198_1_1 r198_1_2 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r198_1_0 15 (Holds.combine h.h17 15 (Holds.combine h.h19 15 (Holds.combine r133_4_0 15 (Holds.zero x)))))) h.one rfl)
      (fun r198_2_0 r198_2_1 r198_2_2 =>
        split3 h.w44
        (fun r199_0_0 r199_0_1 r199_0_2 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r199_0_0 23 (Holds.combine r1_0_0 23 (Holds.combine h.h15 23 (Holds.zero x))))) h.one rfl)
        (fun r199_1_0 r199_1_1 r199_1_2 =>
          Holds.contradiction (Holds.combine r199_1_0 3 (Holds.combine h.h1 15 (Holds.combine h.h17 15 (Holds.combine r187_1_0 3 (Holds.combine h.h19 3 (Holds.combine r198_2_0 11 (Holds.combine h.h8 7 (Holds.combine h.h15 7 (Holds.combine r194_2_0 3 (Holds.combine r133_4_1 7 (Holds.combine h.h12 7 (Holds.zero x)))))))))))) h.one rfl)
        (fun r199_2_0 r199_2_1 r199_2_2 =>
          Holds.contradiction (Holds.combine h.h1 15 (Holds.combine h.h17 15 (Holds.combine r187_1_0 7 (Holds.combine h.h19 7 (Holds.combine r198_2_0 7 (Holds.combine r199_2_0 7 (Holds.combine h.h15 15 (Holds.combine r194_2_0 7 (Holds.combine r133_4_1 7 (Holds.combine h.h12 15 (Holds.zero x))))))))))) h.one rfl))))
  (fun r187_2_0 r187_2_1 r187_2_2 =>
    split3 h.w40
    (fun r190_0_0 r190_0_1 r190_0_2 =>
      split3 h.w52
      (fun r191_0_0 r191_0_1 r191_0_2 =>
        split3 h.w36
        (fun r192_0_0 r192_0_1 r192_0_2 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 7 (Holds.combine r187_2_2 1 (Holds.combine r1_0_0 3 (Holds.combine h.h9 3 (Holds.combine h.h19 3 (Holds.combine h.h7 3 (Holds.combine r190_0_0 3 (Holds.combine h.h15 3 (Holds.combine r192_0_0 3 (Holds.zero x))))))))))) h.one rfl)
        (fun r192_1_0 r192_1_1 r192_1_2 =>
          Holds.contradiction (Holds.combine h.h14 35 (Holds.combine h.h17 11 (Holds.combine r187_2_2 11 (Holds.combine r1_0_0 11 (Holds.combine h.h19 23 (Holds.combine r192_1_0 11 (Holds.combine r190_0_0 11 (Holds.combine r191_0_0 11 (Holds.zero x))))))))) h.one rfl)
        (fun r192_2_0 r192_2_1 r192_2_2 =>
          Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h17 11 (Holds.combine r1_0_0 11 (Holds.combine r192_2_0 11 (Holds.combine r190_0_0 11 (Holds.combine h.h15 23 (Holds.combine r191_0_0 11 (Holds.zero x)))))))) h.one rfl))
      (fun r191_1_0 r191_1_1 r191_1_2 =>
        split3 h.w36
        (fun r193_0_0 r193_0_1 r193_0_2 =>
          Holds.contradiction (Holds.combine h.h14 71 (Holds.combine h.h26 23 (Holds.combine r187_2_2 23 (Holds.combine r1_0_0 23 (Holds.combine h.h19 47 (Holds.combine r190_0_0 23 (Holds.combine h.h15 23 (Holds.combine r193_0_0 23 (Holds.zero x))))))))) h.one rfl)
        (fun r193_1_0 r193_1_1 r193_1_2 =>
          Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h17 11 (Holds.combine h.h19 11 (Holds.combine r193_1_0 11 (Holds.combine r133_4_0 11 (Holds.zero x)))))) h.one rfl)
        (fun r193_2_0 r193_2_1 r193_2_2 =>
          Holds.contradiction (Holds.combine h.h15 23 (Holds.combine r190_0_0 23 (Holds.combine h.h16 23 (Holds.combine r193_2_0 23 (Holds.zero x))))) h.one rfl))
      (fun r191_2_0 r191_2_1 r191_2_2 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 23 (Holds.combine r191_2_0 3 (Holds.combine r1_0_0 3 (Holds.combine h.h3 7 (Holds.combine h.h19 3 (Holds.combine r190_0_0 3 (Holds.combine h.h15 7 (Holds.combine r133_4_0 3 (Holds.combine h.h12 7 (Holds.zero x))))))))))) h.one rfl))
    (fun r190_1_0 r190_1_1 r190_1_2 =>
      Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r190_1_0 11 (Holds.combine h.h17 11 (Holds.combine h.h19 11 (Holds.combine r187_2_0 11 (Holds.zero x)))))) h.one rfl)
    (fun r190_2_0 r190_2_1 r190_2_2 =>
      Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 11 (Holds.combine h.h17 1 (Holds.combine r190_2_0 1 (Holds.combine h.h3 3 (Holds.combine h.h19 1 (Holds.combine r187_2_0 1 (Holds.combine r1_0_1 1 (Holds.combine h.h12 3 (Holds.zero x)))))))))) h.one rfl)))

private theorem node283 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_1_0 : Holds x ⟨⟨497323236409786642155382248146820840100456150797349046668459761809032400819593672654849,105312297945658922084598791519459855605789674017168893311889440768,7⟩,true⟩)
    (r1_1_1 : Holds x ⟨⟨497323236409786642155487560438489397287154068825034046328853669982820118075501807927297,497323236409786642155487560451043600757927430352702966719277432983279021350309316263937,14⟩,true⟩)
    (r1_1_2 : Holds x ⟨⟨994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,210624589614216108782516819204459515920469685290621811626480762881,14⟩,false⟩)
    (r1_1_3 : Holds x ⟨⟨994646472819573284310764496299918781936298982358533882760127190034167157083651379822593,210624589614216108782516819203130288003912931931982342159744368641,14⟩,false⟩)
    (r1_1_4 : Holds x ⟨⟨994646472819573284310869808585310237387610219622381763769238418713465350750441656287233,105312304222760657471279555355249278892684252633788675369467904001,14⟩,false⟩)
    (r266_0_0 : Holds x ⟨⟨29642774844752946028434172162598248829593827221464127711276509959057679918825473,1766847064778384329583297500765219261026014520017159398760737432460591104,7⟩,true⟩)
    (r266_0_1 : Holds x ⟨⟨29642776611600010806818501746269893991669054196008167904075558900178669604438017,29642776611600010806818501745521605197957122298949127552796258539411555154395137,14⟩,false⟩)
    (r266_0_2 : Holds x ⟨⟨59285549689505892056868344325196497659187654442928255422557742284598229499641857,3533694129556768659166595001530438522052029040034314075154991995259191297,14⟩,false⟩)
    (r266_0_3 : Holds x ⟨⟨59285549689505892056868344325196497681488399641458878564088738190763721343631361,3533694129556768659166595001508137776853498416892783079248826503415201793,14⟩,false⟩)
    (r266_0_4 : Holds x ⟨⟨59285551456352956835252673908119854005250204321882632122532327859338003905249281,1766847064778384329583671645184375972173074663334339489580252220853583873,14⟩,false⟩)
    (r267_1_0 : Holds x ⟨⟨374144419156712476288139102091241356838979011346433,497323236409788409002447026531150423397956893715863544924440080674631882956328228880384,7⟩,true⟩)
    (r267_1_1 : Holds x ⟨⟨748288838313424952576357432344996978015551566643201,994646472819576818004894053062300846795913787431727089848800933186749501575062913810433,14⟩,true⟩)
    (r267_1_2 : Holds x ⟨⟨497323236409788409002447026531150424146245732029288497500639056694600332296692707622913,497323236409788409002447026531150423397956893715863544924519308837146147293921772830721,14⟩,false⟩)
    (r268_1_0 : Holds x ⟨⟨6277101735386680763835789423207666416102355444464034512897,29642774844753051340725840719410802328464801074064299074117137325426945441136640,7⟩,true⟩)
    (r268_1_1 : Holds x ⟨⟨12554203470773361527672908074411117752799981178858011361281,59285549689506102681451681438821604656929600818900602363313679380563960939937793,14⟩,true⟩)
    (r268_1_2 : Holds x ⟨⟨29642774844753051340738394922881575689992471323682718622028746766025943567826945,29642774844753051340725840719410802328464802403292294859037732595716875383472129,14⟩,false⟩) : False :=
  split3 h.w16
  (fun r283_0_0 r283_0_1 r283_0_2 =>
    split3 h.w36
  (fun r284_0_0 r284_0_1 r284_0_2 =>
    split3 h.w34
    (fun r285_0_0 r285_0_1 r285_0_2 =>
      Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r285_0_0 19 (Holds.combine h.h15 19 (Holds.combine r284_0_0 19 (Holds.zero x))))) h.one rfl)
    (fun r285_1_0 r285_1_1 r285_1_2 =>
      Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r283_0_0 7 (Holds.combine h.h17 7 (Holds.combine r1_1_0 7 (Holds.combine h.h5 7 (Holds.combine r1_1_2 3 (Holds.combine h.h7 7 (Holds.combine h.h15 3 (Holds.combine r268_1_0 7 (Holds.combine r285_1_0 11 (Holds.combine r284_0_0 3 (Holds.zero x)))))))))))) h.one rfl)
    (fun r285_2_0 r285_2_1 r285_2_2 =>
      split5 h.w18
      (fun r286_0_0 r286_0_1 r286_0_2 r286_0_3 r286_0_4 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r283_0_0 7 (Holds.combine h.h17 7 (Holds.combine r286_0_0 7 (Holds.combine r1_1_2 7 (Holds.combine h.h15 15 (Holds.combine r267_1_0 7 (Holds.combine r284_0_1 7 (Holds.combine r285_2_0 7 (Holds.zero x)))))))))) h.one rfl)
      (fun r286_1_0 r286_1_1 r286_1_2 r286_1_3 r286_1_4 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r283_0_0 7 (Holds.combine h.h17 23 (Holds.combine r286_1_0 7 (Holds.combine r1_1_2 7 (Holds.combine r267_1_0 7 (Holds.combine r285_2_0 7 (Holds.zero x)))))))) h.one rfl)
      (fun r286_2_0 r286_2_1 r286_2_2 r286_2_3 r286_2_4 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r283_0_0 7 (Holds.combine h.h17 23 (Holds.combine r1_1_0 15 (Holds.combine h.h5 15 (Holds.combine r286_2_0 7 (Holds.combine h.h7 15 (Holds.combine h.h15 15 (Holds.combine r268_1_0 15 (Holds.combine r267_1_0 7 (Holds.combine r284_0_1 7 (Holds.combine r285_2_0 7 (Holds.zero x))))))))))))) h.one rfl)
      (fun r286_3_0 r286_3_1 r286_3_2 r286_3_3 r286_3_4 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r286_3_0 7 (Holds.combine h.h17 19 (Holds.combine r1_1_0 7 (Holds.combine h.h5 7 (Holds.combine r1_1_2 3 (Holds.combine h.h7 7 (Holds.combine h.h15 7 (Holds.combine r268_1_0 7 (Holds.combine r267_1_0 11 (Holds.combine r284_0_1 3 (Holds.combine r285_2_0 3 (Holds.zero x))))))))))))) h.one rfl)
      (fun r286_4_0 r286_4_1 r286_4_2 r286_4_3 r286_4_4 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r283_0_0 7 (Holds.combine h.h17 19 (Holds.combine r286_4_0 7 (Holds.combine h.h5 7 (Holds.combine r1_1_2 11 (Holds.combine h.h7 7 (Holds.combine h.h15 7 (Holds.combine r267_1_0 19 (Holds.combine r284_0_1 3 (Holds.combine r285_2_0 3 (Holds.zero x)))))))))))) h.one rfl)))
  (fun r284_1_0 r284_1_1 r284_1_2 =>
    split5 h.w18
    (fun r289_0_0 r289_0_1 r289_0_2 r289_0_3 r289_0_4 =>
      Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r289_0_0 63 (Holds.combine r266_0_0 63 (Holds.combine h.h15 63 (Holds.zero x))))) h.one rfl)
    (fun r289_1_0 r289_1_1 r289_1_2 r289_1_3 r289_1_4 =>
      split3 h.w34
      (fun r290_0_0 r290_0_1 r290_0_2 =>
        Holds.contradiction (Holds.combine h.h14 47 (Holds.combine h.h17 47 (Holds.combine r266_0_0 23 (Holds.combine r290_0_0 23 (Holds.combine r289_1_0 23 (Holds.combine r284_1_0 23 (Holds.zero x))))))) h.one rfl)
      (fun r290_1_0 r290_1_1 r290_1_2 =>
        Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r283_0_0 15 (Holds.combine h.h17 31 (Holds.combine r1_1_0 15 (Holds.combine h.h5 15 (Holds.combine r266_0_0 7 (Holds.combine h.h7 15 (Holds.combine r1_1_2 7 (Holds.combine r268_1_0 15 (Holds.combine r290_1_0 23 (Holds.combine r289_1_0 7 (Holds.combine r284_1_0 7 (Holds.zero x))))))))))))) h.one rfl)
      (fun r290_2_0 r290_2_1 r290_2_2 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r283_0_0 15 (Holds.combine h.h17 47 (Holds.combine r290_2_0 15 (Holds.combine r1_1_2 15 (Holds.combine r267_1_0 15 (Holds.combine r289_1_0 15 (Holds.zero x)))))))) h.one rfl))
    (fun r289_2_0 r289_2_1 r289_2_2 r289_2_3 r289_2_4 =>
      Holds.contradiction (Holds.combine h.h14 39 (Holds.combine r283_0_0 7 (Holds.combine h.h17 39 (Holds.combine r1_1_0 15 (Holds.combine h.h5 15 (Holds.combine r266_0_0 7 (Holds.combine h.h7 15 (Holds.combine r289_2_0 15 (Holds.combine r268_1_0 15 (Holds.combine r267_1_0 7 (Holds.combine h.h11 15 (Holds.combine r284_1_0 7 (Holds.zero x))))))))))))) h.one rfl)
    (fun r289_3_0 r289_3_1 r289_3_2 r289_3_3 r289_3_4 =>
      Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r289_3_0 15 (Holds.combine h.h17 63 (Holds.combine r1_1_0 31 (Holds.combine h.h5 31 (Holds.combine r266_0_0 15 (Holds.combine h.h7 31 (Holds.combine h.h15 15 (Holds.combine r268_1_0 31 (Holds.combine r267_1_0 31 (Holds.zero x))))))))))) h.one rfl)
    (fun r289_4_0 r289_4_1 r289_4_2 r289_4_3 r289_4_4 =>
      Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r283_0_0 15 (Holds.combine h.h17 31 (Holds.combine r1_1_0 31 (Holds.combine h.h5 31 (Holds.combine r266_0_0 15 (Holds.combine h.h7 31 (Holds.combine h.h15 15 (Holds.combine h.h16 31 (Holds.combine r267_1_0 31 (Holds.combine r289_4_0 31 (Holds.zero x)))))))))))) h.one rfl))
  (fun r284_2_0 r284_2_1 r284_2_2 =>
    split5 h.w18
    (fun r287_0_0 r287_0_1 r287_0_2 r287_0_3 r287_0_4 =>
      Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r287_0_0 79 (Holds.combine r266_0_0 79 (Holds.combine h.h15 79 (Holds.zero x))))) h.one rfl)
    (fun r287_1_0 r287_1_1 r287_1_2 r287_1_3 r287_1_4 =>
      split3 h.w40
      (fun r288_0_0 r288_0_1 r288_0_2 =>
        Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r288_0_0 23 (Holds.combine h.h17 47 (Holds.combine h.h5 47 (Holds.combine r266_0_4 23 (Holds.combine r284_2_0 47 (Holds.combine h.h15 47 (Holds.combine r268_1_0 23 (Holds.combine r267_1_0 23 (Holds.combine r287_1_0 23 (Holds.zero x))))))))))) h.one rfl)
      (fun r288_1_0 r288_1_1 r288_1_2 =>
        Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r283_0_0 23 (Holds.combine h.h17 47 (Holds.combine r1_1_0 23 (Holds.combine r288_1_0 23 (Holds.combine r287_1_0 23 (Holds.zero x))))))) h.one rfl)
      (fun r288_2_0 r288_2_1 r288_2_2 =>
        Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r283_0_0 23 (Holds.combine h.h17 55 (Holds.combine r288_2_0 23 (Holds.combine h.h5 15 (Holds.combine r266_0_4 7 (Holds.combine r284_2_0 7 (Holds.combine h.h15 7 (Holds.combine r268_1_0 23 (Holds.combine r267_1_0 15 (Holds.combine r287_1_0 15 (Holds.combine h.h12 15 (Holds.zero x))))))))))))) h.one rfl))
    (fun r287_2_0 r287_2_1 r287_2_2 r287_2_3 r287_2_4 =>
      Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r283_0_0 31 (Holds.combine h.h17 63 (Holds.combine r1_1_0 31 (Holds.combine r287_2_0 31 (Holds.combine r268_1_0 31 (Holds.combine h.h11 31 (Holds.combine h.h12 31 (Holds.zero x))))))))) h.one rfl)
    (fun r287_3_0 r287_3_1 r287_3_2 r287_3_3 r287_3_4 =>
      Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r287_3_0 31 (Holds.combine h.h17 79 (Holds.combine r1_1_0 31 (Holds.combine h.h5 31 (Holds.combine r266_0_0 15 (Holds.combine r284_2_0 15 (Holds.combine h.h15 31 (Holds.combine r268_1_0 31 (Holds.combine r267_1_0 31 (Holds.combine h.h11 15 (Holds.combine h.h12 15 (Holds.zero x))))))))))))) h.one rfl)
    (fun r287_4_0 r287_4_1 r287_4_2 r287_4_3 r287_4_4 =>
      Holds.contradiction (Holds.combine r287_4_0 63 (Holds.combine h.h17 63 (Holds.combine h.h5 127 (Holds.combine r266_0_0 63 (Holds.combine r284_2_0 63 (Holds.combine h.h15 127 (Holds.combine r267_1_0 63 (Holds.zero x)))))))) h.one rfl)))
  (fun r283_1_0 r283_1_1 r283_1_2 =>
    split3 h.w34
  (fun r291_0_0 r291_0_1 r291_0_2 =>
    split3 h.w36
    (fun r292_0_0 r292_0_1 r292_0_2 =>
      Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r291_0_0 11 (Holds.combine r292_0_0 11 (Holds.combine h.h15 11 (Holds.zero x))))) h.one rfl)
    (fun r292_1_0 r292_1_1 r292_1_2 =>
      split5 h.w18
      (fun r293_0_0 r293_0_1 r293_0_2 r293_0_3 r293_0_4 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r293_0_0 15 (Holds.combine r266_0_0 15 (Holds.combine h.h15 15 (Holds.zero x))))) h.one rfl)
      (fun r293_1_0 r293_1_1 r293_1_2 r293_1_3 r293_1_4 =>
        Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r291_0_0 23 (Holds.combine h.h17 47 (Holds.combine r266_0_0 23 (Holds.combine r293_1_0 23 (Holds.combine r292_1_0 23 (Holds.zero x))))))) h.one rfl)
      (fun r293_2_0 r293_2_1 r293_2_2 r293_2_3 r293_2_4 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r293_2_0 15 (Holds.combine r283_1_1 7 (Holds.combine h.h5 15 (Holds.combine r266_0_0 7 (Holds.combine h.h7 15 (Holds.combine h.h15 7 (Holds.combine r283_1_0 7 (Holds.zero x))))))))) h.one rfl)
      (fun r293_3_0 r293_3_1 r293_3_2 r293_3_3 r293_3_4 =>
        Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r291_0_2 7 (Holds.combine h.h17 7 (Holds.combine r283_1_1 7 (Holds.combine h.h5 7 (Holds.combine r266_0_0 11 (Holds.combine h.h7 7 (Holds.combine h.h15 3 (Holds.combine r267_1_0 7 (Holds.combine r293_3_0 3 (Holds.combine r292_1_0 7 (Holds.zero x)))))))))))) h.one rfl)
      (fun r293_4_0 r293_4_1 r293_4_2 r293_4_3 r293_4_4 =>
        Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r291_0_2 7 (Holds.combine h.h17 7 (Holds.combine r283_1_1 3 (Holds.combine h.h5 7 (Holds.combine r266_0_0 11 (Holds.combine h.h7 7 (Holds.combine h.h15 3 (Holds.combine r267_1_0 7 (Holds.combine r293_4_0 3 (Holds.combine r292_1_0 7 (Holds.zero x)))))))))))) h.one rfl))
    (fun r292_2_0 r292_2_1 r292_2_2 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h17 7 (Holds.combine r292_2_0 7 (Holds.combine h.h5 15 (Holds.combine r266_0_0 7 (Holds.combine h.h15 15 (Holds.combine r267_1_0 7 (Holds.combine r283_1_0 7 (Holds.zero x))))))))) h.one rfl))
  (fun r291_1_0 r291_1_1 r291_1_2 =>
    Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h19 3 (Holds.combine r291_1_0 7 (Holds.combine r1_1_2 3 (Holds.combine h.h5 7 (Holds.combine r266_0_0 3 (Holds.combine h.h7 7 (Holds.combine h.h15 3 (Holds.combine r267_1_0 3 (Holds.combine r283_1_0 7 (Holds.zero x))))))))))) h.one rfl)
  (fun r291_2_0 r291_2_1 r291_2_2 =>
    split5 h.w18
    (fun r294_0_0 r294_0_1 r294_0_2 r294_0_3 r294_0_4 =>
      Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r266_0_0 23 (Holds.combine h.h15 23 (Holds.combine r294_0_0 23 (Holds.zero x))))) h.one rfl)
    (fun r294_1_0 r294_1_1 r294_1_2 r294_1_3 r294_1_4 =>
      Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h19 23 (Holds.combine h.h17 23 (Holds.combine r294_1_0 23 (Holds.combine r291_2_0 23 (Holds.zero x)))))) h.one rfl)
    (fun r294_2_0 r294_2_1 r294_2_2 r294_2_3 r294_2_4 =>
      Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r294_2_0 7 (Holds.combine h.h17 15 (Holds.combine r1_1_2 7 (Holds.combine h.h5 15 (Holds.combine r266_0_0 7 (Holds.combine h.h7 15 (Holds.combine h.h15 7 (Holds.combine r267_1_0 15 (Holds.combine r283_1_0 15 (Holds.zero x))))))))))) h.one rfl)
    (fun r294_3_0 r294_3_1 r294_3_2 r294_3_3 r294_3_4 =>
      Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r294_3_0 7 (Holds.combine h.h17 31 (Holds.combine r1_1_2 15 (Holds.combine h.h5 15 (Holds.combine r266_0_0 7 (Holds.combine h.h7 15 (Holds.combine h.h15 7 (Holds.combine r267_1_0 31 (Holds.combine r283_1_0 15 (Holds.zero x))))))))))) h.one rfl)
    (fun r294_4_0 r294_4_1 r294_4_2 r294_4_3 r294_4_4 =>
      Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h19 7 (Holds.combine h.h17 15 (Holds.combine r1_1_2 7 (Holds.combine h.h5 15 (Holds.combine r266_0_0 7 (Holds.combine h.h7 15 (Holds.combine h.h15 7 (Holds.combine r267_1_0 23 (Holds.combine r294_4_0 15 (Holds.zero x))))))))))) h.one rfl)))
  (fun r283_2_0 r283_2_1 r283_2_2 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 7 (Holds.combine h.h17 7 (Holds.combine r1_1_0 3 (Holds.combine h.h5 7 (Holds.combine r283_2_0 3 (Holds.combine h.h7 7 (Holds.combine r268_1_0 3 (Holds.combine r267_1_0 3 (Holds.combine r266_0_4 3 (Holds.zero x))))))))))) h.one rfl)

private theorem node268 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_1_0 : Holds x ⟨⟨497323236409786642155382248146820840100456150797349046668459761809032400819593672654849,105312297945658922084598791519459855605789674017168893311889440768,7⟩,true⟩)
    (r1_1_1 : Holds x ⟨⟨497323236409786642155487560438489397287154068825034046328853669982820118075501807927297,497323236409786642155487560451043600757927430352702966719277432983279021350309316263937,14⟩,true⟩)
    (r1_1_2 : Holds x ⟨⟨994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,210624589614216108782516819204459515920469685290621811626480762881,14⟩,false⟩)
    (r1_1_3 : Holds x ⟨⟨994646472819573284310764496299918781936298982358533882760127190034167157083651379822593,210624589614216108782516819203130288003912931931982342159744368641,14⟩,false⟩)
    (r1_1_4 : Holds x ⟨⟨994646472819573284310869808585310237387610219622381763769238418713465350750441656287233,105312304222760657471279555355249278892684252633788675369467904001,14⟩,false⟩)
    (r266_0_0 : Holds x ⟨⟨29642774844752946028434172162598248829593827221464127711276509959057679918825473,1766847064778384329583297500765219261026014520017159398760737432460591104,7⟩,true⟩)
    (r266_0_1 : Holds x ⟨⟨29642776611600010806818501746269893991669054196008167904075558900178669604438017,29642776611600010806818501745521605197957122298949127552796258539411555154395137,14⟩,false⟩)
    (r266_0_2 : Holds x ⟨⟨59285549689505892056868344325196497659187654442928255422557742284598229499641857,3533694129556768659166595001530438522052029040034314075154991995259191297,14⟩,false⟩)
    (r266_0_3 : Holds x ⟨⟨59285549689505892056868344325196497681488399641458878564088738190763721343631361,3533694129556768659166595001508137776853498416892783079248826503415201793,14⟩,false⟩)
    (r266_0_4 : Holds x ⟨⟨59285551456352956835252673908119854005250204321882632122532327859338003905249281,1766847064778384329583671645184375972173074663334339489580252220853583873,14⟩,false⟩)
    (r267_1_0 : Holds x ⟨⟨374144419156712476288139102091241356838979011346433,497323236409788409002447026531150423397956893715863544924440080674631882956328228880384,7⟩,true⟩)
    (r267_1_1 : Holds x ⟨⟨748288838313424952576357432344996978015551566643201,994646472819576818004894053062300846795913787431727089848800933186749501575062913810433,14⟩,true⟩)
    (r267_1_2 : Holds x ⟨⟨497323236409788409002447026531150424146245732029288497500639056694600332296692707622913,497323236409788409002447026531150423397956893715863544924519308837146147293921772830721,14⟩,false⟩) : False :=
  split3 h.w8
  (fun r268_0_0 r268_0_1 r268_0_2 =>
    split3 h.w36
  (fun r269_0_0 r269_0_1 r269_0_2 =>
    split3 h.w4
    (fun r270_0_0 r270_0_1 r270_0_2 =>
      split3 h.w34
      (fun r271_0_0 r271_0_1 r271_0_2 =>
        Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine r271_0_0 3 (Holds.combine r270_0_0 3 (Holds.combine h.h15 3 (Holds.combine h.h11 3 (Holds.combine h.h12 3 (Holds.zero x)))))))) h.one rfl)
      (fun r271_1_0 r271_1_1 r271_1_2 =>
        Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 11 (Holds.combine r271_1_0 1 (Holds.combine r1_1_2 1 (Holds.combine h.h5 3 (Holds.combine r270_0_0 1 (Holds.combine h.h7 3 (Holds.combine h.h15 1 (Holds.combine h.h11 1 (Holds.combine h.h12 1 (Holds.zero x))))))))))) h.one rfl)
      (fun r271_2_0 r271_2_1 r271_2_2 =>
        split5 h.w18
        (fun r272_0_0 r272_0_1 r272_0_2 r272_0_3 r272_0_4 =>
          Holds.contradiction (Holds.combine h.h14 9 (Holds.combine h.h1 15 (Holds.combine r272_0_0 5 (Holds.combine r1_1_2 3 (Holds.combine h.h5 7 (Holds.combine r270_0_0 9 (Holds.combine h.h7 7 (Holds.combine h.h15 9 (Holds.combine r267_1_0 5 (Holds.combine h.h11 3 (Holds.combine r271_2_0 1 (Holds.zero x)))))))))))) h.one rfl)
        (fun r272_1_0 r272_1_1 r272_1_2 r272_1_3 r272_1_4 =>
          Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 15 (Holds.combine h.h17 7 (Holds.combine r1_1_2 3 (Holds.combine h.h5 7 (Holds.combine r270_0_0 3 (Holds.combine h.h7 7 (Holds.combine h.h15 3 (Holds.combine r267_1_0 3 (Holds.combine r272_1_0 3 (Holds.combine r271_2_0 3 (Holds.zero x)))))))))))) h.one rfl)
        (fun r272_2_0 r272_2_1 r272_2_2 r272_2_3 r272_2_4 =>
          Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 7 (Holds.combine h.h17 5 (Holds.combine r1_1_2 1 (Holds.combine h.h5 3 (Holds.combine r270_0_0 1 (Holds.combine h.h7 3 (Holds.combine h.h15 1 (Holds.combine r272_2_0 5 (Holds.combine h.h11 7 (Holds.combine r271_2_0 3 (Holds.zero x)))))))))))) h.one rfl)
        (fun r272_3_0 r272_3_1 r272_3_2 r272_3_3 r272_3_4 =>
          Holds.contradiction (Holds.combine r272_3_0 15 (Holds.combine h.h17 39 (Holds.combine r1_1_2 15 (Holds.combine r267_1_0 23 (Holds.combine h.h11 15 (Holds.combine r271_2_0 7 (Holds.zero x))))))) h.one rfl)
        (fun r272_4_0 r272_4_1 r272_4_2 r272_4_3 r272_4_4 =>
          Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine h.h17 3 (Holds.combine r1_1_2 3 (Holds.combine h.h5 7 (Holds.combine r270_0_0 3 (Holds.combine h.h7 7 (Holds.combine h.h15 3 (Holds.combine r267_1_0 7 (Holds.combine r272_4_0 3 (Holds.zero x))))))))))) h.one rfl)))
    (fun r270_1_0 r270_1_1 r270_1_2 =>
      split3 h.w34
      (fun r273_0_0 r273_0_1 r273_0_2 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r273_0_0 7 (Holds.combine h.h17 15 (Holds.combine r1_1_2 7 (Holds.combine r268_0_0 7 (Holds.combine r269_0_0 7 (Holds.combine h.h7 15 (Holds.combine r270_1_0 7 (Holds.combine h.h16 7 (Holds.combine r267_1_0 15 (Holds.zero x))))))))))) h.one rfl)
      (fun r273_1_0 r273_1_1 r273_1_2 =>
        Holds.contradiction (Holds.combine h.h14 5 (Holds.combine h.h1 7 (Holds.combine r273_1_0 5 (Holds.combine r1_1_2 3 (Holds.combine r268_0_0 1 (Holds.combine r269_0_0 1 (Holds.combine h.h7 7 (Holds.combine r270_1_0 1 (Holds.combine h.h16 1 (Holds.combine h.h5 3 (Holds.zero x))))))))))) h.one rfl)
      (fun r273_2_0 r273_2_1 r273_2_2 =>
        split5 h.w18
        (fun r274_0_0 r274_0_1 r274_0_2 r274_0_3 r274_0_4 =>
          Holds.contradiction (Holds.combine h.h14 19 (Holds.combine h.h1 7 (Holds.combine h.h17 15 (Holds.combine r1_1_2 11 (Holds.combine r268_0_0 11 (Holds.combine r269_0_1 3 (Holds.combine h.h7 23 (Holds.combine r270_1_0 7 (Holds.combine h.h16 11 (Holds.combine r267_1_0 19 (Holds.combine r274_0_0 3 (Holds.combine r273_2_0 3 (Holds.zero x))))))))))))) h.one rfl)
        (fun r274_1_0 r274_1_1 r274_1_2 r274_1_3 r274_1_4 =>
          Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine h.h17 7 (Holds.combine r1_1_2 3 (Holds.combine r268_0_0 3 (Holds.combine r274_1_0 3 (Holds.combine h.h7 7 (Holds.combine h.h16 3 (Holds.combine r267_1_0 3 (Holds.combine r273_2_0 3 (Holds.zero x))))))))))) h.one rfl)
        (fun r274_2_0 r274_2_1 r274_2_2 r274_2_3 r274_2_4 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r274_2_0 7 (Holds.combine h.h17 11 (Holds.combine r1_1_2 3 (Holds.combine r269_0_1 3 (Holds.combine h.h7 7 (Holds.combine r270_1_0 7 (Holds.combine r267_1_0 3 (Holds.combine h.h5 7 (Holds.combine r273_2_0 3 (Holds.zero x))))))))))) h.one rfl)
        (fun r274_3_0 r274_3_1 r274_3_2 r274_3_3 r274_3_4 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r274_3_0 7 (Holds.combine h.h17 27 (Holds.combine r1_1_2 11 (Holds.combine r269_0_1 3 (Holds.combine h.h7 7 (Holds.combine r270_1_0 7 (Holds.combine r267_1_0 19 (Holds.combine h.h5 7 (Holds.combine r273_2_0 3 (Holds.zero x))))))))))) h.one rfl)
        (fun r274_4_0 r274_4_1 r274_4_2 r274_4_3 r274_4_4 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r274_4_0 7 (Holds.combine h.h17 7 (Holds.combine r1_1_2 7 (Holds.combine r268_0_0 7 (Holds.combine h.h7 15 (Holds.combine h.h16 7 (Holds.combine r267_1_0 15 (Holds.zero x))))))))) h.one rfl)))
    (fun r270_2_0 r270_2_1 r270_2_2 =>
      Holds.contradiction (Holds.combine r270_2_0 15 (Holds.combine r268_0_0 15 (Holds.combine h.h15 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl))
  (fun r269_1_0 r269_1_1 r269_1_2 =>
    split3 h.w34
    (fun r275_0_0 r275_0_1 r275_0_2 =>
      split5 h.w18
      (fun r276_0_0 r276_0_1 r276_0_2 r276_0_3 r276_0_4 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h15 15 (Holds.combine r266_0_0 15 (Holds.combine r276_0_0 15 (Holds.zero x))))) h.one rfl)
      (fun r276_1_0 r276_1_1 r276_1_2 r276_1_3 r276_1_4 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r276_1_0 7 (Holds.combine h.h17 15 (Holds.combine r266_0_0 7 (Holds.combine r269_1_0 7 (Holds.combine r275_0_0 7 (Holds.zero x))))))) h.one rfl)
      (fun r276_2_0 r276_2_1 r276_2_2 r276_2_3 r276_2_4 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r276_2_0 7 (Holds.combine h.h17 15 (Holds.combine r266_0_0 7 (Holds.combine r269_1_0 7 (Holds.combine h.h11 15 (Holds.combine r275_0_0 7 (Holds.zero x)))))))) h.one rfl)
      (fun r276_3_0 r276_3_1 r276_3_2 r276_3_3 r276_3_4 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r276_3_0 7 (Holds.combine h.h17 31 (Holds.combine r1_1_2 7 (Holds.combine r266_0_0 7 (Holds.combine r269_1_0 7 (Holds.combine r267_1_0 15 (Holds.combine h.h11 15 (Holds.combine r275_0_0 7 (Holds.zero x)))))))))) h.one rfl)
      (fun r276_4_0 r276_4_1 r276_4_2 r276_4_3 r276_4_4 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r276_4_0 7 (Holds.combine h.h17 7 (Holds.combine r1_1_2 7 (Holds.combine r268_0_0 7 (Holds.combine h.h7 15 (Holds.combine h.h16 7 (Holds.combine r267_1_0 15 (Holds.zero x))))))))) h.one rfl))
    (fun r275_1_0 r275_1_1 r275_1_2 =>
      Holds.contradiction (Holds.combine h.h14 5 (Holds.combine h.h1 11 (Holds.combine r275_1_0 5 (Holds.combine r1_1_2 3 (Holds.combine r268_0_0 3 (Holds.combine r266_0_1 0 (Holds.combine h.h7 9 (Holds.combine r269_1_0 1 (Holds.combine h.h16 3 (Holds.combine h.h11 3 (Holds.combine h.h5 1 (Holds.zero x)))))))))))) h.one rfl)
    (fun r275_2_0 r275_2_1 r275_2_2 =>
      split5 h.w18
      (fun r277_0_0 r277_0_1 r277_0_2 r277_0_3 r277_0_4 =>
        Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r266_0_0 11 (Holds.combine h.h15 11 (Holds.combine r277_0_0 11 (Holds.zero x))))) h.one rfl)
      (fun r277_1_0 r277_1_1 r277_1_2 r277_1_3 r277_1_4 =>
        Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine h.h17 7 (Holds.combine r1_1_2 3 (Holds.combine r268_0_0 3 (Holds.combine r275_2_0 3 (Holds.combine h.h7 7 (Holds.combine h.h16 3 (Holds.combine r267_1_0 3 (Holds.combine r277_1_0 3 (Holds.zero x))))))))))) h.one rfl)
      (fun r277_2_0 r277_2_1 r277_2_2 r277_2_3 r277_2_4 =>
        Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 3 (Holds.combine h.h17 5 (Holds.combine r1_1_2 1 (Holds.combine r268_0_0 1 (Holds.combine r275_2_0 3 (Holds.combine h.h7 3 (Holds.combine h.h16 1 (Holds.combine r277_2_0 5 (Holds.combine h.h11 7 (Holds.zero x))))))))))) h.one rfl)
      (fun r277_3_0 r277_3_1 r277_3_2 r277_3_3 r277_3_4 =>
        Holds.contradiction (Holds.combine r277_3_0 7 (Holds.combine h.h17 19 (Holds.combine r1_1_2 7 (Holds.combine r275_2_0 3 (Holds.combine r267_1_0 11 (Holds.combine h.h11 7 (Holds.zero x))))))) h.one rfl)
      (fun r277_4_0 r277_4_1 r277_4_2 r277_4_3 r277_4_4 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r277_4_0 7 (Holds.combine h.h17 7 (Holds.combine r1_1_2 7 (Holds.combine r268_0_0 7 (Holds.combine h.h7 15 (Holds.combine h.h16 7 (Holds.combine r267_1_0 15 (Holds.zero x))))))))) h.one rfl)))
  (fun r269_2_0 r269_2_1 r269_2_2 =>
    Holds.contradiction (Holds.combine h.h1 15 (Holds.combine r269_2_0 7 (Holds.combine r268_0_0 7 (Holds.combine h.h15 7 (Holds.combine h.h16 7 (Holds.combine h.h11 7 (Holds.combine h.h12 7 (Holds.zero x)))))))) h.one rfl))
  (fun r268_1_0 r268_1_1 r268_1_2 =>
    node283 h r1_1_0 r1_1_1 r1_1_2 r1_1_3 r1_1_4 r266_0_0 r266_0_1 r266_0_2 r266_0_3 r266_0_4 r267_1_0 r267_1_1 r267_1_2 r268_1_0 r268_1_1 r268_1_2)
  (fun r268_2_0 r268_2_1 r268_2_2 =>
    split3 h.w16
  (fun r278_0_0 r278_0_1 r278_0_2 =>
    Holds.contradiction (Holds.combine r278_0_0 15 (Holds.combine h.h17 15 (Holds.combine r268_2_0 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl)
  (fun r278_1_0 r278_1_1 r278_1_2 =>
    split3 h.w34
    (fun r279_0_0 r279_0_1 r279_0_2 =>
      split3 h.w36
      (fun r280_0_0 r280_0_1 r280_0_2 =>
        Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r279_0_0 11 (Holds.combine r280_0_0 11 (Holds.combine h.h15 11 (Holds.zero x))))) h.one rfl)
      (fun r280_1_0 r280_1_1 r280_1_2 =>
        split5 h.w18
        (fun r281_0_0 r281_0_1 r281_0_2 r281_0_3 r281_0_4 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r281_0_0 15 (Holds.combine r266_0_0 15 (Holds.combine h.h15 15 (Holds.zero x))))) h.one rfl)
        (fun r281_1_0 r281_1_1 r281_1_2 r281_1_3 r281_1_4 =>
          Holds.contradiction (Holds.combine h.h14 47 (Holds.combine h.h17 47 (Holds.combine r279_0_0 23 (Holds.combine r266_0_0 23 (Holds.combine r281_1_0 23 (Holds.combine r280_1_0 23 (Holds.zero x))))))) h.one rfl)
        (fun r281_2_0 r281_2_1 r281_2_2 r281_2_3 r281_2_4 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r268_2_1 7 (Holds.combine r281_2_0 15 (Holds.combine h.h5 15 (Holds.combine r266_0_0 7 (Holds.combine h.h7 15 (Holds.combine h.h15 7 (Holds.combine h.h16 15 (Holds.combine r278_1_0 23 (Holds.zero x)))))))))) h.one rfl)
        (fun r281_3_0 r281_3_1 r281_3_2 r281_3_3 r281_3_4 =>
          Holds.contradiction (Holds.combine r281_3_0 23 (Holds.combine h.h17 7 (Holds.combine r268_2_1 27 (Holds.combine r279_0_2 7 (Holds.combine h.h5 7 (Holds.combine r266_0_0 11 (Holds.combine h.h7 7 (Holds.combine h.h15 3 (Holds.combine h.h16 55 (Holds.combine r267_1_0 7 (Holds.combine r278_1_0 35 (Holds.combine r280_1_0 7 (Holds.zero x))))))))))))) h.one rfl)
        (fun r281_4_0 r281_4_1 r281_4_2 r281_4_3 r281_4_4 =>
          Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h17 7 (Holds.combine r268_2_1 3 (Holds.combine r279_0_2 7 (Holds.combine h.h5 7 (Holds.combine r266_0_0 11 (Holds.combine h.h7 7 (Holds.combine h.h15 3 (Holds.combine h.h16 7 (Holds.combine r267_1_0 7 (Holds.combine r281_4_0 11 (Holds.combine r280_1_0 7 (Holds.zero x))))))))))))) h.one rfl))
      (fun r280_2_0 r280_2_1 r280_2_2 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h17 7 (Holds.combine r280_2_0 7 (Holds.combine h.h5 15 (Holds.combine r266_0_0 7 (Holds.combine h.h15 15 (Holds.combine r267_1_0 7 (Holds.combine r278_1_0 7 (Holds.zero x))))))))) h.one rfl))
    (fun r279_1_0 r279_1_1 r279_1_2 =>
      Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h19 3 (Holds.combine r279_1_0 7 (Holds.combine r1_1_2 3 (Holds.combine h.h5 7 (Holds.combine r266_0_0 3 (Holds.combine h.h7 7 (Holds.combine h.h15 3 (Holds.combine r267_1_0 3 (Holds.combine r278_1_0 7 (Holds.zero x))))))))))) h.one rfl)
    (fun r279_2_0 r279_2_1 r279_2_2 =>
      split5 h.w18
      (fun r282_0_0 r282_0_1 r282_0_2 r282_0_3 r282_0_4 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r266_0_0 23 (Holds.combine h.h15 23 (Holds.combine r282_0_0 23 (Holds.zero x))))) h.one rfl)
      (fun r282_1_0 r282_1_1 r282_1_2 r282_1_3 r282_1_4 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h19 23 (Holds.combine r282_1_0 23 (Holds.combine h.h17 23 (Holds.combine r279_2_0 23 (Holds.zero x)))))) h.one rfl)
      (fun r282_2_0 r282_2_1 r282_2_2 r282_2_3 r282_2_4 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r282_2_0 15 (Holds.combine r268_2_1 7 (Holds.combine h.h5 15 (Holds.combine r266_0_0 7 (Holds.combine h.h7 15 (Holds.combine h.h15 7 (Holds.combine h.h16 15 (Holds.combine r278_1_0 23 (Holds.zero x)))))))))) h.one rfl)
      (fun r282_3_0 r282_3_1 r282_3_2 r282_3_3 r282_3_4 =>
        Holds.contradiction (Holds.combine r282_3_0 31 (Holds.combine h.h19 15 (Holds.combine r268_2_1 39 (Holds.combine h.h5 15 (Holds.combine r266_0_0 7 (Holds.combine h.h7 15 (Holds.combine h.h15 7 (Holds.combine h.h16 79 (Holds.combine r267_1_0 15 (Holds.combine r278_1_0 55 (Holds.zero x))))))))))) h.one rfl)
      (fun r282_4_0 r282_4_1 r282_4_2 r282_4_3 r282_4_4 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h19 15 (Holds.combine r268_2_1 7 (Holds.combine h.h5 15 (Holds.combine r266_0_0 7 (Holds.combine h.h7 15 (Holds.combine h.h15 7 (Holds.combine h.h16 15 (Holds.combine r267_1_0 15 (Holds.combine r282_4_0 23 (Holds.zero x))))))))))) h.one rfl)))
  (fun r278_2_0 r278_2_1 r278_2_2 =>
    Holds.contradiction (Holds.combine r278_2_0 3 (Holds.combine h.h1 15 (Holds.combine h.h17 3 (Holds.combine r268_2_0 3 (Holds.combine h.h5 7 (Holds.combine r266_0_4 3 (Holds.combine h.h7 7 (Holds.combine h.h16 3 (Holds.zero x))))))))) h.one rfl))

private theorem node267 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_1_0 : Holds x ⟨⟨497323236409786642155382248146820840100456150797349046668459761809032400819593672654849,105312297945658922084598791519459855605789674017168893311889440768,7⟩,true⟩)
    (r1_1_1 : Holds x ⟨⟨497323236409786642155487560438489397287154068825034046328853669982820118075501807927297,497323236409786642155487560451043600757927430352702966719277432983279021350309316263937,14⟩,true⟩)
    (r1_1_2 : Holds x ⟨⟨994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,210624589614216108782516819204459515920469685290621811626480762881,14⟩,false⟩)
    (r1_1_3 : Holds x ⟨⟨994646472819573284310764496299918781936298982358533882760127190034167157083651379822593,210624589614216108782516819203130288003912931931982342159744368641,14⟩,false⟩)
    (r1_1_4 : Holds x ⟨⟨994646472819573284310869808585310237387610219622381763769238418713465350750441656287233,105312304222760657471279555355249278892684252633788675369467904001,14⟩,false⟩)
    (r266_0_0 : Holds x ⟨⟨29642774844752946028434172162598248829593827221464127711276509959057679918825473,1766847064778384329583297500765219261026014520017159398760737432460591104,7⟩,true⟩)
    (r266_0_1 : Holds x ⟨⟨29642776611600010806818501746269893991669054196008167904075558900178669604438017,29642776611600010806818501745521605197957122298949127552796258539411555154395137,14⟩,false⟩)
    (r266_0_2 : Holds x ⟨⟨59285549689505892056868344325196497659187654442928255422557742284598229499641857,3533694129556768659166595001530438522052029040034314075154991995259191297,14⟩,false⟩)
    (r266_0_3 : Holds x ⟨⟨59285549689505892056868344325196497681488399641458878564088738190763721343631361,3533694129556768659166595001508137776853498416892783079248826503415201793,14⟩,false⟩)
    (r266_0_4 : Holds x ⟨⟨59285551456352956835252673908119854005250204321882632122532327859338003905249281,1766847064778384329583671645184375972173074663334339489580252220853583873,14⟩,false⟩) : False :=
  split3 h.w50
  (fun r267_0_0 r267_0_1 r267_0_2 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine r267_0_0 3 (Holds.combine r266_0_0 3 (Holds.combine h.h15 3 (Holds.combine h.h11 3 (Holds.combine h.h12 3 (Holds.zero x)))))))) h.one rfl)
  (fun r267_1_0 r267_1_1 r267_1_2 =>
    node268 h r1_1_0 r1_1_1 r1_1_2 r1_1_3 r1_1_4 r266_0_0 r266_0_1 r266_0_2 r266_0_3 r266_0_4 r267_1_0 r267_1_1 r267_1_2)
  (fun r267_2_0 r267_2_1 r267_2_2 =>
    Holds.contradiction (Holds.combine r267_2_0 11 (Holds.combine h.h17 11 (Holds.combine r1_1_0 11 (Holds.combine h.h16 11 (Holds.zero x))))) h.one rfl)

private theorem node308 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_1_0 : Holds x ⟨⟨497323236409786642155382248146820840100456150797349046668459761809032400819593672654849,105312297945658922084598791519459855605789674017168893311889440768,7⟩,true⟩)
    (r1_1_1 : Holds x ⟨⟨497323236409786642155487560438489397287154068825034046328853669982820118075501807927297,497323236409786642155487560451043600757927430352702966719277432983279021350309316263937,14⟩,true⟩)
    (r1_1_2 : Holds x ⟨⟨994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,210624589614216108782516819204459515920469685290621811626480762881,14⟩,false⟩)
    (r1_1_3 : Holds x ⟨⟨994646472819573284310764496299918781936298982358533882760127190034167157083651379822593,210624589614216108782516819203130288003912931931982342159744368641,14⟩,false⟩)
    (r1_1_4 : Holds x ⟨⟨994646472819573284310869808585310237387610219622381763769238418713465350750441656287233,105312304222760657471279555355249278892684252633788675369467904001,14⟩,false⟩)
    (r266_1_0 : Holds x ⟨⟨29642774844752946028434172162224104432737861272934607535636859778674122693804033,1766847064778384329583671645162075226974544040192799048941120989685612544,7⟩,true⟩)
    (r266_1_1 : Holds x ⟨⟨29642776611600010806818501745521605197957122298949127552796258539411555154395137,29642776611600010806818501746269893991669054196008167904075558900178669604438017,14⟩,true⟩)
    (r266_1_2 : Holds x ⟨⟨59285549689505892056868344324822353262331688494398735246918092104214672274620417,3533694129556768659166969145927294488000558560209953725335375552484212737,14⟩,false⟩)
    (r266_1_3 : Holds x ⟨⟨59285549689505892056868344324822353284632433692929358388449088010380164118609921,3533694129556768659166969145904993742802027937068422729429210060640223233,14⟩,false⟩)
    (r266_1_4 : Holds x ⟨⟨59285551456352956835252673907745709608394238373353111946892677678954446680227841,1766847064778384329584045789581231938121604183509979139760635778078605313,14⟩,false⟩)
    (r307_0_0 : Holds x ⟨⟨29642774844752946028434172162224104410437116074403984394101141506025761187823617,1766847064778390606685032887423682352946135100326955655747340595269468160,7⟩,true⟩)
    (r307_0_1 : Holds x ⟨⟨59285549689505892056868344324448208820874233478035964573122878282341452317982721,3533694129556781213370065774847364704563042204868990716224391260596600833,14⟩,false⟩)
    (r307_0_2 : Holds x ⟨⟨59285551456352956835258951009481096244556583765715073330237343489102187702779905,1766847064778390606685032887423682354275363096111876251017630525211803649,14⟩,false⟩) : False :=
  split3 h.w50
  (fun r308_0_0 r308_0_1 r308_0_2 =>
    split3 h.w12
  (fun r316_0_0 r316_0_1 r316_0_2 =>
    Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h1 31 (Holds.combine r316_0_0 7 (Holds.combine r1_1_0 7 (Holds.combine r308_0_0 7 (Holds.combine r266_1_0 7 (Holds.combine h.h16 15 (Holds.combine h.h11 15 (Holds.combine h.h12 15 (Holds.zero x)))))))))) h.one rfl)
  (fun r316_1_0 r316_1_1 r316_1_2 =>
    split5 h.w26
    (fun r317_0_0 r317_0_1 r317_0_2 r317_0_3 r317_0_4 =>
      Holds.contradiction (Holds.combine h.h14 5 (Holds.combine h.h1 3 (Holds.combine r1_1_1 3 (Holds.combine r316_1_0 3 (Holds.combine r317_0_0 5 (Holds.combine h.h6 3 (Holds.combine h.h17 3 (Holds.combine r307_0_0 1 (Holds.combine r266_1_2 3 (Holds.zero x)))))))))) h.one rfl)
    (fun r317_1_0 r317_1_1 r317_1_2 r317_1_3 r317_1_4 =>
      split3 h.w44
      (fun r319_0_0 r319_0_1 r319_0_2 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h1 7 (Holds.combine r1_1_1 7 (Holds.combine r316_1_0 11 (Holds.combine r308_0_0 19 (Holds.combine r319_0_0 11 (Holds.combine h.h16 19 (Holds.combine r266_1_2 7 (Holds.combine r317_1_0 3 (Holds.combine h.h12 7 (Holds.zero x))))))))))) h.one rfl)
      (fun r319_1_0 r319_1_1 r319_1_2 =>
        split3 h.w28
        (fun r320_0_0 r320_0_1 r320_0_2 =>
          Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r320_0_0 15 (Holds.combine r308_0_0 15 (Holds.combine h.h17 15 (Holds.combine h.h16 15 (Holds.combine r317_1_0 15 (Holds.combine r319_1_0 15 (Holds.zero x)))))))) h.one rfl)
        (fun r320_1_0 r320_1_1 r320_1_2 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h1 15 (Holds.combine r1_1_1 3 (Holds.combine r320_1_0 3 (Holds.combine r308_0_0 11 (Holds.combine h.h6 15 (Holds.combine h.h17 11 (Holds.combine r307_0_0 7 (Holds.combine h.h16 11 (Holds.combine r266_1_2 3 (Holds.combine r317_1_0 11 (Holds.combine r319_1_0 11 (Holds.zero x))))))))))))) h.one rfl)
        (fun r320_2_0 r320_2_1 r320_2_2 =>
          Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h1 7 (Holds.combine r1_1_1 7 (Holds.combine r316_1_0 7 (Holds.combine r308_0_0 11 (Holds.combine h.h6 7 (Holds.combine h.h17 19 (Holds.combine r307_0_0 3 (Holds.combine h.h16 11 (Holds.combine r266_1_2 7 (Holds.combine r320_2_0 11 (Holds.combine r319_1_0 11 (Holds.zero x))))))))))))) h.one rfl))
      (fun r319_2_0 r319_2_1 r319_2_2 =>
        Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h1 23 (Holds.combine r319_2_0 11 (Holds.combine r316_1_0 19 (Holds.combine r308_0_0 3 (Holds.combine h.h6 7 (Holds.combine h.h17 31 (Holds.combine r307_0_0 3 (Holds.combine h.h16 3 (Holds.combine r266_1_2 11 (Holds.combine r317_1_0 7 (Holds.combine h.h12 15 (Holds.zero x))))))))))))) h.one rfl))
    (fun r317_2_0 r317_2_1 r317_2_2 r317_2_3 r317_2_4 =>
      Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r317_2_0 15 (Holds.combine r316_1_0 15 (Holds.combine r308_0_0 7 (Holds.combine h.h6 15 (Holds.combine h.h17 15 (Holds.combine r307_0_0 7 (Holds.combine h.h16 7 (Holds.combine h.h11 7 (Holds.combine h.h12 7 (Holds.zero x))))))))))) h.one rfl)
    (fun r317_3_0 r317_3_1 r317_3_2 r317_3_3 r317_3_4 =>
      split3 h.w54
      (fun r318_0_0 r318_0_1 r318_0_2 =>
        Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 15 (Holds.combine r1_1_1 3 (Holds.combine r316_1_0 3 (Holds.combine r308_0_0 3 (Holds.combine r318_0_0 3 (Holds.combine h.h17 3 (Holds.combine r317_3_0 3 (Holds.combine h.h16 7 (Holds.combine r266_1_2 3 (Holds.combine h.h11 7 (Holds.combine h.h12 7 (Holds.zero x))))))))))))) h.one rfl)
      (fun r318_1_0 r318_1_1 r318_1_2 =>
        Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r318_1_0 15 (Holds.combine r1_1_1 15 (Holds.combine r316_1_0 31 (Holds.combine r308_0_0 23 (Holds.combine h.h6 15 (Holds.combine h.h17 31 (Holds.combine r317_3_0 7 (Holds.combine h.h16 7 (Holds.combine r266_1_2 15 (Holds.combine h.h11 7 (Holds.combine h.h12 7 (Holds.zero x))))))))))))) h.one rfl)
      (fun r318_2_0 r318_2_1 r318_2_2 =>
        Holds.contradiction (Holds.combine h.h1 15 (Holds.combine r1_1_1 7 (Holds.combine r308_0_0 11 (Holds.combine h.h6 7 (Holds.combine r317_3_0 3 (Holds.combine h.h16 19 (Holds.combine r318_2_0 7 (Holds.combine h.h11 3 (Holds.combine h.h12 3 (Holds.zero x)))))))))) h.one rfl))
    (fun r317_4_0 r317_4_1 r317_4_2 r317_4_3 r317_4_4 =>
      Holds.contradiction (Holds.combine r317_4_0 5 (Holds.combine h.h1 11 (Holds.combine r1_1_1 5 (Holds.combine r308_0_0 5 (Holds.combine h.h16 5 (Holds.combine r266_1_2 5 (Holds.combine h.h11 5 (Holds.combine h.h12 5 (Holds.zero x))))))))) h.one rfl))
  (fun r316_2_0 r316_2_1 r316_2_2 =>
    Holds.contradiction (Holds.combine h.h17 15 (Holds.combine r316_2_0 15 (Holds.combine r266_1_0 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl))
  (fun r308_1_0 r308_1_1 r308_1_2 =>
    split3 h.w8
  (fun r309_0_0 r309_0_1 r309_0_2 =>
    split3 h.w4
    (fun r310_0_0 r310_0_1 r310_0_2 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 7 (Holds.combine h.h22 3 (Holds.combine h.h17 3 (Holds.combine r1_1_2 3 (Holds.combine r266_1_1 3 (Holds.combine h.h13 3 (Holds.combine r310_0_0 7 (Holds.combine r308_1_0 3 (Holds.combine h.h11 3 (Holds.combine h.h12 3 (Holds.zero x)))))))))))) h.one rfl)
    (fun r310_1_0 r310_1_1 r310_1_2 =>
      split3 h.w34
      (fun r311_0_0 r311_0_1 r311_0_2 =>
        split5 h.w18
        (fun r312_0_0 r312_0_1 r312_0_2 r312_0_3 r312_0_4 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h17 15 (Holds.combine r1_1_2 7 (Holds.combine r266_1_0 7 (Holds.combine h.h6 15 (Holds.combine r310_1_0 7 (Holds.combine r309_0_0 7 (Holds.combine h.h16 7 (Holds.combine r308_1_0 15 (Holds.combine r312_0_0 7 (Holds.zero x))))))))))) h.one rfl)
        (fun r312_1_0 r312_1_1 r312_1_2 r312_1_3 r312_1_4 =>
          split3 h.w36
          (fun r313_0_0 r313_0_1 r313_0_2 =>
            Holds.contradiction (Holds.combine h.h14 159 (Holds.combine r311_0_0 79 (Holds.combine h.h17 127 (Holds.combine r1_1_2 47 (Holds.combine r266_1_0 47 (Holds.combine r313_0_0 79 (Holds.combine r310_1_0 31 (Holds.combine r308_1_0 63 (Holds.combine r312_1_0 15 (Holds.combine h.h12 31 (Holds.zero x))))))))))) h.one rfl)
          (fun r313_1_0 r313_1_1 r313_1_2 =>
            split3 h.w38
            (fun r314_0_0 r314_0_1 r314_0_2 =>
              Holds.contradiction (Holds.combine h.h14 63 (Holds.combine h.h17 31 (Holds.combine r314_0_0 31 (Holds.combine r309_0_0 31 (Holds.combine h.h16 31 (Holds.combine r312_1_0 31 (Holds.combine r313_1_0 31 (Holds.zero x)))))))) h.one rfl)
            (fun r314_1_0 r314_1_1 r314_1_2 =>
              Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r311_0_0 7 (Holds.combine h.h17 23 (Holds.combine r1_1_2 7 (Holds.combine r266_1_0 7 (Holds.combine h.h6 15 (Holds.combine h.h1 15 (Holds.combine r309_0_0 7 (Holds.combine h.h16 7 (Holds.combine r314_1_0 7 (Holds.combine r312_1_0 15 (Holds.combine r313_1_0 15 (Holds.zero x))))))))))))) h.one rfl)
            (fun r314_2_0 r314_2_1 r314_2_2 =>
              Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r311_0_0 15 (Holds.combine h.h17 39 (Holds.combine r1_1_2 7 (Holds.combine r266_1_0 7 (Holds.combine h.h6 31 (Holds.combine h.h1 31 (Holds.combine r309_0_0 15 (Holds.combine h.h16 15 (Holds.combine r308_1_0 7 (Holds.combine r312_1_0 23 (Holds.combine r314_2_0 23 (Holds.zero x))))))))))))) h.one rfl))
          (fun r313_2_0 r313_2_1 r313_2_2 =>
            Holds.contradiction (Holds.combine h.h14 79 (Holds.combine h.h17 95 (Holds.combine r1_1_2 15 (Holds.combine r266_1_0 15 (Holds.combine r313_2_0 79 (Holds.combine r310_1_0 63 (Holds.combine r309_0_0 79 (Holds.combine h.h16 79 (Holds.combine r308_1_0 47 (Holds.combine r312_1_0 31 (Holds.combine h.h12 63 (Holds.zero x)))))))))))) h.one rfl))
        (fun r312_2_0 r312_2_1 r312_2_2 r312_2_3 r312_2_4 =>
          Holds.contradiction (Holds.combine h.h14 35 (Holds.combine r311_0_0 11 (Holds.combine h.h17 23 (Holds.combine h.h6 23 (Holds.combine r310_1_0 23 (Holds.combine r309_0_0 11 (Holds.combine h.h16 11 (Holds.combine r312_2_0 23 (Holds.combine h.h11 11 (Holds.combine h.h12 11 (Holds.zero x))))))))))) h.one rfl)
        (fun r312_3_0 r312_3_1 r312_3_2 r312_3_3 r312_3_4 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r311_0_0 7 (Holds.combine h.h17 47 (Holds.combine r1_1_2 15 (Holds.combine r312_3_0 15 (Holds.combine h.h6 15 (Holds.combine r310_1_0 15 (Holds.combine r309_0_0 7 (Holds.combine h.h16 7 (Holds.combine r308_1_0 31 (Holds.combine h.h11 7 (Holds.combine h.h12 7 (Holds.zero x))))))))))))) h.one rfl)
        (fun r312_4_0 r312_4_1 r312_4_2 r312_4_3 r312_4_4 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h17 15 (Holds.combine r1_1_2 15 (Holds.combine r266_1_1 15 (Holds.combine h.h6 31 (Holds.combine r312_4_0 15 (Holds.combine r309_0_0 15 (Holds.combine h.h16 15 (Holds.combine r308_1_0 31 (Holds.zero x)))))))))) h.one rfl))
      (fun r311_1_0 r311_1_1 r311_1_2 =>
        Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 3 (Holds.combine r311_1_0 3 (Holds.combine r1_1_2 1 (Holds.combine r266_1_1 1 (Holds.combine h.h6 5 (Holds.combine r310_1_0 1 (Holds.combine r309_0_0 1 (Holds.combine h.h16 1 (Holds.combine h.h5 1 (Holds.zero x))))))))))) h.one rfl)
      (fun r311_2_0 r311_2_1 r311_2_2 =>
        split5 h.w18
        (fun r315_0_0 r315_0_1 r315_0_2 r315_0_3 r315_0_4 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h1 15 (Holds.combine h.h17 31 (Holds.combine r1_1_2 15 (Holds.combine r266_1_0 15 (Holds.combine h.h6 15 (Holds.combine h.h11 15 (Holds.combine r309_0_0 7 (Holds.combine h.h16 7 (Holds.combine r308_1_0 23 (Holds.combine r315_0_0 7 (Holds.combine r311_2_0 7 (Holds.zero x))))))))))))) h.one rfl)
        (fun r315_1_0 r315_1_1 r315_1_2 r315_1_3 r315_1_4 =>
          Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine h.h17 7 (Holds.combine r1_1_2 3 (Holds.combine r266_1_1 3 (Holds.combine h.h6 7 (Holds.combine r315_1_0 3 (Holds.combine r309_0_0 3 (Holds.combine h.h16 3 (Holds.combine r308_1_0 3 (Holds.combine r311_2_0 3 (Holds.zero x)))))))))))) h.one rfl)
        (fun r315_2_0 r315_2_1 r315_2_2 r315_2_3 r315_2_4 =>
          Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 3 (Holds.combine h.h17 5 (Holds.combine r1_1_2 1 (Holds.combine r266_1_1 1 (Holds.combine h.h6 3 (Holds.combine h.h11 7 (Holds.combine r309_0_0 1 (Holds.combine h.h16 1 (Holds.combine r315_2_0 5 (Holds.combine r311_2_0 3 (Holds.zero x)))))))))))) h.one rfl)
        (fun r315_3_0 r315_3_1 r315_3_2 r315_3_3 r315_3_4 =>
          Holds.contradiction (Holds.combine r315_3_0 7 (Holds.combine h.h17 19 (Holds.combine r1_1_2 7 (Holds.combine h.h11 7 (Holds.combine r308_1_0 11 (Holds.combine r311_2_0 3 (Holds.zero x))))))) h.one rfl)
        (fun r315_4_0 r315_4_1 r315_4_2 r315_4_3 r315_4_4 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r315_4_0 7 (Holds.combine h.h17 7 (Holds.combine r1_1_2 7 (Holds.combine r266_1_1 7 (Holds.combine h.h6 15 (Holds.combine r309_0_0 7 (Holds.combine h.h16 7 (Holds.combine r308_1_0 15 (Holds.zero x)))))))))) h.one rfl)))
    (fun r310_2_0 r310_2_1 r310_2_2 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine h.h17 7 (Holds.combine r1_1_2 3 (Holds.combine r310_2_0 3 (Holds.combine r266_1_0 3 (Holds.combine r309_0_0 3 (Holds.combine h.h16 3 (Holds.combine r308_1_0 3 (Holds.combine h.h11 3 (Holds.combine h.h12 3 (Holds.zero x)))))))))))) h.one rfl))
  (fun r309_1_0 r309_1_1 r309_1_2 =>
    Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r1_1_0 7 (Holds.combine h.h17 15 (Holds.combine h.h5 7 (Holds.combine h.h6 7 (Holds.combine r266_1_0 7 (Holds.combine r309_1_0 7 (Holds.combine r308_1_0 7 (Holds.zero x))))))))) h.one rfl)
  (fun r309_2_0 r309_2_1 r309_2_2 =>
    Holds.contradiction (Holds.combine h.h1 7 (Holds.combine h.h17 3 (Holds.combine r309_2_0 3 (Holds.combine h.h5 3 (Holds.combine h.h6 3 (Holds.combine r266_1_0 3 (Holds.combine h.h16 3 (Holds.zero x)))))))) h.one rfl))
  (fun r308_2_0 r308_2_1 r308_2_2 =>
    Holds.contradiction (Holds.combine r308_2_0 15 (Holds.combine h.h17 15 (Holds.combine r1_1_0 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl)

private theorem node307 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_1_0 : Holds x ⟨⟨497323236409786642155382248146820840100456150797349046668459761809032400819593672654849,105312297945658922084598791519459855605789674017168893311889440768,7⟩,true⟩)
    (r1_1_1 : Holds x ⟨⟨497323236409786642155487560438489397287154068825034046328853669982820118075501807927297,497323236409786642155487560451043600757927430352702966719277432983279021350309316263937,14⟩,true⟩)
    (r1_1_2 : Holds x ⟨⟨994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,210624589614216108782516819204459515920469685290621811626480762881,14⟩,false⟩)
    (r1_1_3 : Holds x ⟨⟨994646472819573284310764496299918781936298982358533882760127190034167157083651379822593,210624589614216108782516819203130288003912931931982342159744368641,14⟩,false⟩)
    (r1_1_4 : Holds x ⟨⟨994646472819573284310869808585310237387610219622381763769238418713465350750441656287233,105312304222760657471279555355249278892684252633788675369467904001,14⟩,false⟩)
    (r266_1_0 : Holds x ⟨⟨29642774844752946028434172162224104432737861272934607535636859778674122693804033,1766847064778384329583671645162075226974544040192799048941120989685612544,7⟩,true⟩)
    (r266_1_1 : Holds x ⟨⟨29642776611600010806818501745521605197957122298949127552796258539411555154395137,29642776611600010806818501746269893991669054196008167904075558900178669604438017,14⟩,true⟩)
    (r266_1_2 : Holds x ⟨⟨59285549689505892056868344324822353262331688494398735246918092104214672274620417,3533694129556768659166969145927294488000558560209953725335375552484212737,14⟩,false⟩)
    (r266_1_3 : Holds x ⟨⟨59285549689505892056868344324822353284632433692929358388449088010380164118609921,3533694129556768659166969145904993742802027937068422729429210060640223233,14⟩,false⟩)
    (r266_1_4 : Holds x ⟨⟨59285551456352956835252673907745709608394238373353111946892677678954446680227841,1766847064778384329584045789581231938121604183509979139760635778078605313,14⟩,false⟩) : False :=
  split3 h.w24
  (fun r307_0_0 r307_0_1 r307_0_2 =>
    node308 h r1_1_0 r1_1_1 r1_1_2 r1_1_3 r1_1_4 r266_1_0 r266_1_1 r266_1_2 r266_1_3 r266_1_4 r307_0_0 r307_0_1 r307_0_2)
  (fun r307_1_0 r307_1_1 r307_1_2 =>
    Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 3 (Holds.combine h.h17 1 (Holds.combine r1_1_0 1 (Holds.combine r307_1_0 1 (Holds.combine r266_1_2 1 (Holds.combine h.h11 1 (Holds.combine h.h12 1 (Holds.zero x))))))))) h.one rfl)
  (fun r307_2_0 r307_2_1 r307_2_2 =>
    split3 h.w40
  (fun r321_0_0 r321_0_1 r321_0_2 =>
    split3 h.w8
    (fun r322_0_0 r322_0_1 r322_0_2 =>
      Holds.contradiction (Holds.combine r1_1_2 1 (Holds.combine h.h1 11 (Holds.combine h.h17 1 (Holds.combine r322_0_0 1 (Holds.combine h.h5 1 (Holds.combine h.h6 1 (Holds.combine r266_1_0 1 (Holds.combine h.h16 1 (Holds.combine r307_2_2 1 (Holds.combine h.h12 3 (Holds.zero x))))))))))) h.one rfl)
    (fun r322_1_0 r322_1_1 r322_1_2 =>
      split3 h.w54
      (fun r323_0_0 r323_0_1 r323_0_2 =>
        Holds.contradiction (Holds.combine r322_1_0 3 (Holds.combine h.h1 7 (Holds.combine r323_0_0 11 (Holds.combine r1_1_0 11 (Holds.combine r266_1_0 11 (Holds.combine r321_0_0 15 (Holds.combine h.h16 23 (Holds.combine h.h14 23 (Holds.combine r307_2_2 3 (Holds.combine h.h12 7 (Holds.zero x))))))))))) h.one rfl)
      (fun r323_1_0 r323_1_1 r323_1_2 =>
        split3 h.w12
        (fun r324_0_0 r324_0_1 r324_0_2 =>
          Holds.contradiction (Holds.combine r322_1_0 31 (Holds.combine r323_1_0 23 (Holds.combine h.h17 63 (Holds.combine r1_1_0 39 (Holds.combine h.h5 23 (Holds.combine h.h6 7 (Holds.combine r266_1_0 39 (Holds.combine r324_0_0 7 (Holds.combine h.h16 15 (Holds.combine h.h14 63 (Holds.combine r307_2_2 7 (Holds.combine h.h12 15 (Holds.zero x))))))))))))) h.one rfl)
        (fun r324_1_0 r324_1_1 r324_1_2 =>
          Holds.contradiction (Holds.combine r324_1_0 39 (Holds.combine r323_1_0 39 (Holds.combine h.h17 79 (Holds.combine r1_1_0 39 (Holds.combine h.h5 39 (Holds.combine h.h6 39 (Holds.combine r266_1_0 39 (Holds.combine h.h14 79 (Holds.zero x))))))))) h.one rfl)
        (fun r324_2_0 r324_2_1 r324_2_2 =>
          Holds.contradiction (Holds.combine h.h17 87 (Holds.combine r266_1_0 87 (Holds.combine h.h16 87 (Holds.combine r324_2_0 87 (Holds.zero x))))) h.one rfl))
      (fun r323_2_0 r323_2_1 r323_2_2 =>
        Holds.contradiction (Holds.combine h.h1 23 (Holds.combine h.h17 11 (Holds.combine r1_1_0 11 (Holds.combine h.h5 11 (Holds.combine h.h6 11 (Holds.combine r323_2_0 11 (Holds.combine h.h16 11 (Holds.zero x)))))))) h.one rfl))
    (fun r322_2_0 r322_2_1 r322_2_2 =>
      Holds.contradiction (Holds.combine r322_2_0 3 (Holds.combine h.h1 7 (Holds.combine h.h17 3 (Holds.combine h.h5 3 (Holds.combine h.h6 3 (Holds.combine r266_1_0 3 (Holds.combine h.h16 3 (Holds.zero x)))))))) h.one rfl))
  (fun r321_1_0 r321_1_1 r321_1_2 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine h.h17 7 (Holds.combine r1_1_0 3 (Holds.combine h.h5 3 (Holds.combine h.h6 3 (Holds.combine r266_1_0 3 (Holds.combine r321_1_0 3 (Holds.combine h.h16 3 (Holds.combine r307_2_0 3 (Holds.zero x))))))))))) h.one rfl)
  (fun r321_2_0 r321_2_1 r321_2_2 =>
    Holds.contradiction (Holds.combine r321_2_0 3 (Holds.combine h.h1 23 (Holds.combine h.h17 3 (Holds.combine h.h5 7 (Holds.combine h.h6 3 (Holds.combine r266_1_0 3 (Holds.combine h.h3 3 (Holds.combine h.h16 3 (Holds.combine r307_2_2 1 (Holds.combine h.h12 3 (Holds.zero x))))))))))) h.one rfl))

private theorem node332 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_1_0 : Holds x ⟨⟨497323236409786642155382248146820840100456150797349046668459761809032400819593672654849,105312297945658922084598791519459855605789674017168893311889440768,7⟩,true⟩)
    (r1_1_1 : Holds x ⟨⟨497323236409786642155487560438489397287154068825034046328853669982820118075501807927297,497323236409786642155487560451043600757927430352702966719277432983279021350309316263937,14⟩,true⟩)
    (r1_1_2 : Holds x ⟨⟨994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,210624589614216108782516819204459515920469685290621811626480762881,14⟩,false⟩)
    (r1_1_3 : Holds x ⟨⟨994646472819573284310764496299918781936298982358533882760127190034167157083651379822593,210624589614216108782516819203130288003912931931982342159744368641,14⟩,false⟩)
    (r1_1_4 : Holds x ⟨⟨994646472819573284310869808585310237387610219622381763769238418713465350750441656287233,105312304222760657471279555355249278892684252633788675369467904001,14⟩,false⟩)
    (r266_2_0 : Holds x ⟨⟨1766847064778384329583297500765219261026014520017154676394254562798600193,29642774844752946028434172162598248829593827221464127711281232325540549580816384,7⟩,true⟩)
    (r266_2_1 : Holds x ⟨⟨3533694129556768659166969145927294488000558560209953725335375552484212737,59285549689505892056868344324822353262331688494398735246918092104214672274620417,14⟩,true⟩)
    (r266_2_2 : Holds x ⟨⟨3533694129556768659166595001530438522052029040034314075154991995259191297,59285549689505892056868344325196497659187654442928255422557742284598229499641857,14⟩,true⟩)
    (r266_2_3 : Holds x ⟨⟨29642776611600010806818501745895749617113833446009270869966904625960604223406081,29642776611600010806818501745895749572512343048948024586904912813629620535427073,14⟩,false⟩)
    (r266_2_4 : Holds x ⟨⟨29642778378447075585202831328819105940875638126433024428410494294534886785024001,29642774844752946028434172162972393248750538368524271028461323145055337973809153,14⟩,false⟩) : False :=
  split3 h.w24
  (fun r332_0_0 r332_0_1 r332_0_2 =>
    split3 h.w50
  (fun r333_0_0 r333_0_1 r333_0_2 =>
    split3 h.w52
    (fun r334_0_0 r334_0_1 r334_0_2 =>
      Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h15 15 (Holds.combine r333_0_0 15 (Holds.combine r334_0_0 15 (Holds.zero x))))) h.one rfl)
    (fun r334_1_0 r334_1_1 r334_1_2 =>
      split3 h.w44
      (fun r335_0_0 r335_0_1 r335_0_2 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r335_0_0 11 (Holds.combine r1_1_0 11 (Holds.combine r333_0_0 11 (Holds.combine r334_1_0 11 (Holds.combine h.h16 23 (Holds.zero x))))))) h.one rfl)
      (fun r335_1_0 r335_1_1 r335_1_2 =>
        split5 h.w26
        (fun r336_0_0 r336_0_1 r336_0_2 r336_0_3 r336_0_4 =>
          Holds.contradiction (Holds.combine r336_0_1 4 (Holds.combine h.h1 9 (Holds.combine r1_1_1 4 (Holds.combine h.h10 9 (Holds.zero x))))) h.one rfl)
        (fun r336_1_0 r336_1_1 r336_1_2 r336_1_3 r336_1_4 =>
          split3 h.w28
          (fun r338_0_0 r338_0_1 r338_0_2 =>
            Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r338_0_0 7 (Holds.combine r335_1_0 7 (Holds.combine r333_0_0 7 (Holds.combine h.h17 7 (Holds.combine h.h16 7 (Holds.combine r336_1_0 7 (Holds.zero x)))))))) h.one rfl)
          (fun r338_1_0 r338_1_1 r338_1_2 =>
            Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 7 (Holds.combine r338_1_0 3 (Holds.combine r335_1_0 3 (Holds.combine r333_0_0 3 (Holds.combine h.h6 7 (Holds.combine h.h17 3 (Holds.combine h.h16 3 (Holds.combine r336_1_0 3 (Holds.combine r332_0_1 3 (Holds.zero x))))))))))) h.one rfl)
          (fun r338_2_0 r338_2_1 r338_2_2 =>
            Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h19 11 (Holds.combine r335_1_0 11 (Holds.combine h.h17 11 (Holds.combine r338_2_0 11 (Holds.zero x)))))) h.one rfl))
        (fun r336_2_0 r336_2_1 r336_2_2 r336_2_3 r336_2_4 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r266_2_0 7 (Holds.combine r335_1_0 7 (Holds.combine r333_0_0 7 (Holds.combine h.h6 15 (Holds.combine h.h17 7 (Holds.combine r332_0_0 7 (Holds.combine h.h16 15 (Holds.combine h.h10 15 (Holds.combine r266_2_1 7 (Holds.combine r336_2_0 15 (Holds.zero x)))))))))))) h.one rfl)
        (fun r336_3_0 r336_3_1 r336_3_2 r336_3_3 r336_3_4 =>
          split3 h.w54
          (fun r337_0_0 r337_0_1 r337_0_2 =>
            Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 15 (Holds.combine r1_1_1 3 (Holds.combine r335_1_0 3 (Holds.combine r333_0_0 3 (Holds.combine r337_0_0 3 (Holds.combine h.h17 3 (Holds.combine r336_3_0 3 (Holds.combine h.h16 7 (Holds.combine h.h10 11 (Holds.combine r266_2_1 1 (Holds.combine h.h12 3 (Holds.zero x))))))))))))) h.one rfl)
          (fun r337_1_0 r337_1_1 r337_1_2 =>
            Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h1 15 (Holds.combine r1_1_1 7 (Holds.combine r335_1_0 7 (Holds.combine r333_0_0 11 (Holds.combine h.h6 7 (Holds.combine h.h17 7 (Holds.combine r336_3_0 3 (Holds.combine h.h16 11 (Holds.combine h.h10 15 (Holds.combine r266_2_0 3 (Holds.combine r337_1_0 3 (Holds.zero x))))))))))))) h.one rfl)
          (fun r337_2_0 r337_2_1 r337_2_2 =>
            Holds.contradiction (Holds.combine r337_2_0 3 (Holds.combine h.h1 7 (Holds.combine r1_1_1 3 (Holds.combine r333_0_0 5 (Holds.combine h.h6 3 (Holds.combine r336_3_0 1 (Holds.combine h.h16 9 (Holds.combine h.h10 1 (Holds.combine r266_2_1 0 (Holds.combine h.h12 1 (Holds.zero x))))))))))) h.one rfl))
        (fun r336_4_0 r336_4_1 r336_4_2 r336_4_3 r336_4_4 =>
          Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 9 (Holds.combine r1_1_1 2 (Holds.combine r335_1_0 1 (Holds.combine r333_0_0 3 (Holds.combine h.h6 1 (Holds.combine h.h17 1 (Holds.combine r332_0_1 0 (Holds.combine h.h16 3 (Holds.combine h.h10 5 (Holds.combine r336_4_0 1 (Holds.combine h.h12 1 (Holds.zero x))))))))))))) h.one rfl))
      (fun r335_2_0 r335_2_1 r335_2_2 =>
        Holds.contradiction (Holds.combine h.h17 11 (Holds.combine r335_2_0 11 (Holds.combine r334_1_0 11 (Holds.combine h.h16 11 (Holds.zero x))))) h.one rfl))
    (fun r334_2_0 r334_2_1 r334_2_2 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 15 (Holds.combine r1_1_1 3 (Holds.combine r333_0_0 3 (Holds.combine r334_2_0 3 (Holds.combine r332_0_0 3 (Holds.combine h.h16 11 (Holds.combine h.h10 7 (Holds.combine r266_2_0 3 (Holds.combine h.h12 7 (Holds.zero x))))))))))) h.one rfl))
  (fun r333_1_0 r333_1_1 r333_1_2 =>
    Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r333_1_0 23 (Holds.combine h.h5 23 (Holds.combine h.h6 23 (Holds.combine h.h19 23 (Holds.combine r266_2_0 23 (Holds.zero x))))))) h.one rfl)
  (fun r333_2_0 r333_2_1 r333_2_2 =>
    Holds.contradiction (Holds.combine r333_2_0 23 (Holds.combine h.h17 23 (Holds.combine r1_1_0 23 (Holds.combine h.h16 23 (Holds.zero x))))) h.one rfl))
  (fun r332_1_0 r332_1_1 r332_1_2 =>
    split3 h.w58
  (fun r345_0_0 r345_0_1 r345_0_2 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine r345_0_0 1 (Holds.combine r332_1_0 1 (Holds.combine h.h19 1 (Holds.combine r1_1_1 1 (Holds.combine h.h10 3 (Holds.combine h.h12 3 (Holds.zero x))))))))) h.one rfl)
  (fun r345_1_0 r345_1_1 r345_1_2 =>
    split3 h.w52
    (fun r346_0_0 r346_0_1 r346_0_2 =>
      split3 h.w50
      (fun r347_0_0 r347_0_1 r347_0_2 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r347_0_0 23 (Holds.combine h.h15 23 (Holds.combine r346_0_0 23 (Holds.zero x))))) h.one rfl)
      (fun r347_1_0 r347_1_1 r347_1_2 =>
        Holds.contradiction (Holds.combine h.h14 39 (Holds.combine h.h5 15 (Holds.combine h.h17 7 (Holds.combine r1_1_0 7 (Holds.combine r332_1_0 7 (Holds.combine h.h7 15 (Holds.combine h.h19 15 (Holds.combine r346_0_0 7 (Holds.combine r347_1_0 15 (Holds.combine r266_2_0 7 (Holds.zero x))))))))))) h.one rfl)
      (fun r347_2_0 r347_2_1 r347_2_2 =>
        Holds.contradiction (Holds.combine r347_2_0 47 (Holds.combine h.h17 47 (Holds.combine r1_1_0 47 (Holds.combine h.h16 47 (Holds.zero x))))) h.one rfl))
    (fun r346_1_0 r346_1_1 r346_1_2 =>
      split3 h.w44
      (fun r348_0_0 r348_0_1 r348_0_2 =>
        split3 h.w54
        (fun r349_0_0 r349_0_1 r349_0_2 =>
          split3 h.w50
          (fun r351_0_0 r351_0_1 r351_0_2 =>
            Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r351_0_0 23 (Holds.combine r1_1_0 23 (Holds.combine r346_1_0 23 (Holds.combine r348_0_0 23 (Holds.combine h.h16 47 (Holds.zero x))))))) h.one rfl)
          (fun r351_1_0 r351_1_1 r351_1_2 =>
            Holds.contradiction (Holds.combine h.h14 43 (Holds.combine r351_1_0 11 (Holds.combine h.h5 7 (Holds.combine r1_1_0 11 (Holds.combine r332_1_0 15 (Holds.combine r349_0_0 3 (Holds.combine h.h19 15 (Holds.combine r348_0_0 11 (Holds.combine h.h16 7 (Holds.combine h.h10 7 (Holds.combine r346_1_1 7 (Holds.combine h.h12 7 (Holds.zero x))))))))))))) h.one rfl)
          (fun r351_2_0 r351_2_1 r351_2_2 =>
            Holds.contradiction (Holds.combine h.h17 39 (Holds.combine r1_1_0 39 (Holds.combine h.h16 39 (Holds.combine r351_2_0 39 (Holds.zero x))))) h.one rfl))
        (fun r349_1_0 r349_1_1 r349_1_2 =>
          split3 h.w50
          (fun r350_0_0 r350_0_1 r350_0_2 =>
            Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r350_0_0 23 (Holds.combine r1_1_0 23 (Holds.combine r348_0_0 23 (Holds.combine h.h16 47 (Holds.combine r346_1_0 23 (Holds.zero x))))))) h.one rfl)
          (fun r350_1_0 r350_1_1 r350_1_2 =>
            Holds.contradiction (Holds.combine h.h14 55 (Holds.combine r349_1_0 7 (Holds.combine h.h17 7 (Holds.combine r1_1_0 15 (Holds.combine r332_1_0 23 (Holds.combine h.h19 23 (Holds.combine r348_0_0 7 (Holds.combine r350_1_0 7 (Holds.combine h.h10 15 (Holds.combine r346_1_1 7 (Holds.combine h.h12 15 (Holds.zero x)))))))))))) h.one rfl)
          (fun r350_2_0 r350_2_1 r350_2_2 =>
            Holds.contradiction (Holds.combine r350_2_0 31 (Holds.combine h.h17 31 (Holds.combine r1_1_0 31 (Holds.combine h.h16 31 (Holds.zero x))))) h.one rfl))
        (fun r349_2_0 r349_2_1 r349_2_2 =>
          Holds.contradiction (Holds.combine h.h14 35 (Holds.combine r345_1_0 11 (Holds.combine r1_1_0 11 (Holds.combine h.h5 23 (Holds.combine r332_1_1 11 (Holds.combine h.h19 23 (Holds.combine r348_0_0 11 (Holds.combine h.h16 11 (Holds.combine r349_2_0 11 (Holds.zero x)))))))))) h.one rfl))
      (fun r348_1_0 r348_1_1 r348_1_2 =>
        split3 h.w50
        (fun r352_0_0 r352_0_1 r352_0_2 =>
          split3 h.w28
          (fun r353_0_0 r353_0_1 r353_0_2 =>
            Holds.contradiction (Holds.combine h.h14 35 (Holds.combine r345_1_0 11 (Holds.combine h.h16 23 (Holds.combine r353_0_0 11 (Holds.combine r332_1_0 11 (Holds.combine h.h17 11 (Holds.combine r1_1_1 11 (Holds.combine r348_1_0 11 (Holds.combine h.h10 23 (Holds.combine r352_0_0 23 (Holds.zero x))))))))))) h.one rfl)
          (fun r353_1_0 r353_1_1 r353_1_2 =>
            Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r345_1_0 11 (Holds.combine h.h5 11 (Holds.combine r353_1_0 11 (Holds.combine h.h6 11 (Holds.combine h.h19 11 (Holds.zero x))))))) h.one rfl)
          (fun r353_2_0 r353_2_1 r353_2_2 =>
            Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r353_2_0 11 (Holds.combine h.h17 11 (Holds.combine h.h19 11 (Holds.combine r348_1_0 11 (Holds.zero x)))))) h.one rfl))
        (fun r352_1_0 r352_1_1 r352_1_2 =>
          Holds.contradiction (Holds.combine h.h14 47 (Holds.combine h.h5 15 (Holds.combine h.h17 15 (Holds.combine r1_1_0 15 (Holds.combine r332_1_0 15 (Holds.combine h.h6 15 (Holds.combine h.h19 15 (Holds.combine r352_1_0 15 (Holds.combine r346_1_0 15 (Holds.zero x)))))))))) h.one rfl)
        (fun r352_2_0 r352_2_1 r352_2_2 =>
          Holds.contradiction (Holds.combine h.h16 23 (Holds.combine h.h17 23 (Holds.combine r1_1_0 23 (Holds.combine r352_2_0 23 (Holds.zero x))))) h.one rfl))
      (fun r348_2_0 r348_2_1 r348_2_2 =>
        Holds.contradiction (Holds.combine r348_2_0 23 (Holds.combine h.h17 23 (Holds.combine h.h16 23 (Holds.combine r346_1_0 23 (Holds.zero x))))) h.one rfl))
    (fun r346_2_0 r346_2_1 r346_2_2 =>
      Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r345_1_0 7 (Holds.combine h.h17 3 (Holds.combine r1_1_0 3 (Holds.combine h.h28 11 (Holds.combine r346_2_0 23 (Holds.combine h.h16 23 (Holds.combine h.h10 7 (Holds.combine r266_2_3 11 (Holds.combine h.h12 7 (Holds.zero x))))))))))) h.one rfl))
  (fun r345_2_0 r345_2_1 r345_2_2 =>
    split3 h.w50
    (fun r354_0_0 r354_0_1 r354_0_2 =>
      split3 h.w52
      (fun r355_0_0 r355_0_1 r355_0_2 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r355_0_0 7 (Holds.combine h.h15 7 (Holds.combine r354_0_0 7 (Holds.zero x))))) h.one rfl)
      (fun r355_1_0 r355_1_1 r355_1_2 =>
        split3 h.w54
        (fun r356_0_0 r356_0_1 r356_0_2 =>
          Holds.contradiction (Holds.combine h.h14 3 (Holds.combine r356_0_0 3 (Holds.combine h.h16 11 (Holds.combine r345_2_0 3 (Holds.combine r1_1_1 3 (Holds.combine r355_1_0 3 (Holds.combine r354_0_0 3 (Holds.zero x)))))))) h.one rfl)
        (fun r356_1_0 r356_1_1 r356_1_2 =>
          split3 h.w44
          (fun r357_0_0 r357_0_1 r357_0_2 =>
            Holds.contradiction (Holds.combine h.h14 47 (Holds.combine h.h16 47 (Holds.combine r1_1_0 23 (Holds.combine r357_0_0 23 (Holds.combine r355_1_0 23 (Holds.combine r354_0_0 23 (Holds.zero x))))))) h.one rfl)
          (fun r357_1_0 r357_1_1 r357_1_2 =>
            Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r332_1_1 3 (Holds.combine h.h16 3 (Holds.combine r357_1_0 3 (Holds.combine r345_2_1 3 (Holds.combine h.h10 7 (Holds.combine h.h19 7 (Holds.combine r1_1_1 7 (Holds.combine r355_1_0 3 (Holds.combine r356_1_0 7 (Holds.combine r354_0_0 7 (Holds.combine h.h17 3 (Holds.zero x))))))))))))) h.one rfl)
          (fun r357_2_0 r357_2_1 r357_2_2 =>
            Holds.contradiction (Holds.combine h.h16 23 (Holds.combine r357_2_0 23 (Holds.combine h.h17 23 (Holds.combine r355_1_0 23 (Holds.zero x))))) h.one rfl))
        (fun r356_2_0 r356_2_1 r356_2_2 =>
          Holds.contradiction (Holds.combine r356_2_0 3 (Holds.combine h.h1 3 (Holds.combine h.h16 9 (Holds.combine r345_2_0 1 (Holds.combine h.h6 3 (Holds.combine r1_1_1 3 (Holds.combine r354_0_0 5 (Holds.zero x)))))))) h.one rfl))
      (fun r355_2_0 r355_2_1 r355_2_2 =>
        Holds.contradiction (Holds.combine r355_2_0 3 (Holds.combine h.h1 7 (Holds.combine h.h16 5 (Holds.combine r345_2_0 5 (Holds.combine r332_1_1 1 (Holds.combine h.h19 3 (Holds.combine r1_1_1 1 (Holds.combine h.h15 3 (Holds.combine h.h10 3 (Holds.combine r354_0_0 1 (Holds.combine h.h12 3 (Holds.zero x)))))))))))) h.one rfl))
    (fun r354_1_0 r354_1_1 r354_1_2 =>
      Holds.contradiction (Holds.combine h.h14 19 (Holds.combine h.h7 7 (Holds.combine h.h17 5 (Holds.combine r1_1_0 5 (Holds.combine r345_2_0 13 (Holds.combine r332_1_1 9 (Holds.combine h.h19 19 (Holds.combine r354_1_0 7 (Holds.combine h.h10 3 (Holds.combine h.h12 3 (Holds.zero x))))))))))) h.one rfl)
    (fun r354_2_0 r354_2_1 r354_2_2 =>
      Holds.contradiction (Holds.combine h.h16 7 (Holds.combine h.h17 7 (Holds.combine r1_1_0 7 (Holds.combine r354_2_0 7 (Holds.zero x))))) h.one rfl)))
  (fun r332_2_0 r332_2_1 r332_2_2 =>
    split3 h.w44
  (fun r339_0_0 r339_0_1 r339_0_2 =>
    split3 h.w50
    (fun r340_0_0 r340_0_1 r340_0_2 =>
      split3 h.w52
      (fun r341_0_0 r341_0_1 r341_0_2 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h1 15 (Holds.combine r340_0_0 7 (Holds.combine r341_0_0 7 (Holds.combine h.h19 15 (Holds.combine h.h16 7 (Holds.combine r332_2_0 7 (Holds.combine r266_2_0 7 (Holds.combine h.h12 15 (Holds.zero x)))))))))) h.one rfl)
      (fun r341_1_0 r341_1_1 r341_1_2 =>
        Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r1_1_0 23 (Holds.combine r340_0_0 23 (Holds.combine r341_1_0 23 (Holds.combine r339_0_0 23 (Holds.combine h.h16 47 (Holds.zero x))))))) h.one rfl)
      (fun r341_2_0 r341_2_1 r341_2_2 =>
        Holds.contradiction (Holds.combine h.h14 31 (Holds.combine h.h1 31 (Holds.combine h.h28 15 (Holds.combine r341_2_0 15 (Holds.combine h.h19 31 (Holds.combine h.h16 31 (Holds.combine r332_2_0 15 (Holds.combine r266_2_0 15 (Holds.combine h.h12 31 (Holds.zero x)))))))))) h.one rfl))
    (fun r340_1_0 r340_1_1 r340_1_2 =>
      Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r340_1_0 15 (Holds.combine h.h5 15 (Holds.combine h.h6 15 (Holds.combine h.h19 15 (Holds.combine r266_2_0 15 (Holds.zero x))))))) h.one rfl)
    (fun r340_2_0 r340_2_1 r340_2_2 =>
      Holds.contradiction (Holds.combine h.h17 15 (Holds.combine r1_1_0 15 (Holds.combine r340_2_0 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl))
  (fun r339_1_0 r339_1_1 r339_1_2 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 15 (Holds.combine h.h17 7 (Holds.combine h.h5 7 (Holds.combine h.h6 7 (Holds.combine h.h19 7 (Holds.combine r332_2_0 7 (Holds.combine r339_1_0 7 (Holds.zero x))))))))) h.one rfl)
  (fun r339_2_0 r339_2_1 r339_2_2 =>
    split3 h.w40
    (fun r342_0_0 r342_0_1 r342_0_2 =>
      split3 h.w52
      (fun r343_0_0 r343_0_1 r343_0_2 =>
        split3 h.w50
        (fun r344_0_0 r344_0_1 r344_0_2 =>
          Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h1 7 (Holds.combine r344_0_0 3 (Holds.combine r343_0_0 3 (Holds.combine h.h19 7 (Holds.combine h.h16 3 (Holds.combine r332_2_0 3 (Holds.combine r266_2_0 3 (Holds.combine h.h12 7 (Holds.zero x)))))))))) h.one rfl)
        (fun r344_1_0 r344_1_1 r344_1_2 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h17 7 (Holds.combine r339_2_2 7 (Holds.combine h.h7 15 (Holds.combine r343_0_0 7 (Holds.combine h.h19 7 (Holds.combine r342_0_0 7 (Holds.combine h.h16 7 (Holds.combine r344_1_0 7 (Holds.combine r266_2_0 7 (Holds.zero x))))))))))) h.one rfl)
        (fun r344_2_0 r344_2_1 r344_2_2 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 7 (Holds.combine r332_2_2 3 (Holds.combine r339_2_2 3 (Holds.combine h.h17 3 (Holds.combine r343_0_0 3 (Holds.combine h.h19 11 (Holds.combine r342_0_0 3 (Holds.combine h.h16 3 (Holds.combine r344_2_0 3 (Holds.combine r266_2_0 3 (Holds.combine h.h12 7 (Holds.zero x))))))))))))) h.one rfl))
      (fun r343_1_0 r343_1_1 r343_1_2 =>
        Holds.contradiction (Holds.combine h.h17 7 (Holds.combine r339_2_0 7 (Holds.combine h.h16 7 (Holds.combine r343_1_0 7 (Holds.zero x))))) h.one rfl)
      (fun r343_2_0 r343_2_1 r343_2_2 =>
        Holds.contradiction (Holds.combine h.h14 31 (Holds.combine h.h1 31 (Holds.combine r343_2_0 7 (Holds.combine r339_2_0 7 (Holds.combine h.h27 7 (Holds.combine h.h19 31 (Holds.combine r342_0_0 7 (Holds.combine h.h16 31 (Holds.combine r332_2_0 15 (Holds.combine r266_2_0 15 (Holds.combine h.h12 31 (Holds.zero x)))))))))))) h.one rfl))
    (fun r342_1_0 r342_1_1 r342_1_2 =>
      Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r342_1_0 15 (Holds.combine h.h17 15 (Holds.combine h.h19 15 (Holds.combine r332_2_0 15 (Holds.zero x)))))) h.one rfl)
    (fun r342_2_0 r342_2_1 r342_2_2 =>
      Holds.contradiction (Holds.combine h.h27 15 (Holds.combine h.h17 15 (Holds.combine r342_2_0 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl)))

private theorem node266 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_1_0 : Holds x ⟨⟨497323236409786642155382248146820840100456150797349046668459761809032400819593672654849,105312297945658922084598791519459855605789674017168893311889440768,7⟩,true⟩)
    (r1_1_1 : Holds x ⟨⟨497323236409786642155487560438489397287154068825034046328853669982820118075501807927297,497323236409786642155487560451043600757927430352702966719277432983279021350309316263937,14⟩,true⟩)
    (r1_1_2 : Holds x ⟨⟨994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,210624589614216108782516819204459515920469685290621811626480762881,14⟩,false⟩)
    (r1_1_3 : Holds x ⟨⟨994646472819573284310764496299918781936298982358533882760127190034167157083651379822593,210624589614216108782516819203130288003912931931982342159744368641,14⟩,false⟩)
    (r1_1_4 : Holds x ⟨⟨994646472819573284310869808585310237387610219622381763769238418713465350750441656287233,105312304222760657471279555355249278892684252633788675369467904001,14⟩,false⟩) : False :=
  split5 h.w20
    (fun r266_0_0 r266_0_1 r266_0_2 r266_0_3 r266_0_4 =>
      node267 h r1_1_0 r1_1_1 r1_1_2 r1_1_3 r1_1_4 r266_0_0 r266_0_1 r266_0_2 r266_0_3 r266_0_4)
    (fun r266_1_0 r266_1_1 r266_1_2 r266_1_3 r266_1_4 =>
      node307 h r1_1_0 r1_1_1 r1_1_2 r1_1_3 r1_1_4 r266_1_0 r266_1_1 r266_1_2 r266_1_3 r266_1_4)
    (fun r266_2_0 r266_2_1 r266_2_2 r266_2_3 r266_2_4 =>
      node332 h r1_1_0 r1_1_1 r1_1_2 r1_1_3 r1_1_4 r266_2_0 r266_2_1 r266_2_2 r266_2_3 r266_2_4)
    (fun r266_3_0 r266_3_1 r266_3_2 r266_3_3 r266_3_4 =>
      split3 h.w24
  (fun r295_0_0 r295_0_1 r295_0_2 =>
    Holds.contradiction (Holds.combine r295_0_0 19 (Holds.combine r266_3_0 19 (Holds.combine h.h16 19 (Holds.combine h.h15 19 (Holds.zero x))))) h.one rfl)
  (fun r295_1_0 r295_1_1 r295_1_2 =>
    split3 h.w58
    (fun r300_0_0 r300_0_1 r300_0_2 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine r300_0_0 1 (Holds.combine r295_1_0 1 (Holds.combine h.h19 1 (Holds.combine r1_1_1 1 (Holds.combine h.h10 3 (Holds.combine h.h12 3 (Holds.zero x))))))))) h.one rfl)
    (fun r300_1_0 r300_1_1 r300_1_2 =>
      split3 h.w52
      (fun r301_0_0 r301_0_1 r301_0_2 =>
        split3 h.w50
        (fun r302_0_0 r302_0_1 r302_0_2 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r302_0_0 23 (Holds.combine r301_0_0 23 (Holds.combine h.h15 23 (Holds.zero x))))) h.one rfl)
        (fun r302_1_0 r302_1_1 r302_1_2 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h5 11 (Holds.combine r295_1_0 11 (Holds.combine r266_3_4 5 (Holds.combine h.h19 11 (Holds.combine r1_1_1 5 (Holds.combine r302_1_0 11 (Holds.combine h.h10 11 (Holds.zero x))))))))) h.one rfl)
        (fun r302_2_0 r302_2_1 r302_2_2 =>
          Holds.contradiction (Holds.combine r302_2_0 47 (Holds.combine h.h17 47 (Holds.combine r1_1_0 47 (Holds.combine h.h16 47 (Holds.zero x))))) h.one rfl))
      (fun r301_1_0 r301_1_1 r301_1_2 =>
        split3 h.w44
        (fun r303_0_0 r303_0_1 r303_0_2 =>
          split3 h.w50
          (fun r304_0_0 r304_0_1 r304_0_2 =>
            Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r304_0_0 15 (Holds.combine r1_1_0 15 (Holds.combine r303_0_0 15 (Holds.combine h.h16 31 (Holds.combine r301_1_0 15 (Holds.zero x))))))) h.one rfl)
          (fun r304_1_0 r304_1_1 r304_1_2 =>
            Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r304_1_0 3 (Holds.combine r301_1_1 7 (Holds.combine r1_1_0 11 (Holds.combine r295_1_0 7 (Holds.combine r266_3_1 3 (Holds.combine h.h19 7 (Holds.combine r303_0_0 11 (Holds.combine h.h16 15 (Holds.combine h.h5 7 (Holds.combine r301_1_0 3 (Holds.zero x)))))))))))) h.one rfl)
          (fun r304_2_0 r304_2_1 r304_2_2 =>
            Holds.contradiction (Holds.combine h.h17 23 (Holds.combine r1_1_0 23 (Holds.combine h.h16 23 (Holds.combine r304_2_0 23 (Holds.zero x))))) h.one rfl))
        (fun r303_1_0 r303_1_1 r303_1_2 =>
          split3 h.w50
          (fun r305_0_0 r305_0_1 r305_0_2 =>
            split3 h.w28
            (fun r306_0_0 r306_0_1 r306_0_2 =>
              Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r300_1_0 15 (Holds.combine h.h17 15 (Holds.combine h.h16 31 (Holds.combine r295_1_0 15 (Holds.combine r306_0_0 15 (Holds.combine r1_1_1 15 (Holds.combine h.h10 31 (Holds.combine r305_0_0 31 (Holds.combine r303_1_0 15 (Holds.zero x))))))))))) h.one rfl)
            (fun r306_1_0 r306_1_1 r306_1_2 =>
              Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r300_1_0 7 (Holds.combine h.h17 3 (Holds.combine r306_1_0 3 (Holds.combine r295_1_0 7 (Holds.combine r266_3_1 3 (Holds.combine h.h19 11 (Holds.combine r1_1_1 3 (Holds.combine h.h10 7 (Holds.combine h.h5 7 (Holds.combine r303_1_0 3 (Holds.zero x)))))))))))) h.one rfl)
            (fun r306_2_0 r306_2_1 r306_2_2 =>
              Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h17 15 (Holds.combine r306_2_0 15 (Holds.combine h.h19 15 (Holds.combine r303_1_0 15 (Holds.zero x)))))) h.one rfl))
          (fun r305_1_0 r305_1_1 r305_1_2 =>
            Holds.contradiction (Holds.combine h.h14 39 (Holds.combine r305_1_0 11 (Holds.combine h.h17 11 (Holds.combine r1_1_0 7 (Holds.combine r295_1_0 19 (Holds.combine r266_3_1 7 (Holds.combine h.h19 19 (Holds.combine r1_1_1 7 (Holds.combine h.h10 7 (Holds.combine h.h5 15 (Holds.combine r301_1_0 11 (Holds.combine r303_1_0 3 (Holds.zero x))))))))))))) h.one rfl)
          (fun r305_2_0 r305_2_1 r305_2_2 =>
            Holds.contradiction (Holds.combine h.h16 31 (Holds.combine h.h17 31 (Holds.combine r1_1_0 31 (Holds.combine r305_2_0 31 (Holds.zero x))))) h.one rfl))
        (fun r303_2_0 r303_2_1 r303_2_2 =>
          Holds.contradiction (Holds.combine r303_2_0 15 (Holds.combine h.h17 15 (Holds.combine h.h16 15 (Holds.combine r301_1_0 15 (Holds.zero x))))) h.one rfl))
      (fun r301_2_0 r301_2_1 r301_2_2 =>
        Holds.contradiction (Holds.combine h.h28 27 (Holds.combine r301_2_0 27 (Holds.combine h.h16 27 (Holds.combine h.h15 27 (Holds.zero x))))) h.one rfl))
    (fun r300_2_0 r300_2_1 r300_2_2 =>
      Holds.contradiction (Holds.combine r300_2_0 7 (Holds.combine r295_1_0 7 (Holds.combine r266_3_1 7 (Holds.combine h.h19 7 (Holds.combine h.h15 15 (Holds.zero x)))))) h.one rfl))
  (fun r295_2_0 r295_2_1 r295_2_2 =>
    split3 h.w40
    (fun r296_0_0 r296_0_1 r296_0_2 =>
      split3 h.w36
      (fun r297_0_0 r297_0_1 r297_0_2 =>
        split3 h.w50
        (fun r298_0_0 r298_0_1 r298_0_2 =>
          Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h1 15 (Holds.combine r298_0_0 7 (Holds.combine r1_1_2 3 (Holds.combine h.h27 3 (Holds.combine h.h19 3 (Holds.combine r297_0_0 7 (Holds.combine h.h16 3 (Holds.combine r295_2_0 3 (Holds.combine h.h15 7 (Holds.combine h.h12 7 (Holds.zero x)))))))))))) h.one rfl)
        (fun r298_1_0 r298_1_1 r298_1_2 =>
          split3 h.w34
          (fun r299_0_0 r299_0_1 r299_0_2 =>
            Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r299_0_0 15 (Holds.combine r297_0_0 15 (Holds.combine h.h15 15 (Holds.zero x))))) h.one rfl)
          (fun r299_1_0 r299_1_1 r299_1_2 =>
            Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 7 (Holds.combine h.h5 7 (Holds.combine r1_1_2 3 (Holds.combine h.h27 3 (Holds.combine r266_3_4 3 (Holds.combine h.h19 3 (Holds.combine r297_0_0 3 (Holds.combine h.h16 3 (Holds.combine r295_2_0 3 (Holds.combine h.h15 3 (Holds.combine r299_1_0 3 (Holds.zero x))))))))))))) h.one rfl)
          (fun r299_2_0 r299_2_1 r299_2_2 =>
            Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 15 (Holds.combine h.h5 15 (Holds.combine r299_2_0 7 (Holds.combine r266_3_4 7 (Holds.combine h.h19 15 (Holds.combine r297_0_0 7 (Holds.combine h.h16 15 (Holds.combine r295_2_0 15 (Holds.combine h.h15 7 (Holds.zero x))))))))))) h.one rfl))
        (fun r298_2_0 r298_2_1 r298_2_2 =>
          Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine h.h5 7 (Holds.combine r1_1_0 3 (Holds.combine r298_2_0 3 (Holds.combine r266_3_4 3 (Holds.combine h.h19 3 (Holds.combine r297_0_0 3 (Holds.combine h.h16 7 (Holds.combine r295_2_0 3 (Holds.combine h.h15 3 (Holds.zero x)))))))))))) h.one rfl))
      (fun r297_1_0 r297_1_1 r297_1_2 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r266_3_0 7 (Holds.combine r296_0_0 7 (Holds.combine h.h19 15 (Holds.combine h.h16 15 (Holds.combine r295_2_0 7 (Holds.combine r297_1_0 7 (Holds.zero x)))))))) h.one rfl)
      (fun r297_2_0 r297_2_1 r297_2_2 =>
        Holds.contradiction (Holds.combine r297_2_0 7 (Holds.combine r296_0_0 7 (Holds.combine h.h16 7 (Holds.combine h.h15 7 (Holds.zero x))))) h.one rfl))
    (fun r296_1_0 r296_1_1 r296_1_2 =>
      Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r296_1_0 15 (Holds.combine h.h17 15 (Holds.combine h.h19 15 (Holds.combine r295_2_0 15 (Holds.zero x)))))) h.one rfl)
    (fun r296_2_0 r296_2_1 r296_2_2 =>
      Holds.contradiction (Holds.combine h.h27 15 (Holds.combine h.h17 15 (Holds.combine r296_2_0 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl)))
    (fun r266_4_0 r266_4_1 r266_4_2 r266_4_3 r266_4_4 =>
      split3 h.w36
  (fun r325_0_0 r325_0_1 r325_0_2 =>
    split3 h.w50
    (fun r326_0_0 r326_0_1 r326_0_2 =>
      Holds.contradiction (Holds.combine h.h14 31 (Holds.combine h.h26 15 (Holds.combine r326_0_0 15 (Holds.combine r266_4_0 15 (Holds.combine r325_0_0 15 (Holds.combine h.h19 15 (Holds.combine h.h15 31 (Holds.zero x)))))))) h.one rfl)
    (fun r326_1_0 r326_1_1 r326_1_2 =>
      split3 h.w34
      (fun r327_0_0 r327_0_1 r327_0_2 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r327_0_0 7 (Holds.combine r325_0_0 7 (Holds.combine h.h15 7 (Holds.zero x))))) h.one rfl)
      (fun r327_1_0 r327_1_1 r327_1_2 =>
        Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 7 (Holds.combine r327_1_0 1 (Holds.combine h.h5 3 (Holds.combine r1_1_2 1 (Holds.combine h.h7 3 (Holds.combine r325_0_0 1 (Holds.combine h.h15 1 (Holds.zero x))))))))) h.one rfl)
      (fun r327_2_0 r327_2_1 r327_2_2 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r327_2_0 7 (Holds.combine r266_4_4 7 (Holds.combine r325_0_0 7 (Holds.combine h.h19 15 (Holds.combine h.h15 7 (Holds.zero x))))))) h.one rfl))
    (fun r326_2_0 r326_2_1 r326_2_2 =>
      Holds.contradiction (Holds.combine h.h17 7 (Holds.combine r1_1_0 7 (Holds.combine r326_2_0 7 (Holds.combine h.h16 7 (Holds.zero x))))) h.one rfl))
  (fun r325_1_0 r325_1_1 r325_1_2 =>
    Holds.contradiction (Holds.combine h.h14 13 (Holds.combine r325_1_0 13 (Holds.combine h.h17 13 (Holds.combine r266_4_0 13 (Holds.combine h.h19 13 (Holds.zero x)))))) h.one rfl)
  (fun r325_2_0 r325_2_1 r325_2_2 =>
    split3 h.w40
    (fun r328_0_0 r328_0_1 r328_0_2 =>
      Holds.contradiction (Holds.combine r328_0_0 7 (Holds.combine r325_2_0 7 (Holds.combine h.h16 7 (Holds.combine h.h15 7 (Holds.zero x))))) h.one rfl)
    (fun r328_1_0 r328_1_1 r328_1_2 =>
      split3 h.w24
      (fun r329_0_0 r329_0_1 r329_0_2 =>
        Holds.contradiction (Holds.combine r266_4_0 3 (Holds.combine h.h17 7 (Holds.combine r325_2_0 3 (Holds.combine r328_1_0 3 (Holds.combine r329_0_0 3 (Holds.combine h.h15 7 (Holds.zero x))))))) h.one rfl)
      (fun r329_1_0 r329_1_1 r329_1_2 =>
        split3 h.w50
        (fun r330_0_0 r330_0_1 r330_0_2 =>
          split3 h.w52
          (fun r331_0_0 r331_0_1 r331_0_2 =>
            Holds.contradiction (Holds.combine r331_0_0 11 (Holds.combine r330_0_0 11 (Holds.combine h.h14 11 (Holds.combine h.h15 11 (Holds.zero x))))) h.one rfl)
          (fun r331_1_0 r331_1_1 r331_1_2 =>
            Holds.contradiction (Holds.combine r266_4_1 7 (Holds.combine h.h1 15 (Holds.combine h.h17 7 (Holds.combine r325_2_0 7 (Holds.combine r330_0_0 3 (Holds.combine r329_1_0 7 (Holds.combine r331_1_0 3 (Holds.combine r1_1_1 3 (Holds.combine h.h14 11 (Holds.combine h.h19 7 (Holds.combine h.h15 3 (Holds.combine h.h12 15 (Holds.zero x))))))))))))) h.one rfl)
          (fun r331_2_0 r331_2_1 r331_2_2 =>
            Holds.contradiction (Holds.combine r266_4_1 3 (Holds.combine h.h1 11 (Holds.combine r331_2_0 1 (Holds.combine r330_0_0 1 (Holds.combine r329_1_0 3 (Holds.combine h.h7 3 (Holds.combine r1_1_1 1 (Holds.combine h.h14 5 (Holds.combine h.h19 3 (Holds.combine h.h15 1 (Holds.combine h.h12 7 (Holds.zero x)))))))))))) h.one rfl))
        (fun r330_1_0 r330_1_1 r330_1_2 =>
          Holds.contradiction (Holds.combine r330_1_0 7 (Holds.combine h.h5 7 (Holds.combine r329_1_0 7 (Holds.combine h.h7 7 (Holds.combine r1_1_1 3 (Holds.combine h.h14 15 (Holds.combine h.h19 7 (Holds.zero x)))))))) h.one rfl)
        (fun r330_2_0 r330_2_1 r330_2_2 =>
          Holds.contradiction (Holds.combine r266_4_1 3 (Holds.combine h.h1 7 (Holds.combine h.h17 7 (Holds.combine r325_2_0 3 (Holds.combine r1_1_0 3 (Holds.combine r329_1_0 3 (Holds.combine r330_2_0 3 (Holds.combine h.h14 3 (Holds.combine h.h19 3 (Holds.combine h.h15 3 (Holds.combine h.h12 7 (Holds.zero x)))))))))))) h.one rfl))
      (fun r329_2_0 r329_2_1 r329_2_2 =>
        Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h17 3 (Holds.combine r329_2_0 3 (Holds.combine r328_1_0 3 (Holds.combine h.h19 3 (Holds.zero x)))))) h.one rfl))
    (fun r328_2_0 r328_2_1 r328_2_2 =>
      Holds.contradiction (Holds.combine h.h27 11 (Holds.combine h.h17 11 (Holds.combine r328_2_0 11 (Holds.combine h.h16 11 (Holds.zero x))))) h.one rfl)))

private theorem node3 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_2_0 : Holds x ⟨⟨105312291668557186697918027684999660314680011273452918314591322113,497323236409786642155382248153097941835842831561183506863750871471776116794590970773504,7⟩,true⟩)
    (r1_2_1 : Holds x ⟨⟨210624589614216108782516819204459515920469685290621811626480762881,994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,14⟩,true⟩)
    (r1_2_2 : Holds x ⟨⟨210624583337114373395836055369999320708588185061170174222726594561,994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,14⟩,true⟩)
    (r1_2_3 : Holds x ⟨⟨497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,14⟩,false⟩)
    (r1_2_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,14⟩,false⟩)
    (r2_0_0 : Holds x ⟨⟨29642774844752946028434172162598248829593827221464127711276509959057679918825473,1766847064778384329583297500765219261026014520017159398760737432460591104,7⟩,true⟩)
    (r2_0_1 : Holds x ⟨⟨29642776611600010806818501746269893991669054196008167904075558900178669604438017,29642776611600010806818501745521605197957122298949127552796258539411555154395137,14⟩,false⟩)
    (r2_0_2 : Holds x ⟨⟨59285549689505892056868344325196497659187654442928255422557742284598229499641857,3533694129556768659166595001530438522052029040034314075154991995259191297,14⟩,false⟩)
    (r2_0_3 : Holds x ⟨⟨59285549689505892056868344325196497681488399641458878564088738190763721343631361,3533694129556768659166595001508137776853498416892783079248826503415201793,14⟩,false⟩)
    (r2_0_4 : Holds x ⟨⟨59285551456352956835252673908119854005250204321882632122532327859338003905249281,1766847064778384329583671645184375972173074663334339489580252220853583873,14⟩,false⟩) : False :=
  split5 h.w18
  (fun r3_0_0 r3_0_1 r3_0_2 r3_0_3 r3_0_4 =>
    Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r3_0_0 11 (Holds.combine r2_0_0 11 (Holds.combine h.h15 11 (Holds.zero x))))) h.one rfl)
  (fun r3_1_0 r3_1_1 r3_1_2 r3_1_3 r3_1_4 =>
    split3 h.w34
  (fun r9_0_0 r9_0_1 r9_0_2 =>
    split3 h.w36
    (fun r14_0_0 r14_0_1 r14_0_2 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r9_0_0 7 (Holds.combine r14_0_0 7 (Holds.combine h.h15 7 (Holds.zero x))))) h.one rfl)
    (fun r14_1_0 r14_1_1 r14_1_2 =>
      Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r9_0_0 7 (Holds.combine r2_0_0 7 (Holds.combine h.h17 15 (Holds.combine r14_1_0 7 (Holds.combine r3_1_0 7 (Holds.zero x))))))) h.one rfl)
    (fun r14_2_0 r14_2_1 r14_2_2 =>
      split3 h.w8
      (fun r15_0_0 r15_0_1 r15_0_2 =>
        Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine r15_0_0 7 (Holds.combine h.h12 7 (Holds.combine h.h20 3 (Holds.combine r14_2_0 7 (Holds.combine h.h17 3 (Holds.combine h.h15 7 (Holds.combine r3_1_0 3 (Holds.combine h.h16 7 (Holds.zero x))))))))))) h.one rfl)
      (fun r15_1_0 r15_1_1 r15_1_2 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r1_2_0 11 (Holds.combine h.h5 23 (Holds.combine r2_0_4 11 (Holds.combine r14_2_0 11 (Holds.combine h.h17 11 (Holds.combine h.h15 11 (Holds.combine r3_1_0 11 (Holds.combine r15_1_0 11 (Holds.zero x)))))))))) h.one rfl)
      (fun r15_2_0 r15_2_1 r15_2_2 =>
        split3 h.w16
        (fun r16_0_0 r16_0_1 r16_0_2 =>
          Holds.contradiction (Holds.combine r16_0_0 15 (Holds.combine h.h17 15 (Holds.combine r15_2_0 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl)
        (fun r16_1_0 r16_1_1 r16_1_2 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 7 (Holds.combine h.h5 15 (Holds.combine r1_2_1 3 (Holds.combine r16_1_0 3 (Holds.combine r2_0_4 7 (Holds.combine r14_2_0 7 (Holds.combine h.h17 3 (Holds.combine r15_2_0 3 (Holds.combine h.h15 7 (Holds.combine r3_1_0 7 (Holds.combine h.h16 3 (Holds.zero x))))))))))))) h.one rfl)
        (fun r16_2_0 r16_2_1 r16_2_2 =>
          Holds.contradiction (Holds.combine r16_2_0 7 (Holds.combine h.h1 7 (Holds.combine h.h5 15 (Holds.combine r1_2_1 3 (Holds.combine h.h20 3 (Holds.combine r2_0_4 7 (Holds.combine r14_2_0 7 (Holds.combine h.h17 7 (Holds.combine r15_2_0 3 (Holds.combine h.h15 7 (Holds.combine h.h16 3 (Holds.zero x)))))))))))) h.one rfl))))
  (fun r9_1_0 r9_1_1 r9_1_2 =>
    split3 h.w8
    (fun r10_0_0 r10_0_1 r10_0_2 =>
      split3 h.w4
      (fun r11_0_0 r11_0_1 r11_0_2 =>
        split3 h.w2
        (fun r12_0_0 r12_0_1 r12_0_2 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r12_0_0 15 (Holds.combine r11_0_0 15 (Holds.combine h.h15 15 (Holds.zero x))))) h.one rfl)
        (fun r12_1_0 r12_1_1 r12_1_2 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h20 11 (Holds.combine r12_1_0 15 (Holds.combine h.h5 7 (Holds.combine r11_0_0 3 (Holds.combine h.h7 7 (Holds.combine h.h11 7 (Holds.combine h.h9 7 (Holds.combine h.h15 3 (Holds.zero x)))))))))) h.one rfl)
        (fun r12_2_0 r12_2_1 r12_2_2 =>
          Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r12_2_0 11 (Holds.combine h.h19 15 (Holds.combine r9_1_0 15 (Holds.combine h.h5 7 (Holds.combine r11_0_0 3 (Holds.combine h.h7 7 (Holds.combine h.h11 7 (Holds.combine h.h9 7 (Holds.combine h.h15 3 (Holds.zero x))))))))))) h.one rfl))
      (fun r11_1_0 r11_1_1 r11_1_2 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r2_0_1 3 (Holds.combine h.h19 7 (Holds.combine r9_1_0 7 (Holds.combine h.h7 7 (Holds.combine r11_1_0 7 (Holds.combine h.h5 7 (Holds.zero x)))))))) h.one rfl)
      (fun r11_2_0 r11_2_1 r11_2_2 =>
        Holds.contradiction (Holds.combine r11_2_0 23 (Holds.combine r10_0_0 23 (Holds.combine h.h15 23 (Holds.combine h.h16 23 (Holds.zero x))))) h.one rfl))
    (fun r10_1_0 r10_1_1 r10_1_2 =>
      Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h8 7 (Holds.combine h.h19 7 (Holds.combine r9_1_0 7 (Holds.combine h.h7 7 (Holds.combine r10_1_0 7 (Holds.zero x))))))) h.one rfl)
    (fun r10_2_0 r10_2_1 r10_2_2 =>
      split3 h.w16
      (fun r13_0_0 r13_0_1 r13_0_2 =>
        Holds.contradiction (Holds.combine h.h17 63 (Holds.combine r10_2_0 63 (Holds.combine r13_0_0 63 (Holds.combine h.h16 63 (Holds.zero x))))) h.one rfl)
      (fun r13_1_0 r13_1_1 r13_1_2 =>
        Holds.contradiction (Holds.combine h.h14 39 (Holds.combine h.h20 7 (Holds.combine h.h19 15 (Holds.combine r9_1_0 15 (Holds.combine h.h5 15 (Holds.combine r13_1_0 7 (Holds.combine h.h7 15 (Holds.combine r10_2_0 7 (Holds.combine r2_0_4 7 (Holds.combine r3_1_0 7 (Holds.combine h.h16 7 (Holds.zero x)))))))))))) h.one rfl)
      (fun r13_2_0 r13_2_1 r13_2_2 =>
        Holds.contradiction (Holds.combine h.h14 31 (Holds.combine h.h20 15 (Holds.combine h.h19 15 (Holds.combine r9_1_0 15 (Holds.combine h.h5 15 (Holds.combine h.h17 7 (Holds.combine h.h7 15 (Holds.combine r10_2_0 7 (Holds.combine r2_0_4 7 (Holds.combine r13_2_0 7 (Holds.combine h.h16 7 (Holds.zero x)))))))))))) h.one rfl)))
  (fun r9_2_0 r9_2_1 r9_2_2 =>
    Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r9_2_0 11 (Holds.combine h.h19 11 (Holds.combine h.h17 11 (Holds.combine r3_1_0 11 (Holds.zero x)))))) h.one rfl))
  (fun r3_2_0 r3_2_1 r3_2_2 r3_2_3 r3_2_4 =>
    Holds.contradiction (Holds.combine r3_2_1 5 (Holds.combine h.h11 11 (Holds.zero x))) h.one rfl)
  (fun r3_3_0 r3_3_1 r3_3_2 r3_3_3 r3_3_4 =>
    split5 h.w10
  (fun r4_0_0 r4_0_1 r4_0_2 r4_0_3 r4_0_4 =>
    split3 h.w4
    (fun r5_0_0 r5_0_1 r5_0_2 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 7 (Holds.combine h.h19 3 (Holds.combine r1_2_0 3 (Holds.combine r3_3_0 3 (Holds.combine r5_0_0 3 (Holds.combine h.h17 3 (Holds.combine h.h9 7 (Holds.combine h.h15 3 (Holds.combine h.h11 7 (Holds.combine r4_0_0 3 (Holds.zero x)))))))))))) h.one rfl)
    (fun r5_1_0 r5_1_1 r5_1_2 =>
      split3 h.w12
      (fun r8_0_0 r8_0_1 r8_0_2 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r8_0_0 15 (Holds.combine h.h15 15 (Holds.combine r4_0_0 15 (Holds.zero x))))) h.one rfl)
      (fun r8_1_0 r8_1_1 r8_1_2 =>
        Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r8_1_0 3 (Holds.combine h.h19 7 (Holds.combine r1_2_0 7 (Holds.combine r3_3_0 7 (Holds.combine r2_0_1 3 (Holds.combine h.h17 7 (Holds.combine h.h9 7 (Holds.combine h.h15 3 (Holds.combine h.h11 7 (Holds.combine r4_0_0 3 (Holds.zero x)))))))))))) h.one rfl)
      (fun r8_2_0 r8_2_1 r8_2_2 =>
        Holds.contradiction (Holds.combine r8_2_0 39 (Holds.combine r3_3_0 39 (Holds.combine r2_0_0 39 (Holds.combine h.h17 79 (Holds.combine h.h15 79 (Holds.combine r4_0_0 39 (Holds.zero x))))))) h.one rfl))
    (fun r5_2_0 r5_2_1 r5_2_2 =>
      split3 h.w8
      (fun r6_0_0 r6_0_1 r6_0_2 =>
        Holds.contradiction (Holds.combine r6_0_0 7 (Holds.combine r3_3_0 7 (Holds.combine r2_0_1 7 (Holds.combine r5_2_0 7 (Holds.combine h.h17 7 (Holds.combine h.h15 23 (Holds.combine r4_0_0 7 (Holds.zero x)))))))) h.one rfl)
      (fun r6_1_0 r6_1_1 r6_1_2 =>
        split3 h.w12
        (fun r7_0_0 r7_0_1 r7_0_2 =>
          Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r7_0_0 31 (Holds.combine h.h15 31 (Holds.combine r4_0_0 31 (Holds.zero x))))) h.one rfl)
        (fun r7_1_0 r7_1_1 r7_1_2 =>
          Holds.contradiction (Holds.combine h.h8 15 (Holds.combine h.h14 7 (Holds.combine h.h19 7 (Holds.combine r1_2_0 7 (Holds.combine r3_3_0 23 (Holds.combine r2_0_1 15 (Holds.combine r5_2_0 7 (Holds.combine h.h17 23 (Holds.combine r7_1_0 7 (Holds.combine h.h15 31 (Holds.combine r4_0_0 15 (Holds.zero x)))))))))))) h.one rfl)
        (fun r7_2_0 r7_2_1 r7_2_2 =>
          Holds.contradiction (Holds.combine r7_2_0 79 (Holds.combine r3_3_0 79 (Holds.combine r2_0_0 79 (Holds.combine h.h17 159 (Holds.combine h.h15 159 (Holds.combine r4_0_0 79 (Holds.zero x))))))) h.one rfl))
      (fun r6_2_0 r6_2_1 r6_2_2 =>
        Holds.contradiction (Holds.combine r6_2_0 3 (Holds.combine h.h1 7 (Holds.combine h.h19 3 (Holds.combine r1_2_0 3 (Holds.combine r3_3_0 15 (Holds.combine r2_0_1 7 (Holds.combine h.h17 15 (Holds.combine h.h9 7 (Holds.combine h.h15 15 (Holds.combine h.h11 7 (Holds.combine r4_0_0 7 (Holds.zero x)))))))))))) h.one rfl)))
  (fun r4_1_0 r4_1_1 r4_1_2 r4_1_3 r4_1_4 =>
    Holds.contradiction (Holds.combine r4_1_0 3 (Holds.combine r3_3_0 3 (Holds.combine h.h17 3 (Holds.combine h.h16 3 (Holds.zero x))))) h.one rfl)
  (fun r4_2_0 r4_2_1 r4_2_2 r4_2_3 r4_2_4 =>
    Holds.contradiction (Holds.combine r4_2_0 1 (Holds.combine h.h1 3 (Holds.combine r3_3_0 1 (Holds.combine h.h17 1 (Holds.combine h.h9 3 (Holds.combine h.h11 3 (Holds.combine h.h16 1 (Holds.zero x)))))))) h.one rfl)
  (fun r4_3_0 r4_3_1 r4_3_2 r4_3_3 r4_3_4 =>
    Holds.contradiction (Holds.combine r4_3_0 1 (Holds.combine h.h1 3 (Holds.combine r3_3_0 1 (Holds.combine r1_2_3 1 (Holds.combine h.h17 1 (Holds.combine h.h9 3 (Holds.combine h.h11 3 (Holds.combine h.h16 1 (Holds.zero x))))))))) h.one rfl)
  (fun r4_4_0 r4_4_1 r4_4_2 r4_4_3 r4_4_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r4_4_0 3 (Holds.combine h.h19 7 (Holds.combine r1_2_0 7 (Holds.combine r3_3_0 3 (Holds.combine h.h17 3 (Holds.combine h.h9 7 (Holds.combine h.h11 7 (Holds.combine h.h16 3 (Holds.zero x)))))))))) h.one rfl))
  (fun r3_4_0 r3_4_1 r3_4_2 r3_4_3 r3_4_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h10 7 (Holds.combine h.h19 7 (Holds.combine r1_2_0 7 (Holds.combine r3_4_0 7 (Holds.combine h.h9 7 (Holds.combine h.h16 7 (Holds.zero x)))))))) h.one rfl)

private theorem node33 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_2_0 : Holds x ⟨⟨105312291668557186697918027684999660314680011273452918314591322113,497323236409786642155382248153097941835842831561183506863750871471776116794590970773504,7⟩,true⟩)
    (r1_2_1 : Holds x ⟨⟨210624589614216108782516819204459515920469685290621811626480762881,994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,14⟩,true⟩)
    (r1_2_2 : Holds x ⟨⟨210624583337114373395836055369999320708588185061170174222726594561,994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,14⟩,true⟩)
    (r1_2_3 : Holds x ⟨⟨497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,14⟩,false⟩)
    (r1_2_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,14⟩,false⟩)
    (r2_1_0 : Holds x ⟨⟨29642774844752946028434172162224104432737861272934607535636859778674122693804033,1766847064778384329583671645162075226974544040192799048941120989685612544,7⟩,true⟩)
    (r2_1_1 : Holds x ⟨⟨29642776611600010806818501745521605197957122298949127552796258539411555154395137,29642776611600010806818501746269893991669054196008167904075558900178669604438017,14⟩,true⟩)
    (r2_1_2 : Holds x ⟨⟨59285549689505892056868344324822353262331688494398735246918092104214672274620417,3533694129556768659166969145927294488000558560209953725335375552484212737,14⟩,false⟩)
    (r2_1_3 : Holds x ⟨⟨59285549689505892056868344324822353284632433692929358388449088010380164118609921,3533694129556768659166969145904993742802027937068422729429210060640223233,14⟩,false⟩)
    (r2_1_4 : Holds x ⟨⟨59285551456352956835252673907745709608394238373353111946892677678954446680227841,1766847064778384329584045789581231938121604183509979139760635778078605313,14⟩,false⟩)
    (r31_0_0 : Holds x ⟨⟨29642774844753051340725840719410802328464799744836303289196542055137015498801153,6277101735386703064580987953830807956542994575695202484224,7⟩,true⟩)
    (r31_0_1 : Holds x ⟨⟨59285549689506102681451681438821604656929599489672606578397806476756900659593217,12554203470773406129161975907661615908363622668520742977537,14⟩,false⟩)
    (r31_0_2 : Holds x ⟨⟨59285549689506102681457958540556991359994180477626437386344904738366856538095617,6277101735386703064580987953830807961265361058564864475137,14⟩,false⟩)
    (r32_1_0 : Holds x ⟨⟨105312291668557560842337184394817492462212270769002143173041979393,497323236409786642155382248146820840100456173098092915971166346591392033998488442241024,7⟩,true⟩)
    (r32_1_1 : Holds x ⟨⟨210624583337115121684696669534833515626794239770541272301133889537,994646472819573284310764496293641680200912323895440633411630323484551531011021834551297,14⟩,true⟩)
    (r32_1_2 : Holds x ⟨⟨497323236409786642155592872730157955222140825166137352425388401434697501298879476269057,497323236409786642155382248146820840100456195398838114501868716289624570984443492171777,14⟩,false⟩) : False :=
  split3 h.w34
  (fun r33_0_0 r33_0_1 r33_0_2 =>
    split3 h.w4
  (fun r36_0_0 r36_0_1 r36_0_2 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 5 (Holds.combine r33_0_2 0 (Holds.combine r32_1_0 1 (Holds.combine r2_1_1 2 (Holds.combine r36_0_0 3 (Holds.combine h.h9 5 (Holds.combine h.h11 3 (Holds.zero x))))))))) h.one rfl)
  (fun r36_1_0 r36_1_1 r36_1_2 =>
    split5 h.w18
    (fun r38_0_0 r38_0_1 r38_0_2 r38_0_3 r38_0_4 =>
      split5 h.w10
      (fun r39_0_0 r39_0_1 r39_0_2 r39_0_3 r39_0_4 =>
        Holds.contradiction (Holds.combine h.h14 17 (Holds.combine r39_0_0 17 (Holds.combine r31_0_0 17 (Holds.combine h.h15 17 (Holds.zero x))))) h.one rfl)
      (fun r39_1_0 r39_1_1 r39_1_2 r39_1_3 r39_1_4 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r38_0_0 11 (Holds.combine r39_1_0 11 (Holds.combine r31_0_0 11 (Holds.combine r2_1_0 11 (Holds.combine h.h16 23 (Holds.zero x))))))) h.one rfl)
      (fun r39_2_0 r39_2_1 r39_2_2 r39_2_3 r39_2_4 =>
        Holds.contradiction (Holds.combine h.h14 39 (Holds.combine r36_1_0 11 (Holds.combine r33_0_2 3 (Holds.combine r32_1_0 7 (Holds.combine r38_0_0 11 (Holds.combine r39_2_0 11 (Holds.combine r31_0_0 15 (Holds.combine h.h9 23 (Holds.combine r2_1_0 11 (Holds.combine h.h11 15 (Holds.combine h.h16 27 (Holds.zero x)))))))))))) h.one rfl)
      (fun r39_3_0 r39_3_1 r39_3_2 r39_3_3 r39_3_4 =>
        Holds.contradiction (Holds.combine h.h14 39 (Holds.combine r36_1_0 11 (Holds.combine r33_0_2 3 (Holds.combine r32_1_0 7 (Holds.combine r38_0_0 11 (Holds.combine r1_2_3 11 (Holds.combine r39_3_0 11 (Holds.combine r31_0_0 15 (Holds.combine h.h9 23 (Holds.combine r2_1_0 11 (Holds.combine h.h11 15 (Holds.combine h.h16 27 (Holds.zero x))))))))))))) h.one rfl)
      (fun r39_4_0 r39_4_1 r39_4_2 r39_4_3 r39_4_4 =>
        Holds.contradiction (Holds.combine h.h14 21 (Holds.combine r39_4_0 5 (Holds.combine r33_0_2 3 (Holds.combine r32_1_0 1 (Holds.combine r38_0_3 5 (Holds.combine r1_2_0 5 (Holds.combine r31_0_0 9 (Holds.combine h.h9 11 (Holds.combine r2_1_0 11 (Holds.combine h.h11 3 (Holds.combine h.h16 9 (Holds.zero x)))))))))))) h.one rfl))
    (fun r38_1_0 r38_1_1 r38_1_2 r38_1_3 r38_1_4 =>
      Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r36_1_0 7 (Holds.combine h.h17 7 (Holds.combine r32_1_0 7 (Holds.combine r38_1_0 7 (Holds.combine r2_1_1 7 (Holds.combine r31_0_0 15 (Holds.combine h.h9 15 (Holds.combine r33_0_0 7 (Holds.combine h.h16 15 (Holds.zero x))))))))))) h.one rfl)
    (fun r38_2_0 r38_2_1 r38_2_2 r38_2_3 r38_2_4 =>
      Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r36_1_0 7 (Holds.combine h.h17 7 (Holds.combine r32_1_0 7 (Holds.combine r38_2_0 7 (Holds.combine r2_1_1 7 (Holds.combine r31_0_0 15 (Holds.combine h.h9 15 (Holds.combine r33_0_0 7 (Holds.combine h.h11 15 (Holds.combine h.h16 15 (Holds.zero x)))))))))))) h.one rfl)
    (fun r38_3_0 r38_3_1 r38_3_2 r38_3_3 r38_3_4 =>
      split5 h.w10
      (fun r40_0_0 r40_0_1 r40_0_2 r40_0_3 r40_0_4 =>
        Holds.contradiction (Holds.combine h.h14 17 (Holds.combine r40_0_0 17 (Holds.combine r31_0_0 17 (Holds.combine h.h15 17 (Holds.zero x))))) h.one rfl)
      (fun r40_1_0 r40_1_1 r40_1_2 r40_1_3 r40_1_4 =>
        Holds.contradiction (Holds.combine h.h17 15 (Holds.combine r38_3_0 15 (Holds.combine r40_1_0 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl)
      (fun r40_2_0 r40_2_1 r40_2_2 r40_2_3 r40_2_4 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r36_1_0 11 (Holds.combine r33_0_2 3 (Holds.combine r32_1_0 7 (Holds.combine r38_3_0 11 (Holds.combine h.h17 11 (Holds.combine r31_0_0 3 (Holds.combine h.h9 23 (Holds.combine r40_2_0 11 (Holds.combine h.h11 15 (Holds.combine h.h16 15 (Holds.zero x)))))))))))) h.one rfl)
      (fun r40_3_0 r40_3_1 r40_3_2 r40_3_3 r40_3_4 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r36_1_0 11 (Holds.combine r33_0_2 3 (Holds.combine r32_1_0 7 (Holds.combine r38_3_0 11 (Holds.combine r1_2_3 11 (Holds.combine h.h17 11 (Holds.combine r31_0_0 3 (Holds.combine h.h9 23 (Holds.combine r40_3_0 11 (Holds.combine h.h11 15 (Holds.combine h.h16 15 (Holds.zero x))))))))))))) h.one rfl)
      (fun r40_4_0 r40_4_1 r40_4_2 r40_4_3 r40_4_4 =>
        Holds.contradiction (Holds.combine h.h14 9 (Holds.combine r1_2_0 5 (Holds.combine r33_0_2 3 (Holds.combine r32_1_0 1 (Holds.combine r40_4_0 5 (Holds.combine r2_1_1 5 (Holds.combine r31_0_0 9 (Holds.combine h.h9 11 (Holds.combine h.h11 3 (Holds.combine h.h16 9 (Holds.zero x))))))))))) h.one rfl))
    (fun r38_4_0 r38_4_1 r38_4_2 r38_4_3 r38_4_4 =>
      Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r33_0_2 7 (Holds.combine r32_1_0 3 (Holds.combine r38_4_0 11 (Holds.combine r1_2_0 11 (Holds.combine r31_0_0 7 (Holds.combine h.h9 23 (Holds.combine r2_1_0 11 (Holds.combine h.h11 7 (Holds.combine h.h16 19 (Holds.zero x))))))))))) h.one rfl))
  (fun r36_2_0 r36_2_1 r36_2_2 =>
    split3 h.w8
    (fun r37_0_0 r37_0_1 r37_0_2 =>
      Holds.contradiction (Holds.combine r37_0_0 7 (Holds.combine r36_2_0 7 (Holds.combine h.h15 7 (Holds.combine h.h16 7 (Holds.zero x))))) h.one rfl)
    (fun r37_1_0 r37_1_1 r37_1_2 =>
      Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r37_1_0 7 (Holds.combine r33_0_2 7 (Holds.combine r32_1_1 7 (Holds.combine r36_2_0 7 (Holds.combine h.h15 7 (Holds.combine r2_1_1 7 (Holds.combine r31_0_0 15 (Holds.combine h.h9 15 (Holds.combine h.h16 7 (Holds.zero x))))))))))) h.one rfl)
    (fun r37_2_0 r37_2_1 r37_2_2 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 3 (Holds.combine r33_0_0 3 (Holds.combine r32_1_1 1 (Holds.combine r36_2_0 1 (Holds.combine r37_2_0 3 (Holds.combine r2_1_1 5 (Holds.combine r31_0_0 9 (Holds.combine h.h9 3 (Holds.combine h.h11 3 (Holds.combine h.h16 13 (Holds.zero x)))))))))))) h.one rfl)))
  (fun r33_1_0 r33_1_1 r33_1_2 =>
    split3 h.w4
  (fun r34_0_0 r34_0_1 r34_0_2 =>
    Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h20 7 (Holds.combine h.h19 11 (Holds.combine r33_1_0 11 (Holds.combine h.h5 3 (Holds.combine h.h6 3 (Holds.combine r2_1_1 3 (Holds.combine r34_0_0 3 (Holds.combine h.h9 7 (Holds.combine h.h11 7 (Holds.zero x))))))))))) h.one rfl)
  (fun r34_1_0 r34_1_1 r34_1_2 =>
    Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r34_1_0 7 (Holds.combine h.h19 7 (Holds.combine r33_1_0 7 (Holds.combine h.h5 7 (Holds.combine h.h6 7 (Holds.zero x))))))) h.one rfl)
  (fun r34_2_0 r34_2_1 r34_2_2 =>
    split3 h.w8
    (fun r35_0_0 r35_0_1 r35_0_2 =>
      Holds.contradiction (Holds.combine h.h14 31 (Holds.combine h.h20 7 (Holds.combine h.h19 15 (Holds.combine r33_1_0 15 (Holds.combine r35_0_0 7 (Holds.combine r34_2_0 7 (Holds.combine r2_1_1 7 (Holds.combine r31_0_0 7 (Holds.combine h.h9 15 (Holds.combine h.h11 15 (Holds.combine h.h16 15 (Holds.zero x)))))))))))) h.one rfl)
    (fun r35_1_0 r35_1_1 r35_1_2 =>
      Holds.contradiction (Holds.combine h.h14 39 (Holds.combine r35_1_0 11 (Holds.combine h.h19 19 (Holds.combine r33_1_0 19 (Holds.combine h.h5 7 (Holds.combine r34_2_0 3 (Holds.combine r2_1_1 7 (Holds.combine r31_0_0 11 (Holds.combine h.h9 15 (Holds.combine h.h11 15 (Holds.zero x))))))))))) h.one rfl)
    (fun r35_2_0 r35_2_1 r35_2_2 =>
      Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h20 7 (Holds.combine h.h19 7 (Holds.combine r33_1_0 7 (Holds.combine h.h5 15 (Holds.combine r34_2_0 7 (Holds.combine r2_1_1 15 (Holds.combine r31_0_0 23 (Holds.combine r35_2_0 15 (Holds.combine h.h16 39 (Holds.zero x))))))))))) h.one rfl)))
  (fun r33_2_0 r33_2_1 r33_2_2 =>
    split5 h.w18
  (fun r41_0_0 r41_0_1 r41_0_2 r41_0_3 r41_0_4 =>
    split5 h.w10
    (fun r42_0_0 r42_0_1 r42_0_2 r42_0_3 r42_0_4 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine r42_0_0 3 (Holds.combine h.h15 3 (Holds.combine r31_0_0 3 (Holds.zero x))))) h.one rfl)
    (fun r42_1_0 r42_1_1 r42_1_2 r42_1_3 r42_1_4 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r41_0_0 3 (Holds.combine r42_1_0 3 (Holds.combine r31_0_0 3 (Holds.combine r2_1_0 3 (Holds.combine h.h16 7 (Holds.zero x))))))) h.one rfl)
    (fun r42_2_0 r42_2_1 r42_2_2 r42_2_3 r42_2_4 =>
      Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h1 15 (Holds.combine r41_0_0 7 (Holds.combine r42_2_0 7 (Holds.combine r31_0_0 7 (Holds.combine h.h9 15 (Holds.combine r2_1_0 7 (Holds.combine h.h11 15 (Holds.combine h.h16 15 (Holds.zero x)))))))))) h.one rfl)
    (fun r42_3_0 r42_3_1 r42_3_2 r42_3_3 r42_3_4 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 7 (Holds.combine r41_0_0 3 (Holds.combine r1_2_3 3 (Holds.combine r42_3_0 3 (Holds.combine r31_0_0 3 (Holds.combine h.h9 7 (Holds.combine r2_1_0 3 (Holds.combine h.h11 7 (Holds.combine h.h16 7 (Holds.zero x))))))))))) h.one rfl)
    (fun r42_4_0 r42_4_1 r42_4_2 r42_4_3 r42_4_4 =>
      Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r42_4_0 3 (Holds.combine h.h19 7 (Holds.combine r32_1_0 7 (Holds.combine r41_0_3 3 (Holds.combine h.h15 3 (Holds.combine r31_0_0 3 (Holds.combine h.h9 7 (Holds.combine r2_1_0 7 (Holds.combine h.h11 7 (Holds.zero x))))))))))) h.one rfl))
  (fun r41_1_0 r41_1_1 r41_1_2 r41_1_3 r41_1_4 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h17 3 (Holds.combine h.h19 3 (Holds.combine r33_2_0 3 (Holds.combine r41_1_0 3 (Holds.zero x)))))) h.one rfl)
  (fun r41_2_0 r41_2_1 r41_2_2 r41_2_3 r41_2_4 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h17 3 (Holds.combine h.h19 3 (Holds.combine r33_2_0 3 (Holds.combine r41_2_0 3 (Holds.combine h.h11 7 (Holds.zero x))))))) h.one rfl)
  (fun r41_3_0 r41_3_1 r41_3_2 r41_3_3 r41_3_4 =>
    split5 h.w10
    (fun r43_0_0 r43_0_1 r43_0_2 r43_0_3 r43_0_4 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h15 3 (Holds.combine r43_0_0 3 (Holds.combine r31_0_0 3 (Holds.zero x))))) h.one rfl)
    (fun r43_1_0 r43_1_1 r43_1_2 r43_1_3 r43_1_4 =>
      Holds.contradiction (Holds.combine h.h17 3 (Holds.combine r41_3_0 3 (Holds.combine r43_1_0 3 (Holds.combine h.h16 3 (Holds.zero x))))) h.one rfl)
    (fun r43_2_0 r43_2_1 r43_2_2 r43_2_3 r43_2_4 =>
      Holds.contradiction (Holds.combine h.h17 7 (Holds.combine h.h1 15 (Holds.combine r41_3_0 7 (Holds.combine h.h9 15 (Holds.combine r43_2_0 7 (Holds.combine h.h11 15 (Holds.combine h.h16 7 (Holds.zero x)))))))) h.one rfl)
    (fun r43_3_0 r43_3_1 r43_3_2 r43_3_3 r43_3_4 =>
      Holds.contradiction (Holds.combine h.h17 3 (Holds.combine h.h1 7 (Holds.combine r41_3_0 3 (Holds.combine r1_2_3 3 (Holds.combine h.h9 7 (Holds.combine r43_3_0 3 (Holds.combine h.h11 7 (Holds.combine h.h16 3 (Holds.zero x))))))))) h.one rfl)
    (fun r43_4_0 r43_4_1 r43_4_2 r43_4_3 r43_4_4 =>
      Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h15 3 (Holds.combine h.h19 7 (Holds.combine r32_1_0 7 (Holds.combine r43_4_0 3 (Holds.combine r2_1_1 3 (Holds.combine r31_0_0 3 (Holds.combine h.h9 7 (Holds.combine h.h11 7 (Holds.zero x)))))))))) h.one rfl))
  (fun r41_4_0 r41_4_1 r41_4_2 r41_4_3 r41_4_4 =>
    Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h15 3 (Holds.combine h.h19 7 (Holds.combine r32_1_0 7 (Holds.combine r41_4_0 3 (Holds.combine h.h9 7 (Holds.combine r2_1_0 3 (Holds.combine h.h11 7 (Holds.zero x))))))))) h.one rfl))

private theorem node32 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_2_0 : Holds x ⟨⟨105312291668557186697918027684999660314680011273452918314591322113,497323236409786642155382248153097941835842831561183506863750871471776116794590970773504,7⟩,true⟩)
    (r1_2_1 : Holds x ⟨⟨210624589614216108782516819204459515920469685290621811626480762881,994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,14⟩,true⟩)
    (r1_2_2 : Holds x ⟨⟨210624583337114373395836055369999320708588185061170174222726594561,994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,14⟩,true⟩)
    (r1_2_3 : Holds x ⟨⟨497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,14⟩,false⟩)
    (r1_2_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,14⟩,false⟩)
    (r2_1_0 : Holds x ⟨⟨29642774844752946028434172162224104432737861272934607535636859778674122693804033,1766847064778384329583671645162075226974544040192799048941120989685612544,7⟩,true⟩)
    (r2_1_1 : Holds x ⟨⟨29642776611600010806818501745521605197957122298949127552796258539411555154395137,29642776611600010806818501746269893991669054196008167904075558900178669604438017,14⟩,true⟩)
    (r2_1_2 : Holds x ⟨⟨59285549689505892056868344324822353262331688494398735246918092104214672274620417,3533694129556768659166969145927294488000558560209953725335375552484212737,14⟩,false⟩)
    (r2_1_3 : Holds x ⟨⟨59285549689505892056868344324822353284632433692929358388449088010380164118609921,3533694129556768659166969145904993742802027937068422729429210060640223233,14⟩,false⟩)
    (r2_1_4 : Holds x ⟨⟨59285551456352956835252673907745709608394238373353111946892677678954446680227841,1766847064778384329584045789581231938121604183509979139760635778078605313,14⟩,false⟩)
    (r31_0_0 : Holds x ⟨⟨29642774844753051340725840719410802328464799744836303289196542055137015498801153,6277101735386703064580987953830807956542994575695202484224,7⟩,true⟩)
    (r31_0_1 : Holds x ⟨⟨59285549689506102681451681438821604656929599489672606578397806476756900659593217,12554203470773406129161975907661615908363622668520742977537,14⟩,false⟩)
    (r31_0_2 : Holds x ⟨⟨59285549689506102681457958540556991359994180477626437386344904738366856538095617,6277101735386703064580987953830807961265361058564864475137,14⟩,false⟩) : False :=
  split3 h.w38
  (fun r32_0_0 r32_0_1 r32_0_2 =>
    split5 h.w10
  (fun r44_0_0 r44_0_1 r44_0_2 r44_0_3 r44_0_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h15 7 (Holds.combine r44_0_0 7 (Holds.combine r31_0_0 7 (Holds.zero x))))) h.one rfl)
  (fun r44_1_0 r44_1_1 r44_1_2 r44_1_3 r44_1_4 =>
    split5 h.w18
    (fun r45_0_0 r45_0_1 r45_0_2 r45_0_3 r45_0_4 =>
      Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r45_0_0 7 (Holds.combine r44_1_0 7 (Holds.combine r31_0_0 7 (Holds.combine r2_1_0 7 (Holds.combine h.h16 15 (Holds.zero x))))))) h.one rfl)
    (fun r45_1_0 r45_1_1 r45_1_2 r45_1_3 r45_1_4 =>
      split3 h.w4
      (fun r46_0_0 r46_0_1 r46_0_2 =>
        Holds.contradiction (Holds.combine h.h14 5 (Holds.combine h.h1 15 (Holds.combine h.h17 3 (Holds.combine h.h12 1 (Holds.combine h.h5 3 (Holds.combine r32_0_0 1 (Holds.combine r2_1_1 3 (Holds.combine r46_0_0 5 (Holds.combine h.h9 7 (Holds.combine r45_1_0 3 (Holds.combine h.h11 1 (Holds.zero x)))))))))))) h.one rfl)
      (fun r46_1_0 r46_1_1 r46_1_2 =>
        split3 h.w8
        (fun r49_0_0 r49_0_1 r49_0_2 =>
          split3 h.w36
          (fun r50_0_0 r50_0_1 r50_0_2 =>
            Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r49_0_0 31 (Holds.combine h.h17 15 (Holds.combine r1_2_0 15 (Holds.combine r50_0_0 15 (Holds.combine r32_0_0 31 (Holds.combine r2_1_1 15 (Holds.combine h.h9 31 (Holds.combine r45_1_0 15 (Holds.combine r46_1_0 15 (Holds.combine h.h16 47 (Holds.zero x)))))))))))) h.one rfl)
          (fun r50_1_0 r50_1_1 r50_1_2 =>
            Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r49_0_0 23 (Holds.combine h.h17 23 (Holds.combine r32_0_0 23 (Holds.combine r45_1_0 23 (Holds.combine r50_1_0 23 (Holds.combine h.h16 23 (Holds.zero x)))))))) h.one rfl)
          (fun r50_2_0 r50_2_1 r50_2_2 =>
            Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r49_0_0 31 (Holds.combine h.h17 15 (Holds.combine r1_2_0 15 (Holds.combine h.h12 15 (Holds.combine r50_2_0 31 (Holds.combine r2_1_1 7 (Holds.combine r31_0_0 7 (Holds.combine h.h9 15 (Holds.combine r45_1_0 15 (Holds.combine r46_1_0 23 (Holds.combine h.h16 55 (Holds.zero x))))))))))))) h.one rfl))
        (fun r49_1_0 r49_1_1 r49_1_2 =>
          split3 h.w34
          (fun r51_0_0 r51_0_1 r51_0_2 =>
            Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r51_0_0 15 (Holds.combine h.h17 15 (Holds.combine r1_2_0 15 (Holds.combine r2_1_1 15 (Holds.combine r31_0_0 31 (Holds.combine h.h9 31 (Holds.combine r45_1_0 15 (Holds.combine r49_1_0 15 (Holds.combine h.h16 31 (Holds.zero x))))))))))) h.one rfl)
          (fun r51_1_0 r51_1_1 r51_1_2 =>
            Holds.contradiction (Holds.combine h.h14 63 (Holds.combine h.h19 15 (Holds.combine h.h17 15 (Holds.combine r51_1_0 23 (Holds.combine h.h5 15 (Holds.combine r32_0_0 7 (Holds.combine r2_1_1 15 (Holds.combine r31_0_0 23 (Holds.combine h.h9 31 (Holds.combine r45_1_0 15 (Holds.combine r49_1_0 23 (Holds.zero x)))))))))))) h.one rfl)
          (fun r51_2_0 r51_2_1 r51_2_2 =>
            Holds.contradiction (Holds.combine h.h14 31 (Holds.combine h.h19 31 (Holds.combine h.h17 31 (Holds.combine r51_2_0 31 (Holds.combine r45_1_0 31 (Holds.zero x)))))) h.one rfl))
        (fun r49_2_0 r49_2_1 r49_2_2 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r49_2_0 7 (Holds.combine r1_2_0 7 (Holds.combine h.h5 15 (Holds.combine r32_0_0 7 (Holds.combine r2_1_1 7 (Holds.combine r31_0_0 15 (Holds.combine r46_1_0 7 (Holds.combine h.h16 31 (Holds.zero x)))))))))) h.one rfl))
      (fun r46_2_0 r46_2_1 r46_2_2 =>
        split3 h.w8
        (fun r47_0_0 r47_0_1 r47_0_2 =>
          Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine h.h17 3 (Holds.combine r46_2_0 3 (Holds.combine r47_0_0 3 (Holds.combine r2_1_1 3 (Holds.combine r31_0_0 3 (Holds.combine h.h9 7 (Holds.combine r45_1_0 3 (Holds.combine h.h16 7 (Holds.zero x))))))))))) h.one rfl)
        (fun r47_1_0 r47_1_1 r47_1_2 =>
          split3 h.w34
          (fun r48_0_0 r48_0_1 r48_0_2 =>
            Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r1_2_0 15 (Holds.combine h.h17 15 (Holds.combine r48_0_0 15 (Holds.combine r2_1_1 15 (Holds.combine r31_0_0 31 (Holds.combine h.h9 31 (Holds.combine r45_1_0 15 (Holds.combine r47_1_0 15 (Holds.combine h.h16 31 (Holds.zero x))))))))))) h.one rfl)
          (fun r48_1_0 r48_1_1 r48_1_2 =>
            Holds.contradiction (Holds.combine h.h14 43 (Holds.combine r1_2_0 3 (Holds.combine h.h17 11 (Holds.combine r46_2_1 3 (Holds.combine h.h5 7 (Holds.combine h.h19 15 (Holds.combine r2_1_1 11 (Holds.combine r31_0_0 15 (Holds.combine h.h9 23 (Holds.combine r45_1_0 11 (Holds.combine r47_1_0 19 (Holds.combine r48_1_0 11 (Holds.zero x))))))))))))) h.one rfl)
          (fun r48_2_0 r48_2_1 r48_2_2 =>
            Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h17 23 (Holds.combine h.h19 23 (Holds.combine r48_2_0 23 (Holds.combine r45_1_0 23 (Holds.zero x)))))) h.one rfl))
        (fun r47_2_0 r47_2_1 r47_2_2 =>
          Holds.contradiction (Holds.combine h.h1 7 (Holds.combine r46_2_0 3 (Holds.combine h.h5 7 (Holds.combine r2_1_1 7 (Holds.combine r31_0_0 11 (Holds.combine r47_2_0 7 (Holds.combine h.h16 19 (Holds.zero x)))))))) h.one rfl)))
    (fun r45_2_0 r45_2_1 r45_2_2 r45_2_3 r45_2_4 =>
      Holds.contradiction (Holds.combine r45_2_1 13 (Holds.combine h.h11 27 (Holds.zero x))) h.one rfl)
    (fun r45_3_0 r45_3_1 r45_3_2 r45_3_3 r45_3_4 =>
      Holds.contradiction (Holds.combine h.h17 7 (Holds.combine r44_1_0 7 (Holds.combine r45_3_0 7 (Holds.combine h.h16 7 (Holds.zero x))))) h.one rfl)
    (fun r45_4_0 r45_4_1 r45_4_2 r45_4_3 r45_4_4 =>
      Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r45_4_0 7 (Holds.combine r44_1_0 15 (Holds.combine r1_2_0 7 (Holds.combine h.h5 15 (Holds.combine r32_0_0 7 (Holds.combine r2_1_1 7 (Holds.combine r31_0_0 15 (Holds.combine r2_1_0 7 (Holds.combine h.h16 39 (Holds.zero x))))))))))) h.one rfl))
  (fun r44_2_0 r44_2_1 r44_2_2 r44_2_3 r44_2_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h20 7 (Holds.combine r44_2_0 7 (Holds.combine r44_2_1 7 (Holds.combine h.h9 15 (Holds.combine h.h11 15 (Holds.combine h.h16 7 (Holds.zero x)))))))) h.one rfl)
  (fun r44_3_0 r44_3_1 r44_3_2 r44_3_3 r44_3_4 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine r1_2_0 3 (Holds.combine r44_3_0 3 (Holds.combine r32_0_0 3 (Holds.combine r2_1_1 3 (Holds.combine r31_0_0 3 (Holds.combine h.h9 7 (Holds.combine h.h11 7 (Holds.combine h.h16 11 (Holds.zero x))))))))))) h.one rfl)
  (fun r44_4_0 r44_4_1 r44_4_2 r44_4_3 r44_4_4 =>
    Holds.contradiction (Holds.combine h.h14 27 (Holds.combine r44_4_0 11 (Holds.combine h.h19 15 (Holds.combine r1_2_0 19 (Holds.combine h.h5 7 (Holds.combine r32_0_0 3 (Holds.combine r2_1_1 7 (Holds.combine r31_0_0 11 (Holds.combine h.h9 15 (Holds.combine h.h11 15 (Holds.combine h.h16 19 (Holds.zero x)))))))))))) h.one rfl))
  (fun r32_1_0 r32_1_1 r32_1_2 =>
    node33 h r1_2_0 r1_2_1 r1_2_2 r1_2_3 r1_2_4 r2_1_0 r2_1_1 r2_1_2 r2_1_3 r2_1_4 r31_0_0 r31_0_1 r31_0_2 r32_1_0 r32_1_1 r32_1_2)
  (fun r32_2_0 r32_2_1 r32_2_2 =>
    split5 h.w18
  (fun r52_0_0 r52_0_1 r52_0_2 r52_0_3 r52_0_4 =>
    split5 h.w10
    (fun r53_0_0 r53_0_1 r53_0_2 r53_0_3 r53_0_4 =>
      Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r53_0_0 7 (Holds.combine r32_2_0 7 (Holds.combine h.h19 15 (Holds.combine r31_0_0 7 (Holds.combine r1_2_0 7 (Holds.combine h.h11 15 (Holds.combine h.h16 7 (Holds.zero x))))))))) h.one rfl)
    (fun r53_1_0 r53_1_1 r53_1_2 r53_1_3 r53_1_4 =>
      Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r53_1_0 15 (Holds.combine r52_0_0 15 (Holds.combine r31_0_0 15 (Holds.combine r2_1_0 15 (Holds.combine h.h16 31 (Holds.zero x))))))) h.one rfl)
    (fun r53_2_0 r53_2_1 r53_2_2 r53_2_3 r53_2_4 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 7 (Holds.combine h.h9 3 (Holds.combine r32_2_0 3 (Holds.combine r52_0_0 3 (Holds.combine h.h19 3 (Holds.combine r31_0_0 3 (Holds.combine r2_1_2 1 (Holds.combine r53_2_0 3 (Holds.combine h.h11 11 (Holds.combine h.h16 7 (Holds.zero x)))))))))))) h.one rfl)
    (fun r53_3_0 r53_3_1 r53_3_2 r53_3_3 r53_3_4 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 7 (Holds.combine h.h9 3 (Holds.combine r32_2_0 3 (Holds.combine r53_3_0 3 (Holds.combine r52_0_0 3 (Holds.combine h.h19 3 (Holds.combine r31_0_0 3 (Holds.combine r2_1_2 1 (Holds.combine r1_2_3 3 (Holds.combine h.h11 11 (Holds.combine h.h16 7 (Holds.zero x))))))))))))) h.one rfl)
    (fun r53_4_0 r53_4_1 r53_4_2 r53_4_3 r53_4_4 =>
      Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r53_4_0 7 (Holds.combine h.h9 7 (Holds.combine r32_2_0 7 (Holds.combine r52_0_0 7 (Holds.combine h.h19 23 (Holds.combine r31_0_0 7 (Holds.combine r2_1_2 3 (Holds.combine r1_2_0 15 (Holds.combine h.h11 23 (Holds.combine h.h16 15 (Holds.zero x)))))))))))) h.one rfl))
  (fun r52_1_0 r52_1_1 r52_1_2 r52_1_3 r52_1_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 15 (Holds.combine h.h17 7 (Holds.combine r32_2_0 7 (Holds.combine h.h5 7 (Holds.combine h.h6 7 (Holds.combine h.h19 7 (Holds.combine r52_1_0 7 (Holds.zero x))))))))) h.one rfl)
  (fun r52_2_0 r52_2_1 r52_2_2 r52_2_3 r52_2_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 15 (Holds.combine h.h17 7 (Holds.combine r32_2_0 7 (Holds.combine h.h5 7 (Holds.combine h.h6 7 (Holds.combine h.h19 7 (Holds.combine r52_2_0 7 (Holds.combine h.h11 15 (Holds.zero x)))))))))) h.one rfl)
  (fun r52_3_0 r52_3_1 r52_3_2 r52_3_3 r52_3_4 =>
    split5 h.w10
    (fun r54_0_0 r54_0_1 r54_0_2 r54_0_3 r54_0_4 =>
      Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r54_0_0 3 (Holds.combine r32_2_0 3 (Holds.combine h.h19 7 (Holds.combine r31_0_0 3 (Holds.combine r1_2_0 3 (Holds.combine h.h11 7 (Holds.combine h.h16 3 (Holds.zero x))))))))) h.one rfl)
    (fun r54_1_0 r54_1_1 r54_1_2 r54_1_3 r54_1_4 =>
      Holds.contradiction (Holds.combine h.h17 7 (Holds.combine r52_3_0 7 (Holds.combine r54_1_0 7 (Holds.combine h.h16 7 (Holds.zero x))))) h.one rfl)
    (fun r54_2_0 r54_2_1 r54_2_2 r54_2_3 r54_2_4 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine h.h6 3 (Holds.combine r32_2_0 3 (Holds.combine h.h5 3 (Holds.combine h.h19 3 (Holds.combine r54_2_0 3 (Holds.combine h.h11 7 (Holds.combine h.h16 3 (Holds.zero x)))))))))) h.one rfl)
    (fun r54_3_0 r54_3_1 r54_3_2 r54_3_3 r54_3_4 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h13 3 (Holds.combine h.h23 3 (Holds.combine r1_2_3 3 (Holds.combine r32_2_0 3 (Holds.combine h.h19 3 (Holds.combine r54_3_0 7 (Holds.combine h.h11 7 (Holds.combine h.h16 7 (Holds.zero x)))))))))) h.one rfl)
    (fun r54_4_0 r54_4_1 r54_4_2 r54_4_3 r54_4_4 =>
      Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r54_4_0 3 (Holds.combine r1_2_3 3 (Holds.combine r32_2_0 3 (Holds.combine h.h5 7 (Holds.combine h.h19 7 (Holds.combine r31_0_0 3 (Holds.combine r1_2_0 3 (Holds.combine h.h11 7 (Holds.combine h.h16 3 (Holds.zero x))))))))))) h.one rfl))
  (fun r52_4_0 r52_4_1 r52_4_2 r52_4_3 r52_4_4 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h9 3 (Holds.combine r52_4_0 3 (Holds.combine h.h19 3 (Holds.combine r2_1_2 1 (Holds.combine r1_2_0 3 (Holds.combine h.h11 3 (Holds.combine h.h16 3 (Holds.zero x))))))))) h.one rfl))

private theorem node31 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_2_0 : Holds x ⟨⟨105312291668557186697918027684999660314680011273452918314591322113,497323236409786642155382248153097941835842831561183506863750871471776116794590970773504,7⟩,true⟩)
    (r1_2_1 : Holds x ⟨⟨210624589614216108782516819204459515920469685290621811626480762881,994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,14⟩,true⟩)
    (r1_2_2 : Holds x ⟨⟨210624583337114373395836055369999320708588185061170174222726594561,994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,14⟩,true⟩)
    (r1_2_3 : Holds x ⟨⟨497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,14⟩,false⟩)
    (r1_2_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,14⟩,false⟩)
    (r2_1_0 : Holds x ⟨⟨29642774844752946028434172162224104432737861272934607535636859778674122693804033,1766847064778384329583671645162075226974544040192799048941120989685612544,7⟩,true⟩)
    (r2_1_1 : Holds x ⟨⟨29642776611600010806818501745521605197957122298949127552796258539411555154395137,29642776611600010806818501746269893991669054196008167904075558900178669604438017,14⟩,true⟩)
    (r2_1_2 : Holds x ⟨⟨59285549689505892056868344324822353262331688494398735246918092104214672274620417,3533694129556768659166969145927294488000558560209953725335375552484212737,14⟩,false⟩)
    (r2_1_3 : Holds x ⟨⟨59285549689505892056868344324822353284632433692929358388449088010380164118609921,3533694129556768659166969145904993742802027937068422729429210060640223233,14⟩,false⟩)
    (r2_1_4 : Holds x ⟨⟨59285551456352956835252673907745709608394238373353111946892677678954446680227841,1766847064778384329584045789581231938121604183509979139760635778078605313,14⟩,false⟩) : False :=
  split3 h.w12
  (fun r31_0_0 r31_0_1 r31_0_2 =>
    node32 h r1_2_0 r1_2_1 r1_2_2 r1_2_3 r1_2_4 r2_1_0 r2_1_1 r2_1_2 r2_1_3 r2_1_4 r31_0_0 r31_0_1 r31_0_2)
  (fun r31_1_0 r31_1_1 r31_1_2 =>
    Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r31_1_0 7 (Holds.combine h.h19 7 (Holds.combine r1_2_0 7 (Holds.combine h.h5 7 (Holds.combine h.h6 7 (Holds.zero x))))))) h.one rfl)
  (fun r31_2_0 r31_2_1 r31_2_2 =>
    Holds.contradiction (Holds.combine r31_2_0 7 (Holds.combine h.h17 7 (Holds.combine r2_1_0 7 (Holds.combine h.h16 7 (Holds.zero x))))) h.one rfl)

private theorem node72 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_2_0 : Holds x ⟨⟨105312291668557186697918027684999660314680011273452918314591322113,497323236409786642155382248153097941835842831561183506863750871471776116794590970773504,7⟩,true⟩)
    (r1_2_1 : Holds x ⟨⟨210624589614216108782516819204459515920469685290621811626480762881,994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,14⟩,true⟩)
    (r1_2_2 : Holds x ⟨⟨210624583337114373395836055369999320708588185061170174222726594561,994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,14⟩,true⟩)
    (r1_2_3 : Holds x ⟨⟨497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,14⟩,false⟩)
    (r1_2_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,14⟩,false⟩)
    (r2_2_0 : Holds x ⟨⟨1766847064778384329583297500765219261026014520017154676394254562798600193,29642774844752946028434172162598248829593827221464127711281232325540549580816384,7⟩,true⟩)
    (r2_2_1 : Holds x ⟨⟨3533694129556768659166969145927294488000558560209953725335375552484212737,59285549689505892056868344324822353262331688494398735246918092104214672274620417,14⟩,true⟩)
    (r2_2_2 : Holds x ⟨⟨3533694129556768659166595001530438522052029040034314075154991995259191297,59285549689505892056868344325196497659187654442928255422557742284598229499641857,14⟩,true⟩)
    (r2_2_3 : Holds x ⟨⟨29642776611600010806818501745895749617113833446009270869966904625960604223406081,29642776611600010806818501745895749572512343048948024586904912813629620535427073,14⟩,false⟩)
    (r2_2_4 : Holds x ⟨⟨29642778378447075585202831328819105940875638126433024428410494294534886785024001,29642774844752946028434172162972393248750538368524271028461323145055337973809153,14⟩,false⟩)
    (r68_0_0 : Holds x ⟨⟨29642774844753051340725840719410802328464799744836303289196542055137015498801153,6277101735386703064580987953830807956542994575695202484224,7⟩,true⟩)
    (r68_0_1 : Holds x ⟨⟨59285549689506102681451681438821604656929599489672606578397806476756900659593217,12554203470773406129161975907661615908363622668520742977537,14⟩,false⟩)
    (r68_0_2 : Holds x ⟨⟨59285549689506102681457958540556991359994180477626437386344904738366856538095617,6277101735386703064580987953830807961265361058564864475137,14⟩,false⟩)
    (r69_0_0 : Holds x ⟨⟨497323236409786642155382248146820840100456150797347717440463976893159497012533392310273,105312291668557560842359485140016023164581969001539129128091910144,7⟩,true⟩)
    (r69_0_1 : Holds x ⟨⟨994646472819573284310764496293641680200912323895440633411630323484551531011021834551297,210624583337115121684696669534833515626794239770541272301133889537,14⟩,false⟩)
    (r69_0_2 : Holds x ⟨⟨994646472819573284310869808585310237761754638779090252373390166057087996168239826599937,105312291668557560842381785885214553866951667234076115083141840897,14⟩,false⟩)
    (r70_1_0 : Holds x ⟨⟨1329227995784915872903807060297121793,29642774844753051340732117821146189009228635534259590183775158674919073077264384,7⟩,true⟩)
    (r70_1_1 : Holds x ⟨⟨29642774844753051340725840719410802328464802403292374087190802127088729620217857,29642774844753051340738394922881575689992471323682797850191261030363537128554497,14⟩,true⟩)
    (r70_1_2 : Holds x ⟨⟨6277101735386680763837118651282679494489523589117892362241,59285549689506102681457958540556991337693436608323889257887573633863148856410113,14⟩,false⟩)
    (r70_1_3 : Holds x ⟨⟨6277101735386680763838447879199236247848163058584628756481,59285549689506102681457958540556991337693435279095972701134214994393682120015873,14⟩,false⟩)
    (r70_1_4 : Holds x ⟨⟨29642774844753051340725840719410802328464802403292294859028287862751136093044737,29642774844753051340738394922881575689992471323682877078353775294701130655727617,14⟩,false⟩)
    (r71_0_0 : Holds x ⟨⟨29642774844752946028434172162224104410437116074403984394101141506025761187823617,1766847064778390606685032887423682352946135100326955655747340595269468160,7⟩,true⟩)
    (r71_0_1 : Holds x ⟨⟨59285549689505892056868344324448208820874233478035964573122878282341452317982721,3533694129556781213370065774847364704563042204868990716224391260596600833,14⟩,false⟩)
    (r71_0_2 : Holds x ⟨⟨59285551456352956835258951009481096244556583765715073330237343489102187702779905,1766847064778390606685032887423682354275363096111876251017630525211803649,14⟩,false⟩) : False :=
  split3 h.w25
  (fun r72_0_0 r72_0_1 r72_0_2 =>
    split3 h.w51
  (fun r73_0_0 r73_0_1 r73_0_2 =>
    split5 h.w53
    (fun r74_0_0 r74_0_1 r74_0_2 r74_0_3 r74_0_4 =>
      split3 h.w8
      (fun r75_0_0 r75_0_1 r75_0_2 =>
        Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r75_0_0 31 (Holds.combine r1_2_0 31 (Holds.combine r69_0_0 31 (Holds.combine r2_2_0 31 (Holds.combine h.h9 31 (Holds.combine h.h10 31 (Holds.combine h.h16 63 (Holds.zero x))))))))) h.one rfl)
      (fun r75_1_0 r75_1_1 r75_1_2 =>
        split3 h.w54
        (fun r76_0_0 r76_0_1 r76_0_2 =>
          Holds.contradiction (Holds.combine h.h14 143 (Holds.combine r71_0_0 47 (Holds.combine r74_0_0 47 (Holds.combine h.h13 47 (Holds.combine r1_2_0 95 (Holds.combine r76_0_0 47 (Holds.combine r75_1_0 47 (Holds.combine h.h9 47 (Holds.combine h.h10 47 (Holds.combine h.h16 95 (Holds.zero x))))))))))) h.one rfl)
        (fun r76_1_0 r76_1_1 r76_1_2 =>
          Holds.contradiction (Holds.combine h.h14 111 (Holds.combine r74_0_0 111 (Holds.combine h.h13 111 (Holds.combine r76_1_0 111 (Holds.zero x))))) h.one rfl)
        (fun r76_2_0 r76_2_1 r76_2_2 =>
          Holds.contradiction (Holds.combine h.h14 159 (Holds.combine r71_0_0 31 (Holds.combine r74_0_0 63 (Holds.combine h.h13 63 (Holds.combine r1_2_0 95 (Holds.combine h.h5 63 (Holds.combine r69_0_0 63 (Holds.combine r75_1_0 31 (Holds.combine r68_0_0 31 (Holds.combine r76_2_0 31 (Holds.combine r70_1_0 31 (Holds.combine h.h16 159 (Holds.zero x))))))))))))) h.one rfl))
      (fun r75_2_0 r75_2_1 r75_2_2 =>
        Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r71_0_0 31 (Holds.combine r74_0_0 15 (Holds.combine h.h13 15 (Holds.combine r1_2_0 47 (Holds.combine r72_0_1 15 (Holds.combine r69_0_0 31 (Holds.combine r2_2_0 15 (Holds.combine h.h10 31 (Holds.combine r75_2_0 15 (Holds.combine h.h16 63 (Holds.zero x)))))))))))) h.one rfl))
    (fun r74_1_0 r74_1_1 r74_1_2 r74_1_3 r74_1_4 =>
      Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r71_0_0 31 (Holds.combine r74_1_0 31 (Holds.combine r1_2_0 31 (Holds.combine h.h13 31 (Holds.combine r2_2_0 31 (Holds.combine h.h9 31 (Holds.combine h.h10 31 (Holds.combine h.h16 63 (Holds.zero x)))))))))) h.one rfl)
    (fun r74_2_0 r74_2_1 r74_2_2 r74_2_3 r74_2_4 =>
      Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r74_2_0 79 (Holds.combine h.h19 79 (Holds.combine r2_2_0 79 (Holds.combine h.h13 79 (Holds.zero x)))))) h.one rfl)
    (fun r74_3_0 r74_3_1 r74_3_2 r74_3_3 r74_3_4 =>
      Holds.contradiction (Holds.combine h.h14 95 (Holds.combine r73_0_0 31 (Holds.combine h.h19 31 (Holds.combine r1_2_0 31 (Holds.combine r74_3_0 31 (Holds.combine r2_2_0 31 (Holds.combine h.h9 31 (Holds.combine h.h10 31 (Holds.combine h.h16 31 (Holds.zero x)))))))))) h.one rfl)
    (fun r74_4_0 r74_4_1 r74_4_2 r74_4_3 r74_4_4 =>
      Holds.contradiction (Holds.combine h.h14 95 (Holds.combine r73_0_0 47 (Holds.combine r74_4_0 47 (Holds.combine r68_0_0 47 (Holds.combine r70_1_0 47 (Holds.combine h.h16 95 (Holds.zero x))))))) h.one rfl))
  (fun r73_1_0 r73_1_1 r73_1_2 =>
    split5 h.w26
    (fun r77_0_0 r77_0_1 r77_0_2 r77_0_3 r77_0_4 =>
      Holds.contradiction (Holds.combine h.h14 119 (Holds.combine r71_0_0 15 (Holds.combine h.h19 47 (Holds.combine r1_2_0 7 (Holds.combine h.h5 15 (Holds.combine r69_0_0 23 (Holds.combine r2_2_0 39 (Holds.combine r68_0_0 15 (Holds.combine r73_1_1 31 (Holds.combine r77_0_0 39 (Holds.zero x))))))))))) h.one rfl)
    (fun r77_1_0 r77_1_1 r77_1_2 r77_1_3 r77_1_4 =>
      split5 h.w41
      (fun r78_0_0 r78_0_1 r78_0_2 r78_0_3 r78_0_4 =>
        Holds.contradiction (Holds.combine h.h14 95 (Holds.combine r78_0_0 95 (Holds.combine r1_2_0 95 (Holds.combine h.h13 95 (Holds.zero x))))) h.one rfl)
      (fun r78_1_0 r78_1_1 r78_1_2 r78_1_3 r78_1_4 =>
        Holds.contradiction (Holds.combine h.h14 59 (Holds.combine r71_0_0 11 (Holds.combine r78_1_0 11 (Holds.combine r68_0_2 11 (Holds.combine r1_2_0 23 (Holds.combine h.h5 47 (Holds.combine r69_0_0 35 (Holds.combine r2_2_0 35 (Holds.combine r73_1_1 11 (Holds.combine h.h13 11 (Holds.combine h.h16 47 (Holds.zero x)))))))))))) h.one rfl)
      (fun r78_2_0 r78_2_1 r78_2_2 r78_2_3 r78_2_4 =>
        Holds.contradiction (Holds.combine h.h14 95 (Holds.combine r71_0_0 95 (Holds.combine r78_2_0 95 (Holds.combine h.h13 95 (Holds.combine r69_0_0 95 (Holds.combine r2_2_0 95 (Holds.combine h.h16 191 (Holds.zero x)))))))) h.one rfl)
      (fun r78_3_0 r78_3_1 r78_3_2 r78_3_3 r78_3_4 =>
        Holds.contradiction (Holds.combine h.h14 287 (Holds.combine r73_1_0 95 (Holds.combine h.h19 95 (Holds.combine r78_3_0 95 (Holds.combine r69_0_0 95 (Holds.combine r2_2_0 95 (Holds.combine h.h16 95 (Holds.zero x)))))))) h.one rfl)
      (fun r78_4_0 r78_4_1 r78_4_2 r78_4_3 r78_4_4 =>
        Holds.contradiction (Holds.combine h.h14 383 (Holds.combine r73_1_0 63 (Holds.combine h.h19 127 (Holds.combine r1_2_0 63 (Holds.combine h.h5 127 (Holds.combine r69_0_0 63 (Holds.combine r2_2_0 127 (Holds.combine r68_0_0 63 (Holds.combine r78_4_0 63 (Holds.combine r77_1_0 63 (Holds.combine h.h16 127 (Holds.zero x)))))))))))) h.one rfl))
    (fun r77_2_0 r77_2_1 r77_2_2 r77_2_3 r77_2_4 =>
      Holds.contradiction (Holds.combine h.h14 39 (Holds.combine r77_2_0 7 (Holds.combine h.h19 7 (Holds.combine r1_2_0 7 (Holds.combine h.h5 31 (Holds.combine r69_0_0 15 (Holds.combine r2_2_0 23 (Holds.combine r68_0_0 7 (Holds.combine r73_1_1 7 (Holds.combine h.h16 23 (Holds.zero x))))))))))) h.one rfl)
    (fun r77_3_0 r77_3_1 r77_3_2 r77_3_3 r77_3_4 =>
      Holds.contradiction (Holds.combine h.h14 71 (Holds.combine r77_3_0 7 (Holds.combine h.h19 23 (Holds.combine r1_2_0 23 (Holds.combine h.h5 47 (Holds.combine r69_0_0 31 (Holds.combine r2_2_0 39 (Holds.combine r68_0_0 7 (Holds.combine r73_1_1 15 (Holds.combine h.h16 39 (Holds.zero x))))))))))) h.one rfl)
    (fun r77_4_0 r77_4_1 r77_4_2 r77_4_3 r77_4_4 =>
      Holds.contradiction (Holds.combine h.h14 119 (Holds.combine h.h19 79 (Holds.combine r1_2_0 39 (Holds.combine h.h5 79 (Holds.combine r69_0_0 39 (Holds.combine r2_2_0 39 (Holds.combine r73_1_1 39 (Holds.combine r77_4_0 39 (Holds.zero x))))))))) h.one rfl))
  (fun r73_2_0 r73_2_1 r73_2_2 =>
    Holds.contradiction (Holds.combine h.h14 143 (Holds.combine r72_0_0 47 (Holds.combine h.h19 95 (Holds.combine r1_2_0 47 (Holds.combine r73_2_0 47 (Holds.combine r70_1_0 47 (Holds.combine h.h16 47 (Holds.zero x)))))))) h.one rfl))
  (fun r72_1_0 r72_1_1 r72_1_2 =>
    split3 h.w50
  (fun r79_0_0 r79_0_1 r79_0_2 =>
    Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r71_0_0 15 (Holds.combine r1_2_0 31 (Holds.combine r79_0_0 15 (Holds.combine r69_0_0 15 (Holds.combine r2_2_0 31 (Holds.combine r68_0_0 15 (Holds.combine h.h9 31 (Holds.combine h.h10 31 (Holds.combine h.h16 63 (Holds.zero x))))))))))) h.one rfl)
  (fun r79_1_0 r79_1_1 r79_1_2 =>
    Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r79_1_0 3 (Holds.combine r68_0_2 3 (Holds.combine r1_2_0 3 (Holds.combine h.h5 15 (Holds.combine r69_0_0 7 (Holds.combine r2_2_0 11 (Holds.combine r68_0_0 3 (Holds.combine h.h9 7 (Holds.combine r72_1_1 3 (Holds.combine h.h16 15 (Holds.zero x)))))))))))) h.one rfl)
  (fun r79_2_0 r79_2_1 r79_2_2 =>
    split3 h.w34
    (fun r80_0_0 r80_0_1 r80_0_2 =>
      Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r80_0_0 31 (Holds.combine r1_2_0 31 (Holds.combine h.h10 31 (Holds.combine r2_2_0 31 (Holds.combine r68_0_0 31 (Holds.combine h.h9 31 (Holds.combine h.h16 63 (Holds.zero x))))))))) h.one rfl)
    (fun r80_1_0 r80_1_1 r80_1_2 =>
      Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r71_0_0 3 (Holds.combine r68_0_2 11 (Holds.combine r80_1_0 23 (Holds.combine h.h5 47 (Holds.combine r69_0_0 27 (Holds.combine r2_2_0 39 (Holds.combine r68_0_0 11 (Holds.combine h.h9 31 (Holds.combine r79_2_0 3 (Holds.combine r72_1_1 15 (Holds.combine h.h16 47 (Holds.zero x))))))))))))) h.one rfl)
    (fun r80_2_0 r80_2_1 r80_2_2 =>
      split5 h.w53
      (fun r81_0_0 r81_0_1 r81_0_2 r81_0_3 r81_0_4 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r80_2_0 15 (Holds.combine r81_0_0 15 (Holds.combine h.h13 15 (Holds.combine r1_2_0 15 (Holds.combine h.h5 31 (Holds.combine r69_0_0 15 (Holds.combine r2_2_0 15 (Holds.combine r68_0_0 15 (Holds.combine r72_1_1 15 (Holds.combine h.h16 63 (Holds.zero x)))))))))))) h.one rfl)
      (fun r81_1_0 r81_1_1 r81_1_2 r81_1_3 r81_1_4 =>
        Holds.contradiction (Holds.combine h.h13 23 (Holds.combine r80_2_0 19 (Holds.combine r81_1_0 23 (Holds.combine r68_0_2 15 (Holds.combine r1_2_0 11 (Holds.combine h.h5 63 (Holds.combine r69_0_0 7 (Holds.combine r2_2_0 47 (Holds.combine r68_0_0 15 (Holds.combine h.h9 31 (Holds.combine r72_1_1 35 (Holds.combine h.h16 99 (Holds.zero x))))))))))))) h.one rfl)
      (fun r81_2_0 r81_2_1 r81_2_2 r81_2_3 r81_2_4 =>
        Holds.contradiction (Holds.combine h.h14 43 (Holds.combine r81_2_0 43 (Holds.combine r2_2_0 43 (Holds.combine h.h13 43 (Holds.combine h.h19 43 (Holds.zero x)))))) h.one rfl)
      (fun r81_3_0 r81_3_1 r81_3_2 r81_3_3 r81_3_4 =>
        split3 h.w51
        (fun r82_0_0 r82_0_1 r82_0_2 =>
          Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r68_0_2 15 (Holds.combine r1_2_0 15 (Holds.combine h.h5 31 (Holds.combine r69_0_0 15 (Holds.combine r2_2_0 31 (Holds.combine r82_0_0 15 (Holds.combine h.h9 31 (Holds.combine r81_3_0 15 (Holds.combine r72_1_1 15 (Holds.combine h.h16 47 (Holds.zero x)))))))))))) h.one rfl)
        (fun r82_1_0 r82_1_1 r82_1_2 =>
          Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r82_1_0 15 (Holds.combine r1_2_0 15 (Holds.combine h.h5 31 (Holds.combine r69_0_0 15 (Holds.combine r2_2_0 31 (Holds.combine h.h19 31 (Holds.combine r81_3_0 15 (Holds.combine h.h16 15 (Holds.zero x)))))))))) h.one rfl)
        (fun r82_2_0 r82_2_1 r82_2_2 =>
          Holds.contradiction (Holds.combine h.h14 127 (Holds.combine r72_1_0 31 (Holds.combine r68_0_0 31 (Holds.combine r1_2_0 63 (Holds.combine h.h5 63 (Holds.combine r69_0_0 31 (Holds.combine r2_2_0 63 (Holds.combine h.h19 63 (Holds.combine h.h9 63 (Holds.combine r82_2_0 31 (Holds.combine h.h16 127 (Holds.zero x)))))))))))) h.one rfl))
      (fun r81_4_0 r81_4_1 r81_4_2 r81_4_3 r81_4_4 =>
        split3 h.w51
        (fun r83_0_0 r83_0_1 r83_0_2 =>
          Holds.contradiction (Holds.combine h.h14 95 (Holds.combine r83_0_0 31 (Holds.combine r1_2_0 31 (Holds.combine h.h5 63 (Holds.combine r69_0_0 31 (Holds.combine r2_2_0 63 (Holds.combine r68_0_0 63 (Holds.combine h.h9 63 (Holds.combine r81_4_0 31 (Holds.combine r72_1_1 31 (Holds.combine h.h16 159 (Holds.zero x)))))))))))) h.one rfl)
        (fun r83_1_0 r83_1_1 r83_1_2 =>
          split5 h.w41
          (fun r84_0_0 r84_0_1 r84_0_2 r84_0_3 r84_0_4 =>
            Holds.contradiction (Holds.combine h.h14 95 (Holds.combine r84_0_0 15 (Holds.combine h.h19 15 (Holds.combine r1_2_0 47 (Holds.combine h.h5 63 (Holds.combine r69_0_0 31 (Holds.combine r2_2_0 47 (Holds.combine r68_0_0 31 (Holds.combine h.h9 31 (Holds.combine r81_4_0 15 (Holds.combine r72_1_1 15 (Holds.combine h.h16 95 (Holds.zero x))))))))))))) h.one rfl)
          (fun r84_1_0 r84_1_1 r84_1_2 r84_1_3 r84_1_4 =>
            Holds.contradiction (Holds.combine h.h14 95 (Holds.combine r1_2_0 47 (Holds.combine h.h5 95 (Holds.combine r69_0_0 47 (Holds.combine r2_2_0 47 (Holds.combine r68_0_0 47 (Holds.combine r81_4_0 47 (Holds.combine r84_1_0 47 (Holds.combine h.h16 143 (Holds.zero x)))))))))) h.one rfl)
          (fun r84_2_0 r84_2_1 r84_2_2 r84_2_3 r84_2_4 =>
            Holds.contradiction (Holds.combine h.h14 95 (Holds.combine r80_2_0 15 (Holds.combine r84_2_0 15 (Holds.combine h.h19 31 (Holds.combine r1_2_0 31 (Holds.combine h.h5 95 (Holds.combine r69_0_0 47 (Holds.combine r2_2_0 79 (Holds.combine r68_0_0 47 (Holds.combine h.h9 31 (Holds.combine r81_4_0 15 (Holds.combine r72_1_1 31 (Holds.combine h.h16 159 (Holds.zero x)))))))))))))) h.one rfl)
          (fun r84_3_0 r84_3_1 r84_3_2 r84_3_3 r84_3_4 =>
            Holds.contradiction (Holds.combine h.h14 287 (Holds.combine r83_1_0 95 (Holds.combine h.h19 95 (Holds.combine r84_3_0 95 (Holds.combine r69_0_0 95 (Holds.combine r2_2_0 95 (Holds.combine h.h16 95 (Holds.zero x)))))))) h.one rfl)
          (fun r84_4_0 r84_4_1 r84_4_2 r84_4_3 r84_4_4 =>
            Holds.contradiction (Holds.combine h.h14 95 (Holds.combine r84_4_0 7 (Holds.combine r83_1_0 15 (Holds.combine h.h19 23 (Holds.combine r1_2_0 23 (Holds.combine h.h5 63 (Holds.combine r69_0_0 31 (Holds.combine r2_2_0 55 (Holds.combine r68_0_0 31 (Holds.combine h.h9 15 (Holds.combine r81_4_0 7 (Holds.combine r72_1_1 15 (Holds.combine h.h16 79 (Holds.zero x)))))))))))))) h.one rfl))
        (fun r83_2_0 r83_2_1 r83_2_2 =>
          Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r72_1_0 15 (Holds.combine h.h19 31 (Holds.combine r1_2_0 31 (Holds.combine h.h5 31 (Holds.combine r69_0_0 15 (Holds.combine r2_2_0 31 (Holds.combine r68_0_0 15 (Holds.combine h.h9 31 (Holds.combine r83_2_0 15 (Holds.combine h.h16 63 (Holds.zero x)))))))))))) h.one rfl)))))
  (fun r72_2_0 r72_2_1 r72_2_2 =>
    Holds.contradiction (Holds.combine h.h14 63 (Holds.combine h.h2 31 (Holds.combine r1_2_0 31 (Holds.combine r72_2_0 31 (Holds.combine r69_0_0 31 (Holds.combine r2_2_0 31 (Holds.combine h.h16 63 (Holds.zero x)))))))) h.one rfl)

private theorem node71 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_2_0 : Holds x ⟨⟨105312291668557186697918027684999660314680011273452918314591322113,497323236409786642155382248153097941835842831561183506863750871471776116794590970773504,7⟩,true⟩)
    (r1_2_1 : Holds x ⟨⟨210624589614216108782516819204459515920469685290621811626480762881,994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,14⟩,true⟩)
    (r1_2_2 : Holds x ⟨⟨210624583337114373395836055369999320708588185061170174222726594561,994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,14⟩,true⟩)
    (r1_2_3 : Holds x ⟨⟨497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,14⟩,false⟩)
    (r1_2_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,14⟩,false⟩)
    (r2_2_0 : Holds x ⟨⟨1766847064778384329583297500765219261026014520017154676394254562798600193,29642774844752946028434172162598248829593827221464127711281232325540549580816384,7⟩,true⟩)
    (r2_2_1 : Holds x ⟨⟨3533694129556768659166969145927294488000558560209953725335375552484212737,59285549689505892056868344324822353262331688494398735246918092104214672274620417,14⟩,true⟩)
    (r2_2_2 : Holds x ⟨⟨3533694129556768659166595001530438522052029040034314075154991995259191297,59285549689505892056868344325196497659187654442928255422557742284598229499641857,14⟩,true⟩)
    (r2_2_3 : Holds x ⟨⟨29642776611600010806818501745895749617113833446009270869966904625960604223406081,29642776611600010806818501745895749572512343048948024586904912813629620535427073,14⟩,false⟩)
    (r2_2_4 : Holds x ⟨⟨29642778378447075585202831328819105940875638126433024428410494294534886785024001,29642774844752946028434172162972393248750538368524271028461323145055337973809153,14⟩,false⟩)
    (r68_0_0 : Holds x ⟨⟨29642774844753051340725840719410802328464799744836303289196542055137015498801153,6277101735386703064580987953830807956542994575695202484224,7⟩,true⟩)
    (r68_0_1 : Holds x ⟨⟨59285549689506102681451681438821604656929599489672606578397806476756900659593217,12554203470773406129161975907661615908363622668520742977537,14⟩,false⟩)
    (r68_0_2 : Holds x ⟨⟨59285549689506102681457958540556991359994180477626437386344904738366856538095617,6277101735386703064580987953830807961265361058564864475137,14⟩,false⟩)
    (r69_0_0 : Holds x ⟨⟨497323236409786642155382248146820840100456150797347717440463976893159497012533392310273,105312291668557560842359485140016023164581969001539129128091910144,7⟩,true⟩)
    (r69_0_1 : Holds x ⟨⟨994646472819573284310764496293641680200912323895440633411630323484551531011021834551297,210624583337115121684696669534833515626794239770541272301133889537,14⟩,false⟩)
    (r69_0_2 : Holds x ⟨⟨994646472819573284310869808585310237761754638779090252373390166057087996168239826599937,105312291668557560842381785885214553866951667234076115083141840897,14⟩,false⟩)
    (r70_1_0 : Holds x ⟨⟨1329227995784915872903807060297121793,29642774844753051340732117821146189009228635534259590183775158674919073077264384,7⟩,true⟩)
    (r70_1_1 : Holds x ⟨⟨29642774844753051340725840719410802328464802403292374087190802127088729620217857,29642774844753051340738394922881575689992471323682797850191261030363537128554497,14⟩,true⟩)
    (r70_1_2 : Holds x ⟨⟨6277101735386680763837118651282679494489523589117892362241,59285549689506102681457958540556991337693436608323889257887573633863148856410113,14⟩,false⟩)
    (r70_1_3 : Holds x ⟨⟨6277101735386680763838447879199236247848163058584628756481,59285549689506102681457958540556991337693435279095972701134214994393682120015873,14⟩,false⟩)
    (r70_1_4 : Holds x ⟨⟨29642774844753051340725840719410802328464802403292294859028287862751136093044737,29642774844753051340738394922881575689992471323682877078353775294701130655727617,14⟩,false⟩) : False :=
  split3 h.w24
  (fun r71_0_0 r71_0_1 r71_0_2 =>
    node72 h r1_2_0 r1_2_1 r1_2_2 r1_2_3 r1_2_4 r2_2_0 r2_2_1 r2_2_2 r2_2_3 r2_2_4 r68_0_0 r68_0_1 r68_0_2 r69_0_0 r69_0_1 r69_0_2 r70_1_0 r70_1_1 r70_1_2 r70_1_3 r70_1_4 r71_0_0 r71_0_1 r71_0_2)
  (fun r71_1_0 r71_1_1 r71_1_2 =>
    Holds.contradiction (Holds.combine h.h14 47 (Holds.combine h.h19 23 (Holds.combine r1_2_0 23 (Holds.combine h.h9 23 (Holds.combine h.h10 23 (Holds.combine r71_1_0 23 (Holds.zero x))))))) h.one rfl)
  (fun r71_2_0 r71_2_1 r71_2_2 =>
    Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h1 15 (Holds.combine r1_2_0 7 (Holds.combine h.h5 15 (Holds.combine r69_0_0 7 (Holds.combine r2_2_0 7 (Holds.combine h.h9 15 (Holds.combine r68_0_2 7 (Holds.combine r71_2_0 7 (Holds.combine h.h16 15 (Holds.zero x))))))))))) h.one rfl)

private theorem node70 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_2_0 : Holds x ⟨⟨105312291668557186697918027684999660314680011273452918314591322113,497323236409786642155382248153097941835842831561183506863750871471776116794590970773504,7⟩,true⟩)
    (r1_2_1 : Holds x ⟨⟨210624589614216108782516819204459515920469685290621811626480762881,994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,14⟩,true⟩)
    (r1_2_2 : Holds x ⟨⟨210624583337114373395836055369999320708588185061170174222726594561,994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,14⟩,true⟩)
    (r1_2_3 : Holds x ⟨⟨497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,14⟩,false⟩)
    (r1_2_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,14⟩,false⟩)
    (r2_2_0 : Holds x ⟨⟨1766847064778384329583297500765219261026014520017154676394254562798600193,29642774844752946028434172162598248829593827221464127711281232325540549580816384,7⟩,true⟩)
    (r2_2_1 : Holds x ⟨⟨3533694129556768659166969145927294488000558560209953725335375552484212737,59285549689505892056868344324822353262331688494398735246918092104214672274620417,14⟩,true⟩)
    (r2_2_2 : Holds x ⟨⟨3533694129556768659166595001530438522052029040034314075154991995259191297,59285549689505892056868344325196497659187654442928255422557742284598229499641857,14⟩,true⟩)
    (r2_2_3 : Holds x ⟨⟨29642776611600010806818501745895749617113833446009270869966904625960604223406081,29642776611600010806818501745895749572512343048948024586904912813629620535427073,14⟩,false⟩)
    (r2_2_4 : Holds x ⟨⟨29642778378447075585202831328819105940875638126433024428410494294534886785024001,29642774844752946028434172162972393248750538368524271028461323145055337973809153,14⟩,false⟩)
    (r68_0_0 : Holds x ⟨⟨29642774844753051340725840719410802328464799744836303289196542055137015498801153,6277101735386703064580987953830807956542994575695202484224,7⟩,true⟩)
    (r68_0_1 : Holds x ⟨⟨59285549689506102681451681438821604656929599489672606578397806476756900659593217,12554203470773406129161975907661615908363622668520742977537,14⟩,false⟩)
    (r68_0_2 : Holds x ⟨⟨59285549689506102681457958540556991359994180477626437386344904738366856538095617,6277101735386703064580987953830807961265361058564864475137,14⟩,false⟩)
    (r69_0_0 : Holds x ⟨⟨497323236409786642155382248146820840100456150797347717440463976893159497012533392310273,105312291668557560842359485140016023164581969001539129128091910144,7⟩,true⟩)
    (r69_0_1 : Holds x ⟨⟨994646472819573284310764496293641680200912323895440633411630323484551531011021834551297,210624583337115121684696669534833515626794239770541272301133889537,14⟩,false⟩)
    (r69_0_2 : Holds x ⟨⟨994646472819573284310869808585310237761754638779090252373390166057087996168239826599937,105312291668557560842381785885214553866951667234076115083141840897,14⟩,false⟩) : False :=
  split5 h.w10
  (fun r70_0_0 r70_0_1 r70_0_2 r70_0_3 r70_0_4 =>
    Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r70_0_0 7 (Holds.combine h.h19 7 (Holds.combine r1_2_0 7 (Holds.combine r2_2_0 7 (Holds.combine r68_0_0 7 (Holds.combine h.h9 7 (Holds.combine h.h10 7 (Holds.combine h.h16 7 (Holds.zero x)))))))))) h.one rfl)
  (fun r70_1_0 r70_1_1 r70_1_2 r70_1_3 r70_1_4 =>
    node71 h r1_2_0 r1_2_1 r1_2_2 r1_2_3 r1_2_4 r2_2_0 r2_2_1 r2_2_2 r2_2_3 r2_2_4 r68_0_0 r68_0_1 r68_0_2 r69_0_0 r69_0_1 r69_0_2 r70_1_0 r70_1_1 r70_1_2 r70_1_3 r70_1_4)
  (fun r70_2_0 r70_2_1 r70_2_2 r70_2_3 r70_2_4 =>
    Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h1 7 (Holds.combine r70_2_0 3 (Holds.combine r1_2_0 3 (Holds.combine h.h5 7 (Holds.combine r69_0_0 3 (Holds.combine r2_2_0 7 (Holds.combine r68_0_0 3 (Holds.combine h.h9 7 (Holds.combine h.h10 7 (Holds.combine h.h16 11 (Holds.zero x)))))))))))) h.one rfl)
  (fun r70_3_0 r70_3_1 r70_3_2 r70_3_3 r70_3_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r70_3_0 7 (Holds.combine r1_2_0 7 (Holds.combine r69_0_0 7 (Holds.combine r2_2_0 7 (Holds.combine h.h9 7 (Holds.combine h.h10 7 (Holds.combine h.h16 15 (Holds.zero x))))))))) h.one rfl)
  (fun r70_4_0 r70_4_1 r70_4_2 r70_4_3 r70_4_4 =>
    Holds.contradiction (Holds.combine h.h14 39 (Holds.combine r70_4_0 7 (Holds.combine h.h19 15 (Holds.combine r1_2_0 23 (Holds.combine h.h5 15 (Holds.combine r69_0_0 7 (Holds.combine r2_2_0 15 (Holds.combine r68_0_0 7 (Holds.combine h.h9 15 (Holds.combine h.h10 15 (Holds.combine h.h16 23 (Holds.zero x)))))))))))) h.one rfl)

private theorem node69 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_2_0 : Holds x ⟨⟨105312291668557186697918027684999660314680011273452918314591322113,497323236409786642155382248153097941835842831561183506863750871471776116794590970773504,7⟩,true⟩)
    (r1_2_1 : Holds x ⟨⟨210624589614216108782516819204459515920469685290621811626480762881,994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,14⟩,true⟩)
    (r1_2_2 : Holds x ⟨⟨210624583337114373395836055369999320708588185061170174222726594561,994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,14⟩,true⟩)
    (r1_2_3 : Holds x ⟨⟨497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,14⟩,false⟩)
    (r1_2_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,14⟩,false⟩)
    (r2_2_0 : Holds x ⟨⟨1766847064778384329583297500765219261026014520017154676394254562798600193,29642774844752946028434172162598248829593827221464127711281232325540549580816384,7⟩,true⟩)
    (r2_2_1 : Holds x ⟨⟨3533694129556768659166969145927294488000558560209953725335375552484212737,59285549689505892056868344324822353262331688494398735246918092104214672274620417,14⟩,true⟩)
    (r2_2_2 : Holds x ⟨⟨3533694129556768659166595001530438522052029040034314075154991995259191297,59285549689505892056868344325196497659187654442928255422557742284598229499641857,14⟩,true⟩)
    (r2_2_3 : Holds x ⟨⟨29642776611600010806818501745895749617113833446009270869966904625960604223406081,29642776611600010806818501745895749572512343048948024586904912813629620535427073,14⟩,false⟩)
    (r2_2_4 : Holds x ⟨⟨29642778378447075585202831328819105940875638126433024428410494294534886785024001,29642774844752946028434172162972393248750538368524271028461323145055337973809153,14⟩,false⟩)
    (r68_0_0 : Holds x ⟨⟨29642774844753051340725840719410802328464799744836303289196542055137015498801153,6277101735386703064580987953830807956542994575695202484224,7⟩,true⟩)
    (r68_0_1 : Holds x ⟨⟨59285549689506102681451681438821604656929599489672606578397806476756900659593217,12554203470773406129161975907661615908363622668520742977537,14⟩,false⟩)
    (r68_0_2 : Holds x ⟨⟨59285549689506102681457958540556991359994180477626437386344904738366856538095617,6277101735386703064580987953830807961265361058564864475137,14⟩,false⟩) : False :=
  split3 h.w38
  (fun r69_0_0 r69_0_1 r69_0_2 =>
    node70 h r1_2_0 r1_2_1 r1_2_2 r1_2_3 r1_2_4 r2_2_0 r2_2_1 r2_2_2 r2_2_3 r2_2_4 r68_0_0 r68_0_1 r68_0_2 r69_0_0 r69_0_1 r69_0_2)
  (fun r69_1_0 r69_1_1 r69_1_2 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h19 3 (Holds.combine r69_1_0 3 (Holds.combine r2_2_0 3 (Holds.combine h.h9 3 (Holds.combine h.h10 3 (Holds.zero x))))))) h.one rfl)
  (fun r69_2_0 r69_2_1 r69_2_2 =>
    split5 h.w10
  (fun r85_0_0 r85_0_1 r85_0_2 r85_0_3 r85_0_4 =>
    Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r1_2_0 3 (Holds.combine r69_2_0 3 (Holds.combine r85_0_0 3 (Holds.combine h.h19 7 (Holds.combine r68_0_0 3 (Holds.combine h.h10 7 (Holds.combine r2_2_1 3 (Holds.combine h.h16 3 (Holds.zero x)))))))))) h.one rfl)
  (fun r85_1_0 r85_1_1 r85_1_2 r85_1_3 r85_1_4 =>
    split5 h.w18
    (fun r86_0_0 r86_0_1 r86_0_2 r86_0_3 r86_0_4 =>
      split5 h.w26
      (fun r87_0_0 r87_0_1 r87_0_2 r87_0_3 r87_0_4 =>
        Holds.contradiction (Holds.combine h.h14 55 (Holds.combine h.h1 15 (Holds.combine r1_2_0 7 (Holds.combine r69_2_0 15 (Holds.combine r87_0_0 23 (Holds.combine h.h19 23 (Holds.combine r68_0_0 23 (Holds.combine r85_1_0 15 (Holds.combine h.h10 31 (Holds.combine r2_2_0 7 (Holds.combine h.h16 23 (Holds.zero x)))))))))))) h.one rfl)
      (fun r87_1_0 r87_1_1 r87_1_2 r87_1_3 r87_1_4 =>
        Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r69_2_0 31 (Holds.combine r86_0_0 31 (Holds.combine h.h19 31 (Holds.combine r68_0_0 31 (Holds.combine r87_1_0 31 (Holds.combine h.h16 63 (Holds.zero x)))))))) h.one rfl)
      (fun r87_2_0 r87_2_1 r87_2_2 r87_2_3 r87_2_4 =>
        Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r87_2_0 15 (Holds.combine r69_2_0 15 (Holds.combine r86_0_0 31 (Holds.combine h.h19 15 (Holds.combine r68_0_0 31 (Holds.combine r85_1_0 15 (Holds.combine h.h10 31 (Holds.combine r2_2_0 15 (Holds.combine h.h16 63 (Holds.zero x))))))))))) h.one rfl)
      (fun r87_3_0 r87_3_1 r87_3_2 r87_3_3 r87_3_4 =>
        Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r1_2_3 15 (Holds.combine r69_2_0 15 (Holds.combine r87_3_0 15 (Holds.combine r86_0_0 31 (Holds.combine h.h19 15 (Holds.combine r68_0_0 31 (Holds.combine r85_1_0 15 (Holds.combine h.h10 31 (Holds.combine r2_2_0 15 (Holds.combine h.h16 63 (Holds.zero x)))))))))))) h.one rfl)
      (fun r87_4_0 r87_4_1 r87_4_2 r87_4_3 r87_4_4 =>
        Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r87_4_0 15 (Holds.combine r1_2_0 15 (Holds.combine r69_2_0 15 (Holds.combine r86_0_0 15 (Holds.combine h.h19 31 (Holds.combine r68_0_0 15 (Holds.combine r85_1_0 15 (Holds.combine h.h10 31 (Holds.combine h.h16 31 (Holds.zero x))))))))))) h.one rfl))
    (fun r86_1_0 r86_1_1 r86_1_2 r86_1_3 r86_1_4 =>
      Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h1 7 (Holds.combine r1_2_3 3 (Holds.combine r69_2_0 3 (Holds.combine h.h5 11 (Holds.combine h.h6 3 (Holds.combine h.h19 3 (Holds.combine r68_0_0 3 (Holds.combine r86_1_0 3 (Holds.combine r2_2_0 3 (Holds.combine h.h16 3 (Holds.zero x)))))))))))) h.one rfl)
    (fun r86_2_0 r86_2_1 r86_2_2 r86_2_3 r86_2_4 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine r2_2_0 3 (Holds.combine h.h5 3 (Holds.combine h.h6 3 (Holds.combine r86_2_0 3 (Holds.zero x)))))) h.one rfl)
    (fun r86_3_0 r86_3_1 r86_3_2 r86_3_3 r86_3_4 =>
      Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r1_2_0 3 (Holds.combine r1_2_3 3 (Holds.combine r69_2_0 3 (Holds.combine h.h5 7 (Holds.combine r86_3_0 7 (Holds.combine h.h19 7 (Holds.combine r68_0_0 3 (Holds.combine r85_1_0 3 (Holds.combine h.h10 7 (Holds.combine r2_2_1 7 (Holds.combine h.h16 11 (Holds.zero x))))))))))))) h.one rfl)
    (fun r86_4_0 r86_4_1 r86_4_2 r86_4_3 r86_4_4 =>
      Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r1_2_0 3 (Holds.combine r1_2_3 3 (Holds.combine r69_2_0 3 (Holds.combine h.h5 7 (Holds.combine r86_4_0 7 (Holds.combine h.h19 7 (Holds.combine r68_0_0 3 (Holds.combine r85_1_0 3 (Holds.combine h.h10 7 (Holds.combine h.h16 11 (Holds.zero x)))))))))))) h.one rfl))
  (fun r85_2_0 r85_2_1 r85_2_2 r85_2_3 r85_2_4 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine r85_2_0 3 (Holds.combine r69_2_0 3 (Holds.combine h.h5 3 (Holds.combine h.h6 3 (Holds.combine h.h19 3 (Holds.combine h.h10 7 (Holds.combine r2_2_1 3 (Holds.combine h.h16 3 (Holds.zero x))))))))))) h.one rfl)
  (fun r85_3_0 r85_3_1 r85_3_2 r85_3_3 r85_3_4 =>
    Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 3 (Holds.combine r1_2_3 1 (Holds.combine r69_2_0 1 (Holds.combine h.h5 1 (Holds.combine h.h6 1 (Holds.combine h.h19 1 (Holds.combine r85_3_0 1 (Holds.combine h.h10 3 (Holds.combine r2_2_1 1 (Holds.combine h.h16 1 (Holds.zero x)))))))))))) h.one rfl)
  (fun r85_4_0 r85_4_1 r85_4_2 r85_4_3 r85_4_4 =>
    Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r1_2_0 3 (Holds.combine r1_2_3 3 (Holds.combine r69_2_0 3 (Holds.combine h.h5 7 (Holds.combine r85_4_0 3 (Holds.combine h.h19 7 (Holds.combine r68_0_0 3 (Holds.combine h.h10 7 (Holds.combine r2_2_1 3 (Holds.combine h.h16 3 (Holds.zero x)))))))))))) h.one rfl))

private theorem node110 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_2_0 : Holds x ⟨⟨105312291668557186697918027684999660314680011273452918314591322113,497323236409786642155382248153097941835842831561183506863750871471776116794590970773504,7⟩,true⟩)
    (r1_2_1 : Holds x ⟨⟨210624589614216108782516819204459515920469685290621811626480762881,994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,14⟩,true⟩)
    (r1_2_2 : Holds x ⟨⟨210624583337114373395836055369999320708588185061170174222726594561,994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,14⟩,true⟩)
    (r1_2_3 : Holds x ⟨⟨497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,14⟩,false⟩)
    (r1_2_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,14⟩,false⟩)
    (r2_2_0 : Holds x ⟨⟨1766847064778384329583297500765219261026014520017154676394254562798600193,29642774844752946028434172162598248829593827221464127711281232325540549580816384,7⟩,true⟩)
    (r2_2_1 : Holds x ⟨⟨3533694129556768659166969145927294488000558560209953725335375552484212737,59285549689505892056868344324822353262331688494398735246918092104214672274620417,14⟩,true⟩)
    (r2_2_2 : Holds x ⟨⟨3533694129556768659166595001530438522052029040034314075154991995259191297,59285549689505892056868344325196497659187654442928255422557742284598229499641857,14⟩,true⟩)
    (r2_2_3 : Holds x ⟨⟨29642776611600010806818501745895749617113833446009270869966904625960604223406081,29642776611600010806818501745895749572512343048948024586904912813629620535427073,14⟩,false⟩)
    (r2_2_4 : Holds x ⟨⟨29642778378447075585202831328819105940875638126433024428410494294534886785024001,29642774844752946028434172162972393248750538368524271028461323145055337973809153,14⟩,false⟩)
    (r68_2_0 : Holds x ⟨⟨4722366482869661990913,29642774844753051340732117821146189031529380732790134097148362683229841039294464,7⟩,true⟩)
    (r68_2_1 : Holds x ⟨⟨29642774844753051340725840719410802328464799744836303289205986788102754822782977,29642774844753051340738394922881575734593961720743964905100183311322666579787777,14⟩,true⟩)
    (r68_2_2 : Holds x ⟨⟨6277101735386703064580987953830807961265361058564864475137,59285549689506102681457958540556991359994180477626437386344904738366856538095617,14⟩,true⟩)
    (r88_0_0 : Holds x ⟨⟨29642774844752946028434172162224104410437116074403984394101141506025761187823617,1766847064778390606685032887423682352946135100326955655747340595269468160,7⟩,true⟩)
    (r88_0_1 : Holds x ⟨⟨59285549689505892056868344324448208820874233478035964573122878282341452317982721,3533694129556781213370065774847364704563042204868990716224391260596600833,14⟩,false⟩)
    (r88_0_2 : Holds x ⟨⟨59285551456352956835258951009481096244556583765715073330237343489102187702779905,1766847064778390606685032887423682354275363096111876251017630525211803649,14⟩,false⟩)
    (r89_2_0 : Holds x ⟨⟨79228162514264337593543950337,497323236409788409002447026531150423772101312872576021212499954603358975457713696276480,7⟩,true⟩)
    (r89_2_1 : Holds x ⟨⟨497323236409788409002447026531150423397956893715863544924519308837146147293921772830721,497323236409788409002447026531150424146245732029288497500639056694600332296692707622913,14⟩,true⟩)
    (r89_2_2 : Holds x ⟨⟨374144419156712476288297558416269885514166099247105,994646472819576818004894053062300847170058206588439566136860807115476594076448381206529,14⟩,true⟩)
    (r100_3_0 : Holds x ⟨⟨105312291668557186697918027683670432318895095400549392729287688193,497323236409786642155382248153097941835842831561184836091667428229857122746927335604224,7⟩,true⟩)
    (r100_3_1 : Holds x ⟨⟨497323236409786642155487560444766499022540749588867177295990538404662402131201674444801,497323236409786642155487560444766499022540749588869835751982108245852942148111572140033,14⟩,true⟩)
    (r100_3_2 : Holds x ⟨⟨210624589614216108782516819203130287845456606903454229922609889281,994646472819573284310764496299918781936298982358533882760127190043611890049390636695553,14⟩,true⟩)
    (r100_3_3 : Holds x ⟨⟨210624583337114373395836055368670092633575111396369075388500934657,994646472819573284310764496306195883671685663122368342955339071539118975203924745650177,14⟩,true⟩)
    (r100_3_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852716387533097552004555865806446899757057,497323236409786642155382248159375043571229512325020625514875094645959478472866346827777,14⟩,false⟩)
    (r101_2_0 : Holds x ⟨⟨22300745198530702369698232536985955049930753,497323236409786642155487560438489397661298487981742534932926189163928499155706434289664,7⟩,true⟩)
    (r101_2_1 : Holds x ⟨⟨497323236409786642155382248146820840100456195398838114501868716289624570984443492171777,497323236409786642155592872730157955222140825166137352425388401434697501298879476269057,14⟩,true⟩)
    (r101_2_2 : Holds x ⟨⟨105312291668557560842381785885214553866951667234076115083141840897,994646472819573284310869808585310237761754638779090252373390166057087996168239826599937,14⟩,true⟩) : False :=
  split3 h.w25
  (fun r110_0_0 r110_0_1 r110_0_2 =>
    split5 h.w22
  (fun r111_0_0 r111_0_1 r111_0_2 r111_0_3 r111_0_4 =>
    split5 h.w53
    (fun r112_0_0 r112_0_1 r112_0_2 r112_0_3 r112_0_4 =>
      Holds.contradiction (Holds.combine h.h14 159 (Holds.combine r89_2_0 31 (Holds.combine r112_0_0 31 (Holds.combine h.h19 127 (Holds.combine r1_2_0 63 (Holds.combine r111_0_0 31 (Holds.combine r2_2_0 31 (Holds.combine r100_3_0 31 (Holds.combine r101_2_0 31 (Holds.combine h.h10 63 (Holds.combine r68_2_0 63 (Holds.combine h.h16 159 (Holds.zero x))))))))))))) h.one rfl)
    (fun r112_1_0 r112_1_1 r112_1_2 r112_1_3 r112_1_4 =>
      Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r112_1_0 31 (Holds.combine h.h19 63 (Holds.combine r1_2_0 31 (Holds.combine r2_2_0 31 (Holds.combine r100_3_0 31 (Holds.combine r101_2_0 31 (Holds.combine h.h10 63 (Holds.combine r68_2_0 31 (Holds.combine h.h16 95 (Holds.zero x))))))))))) h.one rfl)
    (fun r112_2_0 r112_2_1 r112_2_2 r112_2_3 r112_2_4 =>
      Holds.contradiction (Holds.combine h.h14 159 (Holds.combine r112_2_0 31 (Holds.combine h.h19 127 (Holds.combine r1_2_0 31 (Holds.combine r111_0_0 31 (Holds.combine r2_2_0 63 (Holds.combine r100_3_0 31 (Holds.combine r101_2_0 31 (Holds.combine h.h10 63 (Holds.combine r68_2_0 31 (Holds.combine h.h16 95 (Holds.zero x)))))))))))) h.one rfl)
    (fun r112_3_0 r112_3_1 r112_3_2 r112_3_3 r112_3_4 =>
      split5 h.w18
      (fun r113_0_0 r113_0_1 r113_0_2 r113_0_3 r113_0_4 =>
        Holds.contradiction (Holds.combine h.h14 287 (Holds.combine r110_0_0 63 (Holds.combine h.h19 191 (Holds.combine r1_2_0 95 (Holds.combine r112_3_0 63 (Holds.combine r2_2_0 31 (Holds.combine r113_0_0 31 (Holds.combine r101_2_0 31 (Holds.combine h.h10 63 (Holds.combine r68_2_2 31 (Holds.combine h.h16 31 (Holds.zero x)))))))))))) h.one rfl)
      (fun r113_1_0 r113_1_1 r113_1_2 r113_1_3 r113_1_4 =>
        Holds.contradiction (Holds.combine h.h14 287 (Holds.combine r89_2_0 15 (Holds.combine r110_0_0 47 (Holds.combine h.h19 191 (Holds.combine r1_2_0 79 (Holds.combine r111_0_0 31 (Holds.combine r112_3_0 47 (Holds.combine r2_2_0 31 (Holds.combine h.h5 63 (Holds.combine r101_2_0 47 (Holds.combine r113_1_0 47 (Holds.combine r68_2_2 15 (Holds.combine h.h16 31 (Holds.zero x)))))))))))))) h.one rfl)
      (fun r113_2_0 r113_2_1 r113_2_2 r113_2_3 r113_2_4 =>
        Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r113_2_0 7 (Holds.combine r110_0_0 15 (Holds.combine h.h19 47 (Holds.combine r1_2_0 23 (Holds.combine r111_0_0 7 (Holds.combine r112_3_0 15 (Holds.combine r2_2_0 15 (Holds.combine h.h5 15 (Holds.combine r101_2_0 7 (Holds.combine h.h10 15 (Holds.combine r68_2_2 7 (Holds.combine h.h16 7 (Holds.zero x)))))))))))))) h.one rfl)
      (fun r113_3_0 r113_3_1 r113_3_2 r113_3_3 r113_3_4 =>
        Holds.contradiction (Holds.combine h.h14 231 (Holds.combine r113_3_0 7 (Holds.combine r110_0_0 47 (Holds.combine h.h19 159 (Holds.combine r1_2_0 87 (Holds.combine r111_0_0 15 (Holds.combine r112_3_0 47 (Holds.combine r2_2_0 39 (Holds.combine h.h5 31 (Holds.combine r101_2_0 23 (Holds.combine h.h10 47 (Holds.combine r68_2_2 31 (Holds.combine h.h16 39 (Holds.zero x)))))))))))))) h.one rfl)
      (fun r113_4_0 r113_4_1 r113_4_2 r113_4_3 r113_4_4 =>
        Holds.contradiction (Holds.combine h.h14 119 (Holds.combine r113_4_0 7 (Holds.combine r110_0_0 23 (Holds.combine h.h19 87 (Holds.combine r1_2_0 47 (Holds.combine r111_0_0 7 (Holds.combine r112_3_0 23 (Holds.combine r2_2_0 15 (Holds.combine h.h5 15 (Holds.combine r101_2_0 15 (Holds.combine h.h10 31 (Holds.combine r68_2_2 15 (Holds.combine h.h16 23 (Holds.zero x)))))))))))))) h.one rfl))
    (fun r112_4_0 r112_4_1 r112_4_2 r112_4_3 r112_4_4 =>
      Holds.contradiction (Holds.combine h.h14 287 (Holds.combine r110_0_0 95 (Holds.combine h.h19 191 (Holds.combine r1_2_0 95 (Holds.combine r112_4_0 95 (Holds.combine r68_2_0 95 (Holds.combine h.h16 95 (Holds.zero x)))))))) h.one rfl))
  (fun r111_1_0 r111_1_1 r111_1_2 r111_1_3 r111_1_4 =>
    Holds.contradiction (Holds.combine h.h14 39 (Holds.combine r111_1_0 7 (Holds.combine h.h19 23 (Holds.combine r1_2_0 15 (Holds.combine r110_0_1 7 (Holds.combine r2_2_0 7 (Holds.combine r101_2_0 7 (Holds.combine h.h10 15 (Holds.combine r68_2_0 7 (Holds.combine h.h16 7 (Holds.zero x))))))))))) h.one rfl)
  (fun r111_2_0 r111_2_1 r111_2_2 r111_2_3 r111_2_4 =>
    Holds.contradiction (Holds.combine h.h14 71 (Holds.combine r111_2_0 7 (Holds.combine h.h19 39 (Holds.combine r1_2_0 31 (Holds.combine r110_0_1 15 (Holds.combine r2_2_0 23 (Holds.combine r101_2_0 7 (Holds.combine h.h10 47 (Holds.combine r68_2_0 23 (Holds.combine h.h16 23 (Holds.zero x))))))))))) h.one rfl)
  (fun r111_3_0 r111_3_1 r111_3_2 r111_3_3 r111_3_4 =>
    Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r111_3_0 7 (Holds.combine h.h19 15 (Holds.combine r1_2_0 15 (Holds.combine r110_0_1 7 (Holds.combine r2_2_0 7 (Holds.combine h.h10 15 (Holds.combine r68_2_0 15 (Holds.combine h.h16 15 (Holds.zero x)))))))))) h.one rfl)
  (fun r111_4_0 r111_4_1 r111_4_2 r111_4_3 r111_4_4 =>
    Holds.contradiction (Holds.combine h.h14 55 (Holds.combine r89_2_0 7 (Holds.combine h.h19 55 (Holds.combine r1_2_0 39 (Holds.combine r110_0_1 15 (Holds.combine r111_4_0 23 (Holds.combine r101_2_0 7 (Holds.combine h.h10 47 (Holds.combine r68_2_0 31 (Holds.combine h.h16 39 (Holds.zero x))))))))))) h.one rfl))
  (fun r110_1_0 r110_1_1 r110_1_2 =>
    split5 h.w18
  (fun r117_0_0 r117_0_1 r117_0_2 r117_0_3 r117_0_4 =>
    split5 h.w22
    (fun r118_0_0 r118_0_1 r118_0_2 r118_0_3 r118_0_4 =>
      Holds.contradiction (Holds.combine h.h14 191 (Holds.combine r110_1_0 95 (Holds.combine h.h19 191 (Holds.combine r118_0_0 95 (Holds.combine r100_3_0 95 (Holds.combine r101_2_0 95 (Holds.combine h.h16 191 (Holds.zero x)))))))) h.one rfl)
    (fun r118_1_0 r118_1_1 r118_1_2 r118_1_3 r118_1_4 =>
      Holds.contradiction (Holds.combine h.h14 159 (Holds.combine r110_1_0 31 (Holds.combine h.h19 127 (Holds.combine r1_2_0 31 (Holds.combine r117_0_0 31 (Holds.combine h.h6 63 (Holds.combine r2_2_0 31 (Holds.combine r100_3_0 31 (Holds.combine r101_2_0 63 (Holds.combine r118_1_0 31 (Holds.combine h.h16 95 (Holds.zero x)))))))))))) h.one rfl)
    (fun r118_2_0 r118_2_1 r118_2_2 r118_2_3 r118_2_4 =>
      Holds.contradiction (Holds.combine h.h14 143 (Holds.combine r118_2_0 15 (Holds.combine r110_1_0 47 (Holds.combine h.h19 127 (Holds.combine r1_2_0 15 (Holds.combine r117_0_0 47 (Holds.combine h.h6 95 (Holds.combine r2_2_0 47 (Holds.combine r100_3_0 47 (Holds.combine r101_2_0 63 (Holds.combine r110_1_1 15 (Holds.combine h.h16 143 (Holds.zero x))))))))))))) h.one rfl)
    (fun r118_3_0 r118_3_1 r118_3_2 r118_3_3 r118_3_4 =>
      Holds.contradiction (Holds.combine h.h14 95 (Holds.combine r110_1_0 31 (Holds.combine h.h19 95 (Holds.combine r1_2_0 31 (Holds.combine r117_0_0 31 (Holds.combine h.h6 63 (Holds.combine r2_2_0 31 (Holds.combine r100_3_0 31 (Holds.combine r101_2_0 31 (Holds.combine r118_3_0 31 (Holds.combine r68_2_0 31 (Holds.combine h.h16 127 (Holds.zero x))))))))))))) h.one rfl)
    (fun r118_4_0 r118_4_1 r118_4_2 r118_4_3 r118_4_4 =>
      Holds.contradiction (Holds.combine h.h14 111 (Holds.combine r89_2_0 15 (Holds.combine r110_1_0 47 (Holds.combine h.h19 159 (Holds.combine r1_2_0 31 (Holds.combine r117_0_0 47 (Holds.combine h.h6 95 (Holds.combine r118_4_0 47 (Holds.combine r100_3_0 47 (Holds.combine r101_2_0 63 (Holds.combine r110_1_1 15 (Holds.combine r68_2_0 15 (Holds.combine h.h16 175 (Holds.zero x)))))))))))))) h.one rfl))
  (fun r117_1_0 r117_1_1 r117_1_2 r117_1_3 r117_1_4 =>
    Holds.contradiction (Holds.combine h.h14 159 (Holds.combine r89_2_0 31 (Holds.combine h.h19 127 (Holds.combine r1_2_0 63 (Holds.combine h.h5 63 (Holds.combine h.h6 63 (Holds.combine r2_2_0 63 (Holds.combine r101_2_0 31 (Holds.combine r117_1_0 31 (Holds.combine r68_2_0 31 (Holds.combine h.h16 95 (Holds.zero x)))))))))))) h.one rfl)
  (fun r117_2_0 r117_2_1 r117_2_2 r117_2_3 r117_2_4 =>
    Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r117_2_0 79 (Holds.combine h.h5 79 (Holds.combine h.h6 79 (Holds.combine r2_2_0 79 (Holds.zero x)))))) h.one rfl)
  (fun r117_3_0 r117_3_1 r117_3_2 r117_3_3 r117_3_4 =>
    Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r117_3_0 15 (Holds.combine h.h19 63 (Holds.combine r1_2_0 47 (Holds.combine h.h5 31 (Holds.combine h.h6 31 (Holds.combine r2_2_0 47 (Holds.combine r101_2_0 15 (Holds.combine h.h10 31 (Holds.combine r68_2_0 31 (Holds.combine h.h16 79 (Holds.zero x)))))))))))) h.one rfl)
  (fun r117_4_0 r117_4_1 r117_4_2 r117_4_3 r117_4_4 =>
    Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r117_4_0 15 (Holds.combine h.h19 47 (Holds.combine r1_2_0 31 (Holds.combine h.h5 15 (Holds.combine h.h6 15 (Holds.combine r2_2_0 15 (Holds.combine r101_2_0 15 (Holds.combine h.h10 31 (Holds.combine r68_2_0 15 (Holds.combine h.h16 47 (Holds.zero x)))))))))))) h.one rfl))
  (fun r110_2_0 r110_2_1 r110_2_2 =>
    split5 h.w18
  (fun r114_0_0 r114_0_1 r114_0_2 r114_0_3 r114_0_4 =>
    split5 h.w22
    (fun r115_0_0 r115_0_1 r115_0_2 r115_0_3 r115_0_4 =>
      split3 h.w51
      (fun r116_0_0 r116_0_1 r116_0_2 =>
        Holds.contradiction (Holds.combine h.h14 127 (Holds.combine h.h6 63 (Holds.combine h.h19 63 (Holds.combine r1_2_0 63 (Holds.combine r116_0_0 31 (Holds.combine r2_2_0 63 (Holds.combine r110_2_0 31 (Holds.combine r101_2_0 31 (Holds.combine h.h10 63 (Holds.combine r68_2_0 31 (Holds.combine h.h16 127 (Holds.zero x)))))))))))) h.one rfl)
      (fun r116_1_0 r116_1_1 r116_1_2 =>
        Holds.contradiction (Holds.combine h.h14 287 (Holds.combine h.h19 95 (Holds.combine r116_1_0 95 (Holds.combine r115_0_0 95 (Holds.combine r2_2_0 95 (Holds.combine r110_2_0 95 (Holds.combine h.h16 95 (Holds.zero x)))))))) h.one rfl)
      (fun r116_2_0 r116_2_1 r116_2_2 =>
        Holds.contradiction (Holds.combine h.h14 127 (Holds.combine h.h2 63 (Holds.combine h.h19 127 (Holds.combine r1_2_0 63 (Holds.combine r116_2_0 63 (Holds.combine r2_2_0 63 (Holds.combine r68_2_0 63 (Holds.combine h.h16 127 (Holds.zero x))))))))) h.one rfl))
    (fun r115_1_0 r115_1_1 r115_1_2 r115_1_3 r115_1_4 =>
      Holds.contradiction (Holds.combine h.h14 223 (Holds.combine h.h2 31 (Holds.combine h.h19 127 (Holds.combine r1_2_0 63 (Holds.combine r114_0_0 31 (Holds.combine h.h6 63 (Holds.combine r2_2_0 63 (Holds.combine r110_2_0 31 (Holds.combine r101_2_0 63 (Holds.combine r115_1_0 63 (Holds.combine h.h16 95 (Holds.zero x)))))))))))) h.one rfl)
    (fun r115_2_0 r115_2_1 r115_2_2 r115_2_3 r115_2_4 =>
      Holds.contradiction (Holds.combine h.h14 191 (Holds.combine r115_2_0 31 (Holds.combine h.h2 31 (Holds.combine h.h19 95 (Holds.combine r1_2_0 63 (Holds.combine r114_0_0 31 (Holds.combine h.h6 63 (Holds.combine r2_2_0 95 (Holds.combine r110_2_0 31 (Holds.combine r101_2_0 31 (Holds.combine h.h10 63 (Holds.combine r68_2_0 31 (Holds.combine h.h16 127 (Holds.zero x)))))))))))))) h.one rfl)
    (fun r115_3_0 r115_3_1 r115_3_2 r115_3_3 r115_3_4 =>
      Holds.contradiction (Holds.combine h.h14 95 (Holds.combine h.h2 31 (Holds.combine h.h19 63 (Holds.combine r1_2_0 63 (Holds.combine r114_0_0 31 (Holds.combine h.h6 63 (Holds.combine r2_2_0 63 (Holds.combine r110_2_0 31 (Holds.combine r115_3_0 63 (Holds.combine r68_2_0 63 (Holds.combine h.h16 159 (Holds.zero x)))))))))))) h.one rfl)
    (fun r115_4_0 r115_4_1 r115_4_2 r115_4_3 r115_4_4 =>
      Holds.contradiction (Holds.combine h.h14 127 (Holds.combine r89_2_0 31 (Holds.combine h.h2 31 (Holds.combine h.h19 159 (Holds.combine r1_2_0 95 (Holds.combine r114_0_0 31 (Holds.combine h.h6 63 (Holds.combine r115_4_0 95 (Holds.combine r110_2_0 31 (Holds.combine r101_2_0 31 (Holds.combine h.h10 63 (Holds.combine r68_2_0 63 (Holds.combine h.h16 191 (Holds.zero x)))))))))))))) h.one rfl))
  (fun r114_1_0 r114_1_1 r114_1_2 r114_1_3 r114_1_4 =>
    Holds.contradiction (Holds.combine h.h14 159 (Holds.combine r89_2_0 31 (Holds.combine h.h19 127 (Holds.combine r1_2_0 63 (Holds.combine h.h5 63 (Holds.combine h.h6 63 (Holds.combine r2_2_0 63 (Holds.combine r101_2_0 31 (Holds.combine r114_1_0 31 (Holds.combine r68_2_0 31 (Holds.combine h.h16 95 (Holds.zero x)))))))))))) h.one rfl)
  (fun r114_2_0 r114_2_1 r114_2_2 r114_2_3 r114_2_4 =>
    Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r114_2_0 79 (Holds.combine h.h5 79 (Holds.combine h.h6 79 (Holds.combine r2_2_0 79 (Holds.zero x)))))) h.one rfl)
  (fun r114_3_0 r114_3_1 r114_3_2 r114_3_3 r114_3_4 =>
    Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r114_3_0 15 (Holds.combine h.h19 63 (Holds.combine r1_2_0 47 (Holds.combine h.h5 31 (Holds.combine h.h6 31 (Holds.combine r2_2_0 47 (Holds.combine r101_2_0 15 (Holds.combine h.h10 31 (Holds.combine r68_2_0 31 (Holds.combine h.h16 79 (Holds.zero x)))))))))))) h.one rfl)
  (fun r114_4_0 r114_4_1 r114_4_2 r114_4_3 r114_4_4 =>
    Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r114_4_0 15 (Holds.combine h.h19 47 (Holds.combine r1_2_0 31 (Holds.combine h.h5 15 (Holds.combine h.h6 15 (Holds.combine r2_2_0 15 (Holds.combine r101_2_0 15 (Holds.combine h.h10 31 (Holds.combine r68_2_0 15 (Holds.combine h.h16 47 (Holds.zero x)))))))))))) h.one rfl))

private theorem node101 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_2_0 : Holds x ⟨⟨105312291668557186697918027684999660314680011273452918314591322113,497323236409786642155382248153097941835842831561183506863750871471776116794590970773504,7⟩,true⟩)
    (r1_2_1 : Holds x ⟨⟨210624589614216108782516819204459515920469685290621811626480762881,994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,14⟩,true⟩)
    (r1_2_2 : Holds x ⟨⟨210624583337114373395836055369999320708588185061170174222726594561,994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,14⟩,true⟩)
    (r1_2_3 : Holds x ⟨⟨497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,14⟩,false⟩)
    (r1_2_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,14⟩,false⟩)
    (r2_2_0 : Holds x ⟨⟨1766847064778384329583297500765219261026014520017154676394254562798600193,29642774844752946028434172162598248829593827221464127711281232325540549580816384,7⟩,true⟩)
    (r2_2_1 : Holds x ⟨⟨3533694129556768659166969145927294488000558560209953725335375552484212737,59285549689505892056868344324822353262331688494398735246918092104214672274620417,14⟩,true⟩)
    (r2_2_2 : Holds x ⟨⟨3533694129556768659166595001530438522052029040034314075154991995259191297,59285549689505892056868344325196497659187654442928255422557742284598229499641857,14⟩,true⟩)
    (r2_2_3 : Holds x ⟨⟨29642776611600010806818501745895749617113833446009270869966904625960604223406081,29642776611600010806818501745895749572512343048948024586904912813629620535427073,14⟩,false⟩)
    (r2_2_4 : Holds x ⟨⟨29642778378447075585202831328819105940875638126433024428410494294534886785024001,29642774844752946028434172162972393248750538368524271028461323145055337973809153,14⟩,false⟩)
    (r68_2_0 : Holds x ⟨⟨4722366482869661990913,29642774844753051340732117821146189031529380732790134097148362683229841039294464,7⟩,true⟩)
    (r68_2_1 : Holds x ⟨⟨29642774844753051340725840719410802328464799744836303289205986788102754822782977,29642774844753051340738394922881575734593961720743964905100183311322666579787777,14⟩,true⟩)
    (r68_2_2 : Holds x ⟨⟨6277101735386703064580987953830807961265361058564864475137,59285549689506102681457958540556991359994180477626437386344904738366856538095617,14⟩,true⟩)
    (r88_0_0 : Holds x ⟨⟨29642774844752946028434172162224104410437116074403984394101141506025761187823617,1766847064778390606685032887423682352946135100326955655747340595269468160,7⟩,true⟩)
    (r88_0_1 : Holds x ⟨⟨59285549689505892056868344324448208820874233478035964573122878282341452317982721,3533694129556781213370065774847364704563042204868990716224391260596600833,14⟩,false⟩)
    (r88_0_2 : Holds x ⟨⟨59285551456352956835258951009481096244556583765715073330237343489102187702779905,1766847064778390606685032887423682354275363096111876251017630525211803649,14⟩,false⟩)
    (r89_2_0 : Holds x ⟨⟨79228162514264337593543950337,497323236409788409002447026531150423772101312872576021212499954603358975457713696276480,7⟩,true⟩)
    (r89_2_1 : Holds x ⟨⟨497323236409788409002447026531150423397956893715863544924519308837146147293921772830721,497323236409788409002447026531150424146245732029288497500639056694600332296692707622913,14⟩,true⟩)
    (r89_2_2 : Holds x ⟨⟨374144419156712476288297558416269885514166099247105,994646472819576818004894053062300847170058206588439566136860807115476594076448381206529,14⟩,true⟩)
    (r100_3_0 : Holds x ⟨⟨105312291668557186697918027683670432318895095400549392729287688193,497323236409786642155382248153097941835842831561184836091667428229857122746927335604224,7⟩,true⟩)
    (r100_3_1 : Holds x ⟨⟨497323236409786642155487560444766499022540749588867177295990538404662402131201674444801,497323236409786642155487560444766499022540749588869835751982108245852942148111572140033,14⟩,true⟩)
    (r100_3_2 : Holds x ⟨⟨210624589614216108782516819203130287845456606903454229922609889281,994646472819573284310764496299918781936298982358533882760127190043611890049390636695553,14⟩,true⟩)
    (r100_3_3 : Holds x ⟨⟨210624583337114373395836055368670092633575111396369075388500934657,994646472819573284310764496306195883671685663122368342955339071539118975203924745650177,14⟩,true⟩)
    (r100_3_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852716387533097552004555865806446899757057,497323236409786642155382248159375043571229512325020625514875094645959478472866346827777,14⟩,false⟩) : False :=
  split3 h.w38
  (fun r101_0_0 r101_0_1 r101_0_2 =>
    split3 h.w25
  (fun r102_0_0 r102_0_1 r102_0_2 =>
    split5 h.w53
    (fun r103_0_0 r103_0_1 r103_0_2 r103_0_3 r103_0_4 =>
      Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r89_2_0 15 (Holds.combine r103_0_0 15 (Holds.combine h.h19 31 (Holds.combine r1_2_0 31 (Holds.combine r101_0_0 15 (Holds.combine r2_2_0 15 (Holds.combine r100_3_0 15 (Holds.combine h.h9 15 (Holds.combine h.h10 15 (Holds.combine r68_2_0 15 (Holds.combine h.h16 63 (Holds.zero x))))))))))))) h.one rfl)
    (fun r103_1_0 r103_1_1 r103_1_2 r103_1_3 r103_1_4 =>
      Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r89_2_0 15 (Holds.combine r103_1_0 15 (Holds.combine h.h19 47 (Holds.combine r1_2_0 31 (Holds.combine r2_2_0 31 (Holds.combine r100_3_0 15 (Holds.combine h.h9 31 (Holds.combine h.h10 31 (Holds.combine r68_2_0 15 (Holds.combine h.h16 63 (Holds.zero x)))))))))))) h.one rfl)
    (fun r103_2_0 r103_2_1 r103_2_2 r103_2_3 r103_2_4 =>
      Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r103_2_0 15 (Holds.combine h.h19 31 (Holds.combine r1_2_0 15 (Holds.combine r101_0_0 15 (Holds.combine r2_2_0 31 (Holds.combine r100_3_0 15 (Holds.combine h.h9 15 (Holds.combine h.h10 15 (Holds.combine h.h16 31 (Holds.zero x))))))))))) h.one rfl)
    (fun r103_3_0 r103_3_1 r103_3_2 r103_3_3 r103_3_4 =>
      split5 h.w37
      (fun r104_0_0 r104_0_1 r104_0_2 r104_0_3 r104_0_4 =>
        Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r104_0_0 15 (Holds.combine h.h19 15 (Holds.combine r1_2_0 31 (Holds.combine r101_0_0 15 (Holds.combine r103_3_0 15 (Holds.combine r2_2_0 15 (Holds.combine h.h5 31 (Holds.combine h.h16 31 (Holds.zero x)))))))))) h.one rfl)
      (fun r104_1_0 r104_1_1 r104_1_2 r104_1_3 r104_1_4 =>
        Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r104_1_0 15 (Holds.combine h.h19 31 (Holds.combine r1_2_0 31 (Holds.combine r103_3_0 15 (Holds.combine r2_2_0 31 (Holds.combine h.h5 31 (Holds.combine h.h9 15 (Holds.combine h.h10 15 (Holds.combine h.h16 31 (Holds.zero x))))))))))) h.one rfl)
      (fun r104_2_0 r104_2_1 r104_2_2 r104_2_3 r104_2_4 =>
        Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r89_2_0 7 (Holds.combine r104_2_0 15 (Holds.combine h.h19 55 (Holds.combine r1_2_0 23 (Holds.combine r101_0_0 7 (Holds.combine r103_3_0 15 (Holds.combine r2_2_0 39 (Holds.combine h.h5 15 (Holds.combine h.h9 15 (Holds.combine h.h10 15 (Holds.combine r68_2_2 7 (Holds.combine h.h16 23 (Holds.zero x)))))))))))))) h.one rfl)
      (fun r104_3_0 r104_3_1 r104_3_2 r104_3_3 r104_3_4 =>
        Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r89_2_0 15 (Holds.combine r102_0_0 15 (Holds.combine h.h19 63 (Holds.combine r1_2_0 31 (Holds.combine r104_3_0 15 (Holds.combine r2_2_0 15 (Holds.combine h.h9 15 (Holds.combine h.h10 15 (Holds.combine r68_2_2 15 (Holds.combine h.h16 15 (Holds.zero x)))))))))))) h.one rfl)
      (fun r104_4_0 r104_4_1 r104_4_2 r104_4_3 r104_4_4 =>
        split3 h.w51
        (fun r105_0_0 r105_0_1 r105_0_2 =>
          Holds.contradiction (Holds.combine h.h14 143 (Holds.combine r102_0_0 31 (Holds.combine h.h19 79 (Holds.combine r1_2_0 47 (Holds.combine r103_3_0 31 (Holds.combine r2_2_0 15 (Holds.combine r105_0_0 15 (Holds.combine r104_4_0 15 (Holds.combine h.h10 31 (Holds.combine r68_2_2 15 (Holds.combine h.h16 15 (Holds.zero x)))))))))))) h.one rfl)
        (fun r105_1_0 r105_1_1 r105_1_2 =>
          Holds.contradiction (Holds.combine h.h14 239 (Holds.combine r105_1_0 47 (Holds.combine h.h19 95 (Holds.combine r1_2_0 47 (Holds.combine r101_0_0 47 (Holds.combine r103_3_0 47 (Holds.combine r2_2_0 95 (Holds.combine h.h5 95 (Holds.combine h.h16 47 (Holds.zero x)))))))))) h.one rfl)
        (fun r105_2_0 r105_2_1 r105_2_2 =>
          Holds.contradiction (Holds.combine h.h14 207 (Holds.combine r102_0_0 63 (Holds.combine h.h19 143 (Holds.combine r1_2_0 79 (Holds.combine r103_3_0 31 (Holds.combine r2_2_0 15 (Holds.combine r105_2_0 15 (Holds.combine r104_4_0 15 (Holds.combine h.h10 31 (Holds.combine r68_2_2 31 (Holds.combine h.h16 15 (Holds.zero x)))))))))))) h.one rfl)))
    (fun r103_4_0 r103_4_1 r103_4_2 r103_4_3 r103_4_4 =>
      Holds.contradiction (Holds.combine h.h14 95 (Holds.combine r102_0_0 31 (Holds.combine h.h19 63 (Holds.combine r1_2_0 31 (Holds.combine r103_4_0 31 (Holds.combine r68_2_0 31 (Holds.combine h.h16 31 (Holds.zero x)))))))) h.one rfl))
  (fun r102_1_0 r102_1_1 r102_1_2 =>
    split5 h.w37
    (fun r106_0_0 r106_0_1 r106_0_2 r106_0_3 r106_0_4 =>
      Holds.contradiction (Holds.combine h.h14 95 (Holds.combine r106_0_0 47 (Holds.combine r1_2_0 47 (Holds.combine r101_0_0 47 (Holds.combine r100_3_0 47 (Holds.combine h.h16 95 (Holds.zero x))))))) h.one rfl)
    (fun r106_1_0 r106_1_1 r106_1_2 r106_1_3 r106_1_4 =>
      Holds.contradiction (Holds.combine h.h14 63 (Holds.combine h.h19 31 (Holds.combine r1_2_0 31 (Holds.combine h.h10 31 (Holds.combine r2_2_0 31 (Holds.combine r100_3_0 31 (Holds.combine h.h9 31 (Holds.combine r106_1_0 31 (Holds.combine h.h16 63 (Holds.zero x)))))))))) h.one rfl)
    (fun r106_2_0 r106_2_1 r106_2_2 r106_2_3 r106_2_4 =>
      Holds.contradiction (Holds.combine h.h14 111 (Holds.combine r89_2_0 15 (Holds.combine h.h10 15 (Holds.combine h.h19 63 (Holds.combine r1_2_0 31 (Holds.combine r101_0_0 31 (Holds.combine r2_2_0 47 (Holds.combine r100_3_0 31 (Holds.combine h.h9 47 (Holds.combine r102_1_0 15 (Holds.combine r106_2_0 15 (Holds.combine h.h16 79 (Holds.zero x))))))))))))) h.one rfl)
    (fun r106_3_0 r106_3_1 r106_3_2 r106_3_3 r106_3_4 =>
      Holds.contradiction (Holds.combine h.h14 159 (Holds.combine r89_2_0 31 (Holds.combine h.h19 95 (Holds.combine r1_2_0 63 (Holds.combine r101_0_0 31 (Holds.combine r106_3_0 31 (Holds.combine r2_2_0 63 (Holds.combine h.h5 63 (Holds.combine h.h9 63 (Holds.combine r102_1_0 31 (Holds.combine h.h16 95 (Holds.zero x)))))))))))) h.one rfl)
    (fun r106_4_0 r106_4_1 r106_4_2 r106_4_3 r106_4_4 =>
      split3 h.w51
      (fun r107_0_0 r107_0_1 r107_0_2 =>
        split5 h.w45
        (fun r108_0_0 r108_0_1 r108_0_2 r108_0_3 r108_0_4 =>
          Holds.contradiction (Holds.combine h.h14 383 (Holds.combine r108_0_0 191 (Holds.combine r1_2_0 191 (Holds.combine r101_0_0 191 (Holds.combine r100_3_0 191 (Holds.combine h.h16 191 (Holds.zero x))))))) h.one rfl)
        (fun r108_1_0 r108_1_1 r108_1_2 r108_1_3 r108_1_4 =>
          split5 h.w53
          (fun r109_0_0 r109_0_1 r109_0_2 r109_0_3 r109_0_4 =>
            Holds.contradiction (Holds.combine h.h14 319 (Holds.combine r89_2_0 31 (Holds.combine h.h19 63 (Holds.combine r1_2_0 159 (Holds.combine r101_0_0 127 (Holds.combine r109_0_0 95 (Holds.combine r2_2_0 63 (Holds.combine r100_3_0 127 (Holds.combine r106_4_0 63 (Holds.combine h.h10 127 (Holds.combine r108_1_0 95 (Holds.combine h.h16 383 (Holds.zero x))))))))))))) h.one rfl)
          (fun r109_1_0 r109_1_1 r109_1_2 r109_1_3 r109_1_4 =>
            Holds.contradiction (Holds.combine h.h14 191 (Holds.combine h.h19 95 (Holds.combine r1_2_0 95 (Holds.combine r109_1_0 95 (Holds.combine r2_2_0 95 (Holds.combine r100_3_0 95 (Holds.combine r106_4_0 95 (Holds.combine h.h10 191 (Holds.combine r108_1_0 95 (Holds.combine h.h16 287 (Holds.zero x))))))))))) h.one rfl)
          (fun r109_2_0 r109_2_1 r109_2_2 r109_2_3 r109_2_4 =>
            Holds.contradiction (Holds.combine h.h14 143 (Holds.combine r109_2_0 15 (Holds.combine r107_0_0 15 (Holds.combine h.h19 63 (Holds.combine r1_2_0 47 (Holds.combine r101_0_0 15 (Holds.combine h.h6 31 (Holds.combine r2_2_0 63 (Holds.combine r100_3_0 31 (Holds.combine r106_4_0 31 (Holds.combine h.h10 63 (Holds.combine r108_1_0 31 (Holds.combine h.h16 111 (Holds.zero x)))))))))))))) h.one rfl)
          (fun r109_3_0 r109_3_1 r109_3_2 r109_3_3 r109_3_4 =>
            Holds.contradiction (Holds.combine h.h14 127 (Holds.combine r109_3_0 15 (Holds.combine r107_0_0 31 (Holds.combine h.h19 47 (Holds.combine r1_2_0 47 (Holds.combine h.h6 31 (Holds.combine r2_2_0 47 (Holds.combine r100_3_0 15 (Holds.combine r106_4_0 31 (Holds.combine h.h10 63 (Holds.combine r108_1_0 31 (Holds.combine h.h16 95 (Holds.zero x))))))))))))) h.one rfl)
          (fun r109_4_0 r109_4_1 r109_4_2 r109_4_3 r109_4_4 =>
            Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r109_4_0 15 (Holds.combine r107_0_0 15 (Holds.combine h.h19 31 (Holds.combine r1_2_0 31 (Holds.combine h.h6 31 (Holds.combine r2_2_0 31 (Holds.combine r100_3_0 15 (Holds.combine r106_4_0 15 (Holds.combine h.h10 31 (Holds.combine r108_1_0 31 (Holds.combine h.h16 79 (Holds.zero x))))))))))))) h.one rfl))
        (fun r108_2_0 r108_2_1 r108_2_2 r108_2_3 r108_2_4 =>
          Holds.contradiction (Holds.combine h.h14 383 (Holds.combine h.h19 255 (Holds.combine r101_0_0 127 (Holds.combine r108_2_0 127 (Holds.combine r2_2_0 127 (Holds.combine r100_3_0 127 (Holds.combine r106_4_0 127 (Holds.combine r102_1_0 127 (Holds.combine h.h16 383 (Holds.zero x)))))))))) h.one rfl)
        (fun r108_3_0 r108_3_1 r108_3_2 r108_3_3 r108_3_4 =>
          Holds.contradiction (Holds.combine h.h14 255 (Holds.combine r107_0_0 127 (Holds.combine h.h19 127 (Holds.combine r108_3_0 127 (Holds.combine r106_4_0 127 (Holds.combine r102_1_0 127 (Holds.combine h.h16 255 (Holds.zero x)))))))) h.one rfl)
        (fun r108_4_0 r108_4_1 r108_4_2 r108_4_3 r108_4_4 =>
          Holds.contradiction (Holds.combine h.h14 287 (Holds.combine r89_2_0 31 (Holds.combine r107_0_0 63 (Holds.combine h.h19 191 (Holds.combine r1_2_0 63 (Holds.combine h.h6 127 (Holds.combine r2_2_0 63 (Holds.combine r100_3_0 63 (Holds.combine r108_4_0 95 (Holds.combine r102_1_0 95 (Holds.combine r68_2_0 31 (Holds.combine h.h16 159 (Holds.zero x))))))))))))) h.one rfl))
      (fun r107_1_0 r107_1_1 r107_1_2 =>
        Holds.contradiction (Holds.combine h.h14 191 (Holds.combine r107_1_0 63 (Holds.combine h.h19 63 (Holds.combine r101_0_0 63 (Holds.combine r2_2_0 63 (Holds.combine r100_3_0 63 (Holds.combine h.h16 63 (Holds.zero x)))))))) h.one rfl)
      (fun r107_2_0 r107_2_1 r107_2_2 =>
        Holds.contradiction (Holds.combine h.h14 127 (Holds.combine h.h2 63 (Holds.combine h.h19 127 (Holds.combine r1_2_0 63 (Holds.combine r107_2_0 63 (Holds.combine r2_2_0 63 (Holds.combine r68_2_0 63 (Holds.combine h.h16 127 (Holds.zero x))))))))) h.one rfl)))
  (fun r102_2_0 r102_2_1 r102_2_2 =>
    Holds.contradiction (Holds.combine h.h14 95 (Holds.combine h.h2 47 (Holds.combine r102_2_0 47 (Holds.combine r1_2_0 47 (Holds.combine r101_0_0 47 (Holds.combine r2_2_0 47 (Holds.combine h.h16 95 (Holds.zero x)))))))) h.one rfl))
  (fun r101_1_0 r101_1_1 r101_1_2 =>
    Holds.contradiction (Holds.combine h.h14 95 (Holds.combine h.h19 47 (Holds.combine r2_2_0 47 (Holds.combine h.h9 47 (Holds.combine h.h10 47 (Holds.combine r101_1_0 47 (Holds.zero x))))))) h.one rfl)
  (fun r101_2_0 r101_2_1 r101_2_2 =>
    node110 h r1_2_0 r1_2_1 r1_2_2 r1_2_3 r1_2_4 r2_2_0 r2_2_1 r2_2_2 r2_2_3 r2_2_4 r68_2_0 r68_2_1 r68_2_2 r88_0_0 r88_0_1 r88_0_2 r89_2_0 r89_2_1 r89_2_2 r100_3_0 r100_3_1 r100_3_2 r100_3_3 r100_3_4 r101_2_0 r101_2_1 r101_2_2)

private theorem node100 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_2_0 : Holds x ⟨⟨105312291668557186697918027684999660314680011273452918314591322113,497323236409786642155382248153097941835842831561183506863750871471776116794590970773504,7⟩,true⟩)
    (r1_2_1 : Holds x ⟨⟨210624589614216108782516819204459515920469685290621811626480762881,994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,14⟩,true⟩)
    (r1_2_2 : Holds x ⟨⟨210624583337114373395836055369999320708588185061170174222726594561,994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,14⟩,true⟩)
    (r1_2_3 : Holds x ⟨⟨497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,14⟩,false⟩)
    (r1_2_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,14⟩,false⟩)
    (r2_2_0 : Holds x ⟨⟨1766847064778384329583297500765219261026014520017154676394254562798600193,29642774844752946028434172162598248829593827221464127711281232325540549580816384,7⟩,true⟩)
    (r2_2_1 : Holds x ⟨⟨3533694129556768659166969145927294488000558560209953725335375552484212737,59285549689505892056868344324822353262331688494398735246918092104214672274620417,14⟩,true⟩)
    (r2_2_2 : Holds x ⟨⟨3533694129556768659166595001530438522052029040034314075154991995259191297,59285549689505892056868344325196497659187654442928255422557742284598229499641857,14⟩,true⟩)
    (r2_2_3 : Holds x ⟨⟨29642776611600010806818501745895749617113833446009270869966904625960604223406081,29642776611600010806818501745895749572512343048948024586904912813629620535427073,14⟩,false⟩)
    (r2_2_4 : Holds x ⟨⟨29642778378447075585202831328819105940875638126433024428410494294534886785024001,29642774844752946028434172162972393248750538368524271028461323145055337973809153,14⟩,false⟩)
    (r68_2_0 : Holds x ⟨⟨4722366482869661990913,29642774844753051340732117821146189031529380732790134097148362683229841039294464,7⟩,true⟩)
    (r68_2_1 : Holds x ⟨⟨29642774844753051340725840719410802328464799744836303289205986788102754822782977,29642774844753051340738394922881575734593961720743964905100183311322666579787777,14⟩,true⟩)
    (r68_2_2 : Holds x ⟨⟨6277101735386703064580987953830807961265361058564864475137,59285549689506102681457958540556991359994180477626437386344904738366856538095617,14⟩,true⟩)
    (r88_0_0 : Holds x ⟨⟨29642774844752946028434172162224104410437116074403984394101141506025761187823617,1766847064778390606685032887423682352946135100326955655747340595269468160,7⟩,true⟩)
    (r88_0_1 : Holds x ⟨⟨59285549689505892056868344324448208820874233478035964573122878282341452317982721,3533694129556781213370065774847364704563042204868990716224391260596600833,14⟩,false⟩)
    (r88_0_2 : Holds x ⟨⟨59285551456352956835258951009481096244556583765715073330237343489102187702779905,1766847064778390606685032887423682354275363096111876251017630525211803649,14⟩,false⟩)
    (r89_2_0 : Holds x ⟨⟨79228162514264337593543950337,497323236409788409002447026531150423772101312872576021212499954603358975457713696276480,7⟩,true⟩)
    (r89_2_1 : Holds x ⟨⟨497323236409788409002447026531150423397956893715863544924519308837146147293921772830721,497323236409788409002447026531150424146245732029288497500639056694600332296692707622913,14⟩,true⟩)
    (r89_2_2 : Holds x ⟨⟨374144419156712476288297558416269885514166099247105,994646472819576818004894053062300847170058206588439566136860807115476594076448381206529,14⟩,true⟩) : False :=
  split5 h.w41
  (fun r100_0_0 r100_0_1 r100_0_2 r100_0_3 r100_0_4 =>
    Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r100_0_0 47 (Holds.combine h.h13 47 (Holds.combine r1_2_0 47 (Holds.zero x))))) h.one rfl)
  (fun r100_1_0 r100_1_1 r100_1_2 r100_1_3 r100_1_4 =>
    Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r89_2_0 15 (Holds.combine r100_1_0 15 (Holds.combine h.h19 15 (Holds.combine r1_2_0 15 (Holds.combine h.h5 15 (Holds.combine h.h6 15 (Holds.combine r2_2_0 15 (Holds.combine h.h13 15 (Holds.combine h.h16 31 (Holds.zero x))))))))))) h.one rfl)
  (fun r100_2_0 r100_2_1 r100_2_2 r100_2_3 r100_2_4 =>
    Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r89_2_0 31 (Holds.combine r100_2_0 31 (Holds.combine h.h19 63 (Holds.combine h.h13 31 (Holds.combine r2_2_0 31 (Holds.combine r68_2_0 31 (Holds.combine h.h16 63 (Holds.zero x))))))))) h.one rfl)
  (fun r100_3_0 r100_3_1 r100_3_2 r100_3_3 r100_3_4 =>
    node101 h r1_2_0 r1_2_1 r1_2_2 r1_2_3 r1_2_4 r2_2_0 r2_2_1 r2_2_2 r2_2_3 r2_2_4 r68_2_0 r68_2_1 r68_2_2 r88_0_0 r88_0_1 r88_0_2 r89_2_0 r89_2_1 r89_2_2 r100_3_0 r100_3_1 r100_3_2 r100_3_3 r100_3_4)
  (fun r100_4_0 r100_4_1 r100_4_2 r100_4_3 r100_4_4 =>
    split3 h.w25
  (fun r119_0_0 r119_0_1 r119_0_2 =>
    Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r119_0_0 15 (Holds.combine h.h19 47 (Holds.combine r1_2_0 31 (Holds.combine r2_2_0 15 (Holds.combine r100_4_0 15 (Holds.combine h.h10 31 (Holds.combine r68_2_0 15 (Holds.combine h.h16 15 (Holds.zero x)))))))))) h.one rfl)
  (fun r119_1_0 r119_1_1 r119_1_2 =>
    Holds.contradiction (Holds.combine h.h14 95 (Holds.combine h.h19 63 (Holds.combine r1_2_0 31 (Holds.combine h.h5 31 (Holds.combine h.h6 31 (Holds.combine r2_2_0 31 (Holds.combine r100_4_0 31 (Holds.combine r119_1_0 31 (Holds.combine h.h16 31 (Holds.zero x)))))))))) h.one rfl)
  (fun r119_2_0 r119_2_1 r119_2_2 =>
    split5 h.w18
    (fun r120_0_0 r120_0_1 r120_0_2 r120_0_3 r120_0_4 =>
      split5 h.w22
      (fun r121_0_0 r121_0_1 r121_0_2 r121_0_3 r121_0_4 =>
        split3 h.w51
        (fun r122_0_0 r122_0_1 r122_0_2 =>
          Holds.contradiction (Holds.combine h.h14 95 (Holds.combine h.h2 15 (Holds.combine h.h19 31 (Holds.combine r1_2_0 47 (Holds.combine r122_0_0 15 (Holds.combine h.h6 31 (Holds.combine r2_2_0 47 (Holds.combine r119_2_0 31 (Holds.combine r100_4_1 15 (Holds.combine h.h10 31 (Holds.combine r68_2_0 15 (Holds.combine h.h16 63 (Holds.zero x))))))))))))) h.one rfl)
        (fun r122_1_0 r122_1_1 r122_1_2 =>
          Holds.contradiction (Holds.combine h.h14 191 (Holds.combine h.h19 63 (Holds.combine r122_1_0 63 (Holds.combine r121_0_0 63 (Holds.combine r2_2_0 63 (Holds.combine r119_2_0 63 (Holds.combine h.h16 63 (Holds.zero x)))))))) h.one rfl)
        (fun r122_2_0 r122_2_1 r122_2_2 =>
          Holds.contradiction (Holds.combine h.h14 95 (Holds.combine h.h2 47 (Holds.combine h.h19 95 (Holds.combine r1_2_0 47 (Holds.combine r2_2_0 47 (Holds.combine r122_2_0 47 (Holds.combine r68_2_0 47 (Holds.combine h.h16 95 (Holds.zero x))))))))) h.one rfl))
      (fun r121_1_0 r121_1_1 r121_1_2 r121_1_3 r121_1_4 =>
        Holds.contradiction (Holds.combine h.h14 175 (Holds.combine h.h2 47 (Holds.combine h.h19 63 (Holds.combine r1_2_0 63 (Holds.combine r120_0_0 15 (Holds.combine h.h6 31 (Holds.combine r2_2_0 63 (Holds.combine r119_2_0 47 (Holds.combine r100_4_1 31 (Holds.combine r121_1_0 31 (Holds.combine h.h16 47 (Holds.zero x)))))))))))) h.one rfl)
      (fun r121_2_0 r121_2_1 r121_2_2 r121_2_3 r121_2_4 =>
        Holds.contradiction (Holds.combine h.h14 127 (Holds.combine r121_2_0 15 (Holds.combine h.h2 31 (Holds.combine h.h19 47 (Holds.combine r1_2_0 47 (Holds.combine r120_0_0 15 (Holds.combine h.h6 31 (Holds.combine r2_2_0 63 (Holds.combine r119_2_0 31 (Holds.combine r100_4_1 15 (Holds.combine h.h10 31 (Holds.combine r68_2_0 15 (Holds.combine h.h16 63 (Holds.zero x)))))))))))))) h.one rfl)
      (fun r121_3_0 r121_3_1 r121_3_2 r121_3_3 r121_3_4 =>
        Holds.contradiction (Holds.combine h.h14 47 (Holds.combine h.h2 15 (Holds.combine h.h19 31 (Holds.combine r1_2_0 31 (Holds.combine r120_0_0 15 (Holds.combine h.h6 31 (Holds.combine r2_2_0 31 (Holds.combine r119_2_0 15 (Holds.combine r121_3_0 31 (Holds.combine r68_2_0 31 (Holds.combine h.h16 79 (Holds.zero x)))))))))))) h.one rfl)
      (fun r121_4_0 r121_4_1 r121_4_2 r121_4_3 r121_4_4 =>
        Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r89_2_0 15 (Holds.combine h.h2 31 (Holds.combine h.h19 79 (Holds.combine r1_2_0 63 (Holds.combine r120_0_0 15 (Holds.combine h.h6 31 (Holds.combine r121_4_0 63 (Holds.combine r119_2_0 31 (Holds.combine r100_4_1 15 (Holds.combine h.h10 31 (Holds.combine r68_2_0 31 (Holds.combine h.h16 95 (Holds.zero x)))))))))))))) h.one rfl))
    (fun r120_1_0 r120_1_1 r120_1_2 r120_1_3 r120_1_4 =>
      Holds.contradiction (Holds.combine h.h14 111 (Holds.combine r89_2_0 15 (Holds.combine h.h2 15 (Holds.combine h.h19 63 (Holds.combine r1_2_0 47 (Holds.combine h.h5 31 (Holds.combine h.h6 31 (Holds.combine r2_2_0 47 (Holds.combine r119_2_0 15 (Holds.combine r100_4_1 15 (Holds.combine r120_1_0 15 (Holds.combine r68_2_0 15 (Holds.combine h.h16 47 (Holds.zero x)))))))))))))) h.one rfl)
    (fun r120_2_0 r120_2_1 r120_2_2 r120_2_3 r120_2_4 =>
      Holds.contradiction (Holds.combine h.h14 39 (Holds.combine r120_2_0 39 (Holds.combine h.h5 39 (Holds.combine h.h6 39 (Holds.combine r2_2_0 39 (Holds.zero x)))))) h.one rfl)
    (fun r120_3_0 r120_3_1 r120_3_2 r120_3_3 r120_3_4 =>
      Holds.contradiction (Holds.combine h.h14 55 (Holds.combine r120_3_0 7 (Holds.combine h.h2 7 (Holds.combine h.h19 31 (Holds.combine r1_2_0 31 (Holds.combine h.h5 15 (Holds.combine h.h6 15 (Holds.combine r2_2_0 31 (Holds.combine r119_2_0 7 (Holds.combine r100_4_1 7 (Holds.combine h.h10 15 (Holds.combine r68_2_0 15 (Holds.combine h.h16 39 (Holds.zero x)))))))))))))) h.one rfl)
    (fun r120_4_0 r120_4_1 r120_4_2 r120_4_3 r120_4_4 =>
      Holds.contradiction (Holds.combine h.h14 39 (Holds.combine r120_4_0 7 (Holds.combine h.h2 7 (Holds.combine h.h19 23 (Holds.combine r1_2_0 23 (Holds.combine h.h5 7 (Holds.combine h.h6 7 (Holds.combine r2_2_0 15 (Holds.combine r119_2_0 7 (Holds.combine r100_4_1 7 (Holds.combine h.h10 15 (Holds.combine r68_2_0 7 (Holds.combine h.h16 23 (Holds.zero x)))))))))))))) h.one rfl)))

private theorem node89 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_2_0 : Holds x ⟨⟨105312291668557186697918027684999660314680011273452918314591322113,497323236409786642155382248153097941835842831561183506863750871471776116794590970773504,7⟩,true⟩)
    (r1_2_1 : Holds x ⟨⟨210624589614216108782516819204459515920469685290621811626480762881,994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,14⟩,true⟩)
    (r1_2_2 : Holds x ⟨⟨210624583337114373395836055369999320708588185061170174222726594561,994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,14⟩,true⟩)
    (r1_2_3 : Holds x ⟨⟨497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,14⟩,false⟩)
    (r1_2_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,14⟩,false⟩)
    (r2_2_0 : Holds x ⟨⟨1766847064778384329583297500765219261026014520017154676394254562798600193,29642774844752946028434172162598248829593827221464127711281232325540549580816384,7⟩,true⟩)
    (r2_2_1 : Holds x ⟨⟨3533694129556768659166969145927294488000558560209953725335375552484212737,59285549689505892056868344324822353262331688494398735246918092104214672274620417,14⟩,true⟩)
    (r2_2_2 : Holds x ⟨⟨3533694129556768659166595001530438522052029040034314075154991995259191297,59285549689505892056868344325196497659187654442928255422557742284598229499641857,14⟩,true⟩)
    (r2_2_3 : Holds x ⟨⟨29642776611600010806818501745895749617113833446009270869966904625960604223406081,29642776611600010806818501745895749572512343048948024586904912813629620535427073,14⟩,false⟩)
    (r2_2_4 : Holds x ⟨⟨29642778378447075585202831328819105940875638126433024428410494294534886785024001,29642774844752946028434172162972393248750538368524271028461323145055337973809153,14⟩,false⟩)
    (r68_2_0 : Holds x ⟨⟨4722366482869661990913,29642774844753051340732117821146189031529380732790134097148362683229841039294464,7⟩,true⟩)
    (r68_2_1 : Holds x ⟨⟨29642774844753051340725840719410802328464799744836303289205986788102754822782977,29642774844753051340738394922881575734593961720743964905100183311322666579787777,14⟩,true⟩)
    (r68_2_2 : Holds x ⟨⟨6277101735386703064580987953830807961265361058564864475137,59285549689506102681457958540556991359994180477626437386344904738366856538095617,14⟩,true⟩)
    (r88_0_0 : Holds x ⟨⟨29642774844752946028434172162224104410437116074403984394101141506025761187823617,1766847064778390606685032887423682352946135100326955655747340595269468160,7⟩,true⟩)
    (r88_0_1 : Holds x ⟨⟨59285549689505892056868344324448208820874233478035964573122878282341452317982721,3533694129556781213370065774847364704563042204868990716224391260596600833,14⟩,false⟩)
    (r88_0_2 : Holds x ⟨⟨59285551456352956835258951009481096244556583765715073330237343489102187702779905,1766847064778390606685032887423682354275363096111876251017630525211803649,14⟩,false⟩) : False :=
  split3 h.w50
  (fun r89_0_0 r89_0_1 r89_0_2 =>
    split3 h.w38
  (fun r90_0_0 r90_0_1 r90_0_2 =>
    split3 h.w25
    (fun r91_0_0 r91_0_1 r91_0_2 =>
      split5 h.w53
      (fun r92_0_0 r92_0_1 r92_0_2 r92_0_3 r92_0_4 =>
        split3 h.w8
        (fun r93_0_0 r93_0_1 r93_0_2 =>
          Holds.contradiction (Holds.combine h.h14 95 (Holds.combine r90_0_0 47 (Holds.combine r1_2_0 47 (Holds.combine r2_2_0 47 (Holds.combine r93_0_0 47 (Holds.combine h.h9 47 (Holds.combine h.h10 47 (Holds.combine h.h16 95 (Holds.zero x))))))))) h.one rfl)
        (fun r93_1_0 r93_1_1 r93_1_2 =>
          split3 h.w54
          (fun r94_0_0 r94_0_1 r94_0_2 =>
            Holds.contradiction (Holds.combine h.h14 143 (Holds.combine r94_0_0 47 (Holds.combine r92_0_0 47 (Holds.combine h.h13 47 (Holds.combine r1_2_0 95 (Holds.combine r93_1_0 47 (Holds.combine r88_0_0 47 (Holds.combine h.h9 47 (Holds.combine h.h10 47 (Holds.combine h.h16 95 (Holds.zero x))))))))))) h.one rfl)
          (fun r94_1_0 r94_1_1 r94_1_2 =>
            Holds.contradiction (Holds.combine h.h14 111 (Holds.combine r92_0_0 111 (Holds.combine h.h13 111 (Holds.combine r94_1_0 111 (Holds.zero x))))) h.one rfl)
          (fun r94_2_0 r94_2_1 r94_2_2 =>
            Holds.contradiction (Holds.combine h.h14 127 (Holds.combine r90_0_0 47 (Holds.combine r92_0_0 63 (Holds.combine h.h13 63 (Holds.combine r1_2_0 95 (Holds.combine r91_0_1 15 (Holds.combine r93_1_0 15 (Holds.combine r88_0_0 47 (Holds.combine r94_2_0 15 (Holds.combine h.h10 31 (Holds.combine r68_2_0 31 (Holds.combine h.h16 127 (Holds.zero x))))))))))))) h.one rfl))
        (fun r93_2_0 r93_2_1 r93_2_2 =>
          Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r90_0_0 31 (Holds.combine r92_0_0 15 (Holds.combine h.h13 15 (Holds.combine r1_2_0 47 (Holds.combine r91_0_1 15 (Holds.combine r2_2_0 15 (Holds.combine r88_0_0 31 (Holds.combine r93_2_0 15 (Holds.combine h.h10 31 (Holds.combine h.h16 63 (Holds.zero x)))))))))))) h.one rfl))
      (fun r92_1_0 r92_1_1 r92_1_2 r92_1_3 r92_1_4 =>
        Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r92_1_0 31 (Holds.combine r1_2_0 31 (Holds.combine h.h13 31 (Holds.combine r2_2_0 31 (Holds.combine r88_0_0 31 (Holds.combine h.h9 31 (Holds.combine h.h10 31 (Holds.combine h.h16 63 (Holds.zero x)))))))))) h.one rfl)
      (fun r92_2_0 r92_2_1 r92_2_2 r92_2_3 r92_2_4 =>
        Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r92_2_0 79 (Holds.combine h.h19 79 (Holds.combine r2_2_0 79 (Holds.combine h.h13 79 (Holds.zero x)))))) h.one rfl)
      (fun r92_3_0 r92_3_1 r92_3_2 r92_3_3 r92_3_4 =>
        Holds.contradiction (Holds.combine h.h14 223 (Holds.combine r90_0_0 31 (Holds.combine r91_0_0 31 (Holds.combine h.h19 63 (Holds.combine r1_2_0 95 (Holds.combine r89_0_0 31 (Holds.combine r92_3_0 31 (Holds.combine r2_2_0 63 (Holds.combine r88_0_0 31 (Holds.combine h.h9 63 (Holds.combine h.h10 63 (Holds.combine h.h16 95 (Holds.zero x))))))))))))) h.one rfl)
      (fun r92_4_0 r92_4_1 r92_4_2 r92_4_3 r92_4_4 =>
        Holds.contradiction (Holds.combine h.h14 143 (Holds.combine r91_0_0 47 (Holds.combine h.h19 95 (Holds.combine r1_2_0 47 (Holds.combine r92_4_0 47 (Holds.combine r68_2_0 47 (Holds.combine h.h16 47 (Holds.zero x)))))))) h.one rfl))
    (fun r91_1_0 r91_1_1 r91_1_2 =>
      split3 h.w36
      (fun r95_0_0 r95_0_1 r95_0_2 =>
        Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r90_0_0 15 (Holds.combine h.h19 15 (Holds.combine r1_2_0 31 (Holds.combine r89_0_0 15 (Holds.combine r95_0_0 15 (Holds.combine r2_2_0 31 (Holds.combine r88_0_0 15 (Holds.combine h.h9 31 (Holds.combine h.h10 31 (Holds.combine h.h16 47 (Holds.zero x)))))))))))) h.one rfl)
      (fun r95_1_0 r95_1_1 r95_1_2 =>
        split5 h.w53
        (fun r96_0_0 r96_0_1 r96_0_2 r96_0_3 r96_0_4 =>
          split3 h.w8
          (fun r97_0_0 r97_0_1 r97_0_2 =>
            Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r95_1_0 47 (Holds.combine r89_0_0 47 (Holds.combine h.h6 95 (Holds.combine r2_2_0 47 (Holds.combine r97_0_0 47 (Holds.combine r91_1_1 47 (Holds.combine h.h16 143 (Holds.zero x))))))))) h.one rfl)
          (fun r97_1_0 r97_1_1 r97_1_2 =>
            split3 h.w54
            (fun r98_0_0 r98_0_1 r98_0_2 =>
              Holds.contradiction (Holds.combine h.h14 143 (Holds.combine r96_0_0 47 (Holds.combine h.h13 47 (Holds.combine r1_2_0 95 (Holds.combine r98_0_0 47 (Holds.combine r97_1_0 47 (Holds.combine r88_0_0 47 (Holds.combine h.h9 47 (Holds.combine h.h10 47 (Holds.combine h.h16 95 (Holds.zero x))))))))))) h.one rfl)
            (fun r98_1_0 r98_1_1 r98_1_2 =>
              Holds.contradiction (Holds.combine h.h14 71 (Holds.combine r96_0_0 71 (Holds.combine h.h13 71 (Holds.combine r98_1_0 71 (Holds.zero x))))) h.one rfl)
            (fun r98_2_0 r98_2_1 r98_2_2 =>
              Holds.contradiction (Holds.combine h.h14 127 (Holds.combine r90_0_0 15 (Holds.combine r96_0_0 63 (Holds.combine h.h13 63 (Holds.combine r1_2_0 95 (Holds.combine r89_0_0 31 (Holds.combine h.h6 63 (Holds.combine r97_1_0 47 (Holds.combine r88_0_0 47 (Holds.combine h.h9 31 (Holds.combine r98_2_0 15 (Holds.combine r91_1_1 15 (Holds.combine h.h16 127 (Holds.zero x)))))))))))))) h.one rfl))
          (fun r97_2_0 r97_2_1 r97_2_2 =>
            Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r96_0_0 63 (Holds.combine h.h13 63 (Holds.combine r1_2_1 63 (Holds.combine r88_0_0 63 (Holds.combine r97_2_0 63 (Holds.combine r90_0_0 63 (Holds.combine h.h16 127 (Holds.zero x))))))))) h.one rfl))
        (fun r96_1_0 r96_1_1 r96_1_2 r96_1_3 r96_1_4 =>
          Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r96_1_0 31 (Holds.combine r1_2_0 31 (Holds.combine h.h13 31 (Holds.combine r2_2_0 31 (Holds.combine r88_0_0 31 (Holds.combine h.h9 31 (Holds.combine h.h10 31 (Holds.combine h.h16 63 (Holds.zero x)))))))))) h.one rfl)
        (fun r96_2_0 r96_2_1 r96_2_2 r96_2_3 r96_2_4 =>
          Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r96_2_0 47 (Holds.combine h.h19 47 (Holds.combine r2_2_0 47 (Holds.combine h.h13 47 (Holds.zero x)))))) h.one rfl)
        (fun r96_3_0 r96_3_1 r96_3_2 r96_3_3 r96_3_4 =>
          Holds.contradiction (Holds.combine h.h14 95 (Holds.combine r95_1_0 15 (Holds.combine r91_1_0 15 (Holds.combine h.h19 31 (Holds.combine r1_2_0 31 (Holds.combine r89_0_0 31 (Holds.combine h.h6 31 (Holds.combine r2_2_0 31 (Holds.combine r88_0_0 15 (Holds.combine h.h9 15 (Holds.combine h.h10 15 (Holds.combine r96_3_0 15 (Holds.combine h.h16 63 (Holds.zero x)))))))))))))) h.one rfl)
        (fun r96_4_0 r96_4_1 r96_4_2 r96_4_3 r96_4_4 =>
          split5 h.w37
          (fun r99_0_0 r99_0_1 r99_0_2 r99_0_3 r99_0_4 =>
            Holds.contradiction (Holds.combine h.h14 255 (Holds.combine r99_0_0 63 (Holds.combine h.h19 63 (Holds.combine r1_2_0 127 (Holds.combine r89_0_0 63 (Holds.combine h.h6 127 (Holds.combine r2_2_0 63 (Holds.combine r88_0_0 63 (Holds.combine r68_2_0 63 (Holds.combine r96_4_0 63 (Holds.combine h.h16 255 (Holds.zero x)))))))))))) h.one rfl)
          (fun r99_1_0 r99_1_1 r99_1_2 r99_1_3 r99_1_4 =>
            Holds.contradiction (Holds.combine h.h14 55 (Holds.combine r99_1_0 7 (Holds.combine r91_1_0 7 (Holds.combine h.h19 7 (Holds.combine r1_2_0 23 (Holds.combine r89_0_0 7 (Holds.combine h.h6 31 (Holds.combine r2_2_0 23 (Holds.combine r88_0_0 23 (Holds.combine h.h9 15 (Holds.combine r96_4_0 15 (Holds.combine r89_0_2 7 (Holds.combine h.h16 55 (Holds.zero x)))))))))))))) h.one rfl)
          (fun r99_2_0 r99_2_1 r99_2_2 r99_2_3 r99_2_4 =>
            Holds.contradiction (Holds.combine h.h14 191 (Holds.combine r99_2_0 95 (Holds.combine h.h19 191 (Holds.combine r68_2_0 95 (Holds.combine r2_2_0 95 (Holds.combine r96_4_0 95 (Holds.combine h.h16 95 (Holds.zero x)))))))) h.one rfl)
          (fun r99_3_0 r99_3_1 r99_3_2 r99_3_3 r99_3_4 =>
            Holds.contradiction (Holds.combine h.h14 191 (Holds.combine r95_1_0 95 (Holds.combine r91_1_0 95 (Holds.combine h.h19 95 (Holds.combine r89_0_0 95 (Holds.combine r99_3_0 95 (Holds.combine h.h16 95 (Holds.zero x)))))))) h.one rfl)
          (fun r99_4_0 r99_4_1 r99_4_2 r99_4_3 r99_4_4 =>
            Holds.contradiction (Holds.combine h.h14 191 (Holds.combine r91_1_0 63 (Holds.combine h.h19 63 (Holds.combine r1_2_0 63 (Holds.combine r89_0_0 63 (Holds.combine h.h6 127 (Holds.combine r2_2_0 63 (Holds.combine r88_0_0 63 (Holds.combine r99_4_0 63 (Holds.combine h.h16 191 (Holds.zero x))))))))))) h.one rfl)))
      (fun r95_2_0 r95_2_1 r95_2_2 =>
        Holds.contradiction (Holds.combine h.h14 39 (Holds.combine r95_2_0 7 (Holds.combine h.h19 7 (Holds.combine r1_2_0 23 (Holds.combine r89_0_0 7 (Holds.combine h.h6 15 (Holds.combine r2_2_0 23 (Holds.combine r88_0_0 15 (Holds.combine h.h9 15 (Holds.combine h.h10 15 (Holds.combine h.h16 39 (Holds.zero x)))))))))))) h.one rfl))
    (fun r91_2_0 r91_2_1 r91_2_2 =>
      Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r90_0_0 31 (Holds.combine h.h2 31 (Holds.combine r1_2_0 31 (Holds.combine r91_2_0 31 (Holds.combine r2_2_0 31 (Holds.combine h.h16 63 (Holds.zero x)))))))) h.one rfl))
  (fun r90_1_0 r90_1_1 r90_1_2 =>
    Holds.contradiction (Holds.combine h.h14 47 (Holds.combine h.h19 23 (Holds.combine r2_2_0 23 (Holds.combine h.h9 23 (Holds.combine h.h10 23 (Holds.combine r90_1_0 23 (Holds.zero x))))))) h.one rfl)
  (fun r90_2_0 r90_2_1 r90_2_2 =>
    Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r90_2_0 15 (Holds.combine h.h19 31 (Holds.combine r1_2_0 31 (Holds.combine r89_0_0 15 (Holds.combine h.h6 31 (Holds.combine r2_2_0 31 (Holds.combine r88_0_0 15 (Holds.combine h.h10 31 (Holds.combine r68_2_0 15 (Holds.combine h.h16 63 (Holds.zero x)))))))))))) h.one rfl))
  (fun r89_1_0 r89_1_1 r89_1_2 =>
    Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r89_1_0 15 (Holds.combine h.h19 15 (Holds.combine h.h5 15 (Holds.combine h.h6 15 (Holds.combine r2_2_0 15 (Holds.zero x))))))) h.one rfl)
  (fun r89_2_0 r89_2_1 r89_2_2 =>
    node100 h r1_2_0 r1_2_1 r1_2_2 r1_2_3 r1_2_4 r2_2_0 r2_2_1 r2_2_2 r2_2_3 r2_2_4 r68_2_0 r68_2_1 r68_2_2 r88_0_0 r88_0_1 r88_0_2 r89_2_0 r89_2_1 r89_2_2)

private theorem node88 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_2_0 : Holds x ⟨⟨105312291668557186697918027684999660314680011273452918314591322113,497323236409786642155382248153097941835842831561183506863750871471776116794590970773504,7⟩,true⟩)
    (r1_2_1 : Holds x ⟨⟨210624589614216108782516819204459515920469685290621811626480762881,994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,14⟩,true⟩)
    (r1_2_2 : Holds x ⟨⟨210624583337114373395836055369999320708588185061170174222726594561,994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,14⟩,true⟩)
    (r1_2_3 : Holds x ⟨⟨497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,14⟩,false⟩)
    (r1_2_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,14⟩,false⟩)
    (r2_2_0 : Holds x ⟨⟨1766847064778384329583297500765219261026014520017154676394254562798600193,29642774844752946028434172162598248829593827221464127711281232325540549580816384,7⟩,true⟩)
    (r2_2_1 : Holds x ⟨⟨3533694129556768659166969145927294488000558560209953725335375552484212737,59285549689505892056868344324822353262331688494398735246918092104214672274620417,14⟩,true⟩)
    (r2_2_2 : Holds x ⟨⟨3533694129556768659166595001530438522052029040034314075154991995259191297,59285549689505892056868344325196497659187654442928255422557742284598229499641857,14⟩,true⟩)
    (r2_2_3 : Holds x ⟨⟨29642776611600010806818501745895749617113833446009270869966904625960604223406081,29642776611600010806818501745895749572512343048948024586904912813629620535427073,14⟩,false⟩)
    (r2_2_4 : Holds x ⟨⟨29642778378447075585202831328819105940875638126433024428410494294534886785024001,29642774844752946028434172162972393248750538368524271028461323145055337973809153,14⟩,false⟩)
    (r68_2_0 : Holds x ⟨⟨4722366482869661990913,29642774844753051340732117821146189031529380732790134097148362683229841039294464,7⟩,true⟩)
    (r68_2_1 : Holds x ⟨⟨29642774844753051340725840719410802328464799744836303289205986788102754822782977,29642774844753051340738394922881575734593961720743964905100183311322666579787777,14⟩,true⟩)
    (r68_2_2 : Holds x ⟨⟨6277101735386703064580987953830807961265361058564864475137,59285549689506102681457958540556991359994180477626437386344904738366856538095617,14⟩,true⟩) : False :=
  split3 h.w24
  (fun r88_0_0 r88_0_1 r88_0_2 =>
    node89 h r1_2_0 r1_2_1 r1_2_2 r1_2_3 r1_2_4 r2_2_0 r2_2_1 r2_2_2 r2_2_3 r2_2_4 r68_2_0 r68_2_1 r68_2_2 r88_0_0 r88_0_1 r88_0_2)
  (fun r88_1_0 r88_1_1 r88_1_2 =>
    Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r88_1_0 7 (Holds.combine h.h19 7 (Holds.combine r1_2_0 7 (Holds.combine h.h9 7 (Holds.combine h.h10 7 (Holds.zero x))))))) h.one rfl)
  (fun r88_2_0 r88_2_1 r88_2_2 =>
    split3 h.w40
  (fun r123_0_0 r123_0_1 r123_0_2 =>
    split3 h.w50
    (fun r124_0_0 r124_0_1 r124_0_2 =>
      split3 h.w36
      (fun r125_0_0 r125_0_1 r125_0_2 =>
        Holds.contradiction (Holds.combine h.h14 31 (Holds.combine h.h1 15 (Holds.combine h.h19 23 (Holds.combine h.h12 15 (Holds.combine r124_0_0 7 (Holds.combine r125_0_0 7 (Holds.combine r2_2_0 7 (Holds.combine h.h26 7 (Holds.combine r88_2_0 15 (Holds.combine h.h16 15 (Holds.zero x))))))))))) h.one rfl)
      (fun r125_1_0 r125_1_1 r125_1_2 =>
        split3 h.w44
        (fun r126_0_0 r126_0_1 r126_0_2 =>
          Holds.contradiction (Holds.combine h.h14 63 (Holds.combine h.h19 31 (Holds.combine r124_0_0 31 (Holds.combine r126_0_0 31 (Holds.combine r125_1_0 31 (Holds.combine r88_2_0 31 (Holds.combine h.h16 63 (Holds.zero x)))))))) h.one rfl)
        (fun r126_1_0 r126_1_1 r126_1_2 =>
          Holds.contradiction (Holds.combine h.h14 55 (Holds.combine h.h1 15 (Holds.combine h.h19 31 (Holds.combine r1_2_0 7 (Holds.combine r124_0_0 15 (Holds.combine h.h6 31 (Holds.combine r2_2_0 7 (Holds.combine r123_0_0 15 (Holds.combine r126_1_0 23 (Holds.combine r88_2_0 23 (Holds.combine h.h16 23 (Holds.zero x)))))))))))) h.one rfl)
        (fun r126_2_0 r126_2_1 r126_2_2 =>
          Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r126_2_0 15 (Holds.combine h.h19 47 (Holds.combine r124_0_0 15 (Holds.combine h.h6 31 (Holds.combine r2_2_0 15 (Holds.combine r123_0_0 15 (Holds.combine r125_1_0 31 (Holds.combine r1_2_1 15 (Holds.combine r88_2_0 31 (Holds.combine h.h16 63 (Holds.zero x)))))))))))) h.one rfl))
      (fun r125_2_0 r125_2_1 r125_2_2 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h1 15 (Holds.combine h.h19 15 (Holds.combine h.h12 15 (Holds.combine r125_2_0 7 (Holds.combine r2_2_0 7 (Holds.combine r123_0_0 7 (Holds.combine r88_2_0 7 (Holds.combine h.h16 15 (Holds.zero x)))))))))) h.one rfl))
    (fun r124_1_0 r124_1_1 r124_1_2 =>
      Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r124_1_0 15 (Holds.combine h.h19 15 (Holds.combine h.h5 15 (Holds.combine h.h6 15 (Holds.combine r2_2_0 15 (Holds.zero x))))))) h.one rfl)
    (fun r124_2_0 r124_2_1 r124_2_2 =>
      split5 h.w41
      (fun r127_0_0 r127_0_1 r127_0_2 r127_0_3 r127_0_4 =>
        Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r127_0_0 79 (Holds.combine h.h13 79 (Holds.combine r1_2_0 79 (Holds.zero x))))) h.one rfl)
      (fun r127_1_0 r127_1_1 r127_1_2 r127_1_3 r127_1_4 =>
        Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r127_1_0 31 (Holds.combine h.h19 31 (Holds.combine h.h13 31 (Holds.combine h.h5 31 (Holds.combine h.h6 31 (Holds.combine r2_2_0 31 (Holds.combine r124_2_0 31 (Holds.combine r1_2_0 31 (Holds.combine h.h16 63 (Holds.zero x))))))))))) h.one rfl)
      (fun r127_2_0 r127_2_1 r127_2_2 r127_2_3 r127_2_4 =>
        Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r68_2_0 47 (Holds.combine r127_2_0 47 (Holds.combine h.h19 95 (Holds.combine r2_2_0 47 (Holds.combine r124_2_0 47 (Holds.combine h.h13 47 (Holds.combine h.h16 95 (Holds.zero x))))))))) h.one rfl)
      (fun r127_3_0 r127_3_1 r127_3_2 r127_3_3 r127_3_4 =>
        split3 h.w34
        (fun r128_0_0 r128_0_1 r128_0_2 =>
          split3 h.w38
          (fun r129_0_0 r129_0_1 r129_0_2 =>
            split3 h.w51
            (fun r130_0_0 r130_0_1 r130_0_2 =>
              split3 h.w44
              (fun r131_0_0 r131_0_1 r131_0_2 =>
                split5 h.w45
                (fun r132_0_0 r132_0_1 r132_0_2 r132_0_3 r132_0_4 =>
                  Holds.contradiction (Holds.combine h.h14 287 (Holds.combine r132_0_0 143 (Holds.combine r129_0_0 143 (Holds.combine r127_3_0 143 (Holds.combine r1_2_0 143 (Holds.combine h.h16 143 (Holds.zero x))))))) h.one rfl)
                (fun r132_1_0 r132_1_1 r132_1_2 r132_1_3 r132_1_4 =>
                  Holds.contradiction (Holds.combine h.h14 55 (Holds.combine r88_2_2 7 (Holds.combine r132_1_0 7 (Holds.combine h.h19 47 (Holds.combine h.h9 31 (Holds.combine r130_0_0 7 (Holds.combine h.h6 15 (Holds.combine r2_2_0 23 (Holds.combine r127_3_0 15 (Holds.combine r124_2_0 23 (Holds.combine r1_2_0 23 (Holds.combine r88_2_0 7 (Holds.combine h.h16 55 (Holds.zero x)))))))))))))) h.one rfl)
                (fun r132_2_0 r132_2_1 r132_2_2 r132_2_3 r132_2_4 =>
                  Holds.contradiction (Holds.combine h.h14 255 (Holds.combine r132_2_0 63 (Holds.combine h.h19 191 (Holds.combine h.h9 127 (Holds.combine r129_0_0 63 (Holds.combine r2_2_0 127 (Holds.combine r127_3_0 63 (Holds.combine r124_2_0 63 (Holds.combine r1_2_0 63 (Holds.combine r88_2_0 63 (Holds.combine h.h16 255 (Holds.zero x)))))))))))) h.one rfl)
                (fun r132_3_0 r132_3_1 r132_3_2 r132_3_3 r132_3_4 =>
                  Holds.contradiction (Holds.combine h.h14 191 (Holds.combine h.h19 127 (Holds.combine h.h9 127 (Holds.combine r130_0_0 63 (Holds.combine r132_3_0 63 (Holds.combine r2_2_0 63 (Holds.combine r124_2_0 63 (Holds.combine r1_2_0 63 (Holds.combine r88_2_0 63 (Holds.combine h.h16 191 (Holds.zero x))))))))))) h.one rfl)
                (fun r132_4_0 r132_4_1 r132_4_2 r132_4_3 r132_4_4 =>
                  Holds.contradiction (Holds.combine h.h14 191 (Holds.combine r131_0_0 95 (Holds.combine h.h19 95 (Holds.combine r132_4_0 95 (Holds.combine r130_0_0 95 (Holds.combine r88_2_0 95 (Holds.combine h.h16 95 (Holds.zero x)))))))) h.one rfl))
              (fun r131_1_0 r131_1_1 r131_1_2 =>
                Holds.contradiction (Holds.combine h.h14 287 (Holds.combine r68_2_0 31 (Holds.combine h.h19 191 (Holds.combine r131_1_0 95 (Holds.combine r130_0_0 63 (Holds.combine h.h6 127 (Holds.combine r2_2_0 63 (Holds.combine r127_3_0 63 (Holds.combine r124_2_0 31 (Holds.combine r1_2_0 63 (Holds.combine r88_2_0 95 (Holds.combine h.h16 159 (Holds.zero x))))))))))))) h.one rfl)
              (fun r131_2_0 r131_2_1 r131_2_2 =>
                Holds.contradiction (Holds.combine h.h14 175 (Holds.combine r131_2_0 15 (Holds.combine h.h19 127 (Holds.combine h.h9 95 (Holds.combine r130_0_0 31 (Holds.combine h.h6 63 (Holds.combine r2_2_0 79 (Holds.combine r127_3_0 31 (Holds.combine r124_2_0 63 (Holds.combine r1_2_0 79 (Holds.combine r88_2_0 47 (Holds.combine h.h16 175 (Holds.zero x))))))))))))) h.one rfl))
            (fun r130_1_0 r130_1_1 r130_1_2 =>
              Holds.contradiction (Holds.combine h.h14 143 (Holds.combine h.h19 47 (Holds.combine r129_0_0 47 (Holds.combine r2_2_0 47 (Holds.combine r127_3_0 47 (Holds.combine r130_1_0 47 (Holds.combine h.h16 47 (Holds.zero x)))))))) h.one rfl)
            (fun r130_2_0 r130_2_1 r130_2_2 =>
              Holds.contradiction (Holds.combine h.h14 95 (Holds.combine r68_2_0 47 (Holds.combine h.h2 47 (Holds.combine h.h19 95 (Holds.combine r2_2_0 47 (Holds.combine r130_2_0 47 (Holds.combine r1_2_0 47 (Holds.combine h.h16 95 (Holds.zero x))))))))) h.one rfl))
          (fun r129_1_0 r129_1_1 r129_1_2 =>
            Holds.contradiction (Holds.combine h.h14 79 (Holds.combine r68_2_0 15 (Holds.combine h.h2 15 (Holds.combine h.h19 79 (Holds.combine h.h9 31 (Holds.combine r129_1_0 15 (Holds.combine r2_2_0 31 (Holds.combine r127_3_0 15 (Holds.combine r124_2_0 31 (Holds.combine r1_2_0 15 (Holds.combine r88_2_2 15 (Holds.combine h.h16 47 (Holds.zero x))))))))))))) h.one rfl)
          (fun r129_2_0 r129_2_1 r129_2_2 =>
            Holds.contradiction (Holds.combine h.h14 175 (Holds.combine r68_2_0 63 (Holds.combine h.h2 47 (Holds.combine h.h19 191 (Holds.combine r129_2_0 31 (Holds.combine r128_0_0 15 (Holds.combine h.h6 31 (Holds.combine r2_2_0 63 (Holds.combine r127_3_0 47 (Holds.combine r124_2_0 63 (Holds.combine r1_2_0 63 (Holds.combine r88_2_2 31 (Holds.combine h.h16 175 (Holds.zero x)))))))))))))) h.one rfl))
        (fun r128_1_0 r128_1_1 r128_1_2 =>
          Holds.contradiction (Holds.combine h.h14 55 (Holds.combine r68_2_0 15 (Holds.combine h.h2 7 (Holds.combine h.h19 55 (Holds.combine h.h9 15 (Holds.combine h.h5 7 (Holds.combine h.h6 7 (Holds.combine r2_2_0 23 (Holds.combine r127_3_0 7 (Holds.combine r124_2_0 23 (Holds.combine r128_1_0 23 (Holds.combine r88_2_2 7 (Holds.combine h.h16 23 (Holds.zero x)))))))))))))) h.one rfl)
        (fun r128_2_0 r128_2_1 r128_2_2 =>
          Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r68_2_0 15 (Holds.combine h.h2 15 (Holds.combine h.h19 63 (Holds.combine r128_2_0 15 (Holds.combine r2_2_0 15 (Holds.combine r127_3_0 15 (Holds.combine r124_2_0 15 (Holds.combine r1_2_0 15 (Holds.combine r88_2_2 15 (Holds.combine h.h16 47 (Holds.zero x)))))))))))) h.one rfl))
      (fun r127_4_0 r127_4_1 r127_4_2 r127_4_3 r127_4_4 =>
        Holds.contradiction (Holds.combine h.h14 159 (Holds.combine r68_2_0 31 (Holds.combine h.h2 31 (Holds.combine h.h19 127 (Holds.combine r127_4_0 31 (Holds.combine h.h5 31 (Holds.combine h.h6 31 (Holds.combine r2_2_0 63 (Holds.combine r124_2_0 31 (Holds.combine r1_2_0 63 (Holds.combine r88_2_0 31 (Holds.combine h.h16 95 (Holds.zero x))))))))))))) h.one rfl)))
  (fun r123_1_0 r123_1_1 r123_1_2 =>
    Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r1_2_0 7 (Holds.combine h.h19 15 (Holds.combine h.h5 7 (Holds.combine h.h6 7 (Holds.combine r2_2_0 7 (Holds.combine r123_1_0 7 (Holds.combine r88_2_0 7 (Holds.combine h.h16 7 (Holds.zero x)))))))))) h.one rfl)
  (fun r123_2_0 r123_2_1 r123_2_2 =>
    Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r123_2_0 7 (Holds.combine h.h19 15 (Holds.combine h.h5 7 (Holds.combine h.h6 7 (Holds.combine r2_2_0 7 (Holds.combine h.h26 7 (Holds.combine r1_2_1 7 (Holds.combine r88_2_0 7 (Holds.combine h.h16 15 (Holds.zero x))))))))))) h.one rfl))

private theorem node68 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_2_0 : Holds x ⟨⟨105312291668557186697918027684999660314680011273452918314591322113,497323236409786642155382248153097941835842831561183506863750871471776116794590970773504,7⟩,true⟩)
    (r1_2_1 : Holds x ⟨⟨210624589614216108782516819204459515920469685290621811626480762881,994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,14⟩,true⟩)
    (r1_2_2 : Holds x ⟨⟨210624583337114373395836055369999320708588185061170174222726594561,994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,14⟩,true⟩)
    (r1_2_3 : Holds x ⟨⟨497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,14⟩,false⟩)
    (r1_2_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,14⟩,false⟩)
    (r2_2_0 : Holds x ⟨⟨1766847064778384329583297500765219261026014520017154676394254562798600193,29642774844752946028434172162598248829593827221464127711281232325540549580816384,7⟩,true⟩)
    (r2_2_1 : Holds x ⟨⟨3533694129556768659166969145927294488000558560209953725335375552484212737,59285549689505892056868344324822353262331688494398735246918092104214672274620417,14⟩,true⟩)
    (r2_2_2 : Holds x ⟨⟨3533694129556768659166595001530438522052029040034314075154991995259191297,59285549689505892056868344325196497659187654442928255422557742284598229499641857,14⟩,true⟩)
    (r2_2_3 : Holds x ⟨⟨29642776611600010806818501745895749617113833446009270869966904625960604223406081,29642776611600010806818501745895749572512343048948024586904912813629620535427073,14⟩,false⟩)
    (r2_2_4 : Holds x ⟨⟨29642778378447075585202831328819105940875638126433024428410494294534886785024001,29642774844752946028434172162972393248750538368524271028461323145055337973809153,14⟩,false⟩) : False :=
  split3 h.w12
  (fun r68_0_0 r68_0_1 r68_0_2 =>
    node69 h r1_2_0 r1_2_1 r1_2_2 r1_2_3 r1_2_4 r2_2_0 r2_2_1 r2_2_2 r2_2_3 r2_2_4 r68_0_0 r68_0_1 r68_0_2)
  (fun r68_1_0 r68_1_1 r68_1_2 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r68_1_0 3 (Holds.combine h.h19 3 (Holds.combine r1_2_0 3 (Holds.combine h.h5 3 (Holds.combine h.h6 3 (Holds.zero x))))))) h.one rfl)
  (fun r68_2_0 r68_2_1 r68_2_2 =>
    node88 h r1_2_0 r1_2_1 r1_2_2 r1_2_3 r1_2_4 r2_2_0 r2_2_1 r2_2_2 r2_2_3 r2_2_4 r68_2_0 r68_2_1 r68_2_2)

private theorem node2 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_2_0 : Holds x ⟨⟨105312291668557186697918027684999660314680011273452918314591322113,497323236409786642155382248153097941835842831561183506863750871471776116794590970773504,7⟩,true⟩)
    (r1_2_1 : Holds x ⟨⟨210624589614216108782516819204459515920469685290621811626480762881,994646472819573284310764496299918781936298982358532553532210633280808517614184643428353,14⟩,true⟩)
    (r1_2_2 : Holds x ⟨⟨210624583337114373395836055369999320708588185061170174222726594561,994646472819573284310764496306195883671685663122367013727422514781037969251588397596673,14⟩,true⟩)
    (r1_2_3 : Holds x ⟨⟨497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,14⟩,false⟩)
    (r1_2_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,14⟩,false⟩) : False :=
  split5 h.w20
    (fun r2_0_0 r2_0_1 r2_0_2 r2_0_3 r2_0_4 =>
      node3 h r1_2_0 r1_2_1 r1_2_2 r1_2_3 r1_2_4 r2_0_0 r2_0_1 r2_0_2 r2_0_3 r2_0_4)
    (fun r2_1_0 r2_1_1 r2_1_2 r2_1_3 r2_1_4 =>
      node31 h r1_2_0 r1_2_1 r1_2_2 r1_2_3 r1_2_4 r2_1_0 r2_1_1 r2_1_2 r2_1_3 r2_1_4)
    (fun r2_2_0 r2_2_1 r2_2_2 r2_2_3 r2_2_4 =>
      node68 h r1_2_0 r1_2_1 r1_2_2 r1_2_3 r1_2_4 r2_2_0 r2_2_1 r2_2_2 r2_2_3 r2_2_4)
    (fun r2_3_0 r2_3_1 r2_3_2 r2_3_3 r2_3_4 =>
      split3 h.w24
  (fun r17_0_0 r17_0_1 r17_0_2 =>
    Holds.contradiction (Holds.combine r17_0_0 11 (Holds.combine r2_3_0 11 (Holds.combine h.h15 11 (Holds.combine h.h16 11 (Holds.zero x))))) h.one rfl)
  (fun r17_1_0 r17_1_1 r17_1_2 =>
    Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r17_1_0 11 (Holds.combine h.h19 11 (Holds.combine r1_2_0 11 (Holds.combine h.h9 11 (Holds.combine h.h10 11 (Holds.zero x))))))) h.one rfl)
  (fun r17_2_0 r17_2_1 r17_2_2 =>
    split3 h.w50
    (fun r18_0_0 r18_0_1 r18_0_2 =>
      split3 h.w36
      (fun r25_0_0 r25_0_1 r25_0_2 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r25_0_0 11 (Holds.combine h.h19 11 (Holds.combine r18_0_0 11 (Holds.combine h.h15 11 (Holds.combine h.h26 11 (Holds.combine r17_2_0 11 (Holds.combine h.h16 11 (Holds.zero x))))))))) h.one rfl)
      (fun r25_1_0 r25_1_1 r25_1_2 =>
        split3 h.w40
        (fun r27_0_0 r27_0_1 r27_0_2 =>
          Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r2_3_0 23 (Holds.combine h.h19 47 (Holds.combine r25_1_0 23 (Holds.combine r27_0_0 23 (Holds.combine r17_2_0 23 (Holds.combine h.h16 47 (Holds.zero x)))))))) h.one rfl)
        (fun r27_1_0 r27_1_1 r27_1_2 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h1 15 (Holds.combine h.h19 7 (Holds.combine r1_2_0 7 (Holds.combine r18_0_0 7 (Holds.combine r27_1_0 7 (Holds.combine h.h3 15 (Holds.combine r17_2_0 7 (Holds.combine h.h16 7 (Holds.zero x)))))))))) h.one rfl)
        (fun r27_2_0 r27_2_1 r27_2_2 =>
          Holds.contradiction (Holds.combine h.h14 19 (Holds.combine h.h1 31 (Holds.combine h.h19 7 (Holds.combine r27_2_0 7 (Holds.combine r18_0_0 11 (Holds.combine r2_3_1 3 (Holds.combine r25_1_0 7 (Holds.combine h.h3 23 (Holds.combine h.h28 3 (Holds.combine r1_2_1 7 (Holds.combine r17_2_0 7 (Holds.combine h.h16 19 (Holds.zero x))))))))))))) h.one rfl))
      (fun r25_2_0 r25_2_1 r25_2_2 =>
        split3 h.w40
        (fun r26_0_0 r26_0_1 r26_0_2 =>
          Holds.contradiction (Holds.combine r26_0_0 23 (Holds.combine r25_2_0 23 (Holds.combine h.h15 23 (Holds.combine h.h16 23 (Holds.zero x))))) h.one rfl)
        (fun r26_1_0 r26_1_1 r26_1_2 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h1 15 (Holds.combine h.h19 7 (Holds.combine r1_2_0 7 (Holds.combine r18_0_0 7 (Holds.combine h.h3 15 (Holds.combine r26_1_0 7 (Holds.combine r17_2_0 7 (Holds.combine h.h16 7 (Holds.zero x)))))))))) h.one rfl)
        (fun r26_2_0 r26_2_1 r26_2_2 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h1 15 (Holds.combine h.h19 7 (Holds.combine r26_2_0 7 (Holds.combine r18_0_0 7 (Holds.combine h.h3 15 (Holds.combine h.h26 7 (Holds.combine r1_2_1 7 (Holds.combine r17_2_0 7 (Holds.combine h.h16 15 (Holds.zero x))))))))))) h.one rfl)))
    (fun r18_1_0 r18_1_1 r18_1_2 =>
      split3 h.w36
      (fun r19_0_0 r19_0_1 r19_0_2 =>
        split3 h.w34
        (fun r20_0_0 r20_0_1 r20_0_2 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r20_0_0 15 (Holds.combine h.h15 15 (Holds.combine r19_0_0 15 (Holds.zero x))))) h.one rfl)
        (fun r20_1_0 r20_1_1 r20_1_2 =>
          split3 h.w16
          (fun r21_0_0 r21_0_1 r21_0_2 =>
            split3 h.w8
            (fun r22_0_0 r22_0_1 r22_0_2 =>
              Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h20 7 (Holds.combine h.h19 7 (Holds.combine r20_1_0 7 (Holds.combine r22_0_0 15 (Holds.combine r2_3_4 15 (Holds.combine h.h9 15 (Holds.combine r21_0_0 7 (Holds.combine r17_2_0 23 (Holds.combine h.h16 39 (Holds.zero x))))))))))) h.one rfl)
            (fun r22_1_0 r22_1_1 r22_1_2 =>
              Holds.contradiction (Holds.combine h.h14 55 (Holds.combine h.h20 7 (Holds.combine h.h19 27 (Holds.combine r20_1_0 27 (Holds.combine h.h5 15 (Holds.combine r2_3_4 7 (Holds.combine h.h3 15 (Holds.combine h.h9 7 (Holds.combine r21_0_0 3 (Holds.combine r17_2_0 11 (Holds.combine r22_1_0 11 (Holds.zero x)))))))))))) h.one rfl)
            (fun r22_2_0 r22_2_1 r22_2_2 =>
              Holds.contradiction (Holds.combine h.h14 47 (Holds.combine h.h20 15 (Holds.combine h.h19 23 (Holds.combine r20_1_0 23 (Holds.combine h.h5 15 (Holds.combine r2_3_4 7 (Holds.combine h.h3 15 (Holds.combine r22_2_0 7 (Holds.combine r21_0_0 7 (Holds.combine r17_2_0 7 (Holds.combine h.h16 15 (Holds.zero x)))))))))))) h.one rfl))
          (fun r21_1_0 r21_1_1 r21_1_2 =>
            Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r21_1_0 11 (Holds.combine h.h19 11 (Holds.combine r20_1_0 11 (Holds.combine h.h9 11 (Holds.combine h.h10 11 (Holds.zero x))))))) h.one rfl)
          (fun r21_2_0 r21_2_1 r21_2_2 =>
            Holds.contradiction (Holds.combine h.h14 31 (Holds.combine h.h20 11 (Holds.combine h.h19 15 (Holds.combine r20_1_0 15 (Holds.combine h.h5 7 (Holds.combine r2_3_4 3 (Holds.combine h.h3 7 (Holds.combine h.h9 3 (Holds.combine h.h10 3 (Holds.combine r21_2_0 3 (Holds.zero x))))))))))) h.one rfl))
        (fun r20_2_0 r20_2_1 r20_2_2 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 15 (Holds.combine h.h19 15 (Holds.combine h.h5 15 (Holds.combine r2_3_4 7 (Holds.combine h.h15 7 (Holds.combine r20_2_0 7 (Holds.combine r19_0_0 7 (Holds.combine r17_2_0 15 (Holds.combine h.h16 15 (Holds.zero x))))))))))) h.one rfl))
      (fun r19_1_0 r19_1_1 r19_1_2 =>
        split3 h.w40
        (fun r24_0_0 r24_0_1 r24_0_2 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r24_0_0 7 (Holds.combine h.h19 15 (Holds.combine r19_1_0 7 (Holds.combine r2_3_0 7 (Holds.combine r17_2_0 7 (Holds.combine h.h16 15 (Holds.zero x)))))))) h.one rfl)
        (fun r24_1_0 r24_1_1 r24_1_2 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h17 7 (Holds.combine h.h19 7 (Holds.combine r24_1_0 7 (Holds.combine r17_2_0 7 (Holds.zero x)))))) h.one rfl)
        (fun r24_2_0 r24_2_1 r24_2_2 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 15 (Holds.combine h.h19 7 (Holds.combine h.h5 7 (Holds.combine r24_2_0 3 (Holds.combine r19_1_0 3 (Holds.combine h.h3 7 (Holds.combine r2_3_0 3 (Holds.combine r1_2_1 3 (Holds.combine r17_2_0 3 (Holds.combine h.h16 7 (Holds.zero x)))))))))))) h.one rfl))
      (fun r19_2_0 r19_2_1 r19_2_2 =>
        split3 h.w40
        (fun r23_0_0 r23_0_1 r23_0_2 =>
          Holds.contradiction (Holds.combine r23_0_0 7 (Holds.combine h.h15 7 (Holds.combine r19_2_0 7 (Holds.combine h.h16 7 (Holds.zero x))))) h.one rfl)
        (fun r23_1_0 r23_1_1 r23_1_2 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h17 7 (Holds.combine h.h19 7 (Holds.combine r23_1_0 7 (Holds.combine r17_2_0 7 (Holds.zero x)))))) h.one rfl)
        (fun r23_2_0 r23_2_1 r23_2_2 =>
          Holds.contradiction (Holds.combine r23_2_0 3 (Holds.combine h.h1 15 (Holds.combine h.h5 7 (Holds.combine h.h15 3 (Holds.combine h.h3 7 (Holds.combine r19_2_0 3 (Holds.combine r1_2_1 3 (Holds.combine h.h16 3 (Holds.zero x))))))))) h.one rfl)))
    (fun r18_2_0 r18_2_1 r18_2_2 =>
      split3 h.w40
      (fun r28_0_0 r28_0_1 r28_0_2 =>
        split3 h.w36
        (fun r29_0_0 r29_0_1 r29_0_2 =>
          split3 h.w34
          (fun r30_0_0 r30_0_1 r30_0_2 =>
            Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r30_0_0 23 (Holds.combine h.h15 23 (Holds.combine r29_0_0 23 (Holds.zero x))))) h.one rfl)
          (fun r30_1_0 r30_1_1 r30_1_2 =>
            Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 7 (Holds.combine h.h19 3 (Holds.combine h.h9 3 (Holds.combine h.h5 3 (Holds.combine r2_3_4 1 (Holds.combine h.h15 1 (Holds.combine r29_0_0 1 (Holds.combine r18_2_1 1 (Holds.combine r30_1_0 1 (Holds.combine r17_2_0 3 (Holds.combine h.h16 3 (Holds.zero x))))))))))))) h.one rfl)
          (fun r30_2_0 r30_2_1 r30_2_2 =>
            Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 15 (Holds.combine h.h19 15 (Holds.combine r30_2_0 7 (Holds.combine h.h5 15 (Holds.combine r2_3_4 7 (Holds.combine h.h15 7 (Holds.combine r29_0_0 7 (Holds.combine r17_2_0 15 (Holds.combine h.h16 15 (Holds.zero x))))))))))) h.one rfl))
        (fun r29_1_0 r29_1_1 r29_1_2 =>
          Holds.contradiction (Holds.combine h.h14 31 (Holds.combine h.h19 31 (Holds.combine r28_0_0 15 (Holds.combine r2_3_0 15 (Holds.combine r29_1_0 15 (Holds.combine r17_2_0 15 (Holds.combine h.h16 31 (Holds.zero x)))))))) h.one rfl)
        (fun r29_2_0 r29_2_1 r29_2_2 =>
          Holds.contradiction (Holds.combine r28_0_0 15 (Holds.combine r29_2_0 15 (Holds.combine h.h15 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl))
      (fun r28_1_0 r28_1_1 r28_1_2 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h17 15 (Holds.combine h.h19 15 (Holds.combine r28_1_0 15 (Holds.combine r17_2_0 15 (Holds.zero x)))))) h.one rfl)
      (fun r28_2_0 r28_2_1 r28_2_2 =>
        Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 15 (Holds.combine h.h19 3 (Holds.combine r28_2_0 3 (Holds.combine h.h5 7 (Holds.combine r2_3_4 3 (Holds.combine h.h3 7 (Holds.combine r18_2_0 3 (Holds.combine r1_2_0 3 (Holds.combine r17_2_0 3 (Holds.combine h.h16 11 (Holds.zero x)))))))))))) h.one rfl))))
    (fun r2_4_0 r2_4_1 r2_4_2 r2_4_3 r2_4_4 =>
      split3 h.w8
  (fun r55_0_0 r55_0_1 r55_0_2 =>
    split3 h.w36
    (fun r56_0_0 r56_0_1 r56_0_2 =>
      split3 h.w4
      (fun r57_0_0 r57_0_1 r57_0_2 =>
        Holds.contradiction (Holds.combine r55_0_0 1 (Holds.combine h.h1 7 (Holds.combine r57_0_0 1 (Holds.combine r2_4_4 1 (Holds.combine h.h7 3 (Holds.combine h.h9 3 (Holds.combine h.h15 1 (Holds.combine h.h16 1 (Holds.zero x))))))))) h.one rfl)
      (fun r57_1_0 r57_1_1 r57_1_2 =>
        split3 h.w34
        (fun r58_0_0 r58_0_1 r58_0_2 =>
          Holds.contradiction (Holds.combine r58_0_0 15 (Holds.combine r56_0_0 15 (Holds.combine h.h14 15 (Holds.combine h.h15 15 (Holds.zero x))))) h.one rfl)
        (fun r58_1_0 r58_1_1 r58_1_2 =>
          Holds.contradiction (Holds.combine r55_0_0 3 (Holds.combine h.h1 7 (Holds.combine h.h19 7 (Holds.combine r56_0_0 3 (Holds.combine r2_4_4 3 (Holds.combine h.h14 11 (Holds.combine h.h7 7 (Holds.combine r57_1_0 3 (Holds.combine h.h9 7 (Holds.combine r58_1_0 3 (Holds.combine h.h16 3 (Holds.zero x)))))))))))) h.one rfl)
        (fun r58_2_0 r58_2_1 r58_2_2 =>
          Holds.contradiction (Holds.combine r58_2_0 15 (Holds.combine h.h19 31 (Holds.combine r56_0_0 15 (Holds.combine r2_4_4 15 (Holds.combine h.h14 15 (Holds.combine h.h15 15 (Holds.zero x))))))) h.one rfl))
      (fun r57_2_0 r57_2_1 r57_2_2 =>
        Holds.contradiction (Holds.combine r55_0_0 7 (Holds.combine r57_2_0 7 (Holds.combine h.h15 7 (Holds.combine h.h16 7 (Holds.zero x))))) h.one rfl))
    (fun r56_1_0 r56_1_1 r56_1_2 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h19 7 (Holds.combine r56_1_0 7 (Holds.combine r2_4_0 7 (Holds.combine h.h17 7 (Holds.zero x)))))) h.one rfl)
    (fun r56_2_0 r56_2_1 r56_2_2 =>
      Holds.contradiction (Holds.combine r55_0_0 3 (Holds.combine h.h1 11 (Holds.combine r56_2_0 3 (Holds.combine r2_4_4 1 (Holds.combine h.h12 3 (Holds.combine h.h3 3 (Holds.combine h.h15 3 (Holds.combine h.h16 3 (Holds.zero x))))))))) h.one rfl))
  (fun r55_1_0 r55_1_1 r55_1_2 =>
    split3 h.w36
    (fun r64_0_0 r64_0_1 r64_0_2 =>
      split3 h.w34
      (fun r65_0_0 r65_0_1 r65_0_2 =>
        Holds.contradiction (Holds.combine h.h14 9 (Holds.combine r65_0_0 9 (Holds.combine r64_0_0 9 (Holds.combine h.h15 9 (Holds.zero x))))) h.one rfl)
      (fun r65_1_0 r65_1_1 r65_1_2 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r55_1_0 11 (Holds.combine h.h19 11 (Holds.combine h.h8 11 (Holds.combine h.h7 11 (Holds.combine r65_1_0 11 (Holds.zero x))))))) h.one rfl)
      (fun r65_2_0 r65_2_1 r65_2_2 =>
        Holds.contradiction (Holds.combine h.h14 5 (Holds.combine r65_2_0 5 (Holds.combine h.h19 11 (Holds.combine r2_4_4 5 (Holds.combine r64_0_0 5 (Holds.combine h.h15 5 (Holds.zero x))))))) h.one rfl))
    (fun r64_1_0 r64_1_1 r64_1_2 =>
      Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r64_1_0 11 (Holds.combine h.h19 11 (Holds.combine r2_4_0 11 (Holds.combine h.h17 11 (Holds.zero x)))))) h.one rfl)
    (fun r64_2_0 r64_2_1 r64_2_2 =>
      split3 h.w40
      (fun r66_0_0 r66_0_1 r66_0_2 =>
        Holds.contradiction (Holds.combine r66_0_0 19 (Holds.combine r64_2_0 19 (Holds.combine h.h15 19 (Holds.combine h.h16 19 (Holds.zero x))))) h.one rfl)
      (fun r66_1_0 r66_1_1 r66_1_2 =>
        split3 h.w24
        (fun r67_0_0 r67_0_1 r67_0_2 =>
          Holds.contradiction (Holds.combine r67_0_0 23 (Holds.combine r2_4_0 23 (Holds.combine r64_2_0 23 (Holds.combine h.h15 47 (Holds.combine h.h17 47 (Holds.combine r66_1_0 23 (Holds.zero x))))))) h.one rfl)
        (fun r67_1_0 r67_1_1 r67_1_2 =>
          Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r67_1_0 7 (Holds.combine h.h19 7 (Holds.combine r1_2_0 11 (Holds.combine h.h5 7 (Holds.combine r2_4_1 3 (Holds.combine r64_2_0 7 (Holds.combine h.h3 7 (Holds.combine h.h15 7 (Holds.combine r66_1_0 3 (Holds.zero x))))))))))) h.one rfl)
        (fun r67_2_0 r67_2_1 r67_2_2 =>
          Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h19 11 (Holds.combine r67_2_0 11 (Holds.combine h.h17 11 (Holds.combine r66_1_0 11 (Holds.zero x)))))) h.one rfl))
      (fun r66_2_0 r66_2_1 r66_2_2 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r55_1_0 15 (Holds.combine h.h19 15 (Holds.combine r1_2_1 23 (Holds.combine h.h5 15 (Holds.combine r66_2_0 23 (Holds.combine r64_2_0 7 (Holds.combine h.h3 15 (Holds.combine h.h15 7 (Holds.combine h.h16 7 (Holds.zero x))))))))))) h.one rfl)))
  (fun r55_2_0 r55_2_1 r55_2_2 =>
    split3 h.w16
    (fun r59_0_0 r59_0_1 r59_0_2 =>
      Holds.contradiction (Holds.combine r59_0_0 11 (Holds.combine r55_2_0 11 (Holds.combine h.h17 11 (Holds.combine h.h16 11 (Holds.zero x))))) h.one rfl)
    (fun r59_1_0 r59_1_1 r59_1_2 =>
      split3 h.w36
      (fun r60_0_0 r60_0_1 r60_0_2 =>
        split3 h.w34
        (fun r61_0_0 r61_0_1 r61_0_2 =>
          Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r61_0_0 31 (Holds.combine r60_0_0 31 (Holds.combine h.h15 31 (Holds.zero x))))) h.one rfl)
        (fun r61_1_0 r61_1_1 r61_1_2 =>
          Holds.contradiction (Holds.combine h.h14 31 (Holds.combine h.h19 15 (Holds.combine r61_1_0 15 (Holds.combine r2_4_1 7 (Holds.combine h.h7 15 (Holds.combine h.h9 15 (Holds.combine r59_1_0 15 (Holds.zero x)))))))) h.one rfl)
        (fun r61_2_0 r61_2_1 r61_2_2 =>
          Holds.contradiction (Holds.combine h.h17 79 (Holds.combine r61_2_0 79 (Holds.combine h.h19 79 (Holds.combine r2_4_0 79 (Holds.combine h.h15 79 (Holds.zero x)))))) h.one rfl))
      (fun r60_1_0 r60_1_1 r60_1_2 =>
        Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r2_4_0 31 (Holds.combine h.h19 31 (Holds.combine h.h17 31 (Holds.combine r60_1_0 31 (Holds.zero x)))))) h.one rfl)
      (fun r60_2_0 r60_2_1 r60_2_2 =>
        split3 h.w40
        (fun r62_0_0 r62_0_1 r62_0_2 =>
          Holds.contradiction (Holds.combine r62_0_0 23 (Holds.combine r60_2_0 23 (Holds.combine h.h15 23 (Holds.combine h.h16 23 (Holds.zero x))))) h.one rfl)
        (fun r62_1_0 r62_1_1 r62_1_2 =>
          split3 h.w24
          (fun r63_0_0 r63_0_1 r63_0_2 =>
            Holds.contradiction (Holds.combine r63_0_0 43 (Holds.combine r62_1_0 43 (Holds.combine r2_4_0 43 (Holds.combine r60_2_0 43 (Holds.combine h.h15 87 (Holds.combine h.h17 87 (Holds.zero x))))))) h.one rfl)
          (fun r63_1_0 r63_1_1 r63_1_2 =>
            Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r62_1_0 9 (Holds.combine h.h19 19 (Holds.combine r1_2_1 11 (Holds.combine h.h5 7 (Holds.combine r2_4_1 9 (Holds.combine r60_2_0 13 (Holds.combine h.h3 7 (Holds.combine r55_2_1 11 (Holds.combine h.h15 13 (Holds.combine r59_1_0 5 (Holds.combine r63_1_0 13 (Holds.zero x))))))))))))) h.one rfl)
          (fun r63_2_0 r63_2_1 r63_2_2 =>
            Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r62_1_0 23 (Holds.combine h.h19 23 (Holds.combine r63_2_0 23 (Holds.combine h.h17 23 (Holds.zero x)))))) h.one rfl))
        (fun r62_2_0 r62_2_1 r62_2_2 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h19 15 (Holds.combine r1_2_1 7 (Holds.combine h.h12 15 (Holds.combine r2_4_1 7 (Holds.combine r60_2_0 7 (Holds.combine r62_2_0 7 (Holds.combine h.h15 7 (Holds.combine r59_1_0 15 (Holds.combine h.h16 7 (Holds.zero x))))))))))) h.one rfl)))
    (fun r59_2_0 r59_2_1 r59_2_2 =>
      Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h26 11 (Holds.combine h.h19 11 (Holds.combine r59_2_0 11 (Holds.combine h.h17 11 (Holds.zero x)))))) h.one rfl)))

private theorem node223 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_3_0 : Holds x ⟨⟨105312291668557186697918027683670432398123257914813448847854927873,497323236409786642155382248153097941835842831561184836091667428225134756264057707167744,7⟩,true⟩)
    (r1_3_1 : Holds x ⟨⟨497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,14⟩,true⟩)
    (r1_3_2 : Holds x ⟨⟨210624589614216108782516819203130288003912931931982342159744368641,994646472819573284310764496299918781936298982358533882760127190034167157083651379822593,14⟩,true⟩)
    (r1_3_3 : Holds x ⟨⟨210624583337114373395836055368670092792031431702530704755990200321,994646472819573284310764496306195883671685663122368342955339071534396608721055133990913,14⟩,true⟩)
    (r1_3_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852716387533176780162347763379695838560257,497323236409786642155382248159375043571229512325020625514954322803751376046115285630977,14⟩,false⟩)
    (r222_1_0 : Holds x ⟨⟨105312291668557560842337184394817492462212270769002143173041979393,497323236409786642155382248146820840100456173098092915971166346591392033998488442241024,7⟩,true⟩)
    (r222_1_1 : Holds x ⟨⟨210624583337115121684696669534833515626794239770541272301133889537,994646472819573284310764496293641680200912323895440633411630323484551531011021834551297,14⟩,true⟩)
    (r222_1_2 : Holds x ⟨⟨497323236409786642155592872730157955222140825166137352425388401434697501298879476269057,497323236409786642155382248146820840100456195398838114501868716289624570984443492171777,14⟩,false⟩) : False :=
  split5 h.w20
  (fun r223_0_0 r223_0_1 r223_0_2 r223_0_3 r223_0_4 =>
    split5 h.w18
  (fun r224_0_0 r224_0_1 r224_0_2 r224_0_3 r224_0_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r224_0_0 7 (Holds.combine r223_0_0 7 (Holds.combine h.h15 7 (Holds.zero x))))) h.one rfl)
  (fun r224_1_0 r224_1_1 r224_1_2 r224_1_3 r224_1_4 =>
    split3 h.w34
    (fun r228_0_0 r228_0_1 r228_0_2 =>
      split3 h.w4
      (fun r229_0_0 r229_0_1 r229_0_2 =>
        Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 15 (Holds.combine r228_0_0 3 (Holds.combine r222_1_0 3 (Holds.combine r1_3_1 3 (Holds.combine r229_0_0 3 (Holds.combine h.h7 7 (Holds.combine h.h15 7 (Holds.combine h.h9 7 (Holds.combine r224_1_0 3 (Holds.combine h.h17 3 (Holds.zero x)))))))))))) h.one rfl)
      (fun r229_1_0 r229_1_1 r229_1_2 =>
        split3 h.w36
        (fun r230_0_0 r230_0_1 r230_0_2 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r228_0_0 23 (Holds.combine r230_0_0 23 (Holds.combine h.h15 23 (Holds.zero x))))) h.one rfl)
        (fun r230_1_0 r230_1_1 r230_1_2 =>
          Holds.contradiction (Holds.combine h.h14 63 (Holds.combine r228_0_0 31 (Holds.combine r223_0_0 31 (Holds.combine r230_1_0 31 (Holds.combine r224_1_0 31 (Holds.combine h.h17 63 (Holds.zero x))))))) h.one rfl)
        (fun r230_2_0 r230_2_1 r230_2_2 =>
          Holds.contradiction (Holds.combine r230_2_0 31 (Holds.combine r229_1_0 7 (Holds.combine r228_0_0 11 (Holds.combine r222_1_0 43 (Holds.combine r1_3_1 35 (Holds.combine r223_0_4 11 (Holds.combine h.h7 7 (Holds.combine h.h15 67 (Holds.combine h.h9 7 (Holds.combine r224_1_0 15 (Holds.combine h.h17 15 (Holds.zero x)))))))))))) h.one rfl))
      (fun r229_2_0 r229_2_1 r229_2_2 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r229_2_0 7 (Holds.combine r228_0_0 7 (Holds.combine r222_1_0 7 (Holds.combine r1_3_1 7 (Holds.combine r223_0_4 7 (Holds.combine h.h15 15 (Holds.combine r224_1_0 7 (Holds.combine h.h17 7 (Holds.zero x)))))))))) h.one rfl))
    (fun r228_1_0 r228_1_1 r228_1_2 =>
      Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 7 (Holds.combine h.h19 1 (Holds.combine r228_1_0 1 (Holds.combine r1_3_1 1 (Holds.combine h.h7 3 (Holds.combine h.h9 3 (Holds.combine r224_1_0 1 (Holds.combine h.h17 1 (Holds.zero x)))))))))) h.one rfl)
    (fun r228_2_0 r228_2_1 r228_2_2 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r228_2_0 7 (Holds.combine h.h19 7 (Holds.combine r224_1_0 7 (Holds.combine h.h17 7 (Holds.zero x)))))) h.one rfl))
  (fun r224_2_0 r224_2_1 r224_2_2 r224_2_3 r224_2_4 =>
    Holds.contradiction (Holds.combine h.h17 3 (Holds.combine h.h1 7 (Holds.combine r1_3_1 1 (Holds.combine h.h7 3 (Holds.combine h.h9 3 (Holds.combine r224_2_0 3 (Holds.combine h.h11 3 (Holds.zero x)))))))) h.one rfl)
  (fun r224_3_0 r224_3_1 r224_3_2 r224_3_3 r224_3_4 =>
    split5 h.w10
    (fun r225_0_0 r225_0_1 r225_0_2 r225_0_3 r225_0_4 =>
      split3 h.w12
      (fun r226_0_0 r226_0_1 r226_0_2 =>
        Holds.contradiction (Holds.combine h.h14 3 (Holds.combine r226_0_0 3 (Holds.combine h.h15 3 (Holds.combine r225_0_0 3 (Holds.zero x))))) h.one rfl)
      (fun r226_1_0 r226_1_1 r226_1_2 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r1_3_4 3 (Holds.combine h.h19 7 (Holds.combine r222_1_0 7 (Holds.combine r226_1_0 7 (Holds.combine h.h7 7 (Holds.combine h.h9 7 (Holds.zero x)))))))) h.one rfl)
      (fun r226_2_0 r226_2_1 r226_2_2 =>
        Holds.contradiction (Holds.combine r226_2_0 3 (Holds.combine r223_0_0 3 (Holds.combine h.h17 7 (Holds.combine h.h15 7 (Holds.combine r224_3_0 3 (Holds.combine r225_0_0 3 (Holds.zero x))))))) h.one rfl))
    (fun r225_1_0 r225_1_1 r225_1_2 r225_1_3 r225_1_4 =>
      Holds.contradiction (Holds.combine r225_1_0 3 (Holds.combine h.h17 3 (Holds.combine r224_3_0 3 (Holds.combine h.h16 3 (Holds.zero x))))) h.one rfl)
    (fun r225_2_0 r225_2_1 r225_2_2 r225_2_3 r225_2_4 =>
      Holds.contradiction (Holds.combine r225_2_0 1 (Holds.combine h.h1 3 (Holds.combine h.h17 1 (Holds.combine h.h9 3 (Holds.combine r224_3_0 1 (Holds.combine h.h11 3 (Holds.combine h.h16 1 (Holds.zero x)))))))) h.one rfl)
    (fun r225_3_0 r225_3_1 r225_3_2 r225_3_3 r225_3_4 =>
      split3 h.w6
      (fun r227_0_0 r227_0_1 r227_0_2 =>
        Holds.contradiction (Holds.combine r227_0_0 7 (Holds.combine r225_3_0 7 (Holds.combine h.h15 7 (Holds.combine h.h16 7 (Holds.zero x))))) h.one rfl)
      (fun r227_1_0 r227_1_1 r227_1_2 =>
        Holds.contradiction (Holds.combine r227_1_0 1 (Holds.combine h.h1 7 (Holds.combine r225_3_0 1 (Holds.combine h.h7 3 (Holds.combine h.h15 1 (Holds.combine h.h9 3 (Holds.combine h.h11 3 (Holds.combine h.h16 1 (Holds.zero x))))))))) h.one rfl)
      (fun r227_2_0 r227_2_1 r227_2_2 =>
        Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r227_2_0 7 (Holds.combine h.h19 11 (Holds.combine r222_1_0 11 (Holds.combine r225_3_0 3 (Holds.combine h.h7 7 (Holds.combine h.h15 3 (Holds.combine h.h9 7 (Holds.combine h.h11 7 (Holds.combine h.h16 3 (Holds.zero x))))))))))) h.one rfl))
    (fun r225_4_0 r225_4_1 r225_4_2 r225_4_3 r225_4_4 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine r1_3_4 1 (Holds.combine h.h19 3 (Holds.combine r222_1_0 3 (Holds.combine h.h7 3 (Holds.combine h.h15 3 (Holds.combine h.h9 3 (Holds.combine r225_4_0 3 (Holds.zero x))))))))) h.one rfl))
  (fun r224_4_0 r224_4_1 r224_4_2 r224_4_3 r224_4_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r224_4_0 7 (Holds.combine h.h19 7 (Holds.combine r222_1_0 7 (Holds.combine h.h15 7 (Holds.combine h.h9 7 (Holds.combine h.h10 7 (Holds.zero x)))))))) h.one rfl))
  (fun r223_1_0 r223_1_1 r223_1_2 r223_1_3 r223_1_4 =>
    split3 h.w4
  (fun r231_0_0 r231_0_1 r231_0_2 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 3 (Holds.combine h.h19 1 (Holds.combine r222_1_0 1 (Holds.combine r231_0_0 1 (Holds.combine r223_1_1 1 (Holds.combine h.h9 3 (Holds.combine h.h11 3 (Holds.zero x))))))))) h.one rfl)
  (fun r231_1_0 r231_1_1 r231_1_2 =>
    split3 h.w12
    (fun r232_0_0 r232_0_1 r232_0_2 =>
      split5 h.w10
      (fun r233_0_0 r233_0_1 r233_0_2 r233_0_3 r233_0_4 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r233_0_0 7 (Holds.combine r232_0_0 7 (Holds.combine h.h15 7 (Holds.zero x))))) h.one rfl)
      (fun r233_1_0 r233_1_1 r233_1_2 r233_1_3 r233_1_4 =>
        split5 h.w18
        (fun r236_0_0 r236_0_1 r236_0_2 r236_0_3 r236_0_4 =>
          Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r232_0_0 15 (Holds.combine r236_0_0 15 (Holds.combine r233_1_0 15 (Holds.combine r223_1_0 15 (Holds.combine h.h16 31 (Holds.zero x))))))) h.one rfl)
        (fun r236_1_0 r236_1_1 r236_1_2 r236_1_3 r236_1_4 =>
          split3 h.w34
          (fun r237_0_0 r237_0_1 r237_0_2 =>
            Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r231_1_0 15 (Holds.combine r237_0_0 15 (Holds.combine r222_1_0 15 (Holds.combine r232_0_0 31 (Holds.combine r223_1_1 15 (Holds.combine h.h17 15 (Holds.combine h.h9 31 (Holds.combine r236_1_0 15 (Holds.combine h.h16 31 (Holds.zero x))))))))))) h.one rfl)
          (fun r237_1_0 r237_1_1 r237_1_2 =>
            Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r231_1_0 7 (Holds.combine h.h19 11 (Holds.combine r222_1_0 7 (Holds.combine r237_1_0 3 (Holds.combine h.h6 7 (Holds.combine r223_1_1 3 (Holds.combine h.h17 3 (Holds.combine r1_3_1 3 (Holds.combine h.h9 7 (Holds.combine r236_1_0 3 (Holds.zero x)))))))))))) h.one rfl)
          (fun r237_2_0 r237_2_1 r237_2_2 =>
            Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h19 15 (Holds.combine r237_2_0 15 (Holds.combine h.h17 15 (Holds.combine r236_1_0 15 (Holds.zero x)))))) h.one rfl))
        (fun r236_2_0 r236_2_1 r236_2_2 r236_2_3 r236_2_4 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r231_1_0 3 (Holds.combine h.h19 3 (Holds.combine r222_1_0 3 (Holds.combine h.h17 3 (Holds.combine h.h6 7 (Holds.combine r223_1_1 3 (Holds.combine r233_1_0 3 (Holds.combine r1_3_1 3 (Holds.combine r236_2_0 3 (Holds.combine h.h16 3 (Holds.zero x)))))))))))) h.one rfl)
        (fun r236_3_0 r236_3_1 r236_3_2 r236_3_3 r236_3_4 =>
          Holds.contradiction (Holds.combine h.h17 15 (Holds.combine r233_1_0 15 (Holds.combine r236_3_0 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl)
        (fun r236_4_0 r236_4_1 r236_4_2 r236_4_3 r236_4_4 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r236_4_0 3 (Holds.combine h.h19 7 (Holds.combine r222_1_0 7 (Holds.combine r232_0_0 3 (Holds.combine h.h6 7 (Holds.combine r223_1_1 7 (Holds.combine r233_1_0 11 (Holds.combine r1_3_1 3 (Holds.combine r223_1_0 3 (Holds.combine h.h16 15 (Holds.zero x)))))))))))) h.one rfl))
      (fun r233_2_0 r233_2_1 r233_2_2 r233_2_3 r233_2_4 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r231_1_0 3 (Holds.combine h.h19 3 (Holds.combine r222_1_0 3 (Holds.combine r1_3_1 1 (Holds.combine h.h6 3 (Holds.combine r223_1_1 1 (Holds.combine r233_2_0 3 (Holds.combine h.h9 3 (Holds.combine h.h11 3 (Holds.combine h.h16 3 (Holds.zero x)))))))))))) h.one rfl)
      (fun r233_3_0 r233_3_1 r233_3_2 r233_3_3 r233_3_4 =>
        split5 h.w22
        (fun r234_0_0 r234_0_1 r234_0_2 r234_0_3 r234_0_4 =>
          Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r231_1_0 7 (Holds.combine h.h19 15 (Holds.combine r222_1_0 15 (Holds.combine r233_3_0 7 (Holds.combine r234_0_0 7 (Holds.combine h.h15 7 (Holds.combine h.h9 15 (Holds.combine r223_1_0 7 (Holds.combine h.h11 15 (Holds.combine h.h16 7 (Holds.zero x)))))))))))) h.one rfl)
        (fun r234_1_0 r234_1_1 r234_1_2 r234_1_3 r234_1_4 =>
          split3 h.w6
          (fun r235_0_0 r235_0_1 r235_0_2 =>
            Holds.contradiction (Holds.combine r235_0_0 19 (Holds.combine r233_3_0 19 (Holds.combine h.h15 19 (Holds.combine h.h16 19 (Holds.zero x))))) h.one rfl)
          (fun r235_1_0 r235_1_1 r235_1_2 =>
            Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r231_1_0 7 (Holds.combine r235_1_0 11 (Holds.combine r233_3_0 3 (Holds.combine h.h6 7 (Holds.combine r223_1_1 3 (Holds.combine h.h15 3 (Holds.combine h.h9 7 (Holds.combine h.h11 7 (Holds.combine h.h16 3 (Holds.zero x))))))))))) h.one rfl)
          (fun r235_2_0 r235_2_1 r235_2_2 =>
            Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r235_2_0 7 (Holds.combine h.h19 11 (Holds.combine r222_1_0 11 (Holds.combine r233_3_0 3 (Holds.combine h.h6 7 (Holds.combine r223_1_1 3 (Holds.combine h.h15 3 (Holds.combine h.h9 7 (Holds.combine h.h11 7 (Holds.combine h.h16 3 (Holds.zero x)))))))))))) h.one rfl))
        (fun r234_2_0 r234_2_1 r234_2_2 r234_2_3 r234_2_4 =>
          Holds.contradiction (Holds.combine r234_2_1 9 (Holds.combine h.h11 19 (Holds.zero x))) h.one rfl)
        (fun r234_3_0 r234_3_1 r234_3_2 r234_3_3 r234_3_4 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r231_1_0 7 (Holds.combine h.h19 15 (Holds.combine r222_1_0 15 (Holds.combine h.h17 7 (Holds.combine h.h9 15 (Holds.combine r234_3_0 7 (Holds.combine h.h11 15 (Holds.zero x))))))))) h.one rfl)
        (fun r234_4_0 r234_4_1 r234_4_2 r234_4_3 r234_4_4 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r234_4_0 7 (Holds.combine h.h19 15 (Holds.combine r222_1_0 15 (Holds.combine h.h9 15 (Holds.combine r223_1_0 7 (Holds.combine h.h11 15 (Holds.zero x)))))))) h.one rfl))
      (fun r233_4_0 r233_4_1 r233_4_2 r233_4_3 r233_4_4 =>
        Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r233_4_0 3 (Holds.combine h.h19 7 (Holds.combine r222_1_0 7 (Holds.combine r232_0_0 3 (Holds.combine r223_1_1 3 (Holds.combine h.h15 3 (Holds.combine h.h9 7 (Holds.combine h.h11 7 (Holds.zero x)))))))))) h.one rfl))
    (fun r232_1_0 r232_1_1 r232_1_2 =>
      Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h19 7 (Holds.combine r222_1_0 7 (Holds.combine h.h6 7 (Holds.combine r223_1_1 3 (Holds.combine h.h9 7 (Holds.combine r1_3_4 3 (Holds.combine r232_1_0 7 (Holds.zero x))))))))) h.one rfl)
    (fun r232_2_0 r232_2_1 r232_2_2 =>
      Holds.contradiction (Holds.combine r232_2_0 15 (Holds.combine h.h17 15 (Holds.combine r223_1_0 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl))
  (fun r231_2_0 r231_2_1 r231_2_2 =>
    Holds.contradiction (Holds.combine r1_3_0 7 (Holds.combine h.h19 7 (Holds.combine r231_2_0 7 (Holds.combine h.h15 7 (Holds.combine h.h16 7 (Holds.zero x)))))) h.one rfl))
  (fun r223_2_0 r223_2_1 r223_2_2 r223_2_3 r223_2_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r223_2_0 3 (Holds.combine h.h19 3 (Holds.combine r222_1_0 3 (Holds.combine h.h9 3 (Holds.combine h.h10 3 (Holds.zero x))))))) h.one rfl)
  (fun r223_3_0 r223_3_1 r223_3_2 r223_3_3 r223_3_4 =>
    Holds.contradiction (Holds.combine r223_3_0 1 (Holds.combine h.h1 3 (Holds.combine h.h19 1 (Holds.combine r222_1_0 1 (Holds.combine r1_3_1 1 (Holds.combine h.h15 3 (Holds.combine h.h9 1 (Holds.combine h.h10 1 (Holds.zero x))))))))) h.one rfl)
  (fun r223_4_0 r223_4_1 r223_4_2 r223_4_3 r223_4_4 =>
    split3 h.w4
  (fun r238_0_0 r238_0_1 r238_0_2 =>
    Holds.contradiction (Holds.combine r238_0_0 1 (Holds.combine h.h1 7 (Holds.combine h.h19 1 (Holds.combine r222_1_0 1 (Holds.combine r1_3_1 1 (Holds.combine h.h7 3 (Holds.combine h.h15 3 (Holds.combine h.h9 3 (Holds.combine r223_4_4 1 (Holds.zero x)))))))))) h.one rfl)
  (fun r238_1_0 r238_1_1 r238_1_2 =>
    split3 h.w36
    (fun r239_0_0 r239_0_1 r239_0_2 =>
      split3 h.w34
      (fun r240_0_0 r240_0_1 r240_0_2 =>
        Holds.contradiction (Holds.combine r239_0_0 15 (Holds.combine h.h14 15 (Holds.combine r240_0_0 15 (Holds.combine h.h15 15 (Holds.zero x))))) h.one rfl)
      (fun r240_1_0 r240_1_1 r240_1_2 =>
        Holds.contradiction (Holds.combine r239_0_0 3 (Holds.combine h.h14 19 (Holds.combine h.h19 15 (Holds.combine r222_1_0 3 (Holds.combine r1_3_1 3 (Holds.combine r238_1_0 7 (Holds.combine h.h7 7 (Holds.combine r240_1_0 7 (Holds.combine h.h9 7 (Holds.combine r223_4_4 3 (Holds.zero x))))))))))) h.one rfl)
      (fun r240_2_0 r240_2_1 r240_2_2 =>
        Holds.contradiction (Holds.combine r239_0_0 11 (Holds.combine h.h14 11 (Holds.combine h.h19 23 (Holds.combine r240_2_0 11 (Holds.combine h.h15 11 (Holds.combine r223_4_4 11 (Holds.zero x))))))) h.one rfl))
    (fun r239_1_0 r239_1_1 r239_1_2 =>
      Holds.contradiction (Holds.combine h.h17 11 (Holds.combine h.h14 11 (Holds.combine h.h19 11 (Holds.combine r239_1_0 11 (Holds.combine r223_4_0 11 (Holds.zero x)))))) h.one rfl)
    (fun r239_2_0 r239_2_1 r239_2_2 =>
      Holds.contradiction (Holds.combine h.h17 3 (Holds.combine r239_2_0 15 (Holds.combine h.h19 11 (Holds.combine r222_1_0 27 (Holds.combine r1_3_1 19 (Holds.combine r238_1_0 7 (Holds.combine h.h7 7 (Holds.combine h.h15 39 (Holds.combine h.h9 7 (Holds.combine r223_4_0 3 (Holds.zero x))))))))))) h.one rfl))
  (fun r238_2_0 r238_2_1 r238_2_2 =>
    Holds.contradiction (Holds.combine r238_2_0 7 (Holds.combine h.h19 7 (Holds.combine r222_1_0 7 (Holds.combine r1_3_1 7 (Holds.combine h.h15 15 (Holds.zero x)))))) h.one rfl))

private theorem node254 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_3_0 : Holds x ⟨⟨105312291668557186697918027683670432398123257914813448847854927873,497323236409786642155382248153097941835842831561184836091667428225134756264057707167744,7⟩,true⟩)
    (r1_3_1 : Holds x ⟨⟨497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,14⟩,true⟩)
    (r1_3_2 : Holds x ⟨⟨210624589614216108782516819203130288003912931931982342159744368641,994646472819573284310764496299918781936298982358533882760127190034167157083651379822593,14⟩,true⟩)
    (r1_3_3 : Holds x ⟨⟨210624583337114373395836055368670092792031431702530704755990200321,994646472819573284310764496306195883671685663122368342955339071534396608721055133990913,14⟩,true⟩)
    (r1_3_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852716387533176780162347763379695838560257,497323236409786642155382248159375043571229512325020625514954322803751376046115285630977,14⟩,false⟩)
    (r222_2_0 : Holds x ⟨⟨22300745198530702369698232536985955049930753,497323236409786642155487560438489397661298487981742534932926189163928499155706434289664,7⟩,true⟩)
    (r222_2_1 : Holds x ⟨⟨497323236409786642155382248146820840100456195398838114501868716289624570984443492171777,497323236409786642155592872730157955222140825166137352425388401434697501298879476269057,14⟩,true⟩)
    (r222_2_2 : Holds x ⟨⟨105312291668557560842381785885214553866951667234076115083141840897,994646472819573284310869808585310237761754638779090252373390166057087996168239826599937,14⟩,true⟩)
    (r241_1_0 : Holds x ⟨⟨6277101735386703064580987953830807951820628092825540493313,29642774844753051340725840719410802328464799744836303289201264421619885160792064,7⟩,true⟩)
    (r241_1_1 : Holds x ⟨⟨12554203470773406129161975907661615908363622668520742977537,59285549689506102681451681438821604656929599489672606578397806476756900659593217,14⟩,true⟩)
    (r241_1_2 : Holds x ⟨⟨29642774844753051340738394922881575734593961720743964905100183311322666579787777,29642774844753051340725840719410802328464799744836303289205986788102754822782977,14⟩,false⟩) : False :=
  split3 h.w46
  (fun r254_0_0 r254_0_1 r254_0_2 =>
    split3 h.w54
  (fun r263_0_0 r263_0_1 r263_0_2 =>
    Holds.contradiction (Holds.combine r263_0_0 3 (Holds.combine h.h1 3 (Holds.combine r1_3_4 3 (Holds.combine r222_2_0 5 (Holds.combine r254_0_0 1 (Holds.combine h.h10 3 (Holds.combine h.h16 9 (Holds.zero x)))))))) h.one rfl)
  (fun r263_1_0 r263_1_1 r263_1_2 =>
    split5 h.w22
    (fun r264_0_0 r264_0_1 r264_0_2 r264_0_3 r264_0_4 =>
      split5 h.w26
      (fun r265_0_0 r265_0_1 r265_0_2 r265_0_3 r265_0_4 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h16 3 (Holds.combine r241_1_2 3 (Holds.combine r265_0_0 3 (Holds.combine r1_3_4 7 (Holds.combine h.h6 7 (Holds.combine r222_2_0 7 (Holds.combine h.h15 3 (Holds.combine h.h19 7 (Holds.combine r263_1_0 7 (Holds.combine r264_0_0 3 (Holds.combine r254_0_1 3 (Holds.zero x))))))))))))) h.one rfl)
      (fun r265_1_0 r265_1_1 r265_1_2 r265_1_3 r265_1_4 =>
        Holds.contradiction (Holds.combine h.h14 39 (Holds.combine h.h16 39 (Holds.combine r1_3_0 19 (Holds.combine r222_2_0 19 (Holds.combine r265_1_0 19 (Holds.combine h.h19 39 (Holds.combine r264_0_0 19 (Holds.zero x)))))))) h.one rfl)
      (fun r265_2_0 r265_2_1 r265_2_2 r265_2_3 r265_2_4 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h16 15 (Holds.combine r241_1_2 1 (Holds.combine h.h10 3 (Holds.combine r1_3_4 3 (Holds.combine r222_2_0 5 (Holds.combine r265_2_0 5 (Holds.combine h.h19 3 (Holds.combine r1_3_0 5 (Holds.combine r264_0_0 9 (Holds.combine r254_0_1 3 (Holds.zero x)))))))))))) h.one rfl)
      (fun r265_3_0 r265_3_1 r265_3_2 r265_3_3 r265_3_4 =>
        Holds.contradiction (Holds.combine h.h16 19 (Holds.combine r265_3_0 19 (Holds.combine h.h15 19 (Holds.combine r264_0_0 19 (Holds.zero x))))) h.one rfl)
      (fun r265_4_0 r265_4_1 r265_4_2 r265_4_3 r265_4_4 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h16 19 (Holds.combine r265_4_0 3 (Holds.combine h.h10 7 (Holds.combine r1_3_4 11 (Holds.combine r222_2_0 15 (Holds.combine h.h15 3 (Holds.combine h.h19 15 (Holds.combine r263_1_0 7 (Holds.combine r264_0_0 11 (Holds.combine r254_0_1 3 (Holds.zero x)))))))))))) h.one rfl))
    (fun r264_1_0 r264_1_1 r264_1_2 r264_1_3 r264_1_4 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h17 7 (Holds.combine h.h19 7 (Holds.combine r222_2_0 7 (Holds.combine r264_1_0 7 (Holds.zero x)))))) h.one rfl)
    (fun r264_2_0 r264_2_1 r264_2_2 r264_2_3 r264_2_4 =>
      Holds.contradiction (Holds.combine h.h14 5 (Holds.combine h.h17 1 (Holds.combine r241_1_2 1 (Holds.combine h.h4 3 (Holds.combine r1_3_4 1 (Holds.combine h.h6 3 (Holds.combine r222_2_0 1 (Holds.combine r254_0_0 1 (Holds.combine r264_2_0 1 (Holds.combine r241_1_0 1 (Holds.zero x))))))))))) h.one rfl)
    (fun r264_3_0 r264_3_1 r264_3_2 r264_3_3 r264_3_4 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h17 19 (Holds.combine r264_3_0 7 (Holds.combine h.h4 7 (Holds.combine r1_3_4 3 (Holds.combine h.h6 7 (Holds.combine r222_2_0 3 (Holds.combine r263_1_0 11 (Holds.combine r241_1_0 7 (Holds.combine r254_0_1 7 (Holds.zero x))))))))))) h.one rfl)
    (fun r264_4_0 r264_4_1 r264_4_2 r264_4_3 r264_4_4 =>
      Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h17 3 (Holds.combine r241_1_2 3 (Holds.combine h.h4 7 (Holds.combine r1_3_4 3 (Holds.combine h.h6 7 (Holds.combine r222_2_0 3 (Holds.combine h.h19 3 (Holds.combine r263_1_0 7 (Holds.combine r264_4_0 3 (Holds.combine r254_0_1 3 (Holds.zero x)))))))))))) h.one rfl))
  (fun r263_2_0 r263_2_1 r263_2_2 =>
    Holds.contradiction (Holds.combine h.h17 3 (Holds.combine r254_0_0 3 (Holds.combine r263_2_0 3 (Holds.combine h.h16 3 (Holds.zero x))))) h.one rfl))
  (fun r254_1_0 r254_1_1 r254_1_2 =>
    split5 h.w26
  (fun r255_0_0 r255_0_1 r255_0_2 r255_0_3 r255_0_4 =>
    split3 h.w28
    (fun r256_0_0 r256_0_1 r256_0_2 =>
      Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r256_0_0 23 (Holds.combine r255_0_0 23 (Holds.combine h.h15 23 (Holds.zero x))))) h.one rfl)
    (fun r256_1_0 r256_1_1 r256_1_2 =>
      Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r254_1_0 15 (Holds.combine h.h19 15 (Holds.combine r256_1_0 15 (Holds.combine h.h9 15 (Holds.combine h.h10 15 (Holds.zero x))))))) h.one rfl)
    (fun r256_2_0 r256_2_1 r256_2_2 =>
      Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r254_1_0 7 (Holds.combine h.h19 23 (Holds.combine r255_0_0 7 (Holds.combine r1_3_4 7 (Holds.combine h.h6 15 (Holds.combine r222_2_0 15 (Holds.combine h.h15 7 (Holds.combine r256_2_0 7 (Holds.combine r241_1_0 7 (Holds.combine h.h16 15 (Holds.zero x)))))))))))) h.one rfl))
  (fun r255_1_0 r255_1_1 r255_1_2 r255_1_3 r255_1_4 =>
    split5 h.w22
    (fun r260_0_0 r260_0_1 r260_0_2 r260_0_3 r260_0_4 =>
      Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h19 15 (Holds.combine r260_0_0 7 (Holds.combine r222_2_0 7 (Holds.combine r255_1_0 7 (Holds.combine r1_3_0 7 (Holds.combine h.h16 15 (Holds.zero x)))))))) h.one rfl)
    (fun r260_1_0 r260_1_1 r260_1_2 r260_1_3 r260_1_4 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h19 7 (Holds.combine h.h17 7 (Holds.combine r222_2_0 7 (Holds.combine r260_1_0 7 (Holds.zero x)))))) h.one rfl)
    (fun r260_2_0 r260_2_1 r260_2_2 r260_2_3 r260_2_4 =>
      Holds.contradiction (Holds.combine h.h14 19 (Holds.combine h.h17 3 (Holds.combine h.h19 11 (Holds.combine h.h4 7 (Holds.combine r255_1_3 3 (Holds.combine h.h6 7 (Holds.combine r222_2_0 3 (Holds.combine r260_2_0 3 (Holds.combine r1_3_0 7 (Holds.combine r241_1_0 7 (Holds.zero x))))))))))) h.one rfl)
    (fun r260_3_0 r260_3_1 r260_3_2 r260_3_3 r260_3_4 =>
      split5 h.w10
      (fun r261_0_0 r261_0_1 r261_0_2 r261_0_3 r261_0_4 =>
        split3 h.w14
        (fun r262_0_0 r262_0_1 r262_0_2 =>
          Holds.contradiction (Holds.combine r262_0_0 71 (Holds.combine h.h17 71 (Holds.combine r260_3_0 71 (Holds.combine h.h16 71 (Holds.zero x))))) h.one rfl)
        (fun r262_1_0 r262_1_1 r262_1_2 =>
          Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r262_1_0 23 (Holds.combine h.h19 23 (Holds.combine r261_0_0 7 (Holds.combine r255_1_3 15 (Holds.combine h.h6 15 (Holds.combine h.h17 15 (Holds.combine h.h9 31 (Holds.combine r1_3_0 23 (Holds.combine r260_3_0 15 (Holds.combine r241_1_0 23 (Holds.combine h.h16 15 (Holds.zero x))))))))))))) h.one rfl)
        (fun r262_2_0 r262_2_1 r262_2_2 =>
          Holds.contradiction (Holds.combine h.h14 47 (Holds.combine r254_1_0 23 (Holds.combine h.h19 47 (Holds.combine r261_0_0 7 (Holds.combine r255_1_3 15 (Holds.combine h.h6 15 (Holds.combine h.h17 15 (Holds.combine h.h9 31 (Holds.combine r1_3_0 23 (Holds.combine r260_3_0 15 (Holds.combine r262_2_0 23 (Holds.combine h.h16 15 (Holds.zero x))))))))))))) h.one rfl))
      (fun r261_1_0 r261_1_1 r261_1_2 r261_1_3 r261_1_4 =>
        Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r254_1_0 7 (Holds.combine h.h19 15 (Holds.combine h.h4 15 (Holds.combine r261_1_0 7 (Holds.combine h.h6 15 (Holds.combine h.h17 7 (Holds.combine r1_3_0 7 (Holds.combine r260_3_0 7 (Holds.combine r241_1_0 15 (Holds.combine h.h16 7 (Holds.zero x)))))))))))) h.one rfl)
      (fun r261_2_0 r261_2_1 r261_2_2 r261_2_3 r261_2_4 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r261_2_0 7 (Holds.combine h.h19 7 (Holds.combine h.h4 15 (Holds.combine h.h6 15 (Holds.combine r1_3_0 7 (Holds.combine r241_1_0 15 (Holds.zero x)))))))) h.one rfl)
      (fun r261_3_0 r261_3_1 r261_3_2 r261_3_3 r261_3_4 =>
        Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r254_1_0 7 (Holds.combine h.h19 7 (Holds.combine h.h4 7 (Holds.combine r255_1_3 3 (Holds.combine h.h6 7 (Holds.combine h.h17 3 (Holds.combine h.h9 7 (Holds.combine r261_3_0 7 (Holds.combine r260_3_0 3 (Holds.combine r241_1_0 11 (Holds.combine h.h16 3 (Holds.zero x))))))))))))) h.one rfl)
      (fun r261_4_0 r261_4_1 r261_4_2 r261_4_3 r261_4_4 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r254_1_0 11 (Holds.combine h.h19 23 (Holds.combine r255_1_3 11 (Holds.combine h.h17 11 (Holds.combine h.h9 23 (Holds.combine r1_3_0 11 (Holds.combine r260_3_0 11 (Holds.combine r261_4_0 11 (Holds.combine h.h16 11 (Holds.zero x))))))))))) h.one rfl))
    (fun r260_4_0 r260_4_1 r260_4_2 r260_4_3 r260_4_4 =>
      Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r254_1_0 7 (Holds.combine h.h19 23 (Holds.combine h.h4 15 (Holds.combine r260_4_0 7 (Holds.combine h.h6 15 (Holds.combine r222_2_0 7 (Holds.combine r255_1_0 7 (Holds.combine r1_3_0 7 (Holds.combine r241_1_0 7 (Holds.combine h.h16 15 (Holds.zero x)))))))))))) h.one rfl))
  (fun r255_2_0 r255_2_1 r255_2_2 r255_2_3 r255_2_4 =>
    Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h19 7 (Holds.combine h.h4 15 (Holds.combine h.h17 7 (Holds.combine h.h6 15 (Holds.combine r255_2_0 7 (Holds.combine r1_3_0 7 (Holds.combine r241_1_0 15 (Holds.zero x))))))))) h.one rfl)
  (fun r255_3_0 r255_3_1 r255_3_2 r255_3_3 r255_3_4 =>
    split5 h.w22
    (fun r257_0_0 r257_0_1 r257_0_2 r257_0_3 r257_0_4 =>
      Holds.contradiction (Holds.combine r257_0_0 15 (Holds.combine h.h15 15 (Holds.combine r255_3_0 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl)
    (fun r257_1_0 r257_1_1 r257_1_2 r257_1_3 r257_1_4 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h19 7 (Holds.combine h.h17 7 (Holds.combine r222_2_0 7 (Holds.combine r257_1_0 7 (Holds.zero x)))))) h.one rfl)
    (fun r257_2_0 r257_2_1 r257_2_2 r257_2_3 r257_2_4 =>
      Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h17 3 (Holds.combine h.h19 3 (Holds.combine h.h4 7 (Holds.combine r1_3_4 3 (Holds.combine h.h6 7 (Holds.combine r222_2_0 3 (Holds.combine r257_2_0 3 (Holds.combine r241_1_0 7 (Holds.zero x)))))))))) h.one rfl)
    (fun r257_3_0 r257_3_1 r257_3_2 r257_3_3 r257_3_4 =>
      split5 h.w10
      (fun r258_0_0 r258_0_1 r258_0_2 r258_0_3 r258_0_4 =>
        split3 h.w14
        (fun r259_0_0 r259_0_1 r259_0_2 =>
          Holds.contradiction (Holds.combine r259_0_0 19 (Holds.combine h.h17 19 (Holds.combine r257_3_0 19 (Holds.combine h.h16 19 (Holds.zero x))))) h.one rfl)
        (fun r259_1_0 r259_1_1 r259_1_2 =>
          Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r259_1_0 7 (Holds.combine h.h4 7 (Holds.combine r1_3_4 3 (Holds.combine h.h6 7 (Holds.combine h.h17 3 (Holds.combine h.h9 7 (Holds.combine r257_3_0 3 (Holds.combine r241_1_0 11 (Holds.combine h.h16 3 (Holds.zero x))))))))))) h.one rfl)
        (fun r259_2_0 r259_2_1 r259_2_2 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r254_1_0 7 (Holds.combine h.h19 7 (Holds.combine h.h4 7 (Holds.combine r1_3_4 3 (Holds.combine h.h6 7 (Holds.combine h.h17 3 (Holds.combine h.h9 7 (Holds.combine r257_3_0 3 (Holds.combine r259_2_0 11 (Holds.combine h.h16 3 (Holds.zero x)))))))))))) h.one rfl))
      (fun r258_1_0 r258_1_1 r258_1_2 r258_1_3 r258_1_4 =>
        Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r254_1_0 7 (Holds.combine h.h19 15 (Holds.combine h.h4 15 (Holds.combine r258_1_0 7 (Holds.combine h.h6 15 (Holds.combine h.h17 7 (Holds.combine r1_3_0 7 (Holds.combine r257_3_0 7 (Holds.combine r241_1_0 15 (Holds.combine h.h16 7 (Holds.zero x)))))))))))) h.one rfl)
      (fun r258_2_0 r258_2_1 r258_2_2 r258_2_3 r258_2_4 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r258_2_0 7 (Holds.combine h.h19 7 (Holds.combine h.h4 15 (Holds.combine h.h6 15 (Holds.combine r1_3_0 7 (Holds.combine r241_1_0 15 (Holds.zero x)))))))) h.one rfl)
      (fun r258_3_0 r258_3_1 r258_3_2 r258_3_3 r258_3_4 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r254_1_0 7 (Holds.combine h.h19 7 (Holds.combine h.h4 15 (Holds.combine h.h15 7 (Holds.combine h.h6 15 (Holds.combine r258_3_0 7 (Holds.combine r241_1_0 15 (Holds.zero x))))))))) h.one rfl)
      (fun r258_4_0 r258_4_1 r258_4_2 r258_4_3 r258_4_4 =>
        Holds.contradiction (Holds.combine r258_4_4 9 (Holds.combine h.h4 19 (Holds.zero x))) h.one rfl))
    (fun r257_4_0 r257_4_1 r257_4_2 r257_4_3 r257_4_4 =>
      Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r254_1_0 7 (Holds.combine h.h19 7 (Holds.combine h.h4 15 (Holds.combine r257_4_0 7 (Holds.combine h.h6 15 (Holds.combine h.h15 7 (Holds.combine r255_3_0 7 (Holds.combine r241_1_0 7 (Holds.combine h.h16 7 (Holds.zero x))))))))))) h.one rfl))
  (fun r255_4_0 r255_4_1 r255_4_2 r255_4_3 r255_4_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r254_1_0 7 (Holds.combine h.h19 7 (Holds.combine r255_4_0 7 (Holds.combine h.h15 7 (Holds.combine h.h9 7 (Holds.combine h.h10 7 (Holds.zero x)))))))) h.one rfl))
  (fun r254_2_0 r254_2_1 r254_2_2 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 3 (Holds.combine h.h19 1 (Holds.combine h.h4 3 (Holds.combine r1_3_4 1 (Holds.combine h.h6 3 (Holds.combine r254_2_0 1 (Holds.combine r241_1_0 1 (Holds.zero x))))))))) h.one rfl)

private theorem node241 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_3_0 : Holds x ⟨⟨105312291668557186697918027683670432398123257914813448847854927873,497323236409786642155382248153097941835842831561184836091667428225134756264057707167744,7⟩,true⟩)
    (r1_3_1 : Holds x ⟨⟨497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,14⟩,true⟩)
    (r1_3_2 : Holds x ⟨⟨210624589614216108782516819203130288003912931931982342159744368641,994646472819573284310764496299918781936298982358533882760127190034167157083651379822593,14⟩,true⟩)
    (r1_3_3 : Holds x ⟨⟨210624583337114373395836055368670092792031431702530704755990200321,994646472819573284310764496306195883671685663122368342955339071534396608721055133990913,14⟩,true⟩)
    (r1_3_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852716387533176780162347763379695838560257,497323236409786642155382248159375043571229512325020625514954322803751376046115285630977,14⟩,false⟩)
    (r222_2_0 : Holds x ⟨⟨22300745198530702369698232536985955049930753,497323236409786642155487560438489397661298487981742534932926189163928499155706434289664,7⟩,true⟩)
    (r222_2_1 : Holds x ⟨⟨497323236409786642155382248146820840100456195398838114501868716289624570984443492171777,497323236409786642155592872730157955222140825166137352425388401434697501298879476269057,14⟩,true⟩)
    (r222_2_2 : Holds x ⟨⟨105312291668557560842381785885214553866951667234076115083141840897,994646472819573284310869808585310237761754638779090252373390166057087996168239826599937,14⟩,true⟩) : False :=
  split3 h.w12
  (fun r241_0_0 r241_0_1 r241_0_2 =>
    split5 h.w10
  (fun r242_0_0 r242_0_1 r242_0_2 r242_0_3 r242_0_4 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine r242_0_0 3 (Holds.combine r241_0_0 3 (Holds.combine h.h15 3 (Holds.zero x))))) h.one rfl)
  (fun r242_1_0 r242_1_1 r242_1_2 r242_1_3 r242_1_4 =>
    split5 h.w22
    (fun r245_0_0 r245_0_1 r245_0_2 r245_0_3 r245_0_4 =>
      split5 h.w20
      (fun r246_0_0 r246_0_1 r246_0_2 r246_0_3 r246_0_4 =>
        split5 h.w18
        (fun r247_0_0 r247_0_1 r247_0_2 r247_0_3 r247_0_4 =>
          Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r247_0_0 19 (Holds.combine r246_0_0 19 (Holds.combine h.h15 19 (Holds.zero x))))) h.one rfl)
        (fun r247_1_0 r247_1_1 r247_1_2 r247_1_3 r247_1_4 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r247_1_0 7 (Holds.combine h.h19 15 (Holds.combine r1_3_0 7 (Holds.combine r245_0_0 7 (Holds.combine r222_2_0 7 (Holds.combine h.h16 7 (Holds.zero x)))))))) h.one rfl)
        (fun r247_2_0 r247_2_1 r247_2_2 r247_2_3 r247_2_4 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r247_2_0 7 (Holds.combine h.h19 15 (Holds.combine r1_3_0 7 (Holds.combine r245_0_0 7 (Holds.combine r222_2_0 7 (Holds.combine h.h11 15 (Holds.combine h.h16 7 (Holds.zero x))))))))) h.one rfl)
        (fun r247_3_0 r247_3_1 r247_3_2 r247_3_3 r247_3_4 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r247_3_0 7 (Holds.combine h.h19 7 (Holds.combine r1_3_4 7 (Holds.combine r245_0_0 7 (Holds.combine r222_2_0 7 (Holds.combine r242_1_0 7 (Holds.combine h.h16 23 (Holds.zero x))))))))) h.one rfl)
        (fun r247_4_0 r247_4_1 r247_4_2 r247_4_3 r247_4_4 =>
          Holds.contradiction (Holds.combine h.h14 19 (Holds.combine h.h4 39 (Holds.combine r246_0_0 19 (Holds.combine r247_4_0 19 (Holds.combine h.h15 19 (Holds.zero x)))))) h.one rfl))
      (fun r246_1_0 r246_1_1 r246_1_2 r246_1_3 r246_1_4 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r246_1_0 3 (Holds.combine h.h19 3 (Holds.combine r1_3_0 3 (Holds.combine r245_0_0 3 (Holds.combine r242_1_0 3 (Holds.combine h.h16 7 (Holds.zero x)))))))) h.one rfl)
      (fun r246_2_0 r246_2_1 r246_2_2 r246_2_3 r246_2_4 =>
        split5 h.w26
        (fun r248_0_0 r248_0_1 r248_0_2 r248_0_3 r248_0_4 =>
          Holds.contradiction (Holds.combine h.h14 31 (Holds.combine h.h1 15 (Holds.combine h.h19 15 (Holds.combine r248_0_0 7 (Holds.combine r1_3_0 7 (Holds.combine r245_0_0 7 (Holds.combine r222_2_0 7 (Holds.combine r241_0_2 7 (Holds.combine r242_1_0 15 (Holds.combine h.h10 15 (Holds.combine h.h16 15 (Holds.zero x)))))))))))) h.one rfl)
        (fun r248_1_0 r248_1_1 r248_1_2 r248_1_3 r248_1_4 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r248_1_0 7 (Holds.combine h.h19 15 (Holds.combine r1_3_0 7 (Holds.combine r245_0_0 7 (Holds.combine r222_2_0 7 (Holds.combine h.h16 15 (Holds.zero x)))))))) h.one rfl)
        (fun r248_2_0 r248_2_1 r248_2_2 r248_2_3 r248_2_4 =>
          Holds.contradiction (Holds.combine h.h14 31 (Holds.combine r248_2_0 7 (Holds.combine h.h19 23 (Holds.combine r1_3_0 15 (Holds.combine r245_0_0 15 (Holds.combine r222_2_0 7 (Holds.combine r242_1_0 7 (Holds.combine h.h10 15 (Holds.combine r246_2_0 7 (Holds.combine h.h16 31 (Holds.zero x))))))))))) h.one rfl)
        (fun r248_3_0 r248_3_1 r248_3_2 r248_3_3 r248_3_4 =>
          Holds.contradiction (Holds.combine h.h15 15 (Holds.combine r248_3_0 15 (Holds.combine r245_0_0 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl)
        (fun r248_4_0 r248_4_1 r248_4_2 r248_4_3 r248_4_4 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h1 7 (Holds.combine h.h19 7 (Holds.combine h.h4 7 (Holds.combine r1_3_0 3 (Holds.combine r245_0_0 3 (Holds.combine r222_2_0 3 (Holds.combine r241_0_2 3 (Holds.combine r242_1_0 7 (Holds.combine h.h10 7 (Holds.combine r248_4_0 3 (Holds.combine h.h16 7 (Holds.zero x))))))))))))) h.one rfl))
      (fun r246_3_0 r246_3_1 r246_3_2 r246_3_3 r246_3_4 =>
        Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 3 (Holds.combine h.h19 5 (Holds.combine r1_3_4 1 (Holds.combine r1_3_0 1 (Holds.combine r246_3_0 3 (Holds.combine r222_2_0 3 (Holds.combine r242_1_0 1 (Holds.combine h.h10 3 (Holds.combine h.h16 7 (Holds.zero x))))))))))) h.one rfl)
      (fun r246_4_0 r246_4_1 r246_4_2 r246_4_3 r246_4_4 =>
        Holds.contradiction (Holds.combine h.h14 3 (Holds.combine r246_4_0 3 (Holds.combine h.h19 7 (Holds.combine r1_3_4 3 (Holds.combine r245_0_0 3 (Holds.combine r222_2_0 7 (Holds.combine h.h16 7 (Holds.zero x)))))))) h.one rfl))
    (fun r245_1_0 r245_1_1 r245_1_2 r245_1_3 r245_1_4 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h17 3 (Holds.combine h.h19 3 (Holds.combine r222_2_0 3 (Holds.combine r245_1_0 3 (Holds.zero x)))))) h.one rfl)
    (fun r245_2_0 r245_2_1 r245_2_2 r245_2_3 r245_2_4 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h17 3 (Holds.combine h.h19 3 (Holds.combine r222_2_0 3 (Holds.combine r245_2_0 3 (Holds.combine h.h11 7 (Holds.zero x))))))) h.one rfl)
    (fun r245_3_0 r245_3_1 r245_3_2 r245_3_3 r245_3_4 =>
      Holds.contradiction (Holds.combine h.h6 7 (Holds.combine h.h1 15 (Holds.combine h.h17 7 (Holds.combine h.h4 7 (Holds.combine r245_3_0 7 (Holds.combine r242_1_0 7 (Holds.combine r1_3_1 3 (Holds.combine h.h16 7 (Holds.zero x))))))))) h.one rfl)
    (fun r245_4_0 r245_4_1 r245_4_2 r245_4_3 r245_4_4 =>
      Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h1 15 (Holds.combine r1_3_1 1 (Holds.combine h.h19 3 (Holds.combine h.h4 19 (Holds.combine r241_0_0 7 (Holds.combine h.h6 3 (Holds.combine r222_2_0 3 (Holds.combine r245_4_0 7 (Holds.combine r242_1_0 3 (Holds.combine h.h10 7 (Holds.combine h.h16 11 (Holds.zero x))))))))))))) h.one rfl))
  (fun r242_2_0 r242_2_1 r242_2_2 r242_2_3 r242_2_4 =>
    Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 3 (Holds.combine h.h19 1 (Holds.combine h.h4 1 (Holds.combine r1_3_1 0 (Holds.combine h.h6 1 (Holds.combine r222_2_0 1 (Holds.combine r242_2_0 1 (Holds.combine h.h11 3 (Holds.combine h.h16 1 (Holds.zero x))))))))))) h.one rfl)
  (fun r242_3_0 r242_3_1 r242_3_2 r242_3_3 r242_3_4 =>
    split5 h.w22
    (fun r243_0_0 r243_0_1 r243_0_2 r243_0_3 r243_0_4 =>
      Holds.contradiction (Holds.combine h.h1 7 (Holds.combine r243_0_0 3 (Holds.combine r242_3_0 3 (Holds.combine h.h15 3 (Holds.combine h.h9 3 (Holds.combine h.h10 3 (Holds.combine h.h16 3 (Holds.zero x)))))))) h.one rfl)
    (fun r243_1_0 r243_1_1 r243_1_2 r243_1_3 r243_1_4 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h17 7 (Holds.combine h.h19 7 (Holds.combine r222_2_0 7 (Holds.combine r243_1_0 7 (Holds.zero x)))))) h.one rfl)
    (fun r243_2_0 r243_2_1 r243_2_2 r243_2_3 r243_2_4 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h17 7 (Holds.combine h.h19 7 (Holds.combine r222_2_0 7 (Holds.combine r243_2_0 7 (Holds.combine h.h11 15 (Holds.zero x))))))) h.one rfl)
    (fun r243_3_0 r243_3_1 r243_3_2 r243_3_3 r243_3_4 =>
      split3 h.w6
      (fun r244_0_0 r244_0_1 r244_0_2 =>
        Holds.contradiction (Holds.combine r244_0_0 11 (Holds.combine r242_3_0 11 (Holds.combine h.h15 11 (Holds.combine h.h16 11 (Holds.zero x))))) h.one rfl)
      (fun r244_1_0 r244_1_1 r244_1_2 =>
        Holds.contradiction (Holds.combine h.h17 3 (Holds.combine h.h1 7 (Holds.combine r244_1_0 3 (Holds.combine h.h9 7 (Holds.combine r243_3_0 3 (Holds.combine h.h11 7 (Holds.zero x))))))) h.one rfl)
      (fun r244_2_0 r244_2_1 r244_2_2 =>
        Holds.contradiction (Holds.combine h.h1 7 (Holds.combine h.h4 7 (Holds.combine r242_3_0 3 (Holds.combine h.h6 7 (Holds.combine h.h15 3 (Holds.combine r244_2_0 3 (Holds.combine h.h16 3 (Holds.zero x)))))))) h.one rfl))
    (fun r243_4_0 r243_4_1 r243_4_2 r243_4_3 r243_4_4 =>
      Holds.contradiction (Holds.combine h.h1 15 (Holds.combine h.h4 7 (Holds.combine r242_3_0 3 (Holds.combine h.h6 7 (Holds.combine h.h15 3 (Holds.combine h.h9 3 (Holds.combine h.h10 3 (Holds.combine r243_4_0 3 (Holds.combine h.h16 3 (Holds.zero x)))))))))) h.one rfl))
  (fun r242_4_0 r242_4_1 r242_4_2 r242_4_3 r242_4_4 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine r242_4_0 3 (Holds.combine h.h4 7 (Holds.combine r241_0_0 3 (Holds.combine h.h15 3 (Holds.zero x)))))) h.one rfl))
  (fun r241_1_0 r241_1_1 r241_1_2 =>
    node254 h r1_3_0 r1_3_1 r1_3_2 r1_3_3 r1_3_4 r222_2_0 r222_2_1 r222_2_2 r241_1_0 r241_1_1 r241_1_2)
  (fun r241_2_0 r241_2_1 r241_2_2 =>
    split5 h.w22
  (fun r249_0_0 r249_0_1 r249_0_2 r249_0_3 r249_0_4 =>
    split5 h.w20
    (fun r250_0_0 r250_0_1 r250_0_2 r250_0_3 r250_0_4 =>
      split5 h.w18
      (fun r251_0_0 r251_0_1 r251_0_2 r251_0_3 r251_0_4 =>
        Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r251_0_0 11 (Holds.combine r250_0_0 11 (Holds.combine h.h15 11 (Holds.zero x))))) h.one rfl)
      (fun r251_1_0 r251_1_1 r251_1_2 r251_1_3 r251_1_4 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h19 23 (Holds.combine r249_0_0 11 (Holds.combine r1_3_0 11 (Holds.combine r222_2_0 11 (Holds.combine r251_1_0 11 (Holds.combine h.h16 11 (Holds.zero x)))))))) h.one rfl)
      (fun r251_2_0 r251_2_1 r251_2_2 r251_2_3 r251_2_4 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine h.h19 23 (Holds.combine r249_0_0 11 (Holds.combine r1_3_0 11 (Holds.combine r222_2_0 11 (Holds.combine r251_2_0 11 (Holds.combine h.h11 23 (Holds.combine h.h16 11 (Holds.zero x))))))))) h.one rfl)
      (fun r251_3_0 r251_3_1 r251_3_2 r251_3_3 r251_3_4 =>
        Holds.contradiction (Holds.combine h.h14 3 (Holds.combine r251_3_0 3 (Holds.combine h.h19 7 (Holds.combine r249_0_0 7 (Holds.combine r1_3_4 7 (Holds.combine r250_0_0 3 (Holds.combine r222_2_0 7 (Holds.combine h.h15 3 (Holds.combine r241_2_2 3 (Holds.combine h.h16 15 (Holds.zero x))))))))))) h.one rfl)
      (fun r251_4_0 r251_4_1 r251_4_2 r251_4_3 r251_4_4 =>
        Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h4 23 (Holds.combine r250_0_0 11 (Holds.combine h.h15 11 (Holds.combine r251_4_0 11 (Holds.zero x)))))) h.one rfl))
    (fun r250_1_0 r250_1_1 r250_1_2 r250_1_3 r250_1_4 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine r250_1_0 3 (Holds.combine h.h19 3 (Holds.combine r249_0_0 3 (Holds.combine r1_3_4 3 (Holds.combine r222_2_0 3 (Holds.combine r241_2_0 3 (Holds.combine h.h16 11 (Holds.zero x))))))))) h.one rfl)
    (fun r250_2_0 r250_2_1 r250_2_2 r250_2_3 r250_2_4 =>
      split5 h.w26
      (fun r252_0_0 r252_0_1 r252_0_2 r252_0_3 r252_0_4 =>
        split3 h.w28
        (fun r253_0_0 r253_0_1 r253_0_2 =>
          Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r253_0_0 23 (Holds.combine r252_0_0 23 (Holds.combine h.h15 23 (Holds.zero x))))) h.one rfl)
        (fun r253_1_0 r253_1_1 r253_1_2 =>
          Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 7 (Holds.combine h.h19 3 (Holds.combine r252_0_0 1 (Holds.combine r1_3_4 1 (Holds.combine h.h6 3 (Holds.combine r222_2_0 3 (Holds.combine h.h15 1 (Holds.combine r241_2_1 1 (Holds.combine h.h10 3 (Holds.combine r253_1_0 1 (Holds.combine h.h16 3 (Holds.zero x))))))))))))) h.one rfl)
        (fun r253_2_0 r253_2_1 r253_2_2 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h1 15 (Holds.combine h.h19 15 (Holds.combine r252_0_0 7 (Holds.combine r1_3_4 7 (Holds.combine h.h6 15 (Holds.combine r222_2_0 15 (Holds.combine h.h15 7 (Holds.combine r253_2_0 7 (Holds.combine h.h16 15 (Holds.zero x))))))))))) h.one rfl))
      (fun r252_1_0 r252_1_1 r252_1_2 r252_1_3 r252_1_4 =>
        Holds.contradiction (Holds.combine h.h14 31 (Holds.combine h.h19 31 (Holds.combine r249_0_0 15 (Holds.combine r1_3_0 15 (Holds.combine r222_2_0 15 (Holds.combine r252_1_0 15 (Holds.combine h.h16 31 (Holds.zero x)))))))) h.one rfl)
      (fun r252_2_0 r252_2_1 r252_2_2 r252_2_3 r252_2_4 =>
        Holds.contradiction (Holds.combine h.h14 23 (Holds.combine r1_3_0 7 (Holds.combine h.h19 23 (Holds.combine r249_0_0 15 (Holds.combine r1_3_4 7 (Holds.combine r222_2_0 15 (Holds.combine r252_2_0 7 (Holds.combine r241_2_0 7 (Holds.combine h.h10 15 (Holds.combine r250_2_0 7 (Holds.combine h.h16 39 (Holds.zero x)))))))))))) h.one rfl)
      (fun r252_3_0 r252_3_1 r252_3_2 r252_3_3 r252_3_4 =>
        Holds.contradiction (Holds.combine r249_0_0 15 (Holds.combine r252_3_0 15 (Holds.combine h.h15 15 (Holds.combine h.h16 15 (Holds.zero x))))) h.one rfl)
      (fun r252_4_0 r252_4_1 r252_4_2 r252_4_3 r252_4_4 =>
        Holds.contradiction (Holds.combine r241_2_1 3 (Holds.combine h.h1 7 (Holds.combine h.h19 7 (Holds.combine r249_0_0 3 (Holds.combine r1_3_4 3 (Holds.combine r222_2_0 7 (Holds.combine h.h15 3 (Holds.combine h.h10 7 (Holds.combine r252_4_0 3 (Holds.combine h.h16 11 (Holds.zero x))))))))))) h.one rfl))
    (fun r250_3_0 r250_3_1 r250_3_2 r250_3_3 r250_3_4 =>
      Holds.contradiction (Holds.combine r250_3_0 3 (Holds.combine h.h1 3 (Holds.combine h.h19 5 (Holds.combine r1_3_4 3 (Holds.combine r222_2_0 5 (Holds.combine r241_2_0 1 (Holds.combine h.h10 3 (Holds.combine h.h16 9 (Holds.zero x))))))))) h.one rfl)
    (fun r250_4_0 r250_4_1 r250_4_2 r250_4_3 r250_4_4 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine r250_4_0 3 (Holds.combine h.h19 7 (Holds.combine r249_0_0 3 (Holds.combine r1_3_4 3 (Holds.combine r222_2_0 7 (Holds.combine h.h16 7 (Holds.zero x)))))))) h.one rfl))
  (fun r249_1_0 r249_1_1 r249_1_2 r249_1_3 r249_1_4 =>
    Holds.contradiction (Holds.combine h.h19 5 (Holds.combine r249_1_0 5 (Holds.combine r222_2_0 5 (Holds.combine h.h14 5 (Holds.combine h.h17 5 (Holds.zero x)))))) h.one rfl)
  (fun r249_2_0 r249_2_1 r249_2_2 r249_2_3 r249_2_4 =>
    Holds.contradiction (Holds.combine h.h19 5 (Holds.combine r249_2_0 5 (Holds.combine r222_2_0 5 (Holds.combine h.h14 5 (Holds.combine h.h11 11 (Holds.combine h.h17 5 (Holds.zero x))))))) h.one rfl)
  (fun r249_3_0 r249_3_1 r249_3_2 r249_3_3 r249_3_4 =>
    Holds.contradiction (Holds.combine h.h17 3 (Holds.combine h.h1 7 (Holds.combine h.h19 3 (Holds.combine h.h4 3 (Holds.combine r1_3_4 1 (Holds.combine h.h6 3 (Holds.combine r222_2_0 3 (Holds.combine r241_2_0 3 (Holds.combine r249_3_0 3 (Holds.combine h.h11 3 (Holds.combine h.h16 7 (Holds.zero x)))))))))))) h.one rfl)
  (fun r249_4_0 r249_4_1 r249_4_2 r249_4_3 r249_4_4 =>
    Holds.contradiction (Holds.combine r241_2_1 1 (Holds.combine h.h1 7 (Holds.combine h.h19 3 (Holds.combine h.h4 3 (Holds.combine r1_3_4 1 (Holds.combine h.h6 3 (Holds.combine r222_2_0 3 (Holds.combine h.h10 3 (Holds.combine r249_4_0 3 (Holds.combine h.h16 7 (Holds.zero x))))))))))) h.one rfl))

private theorem node222 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_3_0 : Holds x ⟨⟨105312291668557186697918027683670432398123257914813448847854927873,497323236409786642155382248153097941835842831561184836091667428225134756264057707167744,7⟩,true⟩)
    (r1_3_1 : Holds x ⟨⟨497323236409786642155487560444766499022540749588867177296148994729690930243438825701377,497323236409786642155487560444766499022540749588869835751982108236408209182372298489857,14⟩,true⟩)
    (r1_3_2 : Holds x ⟨⟨210624589614216108782516819203130288003912931931982342159744368641,994646472819573284310764496299918781936298982358533882760127190034167157083651379822593,14⟩,true⟩)
    (r1_3_3 : Holds x ⟨⟨210624583337114373395836055368670092792031431702530704755990200321,994646472819573284310764496306195883671685663122368342955339071534396608721055133990913,14⟩,true⟩)
    (r1_3_4 : Holds x ⟨⟨497323236409786642155592872730157954473851986852716387533176780162347763379695838560257,497323236409786642155382248159375043571229512325020625514954322803751376046115285630977,14⟩,false⟩) : False :=
  split3 h.w38
    (fun r222_0_0 r222_0_1 r222_0_2 =>
      Holds.contradiction (Holds.combine r222_0_0 7 (Holds.combine r1_3_0 7 (Holds.combine h.h15 7 (Holds.combine h.h16 7 (Holds.zero x))))) h.one rfl)
    (fun r222_1_0 r222_1_1 r222_1_2 =>
      node223 h r1_3_0 r1_3_1 r1_3_2 r1_3_3 r1_3_4 r222_1_0 r222_1_1 r222_1_2)
    (fun r222_2_0 r222_2_1 r222_2_2 =>
      node241 h r1_3_0 r1_3_1 r1_3_2 r1_3_3 r1_3_4 r222_2_0 r222_2_1 r222_2_2)

private theorem node370 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_4_0 : Holds x ⟨⟨6277101735386680763835789423286894578616619782057578463233,497323236409786642155487560438489397287154068825032717100778656904432949930847983632384,7⟩,true⟩)
    (r1_4_1 : Holds x ⟨⟨497323236409786642155382248159375043571229512325020625514954322803751376046115285630977,497323236409786642155592872730157954473851986852716387533176780162347763379695838560257,14⟩,true⟩)
    (r1_4_2 : Holds x ⟨⟨497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,14⟩,true⟩)
    (r1_4_3 : Holds x ⟨⟨105312304222760657471279555355249278892684252633788675369467904001,994646472819573284310869808585310237387610219622381763769238418713465350750441656287233,14⟩,true⟩)
    (r1_4_4 : Holds x ⟨⟨105312297945658922084598791520789083680802752404337037965713735681,994646472819573284310869808591587339122996900386216223964450300213694802387845410455553,14⟩,true⟩)
    (r358_1_0 : Holds x ⟨⟨29642774844752946028434172162224104432737861272934607535636859778674122693804033,1766847064778384329583671645162075226974544040192799048941120989685612544,7⟩,true⟩)
    (r358_1_1 : Holds x ⟨⟨29642776611600010806818501745521605197957122298949127552796258539411555154395137,29642776611600010806818501746269893991669054196008167904075558900178669604438017,14⟩,true⟩)
    (r358_1_2 : Holds x ⟨⟨59285549689505892056868344324822353262331688494398735246918092104214672274620417,3533694129556768659166969145927294488000558560209953725335375552484212737,14⟩,false⟩)
    (r358_1_3 : Holds x ⟨⟨59285549689505892056868344324822353284632433692929358388449088010380164118609921,3533694129556768659166969145904993742802027937068422729429210060640223233,14⟩,false⟩)
    (r358_1_4 : Holds x ⟨⟨59285551456352956835252673907745709608394238373353111946892677678954446680227841,1766847064778384329584045789581231938121604183509979139760635778078605313,14⟩,false⟩) : False :=
  split5 h.w26
  (fun r370_0_0 r370_0_1 r370_0_2 r370_0_3 r370_0_4 =>
    split3 h.w12
  (fun r371_0_0 r371_0_1 r371_0_2 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine r370_0_0 3 (Holds.combine r1_4_1 1 (Holds.combine r358_1_2 1 (Holds.combine h.h8 3 (Holds.combine h.h15 3 (Holds.combine h.h11 3 (Holds.combine r371_0_0 3 (Holds.zero x)))))))))) h.one rfl)
  (fun r371_1_0 r371_1_1 r371_1_2 =>
    split3 h.w28
    (fun r372_0_0 r372_0_1 r372_0_2 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r372_0_0 7 (Holds.combine r370_0_0 7 (Holds.combine h.h15 7 (Holds.zero x))))) h.one rfl)
    (fun r372_1_0 r372_1_1 r372_1_2 =>
      Holds.contradiction (Holds.combine h.h14 1 (Holds.combine h.h1 7 (Holds.combine r372_1_0 1 (Holds.combine r370_0_0 1 (Holds.combine h.h6 3 (Holds.combine r358_1_2 1 (Holds.combine h.h8 3 (Holds.combine h.h15 1 (Holds.zero x))))))))) h.one rfl)
    (fun r372_2_0 r372_2_1 r372_2_2 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h19 15 (Holds.combine r370_0_0 7 (Holds.combine r1_4_4 7 (Holds.combine h.h15 7 (Holds.combine r372_2_0 7 (Holds.zero x))))))) h.one rfl))
  (fun r371_2_0 r371_2_1 r371_2_2 =>
    Holds.contradiction (Holds.combine r371_2_0 7 (Holds.combine r358_1_0 7 (Holds.combine h.h16 7 (Holds.combine h.h17 7 (Holds.zero x))))) h.one rfl))
  (fun r370_1_0 r370_1_1 r370_1_2 r370_1_3 r370_1_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r370_1_0 7 (Holds.combine h.h19 7 (Holds.combine r1_4_0 7 (Holds.combine h.h17 7 (Holds.zero x)))))) h.one rfl)
  (fun r370_2_0 r370_2_1 r370_2_2 r370_2_3 r370_2_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r370_2_0 7 (Holds.combine h.h19 7 (Holds.combine r1_4_0 7 (Holds.combine h.h11 15 (Holds.combine h.h17 7 (Holds.zero x))))))) h.one rfl)
  (fun r370_3_0 r370_3_1 r370_3_2 r370_3_3 r370_3_4 =>
    split5 h.w22
  (fun r373_0_0 r373_0_1 r373_0_2 r373_0_3 r373_0_4 =>
    Holds.contradiction (Holds.combine r373_0_0 3 (Holds.combine r370_3_0 3 (Holds.combine h.h15 3 (Holds.combine h.h16 3 (Holds.zero x))))) h.one rfl)
  (fun r373_1_0 r373_1_1 r373_1_2 r373_1_3 r373_1_4 =>
    split3 h.w12
    (fun r379_0_0 r379_0_1 r379_0_2 =>
      split3 h.w38
      (fun r380_0_0 r380_0_1 r380_0_2 =>
        Holds.contradiction (Holds.combine r380_0_0 7 (Holds.combine r1_4_0 7 (Holds.combine r370_3_0 7 (Holds.combine h.h15 15 (Holds.combine r373_1_0 7 (Holds.combine h.h17 15 (Holds.zero x))))))) h.one rfl)
      (fun r380_1_0 r380_1_1 r380_1_2 =>
        split5 h.w10
        (fun r381_0_0 r381_0_1 r381_0_2 r381_0_3 r381_0_4 =>
          Holds.contradiction (Holds.combine r381_0_0 7 (Holds.combine r379_0_0 7 (Holds.combine h.h14 7 (Holds.combine h.h15 7 (Holds.zero x))))) h.one rfl)
        (fun r381_1_0 r381_1_1 r381_1_2 r381_1_3 r381_1_4 =>
          Holds.contradiction (Holds.combine r1_4_1 7 (Holds.combine r381_1_0 3 (Holds.combine r379_0_0 3 (Holds.combine r358_1_1 3 (Holds.combine r380_1_0 7 (Holds.combine h.h14 11 (Holds.combine r370_3_0 7 (Holds.combine h.h15 3 (Holds.combine h.h19 7 (Holds.combine h.h11 15 (Holds.combine h.h17 7 (Holds.zero x)))))))))))) h.one rfl)
        (fun r381_2_0 r381_2_1 r381_2_2 r381_2_3 r381_2_4 =>
          Holds.contradiction (Holds.combine r1_4_1 5 (Holds.combine r381_2_0 5 (Holds.combine r370_3_0 5 (Holds.combine h.h11 11 (Holds.combine h.h17 5 (Holds.zero x)))))) h.one rfl)
        (fun r381_3_0 r381_3_1 r381_3_2 r381_3_3 r381_3_4 =>
          Holds.contradiction (Holds.combine r1_4_1 3 (Holds.combine h.h1 3 (Holds.combine r379_0_0 1 (Holds.combine r358_1_1 1 (Holds.combine r380_1_0 3 (Holds.combine h.h14 5 (Holds.combine r381_3_0 1 (Holds.combine h.h8 3 (Holds.combine h.h15 1 (Holds.combine h.h19 3 (Holds.combine h.h11 7 (Holds.zero x)))))))))))) h.one rfl)
        (fun r381_4_0 r381_4_1 r381_4_2 r381_4_3 r381_4_4 =>
          Holds.contradiction (Holds.combine r1_4_1 3 (Holds.combine r381_4_0 3 (Holds.combine r379_0_0 3 (Holds.combine r358_1_1 3 (Holds.combine r380_1_0 7 (Holds.combine h.h14 11 (Holds.combine h.h8 7 (Holds.combine h.h15 3 (Holds.combine h.h19 7 (Holds.combine h.h11 7 (Holds.zero x))))))))))) h.one rfl))
      (fun r380_2_0 r380_2_1 r380_2_2 =>
        Holds.contradiction (Holds.combine h.h19 7 (Holds.combine r380_2_0 7 (Holds.combine h.h14 7 (Holds.combine r373_1_0 7 (Holds.combine h.h17 7 (Holds.zero x)))))) h.one rfl))
    (fun r379_1_0 r379_1_1 r379_1_2 =>
      split3 h.w38
      (fun r382_0_0 r382_0_1 r382_0_2 =>
        Holds.contradiction (Holds.combine r382_0_0 7 (Holds.combine r1_4_0 7 (Holds.combine r370_3_0 7 (Holds.combine h.h15 15 (Holds.combine r373_1_0 7 (Holds.combine h.h17 15 (Holds.zero x))))))) h.one rfl)
      (fun r382_1_0 r382_1_1 r382_1_2 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h19 7 (Holds.combine r358_1_1 3 (Holds.combine r382_1_0 7 (Holds.combine h.h6 7 (Holds.combine h.h8 7 (Holds.combine r379_1_0 7 (Holds.zero x)))))))) h.one rfl)
      (fun r382_2_0 r382_2_1 r382_2_2 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h19 7 (Holds.combine r382_2_0 7 (Holds.combine r373_1_0 7 (Holds.combine h.h17 7 (Holds.zero x)))))) h.one rfl))
    (fun r379_2_0 r379_2_1 r379_2_2 =>
      Holds.contradiction (Holds.combine r1_4_1 3 (Holds.combine r358_1_0 3 (Holds.combine r370_3_0 3 (Holds.combine r379_2_0 3 (Holds.combine h.h15 3 (Holds.combine r373_1_0 3 (Holds.combine h.h17 11 (Holds.zero x)))))))) h.one rfl))
  (fun r373_2_0 r373_2_1 r373_2_2 r373_2_3 r373_2_4 =>
    Holds.contradiction (Holds.combine r373_2_1 1 (Holds.combine h.h11 3 (Holds.zero x))) h.one rfl)
  (fun r373_3_0 r373_3_1 r373_3_2 r373_3_3 r373_3_4 =>
    split3 h.w12
    (fun r374_0_0 r374_0_1 r374_0_2 =>
      split3 h.w14
      (fun r375_0_0 r375_0_1 r375_0_2 =>
        Holds.contradiction (Holds.combine r375_0_0 7 (Holds.combine r373_3_0 7 (Holds.combine h.h16 7 (Holds.combine h.h17 7 (Holds.zero x))))) h.one rfl)
      (fun r375_1_0 r375_1_1 r375_1_2 =>
        Holds.contradiction (Holds.combine r1_4_1 3 (Holds.combine h.h1 7 (Holds.combine r375_1_0 3 (Holds.combine r373_3_0 3 (Holds.combine h.h8 7 (Holds.combine h.h16 3 (Holds.combine h.h11 7 (Holds.combine h.h17 3 (Holds.zero x))))))))) h.one rfl)
      (fun r375_2_0 r375_2_1 r375_2_2 =>
        Holds.contradiction (Holds.combine r375_2_0 7 (Holds.combine r374_0_0 7 (Holds.combine h.h4 15 (Holds.combine h.h14 7 (Holds.zero x))))) h.one rfl))
    (fun r374_1_0 r374_1_1 r374_1_2 =>
      split3 h.w46
      (fun r376_0_0 r376_0_1 r376_0_2 =>
        Holds.contradiction (Holds.combine r376_0_0 23 (Holds.combine h.h30 11 (Holds.combine r1_4_0 11 (Holds.combine r373_3_0 23 (Holds.combine h.h15 11 (Holds.combine h.h16 23 (Holds.combine h.h11 23 (Holds.combine h.h17 35 (Holds.zero x))))))))) h.one rfl)
      (fun r376_1_0 r376_1_1 r376_1_2 =>
        split3 h.w14
        (fun r377_0_0 r377_0_1 r377_0_2 =>
          Holds.contradiction (Holds.combine r377_0_0 19 (Holds.combine r373_3_0 19 (Holds.combine h.h16 19 (Holds.combine h.h17 19 (Holds.zero x))))) h.one rfl)
        (fun r377_1_0 r377_1_1 r377_1_2 =>
          Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r377_1_0 7 (Holds.combine r374_1_0 11 (Holds.combine h.h4 7 (Holds.combine h.h6 7 (Holds.combine r373_3_0 3 (Holds.combine h.h8 7 (Holds.combine h.h16 3 (Holds.combine h.h17 3 (Holds.zero x)))))))))) h.one rfl)
        (fun r377_2_0 r377_2_1 r377_2_2 =>
          Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h19 7 (Holds.combine r377_2_0 11 (Holds.combine h.h4 7 (Holds.combine h.h6 7 (Holds.combine r373_3_0 3 (Holds.combine h.h8 7 (Holds.combine h.h16 3 (Holds.combine r376_1_0 7 (Holds.combine h.h17 3 (Holds.zero x))))))))))) h.one rfl))
      (fun r376_2_0 r376_2_1 r376_2_2 =>
        split3 h.w30
        (fun r378_0_0 r378_0_1 r378_0_2 =>
          Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r378_0_0 11 (Holds.combine h.h19 11 (Holds.combine r376_2_0 11 (Holds.combine h.h17 11 (Holds.zero x)))))) h.one rfl)
        (fun r378_1_0 r378_1_1 r378_1_2 =>
          Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r378_1_0 11 (Holds.combine h.h19 11 (Holds.combine r376_2_0 11 (Holds.combine h.h11 23 (Holds.combine h.h17 11 (Holds.zero x))))))) h.one rfl)
        (fun r378_2_0 r378_2_1 r378_2_2 =>
          Holds.contradiction (Holds.combine h.h1 15 (Holds.combine h.h4 7 (Holds.combine h.h6 7 (Holds.combine r373_3_0 3 (Holds.combine h.h8 7 (Holds.combine h.h16 3 (Holds.combine r378_2_0 3 (Holds.zero x)))))))) h.one rfl)))
    (fun r374_2_0 r374_2_1 r374_2_2 =>
      Holds.contradiction (Holds.combine r374_2_0 11 (Holds.combine h.h1 7 (Holds.combine h.h19 7 (Holds.combine h.h4 7 (Holds.combine r1_4_0 3 (Holds.combine h.h29 3 (Holds.combine r373_3_0 11 (Holds.combine h.h15 3 (Holds.combine h.h16 11 (Holds.combine h.h11 7 (Holds.combine h.h17 15 (Holds.zero x)))))))))))) h.one rfl))
  (fun r373_4_0 r373_4_1 r373_4_2 r373_4_3 r373_4_4 =>
    Holds.contradiction (Holds.combine r373_4_0 1 (Holds.combine h.h1 3 (Holds.combine h.h4 3 (Holds.combine h.h6 3 (Holds.combine r370_3_0 1 (Holds.combine h.h15 1 (Holds.combine h.h16 1 (Holds.zero x)))))))) h.one rfl))
  (fun r370_4_0 r370_4_1 r370_4_2 r370_4_3 r370_4_4 =>
    Holds.contradiction (Holds.combine h.h1 7 (Holds.combine h.h4 3 (Holds.combine h.h6 3 (Holds.combine r358_1_2 1 (Holds.combine h.h8 3 (Holds.combine h.h15 3 (Holds.combine r370_4_0 3 (Holds.zero x)))))))) h.one rfl)

private theorem node383 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_4_0 : Holds x ⟨⟨6277101735386680763835789423286894578616619782057578463233,497323236409786642155487560438489397287154068825032717100778656904432949930847983632384,7⟩,true⟩)
    (r1_4_1 : Holds x ⟨⟨497323236409786642155382248159375043571229512325020625514954322803751376046115285630977,497323236409786642155592872730157954473851986852716387533176780162347763379695838560257,14⟩,true⟩)
    (r1_4_2 : Holds x ⟨⟨497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,14⟩,true⟩)
    (r1_4_3 : Holds x ⟨⟨105312304222760657471279555355249278892684252633788675369467904001,994646472819573284310869808585310237387610219622381763769238418713465350750441656287233,14⟩,true⟩)
    (r1_4_4 : Holds x ⟨⟨105312297945658922084598791520789083680802752404337037965713735681,994646472819573284310869808591587339122996900386216223964450300213694802387845410455553,14⟩,true⟩)
    (r358_2_0 : Holds x ⟨⟨1766847064778384329583297500765219261026014520017154676394254562798600193,29642774844752946028434172162598248829593827221464127711281232325540549580816384,7⟩,true⟩)
    (r358_2_1 : Holds x ⟨⟨3533694129556768659166969145927294488000558560209953725335375552484212737,59285549689505892056868344324822353262331688494398735246918092104214672274620417,14⟩,true⟩)
    (r358_2_2 : Holds x ⟨⟨3533694129556768659166595001530438522052029040034314075154991995259191297,59285549689505892056868344325196497659187654442928255422557742284598229499641857,14⟩,true⟩)
    (r358_2_3 : Holds x ⟨⟨29642776611600010806818501745895749617113833446009270869966904625960604223406081,29642776611600010806818501745895749572512343048948024586904912813629620535427073,14⟩,false⟩)
    (r358_2_4 : Holds x ⟨⟨29642778378447075585202831328819105940875638126433024428410494294534886785024001,29642774844752946028434172162972393248750538368524271028461323145055337973809153,14⟩,false⟩) : False :=
  split5 h.w26
  (fun r383_0_0 r383_0_1 r383_0_2 r383_0_3 r383_0_4 =>
    split3 h.w28
  (fun r384_0_0 r384_0_1 r384_0_2 =>
    Holds.contradiction (Holds.combine h.h14 5 (Holds.combine r384_0_0 5 (Holds.combine r383_0_0 5 (Holds.combine h.h15 5 (Holds.zero x))))) h.one rfl)
  (fun r384_1_0 r384_1_1 r384_1_2 =>
    split3 h.w54
    (fun r385_0_0 r385_0_1 r385_0_2 =>
      split3 h.w58
      (fun r386_0_0 r386_0_1 r386_0_2 =>
        Holds.contradiction (Holds.combine h.h14 31 (Holds.combine h.h30 15 (Holds.combine h.h19 15 (Holds.combine r385_0_0 7 (Holds.combine r386_0_0 7 (Holds.combine r1_4_4 7 (Holds.combine r384_1_0 15 (Holds.combine h.h8 15 (Holds.combine h.h15 7 (Holds.combine h.h10 15 (Holds.combine h.h16 7 (Holds.zero x)))))))))))) h.one rfl)
      (fun r386_1_0 r386_1_1 r386_1_2 =>
        Holds.contradiction (Holds.combine h.h14 39 (Holds.combine h.h30 7 (Holds.combine h.h19 23 (Holds.combine r385_0_0 7 (Holds.combine r383_0_0 7 (Holds.combine r1_4_4 7 (Holds.combine r384_1_0 15 (Holds.combine h.h8 15 (Holds.combine r386_1_0 7 (Holds.combine h.h10 15 (Holds.combine h.h16 7 (Holds.zero x)))))))))))) h.one rfl)
      (fun r386_2_0 r386_2_1 r386_2_2 =>
        Holds.contradiction (Holds.combine r386_2_0 31 (Holds.combine r385_0_0 31 (Holds.combine h.h15 31 (Holds.combine h.h16 31 (Holds.zero x))))) h.one rfl))
    (fun r385_1_0 r385_1_1 r385_1_2 =>
      Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h7 7 (Holds.combine h.h19 7 (Holds.combine r384_1_0 7 (Holds.combine h.h8 7 (Holds.combine r385_1_0 7 (Holds.zero x))))))) h.one rfl)
    (fun r385_2_0 r385_2_1 r385_2_2 =>
      split3 h.w46
      (fun r387_0_0 r387_0_1 r387_0_2 =>
        Holds.contradiction (Holds.combine r387_0_0 23 (Holds.combine r385_2_0 23 (Holds.combine h.h16 23 (Holds.combine h.h17 23 (Holds.zero x))))) h.one rfl)
      (fun r387_1_0 r387_1_1 r387_1_2 =>
        Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r1_4_1 3 (Holds.combine h.h19 7 (Holds.combine r384_1_0 7 (Holds.combine h.h8 7 (Holds.combine h.h10 7 (Holds.combine r387_1_0 7 (Holds.zero x)))))))) h.one rfl)
      (fun r387_2_0 r387_2_1 r387_2_2 =>
        split3 h.w30
        (fun r388_0_0 r388_0_1 r388_0_2 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h19 15 (Holds.combine r387_2_0 15 (Holds.combine r388_0_0 15 (Holds.combine h.h17 15 (Holds.zero x)))))) h.one rfl)
        (fun r388_1_0 r388_1_1 r388_1_2 =>
          Holds.contradiction (Holds.combine h.h14 19 (Holds.combine r388_1_0 11 (Holds.combine h.h19 3 (Holds.combine h.h4 7 (Holds.combine r387_2_0 3 (Holds.combine h.h6 7 (Holds.combine r384_1_0 15 (Holds.combine h.h8 7 (Holds.combine h.h10 7 (Holds.combine h.h17 3 (Holds.zero x))))))))))) h.one rfl)
        (fun r388_2_0 r388_2_1 r388_2_2 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine h.h30 11 (Holds.combine h.h19 15 (Holds.combine h.h4 7 (Holds.combine r387_2_0 3 (Holds.combine h.h6 7 (Holds.combine r388_2_0 15 (Holds.combine h.h8 7 (Holds.combine h.h10 7 (Holds.combine h.h17 3 (Holds.zero x))))))))))) h.one rfl))))
  (fun r384_2_0 r384_2_1 r384_2_2 =>
    Holds.contradiction (Holds.combine h.h14 5 (Holds.combine r384_2_0 5 (Holds.combine h.h19 11 (Holds.combine r383_0_0 5 (Holds.combine r1_4_4 5 (Holds.combine h.h15 5 (Holds.zero x))))))) h.one rfl))
  (fun r383_1_0 r383_1_1 r383_1_2 r383_1_3 r383_1_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r383_1_0 7 (Holds.combine h.h19 7 (Holds.combine r1_4_0 7 (Holds.combine h.h17 7 (Holds.zero x)))))) h.one rfl)
  (fun r383_2_0 r383_2_1 r383_2_2 r383_2_3 r383_2_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r383_2_0 7 (Holds.combine h.h19 7 (Holds.combine r1_4_0 7 (Holds.combine r358_2_1 7 (Holds.combine h.h10 15 (Holds.combine h.h17 7 (Holds.zero x)))))))) h.one rfl)
  (fun r383_3_0 r383_3_1 r383_3_2 r383_3_3 r383_3_4 =>
    split3 h.w54
  (fun r389_0_0 r389_0_1 r389_0_2 =>
    Holds.contradiction (Holds.combine r358_2_1 7 (Holds.combine h.h30 7 (Holds.combine r389_0_0 15 (Holds.combine r1_4_0 7 (Holds.combine r383_3_0 15 (Holds.combine h.h15 23 (Holds.combine h.h10 15 (Holds.combine h.h16 15 (Holds.combine h.h17 7 (Holds.zero x)))))))))) h.one rfl)
  (fun r389_1_0 r389_1_1 r389_1_2 =>
    split5 h.w22
    (fun r390_0_0 r390_0_1 r390_0_2 r390_0_3 r390_0_4 =>
      Holds.contradiction (Holds.combine r390_0_0 11 (Holds.combine r383_3_0 11 (Holds.combine h.h15 11 (Holds.combine h.h16 11 (Holds.zero x))))) h.one rfl)
    (fun r390_1_0 r390_1_1 r390_1_2 r390_1_3 r390_1_4 =>
      split3 h.w38
      (fun r391_0_0 r391_0_1 r391_0_2 =>
        Holds.contradiction (Holds.combine r391_0_0 15 (Holds.combine r1_4_0 15 (Holds.combine r383_3_0 15 (Holds.combine h.h15 31 (Holds.combine r390_1_0 15 (Holds.combine h.h17 31 (Holds.zero x))))))) h.one rfl)
      (fun r391_1_0 r391_1_1 r391_1_2 =>
        Holds.contradiction (Holds.combine h.h14 11 (Holds.combine h.h19 3 (Holds.combine r1_4_1 3 (Holds.combine h.h4 7 (Holds.combine r391_1_0 3 (Holds.combine h.h6 7 (Holds.combine r358_2_0 7 (Holds.combine r383_3_0 7 (Holds.combine h.h15 7 (Holds.combine r390_1_0 3 (Holds.combine h.h17 3 (Holds.zero x)))))))))))) h.one rfl)
      (fun r391_2_0 r391_2_1 r391_2_2 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h19 7 (Holds.combine r391_2_0 7 (Holds.combine r390_1_0 7 (Holds.combine h.h17 7 (Holds.zero x)))))) h.one rfl))
    (fun r390_2_0 r390_2_1 r390_2_2 r390_2_3 r390_2_4 =>
      Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r390_2_0 3 (Holds.combine h.h4 7 (Holds.combine h.h6 7 (Holds.combine r358_2_0 7 (Holds.combine r383_3_0 3 (Holds.combine h.h15 3 (Holds.combine h.h16 3 (Holds.zero x))))))))) h.one rfl)
    (fun r390_3_0 r390_3_1 r390_3_2 r390_3_3 r390_3_4 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h19 3 (Holds.combine r390_3_0 7 (Holds.combine h.h4 7 (Holds.combine r389_1_0 3 (Holds.combine h.h6 7 (Holds.combine r358_2_1 7 (Holds.combine r383_3_0 3 (Holds.combine h.h15 3 (Holds.combine h.h16 3 (Holds.zero x))))))))))) h.one rfl)
    (fun r390_4_0 r390_4_1 r390_4_2 r390_4_3 r390_4_4 =>
      Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h19 3 (Holds.combine h.h4 7 (Holds.combine r389_1_0 3 (Holds.combine h.h6 7 (Holds.combine r390_4_0 7 (Holds.combine r383_3_0 3 (Holds.combine h.h15 3 (Holds.combine h.h16 3 (Holds.zero x)))))))))) h.one rfl))
  (fun r389_2_0 r389_2_1 r389_2_2 =>
    split3 h.w46
    (fun r392_0_0 r392_0_1 r392_0_2 =>
      Holds.contradiction (Holds.combine r392_0_0 3 (Holds.combine r389_2_0 3 (Holds.combine h.h16 3 (Holds.combine h.h17 3 (Holds.zero x))))) h.one rfl)
    (fun r392_1_0 r392_1_1 r392_1_2 =>
      split5 h.w22
      (fun r393_0_0 r393_0_1 r393_0_2 r393_0_3 r393_0_4 =>
        Holds.contradiction (Holds.combine r393_0_0 11 (Holds.combine r383_3_0 11 (Holds.combine h.h15 11 (Holds.combine h.h16 11 (Holds.zero x))))) h.one rfl)
      (fun r393_1_0 r393_1_1 r393_1_2 r393_1_3 r393_1_4 =>
        split3 h.w38
        (fun r394_0_0 r394_0_1 r394_0_2 =>
          Holds.contradiction (Holds.combine r394_0_0 27 (Holds.combine r393_1_0 27 (Holds.combine r1_4_0 27 (Holds.combine r383_3_0 27 (Holds.combine h.h15 55 (Holds.combine h.h17 55 (Holds.zero x))))))) h.one rfl)
        (fun r394_1_0 r394_1_1 r394_1_2 =>
          Holds.contradiction (Holds.combine h.h14 11 (Holds.combine r393_1_0 5 (Holds.combine r1_4_1 5 (Holds.combine h.h4 7 (Holds.combine r358_2_1 7 (Holds.combine h.h6 7 (Holds.combine h.h19 11 (Holds.combine r383_3_0 9 (Holds.combine h.h15 9 (Holds.combine r389_2_1 7 (Holds.combine r394_1_0 9 (Holds.combine r392_1_0 1 (Holds.zero x))))))))))))) h.one rfl)
        (fun r394_2_0 r394_2_1 r394_2_2 =>
          Holds.contradiction (Holds.combine h.h14 15 (Holds.combine r393_1_0 15 (Holds.combine r394_2_0 15 (Holds.combine h.h19 15 (Holds.combine h.h17 15 (Holds.zero x)))))) h.one rfl))
      (fun r393_2_0 r393_2_1 r393_2_2 r393_2_3 r393_2_4 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r393_2_0 3 (Holds.combine h.h4 7 (Holds.combine r358_2_1 7 (Holds.combine h.h6 7 (Holds.combine h.h19 7 (Holds.combine r383_3_0 3 (Holds.combine h.h15 3 (Holds.combine r389_2_0 7 (Holds.combine h.h16 3 (Holds.zero x))))))))))) h.one rfl)
      (fun r393_3_0 r393_3_1 r393_3_2 r393_3_3 r393_3_4 =>
        Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h10 3 (Holds.combine r1_4_1 1 (Holds.combine h.h4 3 (Holds.combine r358_2_1 5 (Holds.combine h.h6 3 (Holds.combine h.h19 3 (Holds.combine r383_3_0 3 (Holds.combine h.h15 3 (Holds.combine r393_3_0 3 (Holds.combine h.h16 3 (Holds.combine r392_1_0 3 (Holds.zero x))))))))))))) h.one rfl)
      (fun r393_4_0 r393_4_1 r393_4_2 r393_4_3 r393_4_4 =>
        Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h10 3 (Holds.combine r1_4_1 1 (Holds.combine h.h4 3 (Holds.combine r358_2_1 1 (Holds.combine h.h6 3 (Holds.combine h.h19 3 (Holds.combine r383_3_0 3 (Holds.combine h.h15 3 (Holds.combine r393_4_0 3 (Holds.combine h.h16 3 (Holds.combine r392_1_0 3 (Holds.zero x))))))))))))) h.one rfl))
    (fun r392_2_0 r392_2_1 r392_2_2 =>
      split3 h.w30
      (fun r395_0_0 r395_0_1 r395_0_2 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r395_0_0 7 (Holds.combine r392_2_0 7 (Holds.combine h.h19 7 (Holds.combine h.h17 7 (Holds.zero x)))))) h.one rfl)
      (fun r395_1_0 r395_1_1 r395_1_2 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r395_1_0 7 (Holds.combine r392_2_0 7 (Holds.combine r358_2_1 7 (Holds.combine h.h19 7 (Holds.combine h.h10 15 (Holds.combine h.h17 7 (Holds.zero x)))))))) h.one rfl)
      (fun r395_2_0 r395_2_1 r395_2_2 =>
        Holds.contradiction (Holds.combine h.h1 7 (Holds.combine h.h4 7 (Holds.combine r395_2_0 3 (Holds.combine h.h6 7 (Holds.combine r383_3_0 3 (Holds.combine h.h15 3 (Holds.zero x))))))) h.one rfl))))
  (fun r383_4_0 r383_4_1 r383_4_2 r383_4_3 r383_4_4 =>
    Holds.contradiction (Holds.combine r383_4_4 5 (Holds.combine h.h4 11 (Holds.zero x))) h.one rfl)

private theorem node358 {x : Fin 13 → ℝ} (h : Cases x)
    (r1_4_0 : Holds x ⟨⟨6277101735386680763835789423286894578616619782057578463233,497323236409786642155487560438489397287154068825032717100778656904432949930847983632384,7⟩,true⟩)
    (r1_4_1 : Holds x ⟨⟨497323236409786642155382248159375043571229512325020625514954322803751376046115285630977,497323236409786642155592872730157954473851986852716387533176780162347763379695838560257,14⟩,true⟩)
    (r1_4_2 : Holds x ⟨⟨497323236409786642155382248159375043571229512325019296287037766050392736576648549236737,497323236409786642155592872730157954473851986852717716761093336915706402849162574954497,14⟩,true⟩)
    (r1_4_3 : Holds x ⟨⟨105312304222760657471279555355249278892684252633788675369467904001,994646472819573284310869808585310237387610219622381763769238418713465350750441656287233,14⟩,true⟩)
    (r1_4_4 : Holds x ⟨⟨105312297945658922084598791520789083680802752404337037965713735681,994646472819573284310869808591587339122996900386216223964450300213694802387845410455553,14⟩,true⟩) : False :=
  split5 h.w20
    (fun r358_0_0 r358_0_1 r358_0_2 r358_0_3 r358_0_4 =>
      split5 h.w26
  (fun r359_0_0 r359_0_1 r359_0_2 r359_0_3 r359_0_4 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine r359_0_0 3 (Holds.combine r358_0_0 3 (Holds.combine h.h7 3 (Holds.combine h.h8 3 (Holds.combine h.h15 3 (Holds.zero x)))))))) h.one rfl)
  (fun r359_1_0 r359_1_1 r359_1_2 r359_1_3 r359_1_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r359_1_0 7 (Holds.combine h.h19 7 (Holds.combine r1_4_0 7 (Holds.combine h.h17 7 (Holds.zero x)))))) h.one rfl)
  (fun r359_2_0 r359_2_1 r359_2_2 r359_2_3 r359_2_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r359_2_0 7 (Holds.combine h.h19 7 (Holds.combine r1_4_0 7 (Holds.combine h.h11 15 (Holds.combine h.h17 7 (Holds.zero x))))))) h.one rfl)
  (fun r359_3_0 r359_3_1 r359_3_2 r359_3_3 r359_3_4 =>
    split3 h.w38
    (fun r360_0_0 r360_0_1 r360_0_2 =>
      split5 h.w22
      (fun r365_0_0 r365_0_1 r365_0_2 r365_0_3 r365_0_4 =>
        Holds.contradiction (Holds.combine h.h16 7 (Holds.combine r365_0_0 7 (Holds.combine h.h15 7 (Holds.combine r359_3_0 7 (Holds.zero x))))) h.one rfl)
      (fun r365_1_0 r365_1_1 r365_1_2 r365_1_3 r365_1_4 =>
        Holds.contradiction (Holds.combine r365_1_0 7 (Holds.combine r1_4_0 7 (Holds.combine r360_0_0 7 (Holds.combine h.h15 15 (Holds.combine r359_3_0 7 (Holds.combine h.h17 15 (Holds.zero x))))))) h.one rfl)
      (fun r365_2_0 r365_2_1 r365_2_2 r365_2_3 r365_2_4 =>
        Holds.contradiction (Holds.combine r365_2_0 7 (Holds.combine r1_4_0 7 (Holds.combine r360_0_0 7 (Holds.combine h.h15 15 (Holds.combine r359_3_0 7 (Holds.combine h.h11 15 (Holds.combine h.h17 15 (Holds.zero x)))))))) h.one rfl)
      (fun r365_3_0 r365_3_1 r365_3_2 r365_3_3 r365_3_4 =>
        Holds.contradiction (Holds.combine r358_0_1 3 (Holds.combine h.h1 7 (Holds.combine h.h4 7 (Holds.combine r1_4_0 3 (Holds.combine r365_3_0 3 (Holds.combine r360_0_0 3 (Holds.combine h.h15 7 (Holds.combine r359_3_0 3 (Holds.combine h.h11 7 (Holds.combine h.h17 7 (Holds.zero x))))))))))) h.one rfl)
      (fun r365_4_0 r365_4_1 r365_4_2 r365_4_3 r365_4_4 =>
        Holds.contradiction (Holds.combine h.h14 7 (Holds.combine r365_4_0 7 (Holds.combine r358_0_0 7 (Holds.combine h.h4 15 (Holds.zero x))))) h.one rfl))
    (fun r360_1_0 r360_1_1 r360_1_2 =>
      split3 h.w12
      (fun r361_0_0 r361_0_1 r361_0_2 =>
        split5 h.w10
        (fun r362_0_0 r362_0_1 r362_0_2 r362_0_3 r362_0_4 =>
          Holds.contradiction (Holds.combine r362_0_0 7 (Holds.combine h.h14 7 (Holds.combine r361_0_0 7 (Holds.combine h.h15 7 (Holds.zero x))))) h.one rfl)
        (fun r362_1_0 r362_1_1 r362_1_2 r362_1_3 r362_1_4 =>
          split5 h.w18
          (fun r363_0_0 r363_0_1 r363_0_2 r363_0_3 r363_0_4 =>
            Holds.contradiction (Holds.combine r1_4_1 5 (Holds.combine h.h19 5 (Holds.combine h.h14 17 (Holds.combine r360_1_0 5 (Holds.combine r361_0_2 5 (Holds.combine r362_1_0 5 (Holds.combine h.h15 5 (Holds.combine r359_3_0 5 (Holds.combine h.h11 11 (Holds.combine r363_0_0 5 (Holds.zero x))))))))))) h.one rfl)
          (fun r363_1_0 r363_1_1 r363_1_2 r363_1_3 r363_1_4 =>
            Holds.contradiction (Holds.combine r1_4_1 7 (Holds.combine h.h1 7 (Holds.combine h.h7 7 (Holds.combine r362_1_0 3 (Holds.combine r359_3_0 11 (Holds.combine r363_1_0 7 (Holds.combine h.h17 19 (Holds.zero x)))))))) h.one rfl)
          (fun r363_2_0 r363_2_1 r363_2_2 r363_2_3 r363_2_4 =>
            Holds.contradiction (Holds.combine r1_4_1 3 (Holds.combine h.h1 3 (Holds.combine r363_2_0 3 (Holds.combine h.h7 3 (Holds.combine r362_1_0 1 (Holds.combine r359_3_0 5 (Holds.combine h.h11 7 (Holds.combine h.h17 9 (Holds.zero x))))))))) h.one rfl)
          (fun r363_3_0 r363_3_1 r363_3_2 r363_3_3 r363_3_4 =>
            Holds.contradiction (Holds.combine r1_4_1 3 (Holds.combine r363_3_0 3 (Holds.combine h.h19 3 (Holds.combine h.h14 3 (Holds.combine r360_1_0 3 (Holds.combine r362_1_0 3 (Holds.combine h.h15 3 (Holds.combine r359_3_0 3 (Holds.combine h.h11 7 (Holds.combine h.h17 7 (Holds.zero x))))))))))) h.one rfl)
          (fun r363_4_0 r363_4_1 r363_4_2 r363_4_3 r363_4_4 =>
            Holds.contradiction (Holds.combine r1_4_1 7 (Holds.combine r363_4_0 3 (Holds.combine h.h19 11 (Holds.combine h.h14 11 (Holds.combine r360_1_0 11 (Holds.combine h.h7 7 (Holds.combine r362_1_0 3 (Holds.combine h.h15 11 (Holds.combine r359_3_0 11 (Holds.combine h.h11 15 (Holds.combine h.h17 7 (Holds.zero x)))))))))))) h.one rfl))
        (fun r362_2_0 r362_2_1 r362_2_2 r362_2_3 r362_2_4 =>
          Holds.contradiction (Holds.combine r1_4_1 7 (Holds.combine r362_2_0 7 (Holds.combine r359_3_0 7 (Holds.combine h.h11 15 (Holds.combine h.h17 7 (Holds.zero x)))))) h.one rfl)
        (fun r362_3_0 r362_3_1 r362_3_2 r362_3_3 r362_3_4 =>
          Holds.contradiction (Holds.combine r1_4_1 3 (Holds.combine h.h1 7 (Holds.combine h.h19 3 (Holds.combine h.h14 3 (Holds.combine r360_1_0 3 (Holds.combine h.h7 3 (Holds.combine h.h8 3 (Holds.combine h.h15 3 (Holds.combine r362_3_0 3 (Holds.combine h.h11 7 (Holds.zero x))))))))))) h.one rfl)
        (fun r362_4_0 r362_4_1 r362_4_2 r362_4_3 r362_4_4 =>
          Holds.contradiction (Holds.combine r362_4_0 7 (Holds.combine h.h19 7 (Holds.combine h.h14 7 (Holds.combine r360_1_0 7 (Holds.combine h.h7 7 (Holds.combine h.h8 7 (Holds.combine h.h15 7 (Holds.zero x)))))))) h.one rfl))
      (fun r361_1_0 r361_1_1 r361_1_2 =>
        Holds.contradiction (Holds.combine r361_1_0 3 (Holds.combine h.h19 3 (Holds.combine h.h14 7 (Holds.combine r360_1_0 3 (Holds.combine h.h7 3 (Holds.combine h.h8 3 (Holds.zero x))))))) h.one rfl)
      (fun r361_2_0 r361_2_1 r361_2_2 =>
        split5 h.w18
        (fun r364_0_0 r364_0_1 r364_0_2 r364_0_3 r364_0_4 =>
          Holds.contradiction (Holds.combine r364_0_0 15 (Holds.combine h.h14 15 (Holds.combine r358_0_0 15 (Holds.combine h.h15 15 (Holds.zero x))))) h.one rfl)
        (fun r364_1_0 r364_1_1 r364_1_2 r364_1_3 r364_1_4 =>
          Holds.contradiction (Holds.combine r1_4_1 7 (Holds.combine h.h1 7 (Holds.combine h.h19 3 (Holds.combine r364_1_0 3 (Holds.combine r360_1_0 3 (Holds.combine h.h7 7 (Holds.combine r361_2_0 3 (Holds.combine h.h15 7 (Holds.combine r359_3_0 11 (Holds.combine h.h11 7 (Holds.combine h.h17 15 (Holds.zero x)))))))))))) h.one rfl)
        (fun r364_2_0 r364_2_1 r364_2_2 r364_2_3 r364_2_4 =>
          Holds.contradiction (Holds.combine r1_4_1 7 (Holds.combine h.h1 7 (Holds.combine h.h19 3 (Holds.combine r364_2_0 3 (Holds.combine r360_1_0 3 (Holds.combine h.h7 7 (Holds.combine r361_2_0 3 (Holds.combine h.h15 7 (Holds.combine r359_3_0 11 (Holds.combine h.h11 15 (Holds.combine h.h17 15 (Holds.zero x)))))))))))) h.one rfl)
        (fun r364_3_0 r364_3_1 r364_3_2 r364_3_3 r364_3_4 =>
          Holds.contradiction (Holds.combine r1_4_1 7 (Holds.combine r364_3_0 7 (Holds.combine h.h19 7 (Holds.combine r360_1_0 7 (Holds.combine r361_2_0 7 (Holds.combine h.h15 15 (Holds.combine r359_3_0 7 (Holds.combine h.h11 15 (Holds.combine h.h17 15 (Holds.zero x)))))))))) h.one rfl)
        (fun r364_4_0 r364_4_1 r364_4_2 r364_4_3 r364_4_4 =>
          Holds.contradiction (Holds.combine r1_4_1 15 (Holds.combine r364_4_0 7 (Holds.combine h.h19 23 (Holds.combine h.h14 15 (Holds.combine r360_1_0 23 (Holds.combine h.h7 15 (Holds.combine r361_2_0 7 (Holds.combine h.h15 31 (Holds.combine r359_3_0 23 (Holds.combine h.h11 31 (Holds.combine h.h17 15 (Holds.zero x)))))))))))) h.one rfl)))
    (fun r360_2_0 r360_2_1 r360_2_2 =>
      split5 h.w22
      (fun r366_0_0 r366_0_1 r366_0_2 r366_0_3 r366_0_4 =>
        Holds.contradiction (Holds.combine h.h16 7 (Holds.combine r366_0_0 7 (Holds.combine h.h15 7 (Holds.combine r359_3_0 7 (Holds.zero x))))) h.one rfl)
      (fun r366_1_0 r366_1_1 r366_1_2 r366_1_3 r366_1_4 =>
        Holds.contradiction (Holds.combine r366_1_0 3 (Holds.combine h.h19 3 (Holds.combine r360_2_0 3 (Holds.combine h.h14 3 (Holds.combine h.h17 3 (Holds.zero x)))))) h.one rfl)
      (fun r366_2_0 r366_2_1 r366_2_2 r366_2_3 r366_2_4 =>
        Holds.contradiction (Holds.combine r366_2_0 3 (Holds.combine h.h19 3 (Holds.combine r360_2_0 3 (Holds.combine h.h14 3 (Holds.combine h.h11 7 (Holds.combine h.h17 3 (Holds.zero x))))))) h.one rfl)
      (fun r366_3_0 r366_3_1 r366_3_2 r366_3_3 r366_3_4 =>
        Holds.contradiction (Holds.combine r366_3_0 1 (Holds.combine h.h1 3 (Holds.combine h.h19 1 (Holds.combine h.h4 3 (Holds.combine r360_2_0 1 (Holds.combine r358_0_1 1 (Holds.combine h.h14 1 (Holds.combine h.h11 3 (Holds.combine h.h17 1 (Holds.zero x)))))))))) h.one rfl)
      (fun r366_4_0 r366_4_1 r366_4_2 r366_4_3 r366_4_4 =>
        Holds.contradiction (Holds.combine r358_0_0 3 (Holds.combine r366_4_0 3 (Holds.combine h.h4 7 (Holds.combine h.h14 3 (Holds.zero x))))) h.one rfl)))
  (fun r359_4_0 r359_4_1 r359_4_2 r359_4_3 r359_4_4 =>
    Holds.contradiction (Holds.combine h.h14 3 (Holds.combine h.h1 7 (Holds.combine h.h4 7 (Holds.combine r358_0_0 3 (Holds.combine h.h7 3 (Holds.combine h.h8 3 (Holds.combine h.h15 3 (Holds.combine r359_4_0 3 (Holds.zero x))))))))) h.one rfl))
    (fun r358_1_0 r358_1_1 r358_1_2 r358_1_3 r358_1_4 =>
      node370 h r1_4_0 r1_4_1 r1_4_2 r1_4_3 r1_4_4 r358_1_0 r358_1_1 r358_1_2 r358_1_3 r358_1_4)
    (fun r358_2_0 r358_2_1 r358_2_2 r358_2_3 r358_2_4 =>
      node383 h r1_4_0 r1_4_1 r1_4_2 r1_4_3 r1_4_4 r358_2_0 r358_2_1 r358_2_2 r358_2_3 r358_2_4)
    (fun r358_3_0 r358_3_1 r358_3_2 r358_3_3 r358_3_4 =>
      split5 h.w26
  (fun r367_0_0 r367_0_1 r367_0_2 r367_0_3 r367_0_4 =>
    split3 h.w24
    (fun r368_0_0 r368_0_1 r368_0_2 =>
      Holds.contradiction (Holds.combine h.h16 7 (Holds.combine r368_0_0 7 (Holds.combine r358_3_0 7 (Holds.combine h.h15 7 (Holds.zero x))))) h.one rfl)
    (fun r368_1_0 r368_1_1 r368_1_2 =>
      split3 h.w28
      (fun r369_0_0 r369_0_1 r369_0_2 =>
        Holds.contradiction (Holds.combine r369_0_0 7 (Holds.combine r367_0_0 7 (Holds.combine h.h14 7 (Holds.combine h.h15 7 (Holds.zero x))))) h.one rfl)
      (fun r369_1_0 r369_1_1 r369_1_2 =>
        Holds.contradiction (Holds.combine r358_3_1 1 (Holds.combine h.h1 7 (Holds.combine h.h19 3 (Holds.combine r367_0_0 1 (Holds.combine h.h14 1 (Holds.combine r1_4_4 1 (Holds.combine h.h8 3 (Holds.combine h.h15 1 (Holds.combine h.h10 3 (Holds.combine r369_1_0 1 (Holds.zero x))))))))))) h.one rfl)
      (fun r369_2_0 r369_2_1 r369_2_2 =>
        Holds.contradiction (Holds.combine r369_2_0 7 (Holds.combine h.h19 15 (Holds.combine r367_0_0 7 (Holds.combine h.h14 7 (Holds.combine r1_4_4 7 (Holds.combine h.h15 7 (Holds.zero x))))))) h.one rfl))
    (fun r368_2_0 r368_2_1 r368_2_2 =>
      Holds.contradiction (Holds.combine r368_2_0 7 (Holds.combine h.h19 15 (Holds.combine r367_0_0 7 (Holds.combine h.h14 7 (Holds.combine r1_4_4 7 (Holds.zero x)))))) h.one rfl))
  (fun r367_1_0 r367_1_1 r367_1_2 r367_1_3 r367_1_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h19 7 (Holds.combine r367_1_0 7 (Holds.combine r1_4_0 7 (Holds.combine h.h17 7 (Holds.zero x)))))) h.one rfl)
  (fun r367_2_0 r367_2_1 r367_2_2 r367_2_3 r367_2_4 =>
    Holds.contradiction (Holds.combine h.h14 7 (Holds.combine h.h19 7 (Holds.combine r367_2_0 7 (Holds.combine r1_4_0 7 (Holds.combine h.h11 15 (Holds.combine h.h17 7 (Holds.zero x))))))) h.one rfl)
  (fun r367_3_0 r367_3_1 r367_3_2 r367_3_3 r367_3_4 =>
    Holds.contradiction (Holds.combine h.h16 3 (Holds.combine h.h1 7 (Holds.combine h.h19 3 (Holds.combine h.h12 3 (Holds.combine r358_3_0 3 (Holds.combine r367_3_0 3 (Holds.combine h.h15 3 (Holds.combine h.h11 3 (Holds.zero x))))))))) h.one rfl)
  (fun r367_4_0 r367_4_1 r367_4_2 r367_4_3 r367_4_4 =>
    Holds.contradiction (Holds.combine r358_3_1 0 (Holds.combine h.h1 5 (Holds.combine h.h19 1 (Holds.combine h.h12 1 (Holds.combine h.h8 1 (Holds.combine h.h15 1 (Holds.combine h.h10 1 (Holds.combine r367_4_0 1 (Holds.zero x))))))))) h.one rfl))
    (fun r358_4_0 r358_4_1 r358_4_2 r358_4_3 r358_4_4 =>
      Holds.contradiction (Holds.combine r358_4_0 1 (Holds.combine h.h1 3 (Holds.combine h.h19 1 (Holds.combine r1_4_0 1 (Holds.combine h.h7 1 (Holds.combine h.h8 1 (Holds.combine h.h15 1 (Holds.combine h.h17 1 (Holds.zero x))))))))) h.one rfl)

theorem impossible {x : Fin 13 → ℝ} (h : Cases x) : False :=
  split5 h.w42
  (fun r1_0_0 r1_0_1 r1_0_2 r1_0_3 r1_0_4 =>
    node133 h r1_0_0 r1_0_1 r1_0_2 r1_0_3 r1_0_4)
  (fun r1_1_0 r1_1_1 r1_1_2 r1_1_3 r1_1_4 =>
    node266 h r1_1_0 r1_1_1 r1_1_2 r1_1_3 r1_1_4)
  (fun r1_2_0 r1_2_1 r1_2_2 r1_2_3 r1_2_4 =>
    node2 h r1_2_0 r1_2_1 r1_2_2 r1_2_3 r1_2_4)
  (fun r1_3_0 r1_3_1 r1_3_2 r1_3_3 r1_3_4 =>
    node222 h r1_3_0 r1_3_1 r1_3_2 r1_3_3 r1_3_4)
  (fun r1_4_0 r1_4_1 r1_4_2 r1_4_3 r1_4_4 =>
    node358 h r1_4_0 r1_4_1 r1_4_2 r1_4_3 r1_4_4)

end C95.Cert.Size6
