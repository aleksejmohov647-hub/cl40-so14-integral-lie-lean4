set_option maxRecDepth 2000000 in
theorem B1_in_L5 : InLieSpan5 B1 := by
  have hD1 : InLieSpan5 D1 := InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genA1 InLieSpan5.genA0)
  have hB0D1 : InLieSpan5 B0D1 := InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genB0 hD1)
  have h21 : InLieSpan5 N21 := InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genA2
    (InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genB0
      (InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genA2 hD1)))))
  have h31 : InLieSpan5 N31 := InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genA3
    (InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genB0
      (InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genA3 hD1)))))
  exact InLieSpan5.congr (by decide) (InLieSpan5.add hB0D1 (InLieSpan5.add h21 h31))

set_option maxRecDepth 2000000 in
theorem B2_in_L5 : InLieSpan5 B2 := by
  have hD2 : InLieSpan5 D2 := InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genA2 InLieSpan5.genA0)
  have hB0D2 : InLieSpan5 B0D2 := InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genB0 hD2)
  have h12 : InLieSpan5 N12 := InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genA1
    (InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genB0
      (InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genA1 hD2)))))
  have h32 : InLieSpan5 N32 := InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genA3
    (InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genB0
      (InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genA3 hD2)))))
  exact InLieSpan5.congr (by decide) (InLieSpan5.add hB0D2 (InLieSpan5.add h12 h32))

set_option maxRecDepth 2000000 in
theorem B3_in_L5 : InLieSpan5 B3 := by
  have hD3 : InLieSpan5 D3 := InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genA3 InLieSpan5.genA0)
  have hB0D3 : InLieSpan5 B0D3 := InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genB0 hD3)
  have h13 : InLieSpan5 N13 := InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genA1
    (InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genB0
      (InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genA1 hD3)))))
  have h23 : InLieSpan5 N23 := InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genA2
    (InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genB0
      (InLieSpan5.congr (by decide) (InLieSpan5.comm InLieSpan5.genA2 hD3)))))
  exact InLieSpan5.congr (by decide) (InLieSpan5.add hB0D3 (InLieSpan5.add h13 h23))
