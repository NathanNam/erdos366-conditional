import BoxData

/-! Reproducible small-region witnesses from scan/extra.py. -/
namespace Weighted93
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem boxRow1 : Clear 1 3159 4096 :=
  clearMerge row1block0 (clearMerge row1block1 (clearMerge row1block2 (clearMerge row1block3 (clearMerge row1block4 (clearMerge row1block5 (clearMerge row1block6 (clearMerge row1block7 (clearMerge row1block8 (clearMerge row1block9 (clearMerge row1block10 (clearMerge row1block11 (clearMerge row1block12 (clearMerge row1block13 (clearMerge row1block14 (clearMerge row1block15 (clearMerge row1block16 (clearMerge row1block17 (clearMerge row1block18 (clearMerge row1block19 (clearMerge row1block20 (clearMerge row1block21 (clearMerge row1block22 (clearMerge row1block23 (clearMerge row1block24 (clearMerge row1block25 (clearMerge row1block26 (clearMerge row1block27 (clearMerge row1block28 (row1block29)))))))))))))))))))))))))))))

theorem boxRow2 : Clear 16 1962 2352 :=
  clearMerge row2block0 (clearMerge row2block1 (clearMerge row2block2 (clearMerge row2block3 (clearMerge row2block4 (clearMerge row2block5 (clearMerge row2block6 (clearMerge row2block7 (clearMerge row2block8 (clearMerge row2block9 (clearMerge row2block10 (clearMerge row2block11 (row2block12))))))))))))

theorem boxRow3 : Clear 81 1485 1700 :=
  clearMerge row3block0 (clearMerge row3block1 (clearMerge row3block2 (clearMerge row3block3 (clearMerge row3block4 (clearMerge row3block5 (row3block6))))))

theorem boxRow4 : Clear 256 1218 1351 :=
  clearMerge row4block0 (clearMerge row4block1 (clearMerge row4block2 (clearMerge row4block3 (row4block4))))

theorem boxRow5 : Clear 625 1045 1130 :=
  clearMerge row5block0 (clearMerge row5block1 (row5block2))

theorem boxRow6 : Clear 1296 922 976 :=
  clearMerge row6block0 (row6block1)

theorem boxRow7 : Clear 2401 829 863 :=
  clearMerge row7block0 (row7block1)

theorem boxRow8 : Clear 4096 757 776 :=
  row8block0

theorem boxRow9 : Clear 6561 698 706 :=
  row9block0

theorem boxRow10 : Clear 10000 649 649 :=
  row10block0

theorem boxRow11 : Clear 8 2436 2702 :=
  clearMerge row11block0 (clearMerge row11block1 (clearMerge row11block2 (clearMerge row11block3 (clearMerge row11block4 (clearMerge row11block5 (clearMerge row11block6 (clearMerge row11block7 (row11block8))))))))

theorem boxRow12 : Clear 128 1513 1552 :=
  clearMerge row12block0 (row12block1)

theorem boxRow13 : Clear 27 2092 2118 :=
  row13block0

theorem beyond_weight {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : x^3*y^4*z^5 ≤ 2^60) (hw : 2^186 < x^6*y^11*z^16) :
    Clean (x^3*y^4*z^5) :=
  scanRows boxRow1 boxRow2 boxRow3 boxRow4 boxRow5 boxRow6 boxRow7 boxRow8 boxRow9 boxRow10 boxRow11 boxRow12 boxRow13 hx hy hz ha hw

end Weighted93
#print axioms Weighted93.beyond_weight
