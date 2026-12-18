import Cap
namespace Shortest
def x36 : Word := []
def x35 : Word := true :: x36
def x34 : Word := true :: x35
def x33 : Word := false :: x34
def x32 : Word := true :: x33
def x31 : Word := true :: x32
def x30 : Word := false :: x31
def x29 : Word := true :: x30
def x28 : Word := true :: x29
def x27 : Word := false :: x28
def x26 : Word := true :: x27
def x25 : Word := true :: x26
def x24 : Word := false :: x25
def x23 : Word := true :: x24
def x22 : Word := true :: x23
def x21 : Word := false :: x22
def x20 : Word := true :: x21
def x19 : Word := false :: x20
def x18 : Word := false :: x19
def x17 : Word := true :: x18
def x16 : Word := true :: x17
def x15 : Word := false :: x16
def x14 : Word := true :: x15
def x13 : Word := false :: x14
def x12 : Word := false :: x13
def x11 : Word := true :: x12
def x10 : Word := false :: x11
def x9 : Word := false :: x10
def x8 : Word := true :: x9
def x7 : Word := false :: x8
def x6 : Word := false :: x7
def x5 : Word := true :: x6
def x4 : Word := false :: x5
def x3 : Word := false :: x4
def x2 : Word := true :: x3
def x1 : Word := false :: x2
def x0 : Word := false :: x1
def y36 : Word := []
def y35 : Word := false :: y36
def y34 : Word := false :: y35
def y33 : Word := true :: y34
def y32 : Word := false :: y33
def y31 : Word := false :: y32
def y30 : Word := true :: y31
def y29 : Word := false :: y30
def y28 : Word := false :: y29
def y27 : Word := true :: y28
def y26 : Word := false :: y27
def y25 : Word := false :: y26
def y24 : Word := true :: y25
def y23 : Word := false :: y24
def y22 : Word := false :: y23
def y21 : Word := true :: y22
def y20 : Word := false :: y21
def y19 : Word := true :: y20
def y18 : Word := true :: y19
def y17 : Word := false :: y18
def y16 : Word := false :: y17
def y15 : Word := true :: y16
def y14 : Word := false :: y15
def y13 : Word := true :: y14
def y12 : Word := true :: y13
def y11 : Word := false :: y12
def y10 : Word := true :: y11
def y9 : Word := true :: y10
def y8 : Word := false :: y9
def y7 : Word := true :: y8
def y6 : Word := true :: y7
def y5 : Word := false :: y6
def y4 : Word := true :: y5
def y3 : Word := true :: y4
def y2 : Word := false :: y3
def y1 : Word := true :: y2
def y0 : Word := true :: y1
theorem c36_20 : Cap x36 y20 0 := emptyL y20
theorem c35_19 : Cap x35 y19 1 := equal true c36_20
theorem c34_18 : Cap x34 y18 2 := equal true c35_19
theorem c33_17 : Cap x33 y17 3 := equal false c34_18
theorem c36_22 : Cap x36 y22 0 := emptyL y22
theorem c35_21 : Cap x35 y21 1 := equal true c36_22
theorem c35_20 : Cap x35 y20 1 := diff (a := true) (b := false) (by decide) c36_20 c35_21 (by decide) (by decide)
theorem c34_19 : Cap x34 y19 2 := equal true c35_20
theorem c36_23 : Cap x36 y23 0 := emptyL y23
theorem c36_25 : Cap x36 y25 0 := emptyL y25
theorem c35_24 : Cap x35 y24 1 := equal true c36_25
theorem c35_23 : Cap x35 y23 1 := diff (a := true) (b := false) (by decide) c36_23 c35_24 (by decide) (by decide)
theorem c35_22 : Cap x35 y22 1 := diff (a := true) (b := false) (by decide) c36_22 c35_23 (by decide) (by decide)
theorem c34_21 : Cap x34 y21 2 := equal true c35_22
theorem c33_20 : Cap x33 y20 3 := equal false c34_21
theorem c33_19 : Cap x33 y19 3 := diff (a := false) (b := true) (by decide) c34_19 c33_20 (by decide) (by decide)
theorem c32_18 : Cap x32 y18 4 := equal true c33_19
theorem c32_17 : Cap x32 y17 4 := diff (a := true) (b := false) (by decide) c33_17 c32_18 (by decide) (by decide)
theorem c32_19 : Cap x32 y19 4 := equal true c33_20
theorem c31_18 : Cap x31 y18 5 := equal true c32_19
theorem c31_17 : Cap x31 y17 5 := diff (a := true) (b := false) (by decide) c32_17 c31_18 (by decide) (by decide)
theorem c30_16 : Cap x30 y16 6 := equal false c31_17
theorem c30_17 : Cap x30 y17 6 := equal false c31_18
theorem c36_26 : Cap x36 y26 0 := emptyL y26
theorem c36_28 : Cap x36 y28 0 := emptyL y28
theorem c35_27 : Cap x35 y27 1 := equal true c36_28
theorem c35_26 : Cap x35 y26 1 := diff (a := true) (b := false) (by decide) c36_26 c35_27 (by decide) (by decide)
theorem c35_25 : Cap x35 y25 1 := diff (a := true) (b := false) (by decide) c36_25 c35_26 (by decide) (by decide)
theorem c34_24 : Cap x34 y24 2 := equal true c35_25
theorem c34_23 : Cap x34 y23 2 := diff (a := true) (b := false) (by decide) c35_23 c34_24 (by decide) (by decide)
theorem c33_22 : Cap x33 y22 3 := equal false c34_23
theorem c32_21 : Cap x32 y21 4 := equal true c33_22
theorem c32_20 : Cap x32 y20 4 := diff (a := true) (b := false) (by decide) c33_20 c32_21 (by decide) (by decide)
theorem c31_19 : Cap x31 y19 5 := equal true c32_20
theorem c33_23 : Cap x33 y23 3 := equal false c34_24
theorem c36_29 : Cap x36 y29 0 := emptyL y29
theorem c36_31 : Cap x36 y31 0 := emptyL y31
theorem c35_30 : Cap x35 y30 1 := equal true c36_31
theorem c35_29 : Cap x35 y29 1 := diff (a := true) (b := false) (by decide) c36_29 c35_30 (by decide) (by decide)
theorem c35_28 : Cap x35 y28 1 := diff (a := true) (b := false) (by decide) c36_28 c35_29 (by decide) (by decide)
theorem c34_27 : Cap x34 y27 2 := equal true c35_28
theorem c34_26 : Cap x34 y26 2 := diff (a := true) (b := false) (by decide) c35_26 c34_27 (by decide) (by decide)
theorem c33_25 : Cap x33 y25 3 := equal false c34_26
theorem c32_24 : Cap x32 y24 4 := equal true c33_25
theorem c32_23 : Cap x32 y23 4 := diff (a := true) (b := false) (by decide) c33_23 c32_24 (by decide) (by decide)
theorem c32_22 : Cap x32 y22 4 := diff (a := true) (b := false) (by decide) c33_22 c32_23 (by decide) (by decide)
theorem c31_21 : Cap x31 y21 5 := equal true c32_22
theorem c30_20 : Cap x30 y20 6 := equal false c31_21
theorem c30_19 : Cap x30 y19 6 := diff (a := false) (b := true) (by decide) c31_19 c30_20 (by decide) (by decide)
theorem c29_18 : Cap x29 y18 7 := equal true c30_19
theorem c29_17 : Cap x29 y17 7 := diff (a := true) (b := false) (by decide) c30_17 c29_18 (by decide) (by decide)
theorem c29_16 : Cap x29 y16 7 := diff (a := true) (b := false) (by decide) c30_16 c29_17 (by decide) (by decide)
theorem c28_15 : Cap x28 y15 8 := equal true c29_16
theorem c27_14 : Cap x27 y14 9 := equal false c28_15
theorem c26_13 : Cap x26 y13 10 := equal true c27_14
theorem c25_12 : Cap x25 y12 11 := equal true c26_13
theorem c24_11 : Cap x24 y11 12 := equal false c25_12
theorem c29_19 : Cap x29 y19 7 := equal true c30_20
theorem c28_18 : Cap x28 y18 8 := equal true c29_19
theorem c28_17 : Cap x28 y17 8 := diff (a := true) (b := false) (by decide) c29_17 c28_18 (by decide) (by decide)
theorem c27_16 : Cap x27 y16 9 := equal false c28_17
theorem c26_15 : Cap x26 y15 10 := equal true c27_16
theorem c26_14 : Cap x26 y14 10 := diff (a := true) (b := false) (by decide) c27_14 c26_15 (by decide) (by decide)
theorem c25_13 : Cap x25 y13 11 := equal true c26_14
theorem c27_17 : Cap x27 y17 9 := equal false c28_18
theorem c33_26 : Cap x33 y26 3 := equal false c34_27
theorem c36_32 : Cap x36 y32 0 := emptyL y32
theorem c36_34 : Cap x36 y34 0 := emptyL y34
theorem c35_33 : Cap x35 y33 1 := equal true c36_34
theorem c35_32 : Cap x35 y32 1 := diff (a := true) (b := false) (by decide) c36_32 c35_33 (by decide) (by decide)
theorem c35_31 : Cap x35 y31 1 := diff (a := true) (b := false) (by decide) c36_31 c35_32 (by decide) (by decide)
theorem c34_30 : Cap x34 y30 2 := equal true c35_31
theorem c34_29 : Cap x34 y29 2 := diff (a := true) (b := false) (by decide) c35_29 c34_30 (by decide) (by decide)
theorem c33_28 : Cap x33 y28 3 := equal false c34_29
theorem c32_27 : Cap x32 y27 4 := equal true c33_28
theorem c32_26 : Cap x32 y26 4 := diff (a := true) (b := false) (by decide) c33_26 c32_27 (by decide) (by decide)
theorem c32_25 : Cap x32 y25 4 := diff (a := true) (b := false) (by decide) c33_25 c32_26 (by decide) (by decide)
theorem c31_24 : Cap x31 y24 5 := equal true c32_25
theorem c31_23 : Cap x31 y23 5 := diff (a := true) (b := false) (by decide) c32_23 c31_24 (by decide) (by decide)
theorem c30_22 : Cap x30 y22 6 := equal false c31_23
theorem c29_21 : Cap x29 y21 7 := equal true c30_22
theorem c29_20 : Cap x29 y20 7 := diff (a := true) (b := false) (by decide) c30_20 c29_21 (by decide) (by decide)
theorem c28_19 : Cap x28 y19 8 := equal true c29_20
theorem c30_23 : Cap x30 y23 6 := equal false c31_24
theorem c33_29 : Cap x33 y29 3 := equal false c34_30
theorem c36_35 : Cap x36 y35 0 := emptyL y35
theorem c35_36 : Cap x35 y36 0 := emptyR x35
theorem c35_35 : Cap x35 y35 0 := diff (a := true) (b := false) (by decide) c36_35 c35_36 (by decide) (by decide)
theorem c35_34 : Cap x35 y34 0 := diff (a := true) (b := false) (by decide) c36_34 c35_35 (by decide) (by decide)
theorem c34_33 : Cap x34 y33 1 := equal true c35_34
theorem c34_32 : Cap x34 y32 1 := diff (a := true) (b := false) (by decide) c35_32 c34_33 (by decide) (by decide)
theorem c33_31 : Cap x33 y31 2 := equal false c34_32
theorem c32_30 : Cap x32 y30 3 := equal true c33_31
theorem c32_29 : Cap x32 y29 3 := diff (a := true) (b := false) (by decide) c33_29 c32_30 (by decide) (by decide)
theorem c32_28 : Cap x32 y28 3 := diff (a := true) (b := false) (by decide) c33_28 c32_29 (by decide) (by decide)
theorem c31_27 : Cap x31 y27 4 := equal true c32_28
theorem c31_26 : Cap x31 y26 4 := diff (a := true) (b := false) (by decide) c32_26 c31_27 (by decide) (by decide)
theorem c30_25 : Cap x30 y25 5 := equal false c31_26
theorem c29_24 : Cap x29 y24 6 := equal true c30_25
theorem c29_23 : Cap x29 y23 6 := diff (a := true) (b := false) (by decide) c30_23 c29_24 (by decide) (by decide)
theorem c29_22 : Cap x29 y22 6 := diff (a := true) (b := false) (by decide) c30_22 c29_23 (by decide) (by decide)
theorem c28_21 : Cap x28 y21 7 := equal true c29_22
theorem c27_20 : Cap x27 y20 8 := equal false c28_21
theorem c27_19 : Cap x27 y19 8 := diff (a := false) (b := true) (by decide) c28_19 c27_20 (by decide) (by decide)
theorem c26_18 : Cap x26 y18 9 := equal true c27_19
theorem c26_17 : Cap x26 y17 9 := diff (a := true) (b := false) (by decide) c27_17 c26_18 (by decide) (by decide)
theorem c26_16 : Cap x26 y16 9 := diff (a := true) (b := false) (by decide) c27_16 c26_17 (by decide) (by decide)
theorem c25_15 : Cap x25 y15 10 := equal true c26_16
theorem c24_14 : Cap x24 y14 11 := equal false c25_15
theorem c24_13 : Cap x24 y13 11 := diff (a := false) (b := true) (by decide) c25_13 c24_14 (by decide) (by decide)
theorem c23_12 : Cap x23 y12 12 := equal true c24_13
theorem c23_11 : Cap x23 y11 12 := diff (a := true) (b := false) (by decide) c24_11 c23_12 (by decide) (by decide)
theorem c22_10 : Cap x22 y10 13 := equal true c23_11
theorem c23_13 : Cap x23 y13 12 := equal true c24_14
theorem c22_12 : Cap x22 y12 13 := equal true c23_13
theorem c21_11 : Cap x21 y11 14 := equal false c22_12
theorem c21_10 : Cap x21 y10 14 := diff (a := false) (b := true) (by decide) c22_10 c21_11 (by decide) (by decide)
theorem c20_9 : Cap x20 y9 15 := equal true c21_10
theorem c20_10 : Cap x20 y10 15 := equal true c21_11
theorem c26_19 : Cap x26 y19 9 := equal true c27_20
theorem c25_18 : Cap x25 y18 10 := equal true c26_19
theorem c25_17 : Cap x25 y17 10 := diff (a := true) (b := false) (by decide) c26_17 c25_18 (by decide) (by decide)
theorem c24_16 : Cap x24 y16 11 := equal false c25_17
theorem c23_15 : Cap x23 y15 12 := equal true c24_16
theorem c23_14 : Cap x23 y14 12 := diff (a := true) (b := false) (by decide) c24_14 c23_15 (by decide) (by decide)
theorem c22_13 : Cap x22 y13 13 := equal true c23_14
theorem c24_17 : Cap x24 y17 11 := equal false c25_18
theorem c30_26 : Cap x30 y26 5 := equal false c31_27
theorem c33_32 : Cap x33 y32 2 := equal false c34_33
theorem c34_36 : Cap x34 y36 0 := emptyR x34
theorem c34_35 : Cap x34 y35 0 := diff (a := true) (b := false) (by decide) c35_35 c34_36 (by decide) (by decide)
theorem c33_34 : Cap x33 y34 1 := equal false c34_35
theorem c32_33 : Cap x32 y33 2 := equal true c33_34
theorem c32_32 : Cap x32 y32 2 := diff (a := true) (b := false) (by decide) c33_32 c32_33 (by decide) (by decide)
theorem c32_31 : Cap x32 y31 2 := diff (a := true) (b := false) (by decide) c33_31 c32_32 (by decide) (by decide)
theorem c31_30 : Cap x31 y30 3 := equal true c32_31
theorem c31_29 : Cap x31 y29 3 := diff (a := true) (b := false) (by decide) c32_29 c31_30 (by decide) (by decide)
theorem c30_28 : Cap x30 y28 4 := equal false c31_29
theorem c29_27 : Cap x29 y27 5 := equal true c30_28
theorem c29_26 : Cap x29 y26 5 := diff (a := true) (b := false) (by decide) c30_26 c29_27 (by decide) (by decide)
theorem c29_25 : Cap x29 y25 5 := diff (a := true) (b := false) (by decide) c30_25 c29_26 (by decide) (by decide)
theorem c28_24 : Cap x28 y24 6 := equal true c29_25
theorem c28_23 : Cap x28 y23 6 := diff (a := true) (b := false) (by decide) c29_23 c28_24 (by decide) (by decide)
theorem c27_22 : Cap x27 y22 7 := equal false c28_23
theorem c26_21 : Cap x26 y21 8 := equal true c27_22
theorem c26_20 : Cap x26 y20 8 := diff (a := true) (b := false) (by decide) c27_20 c26_21 (by decide) (by decide)
theorem c25_19 : Cap x25 y19 9 := equal true c26_20
theorem c27_23 : Cap x27 y23 7 := equal false c28_24
theorem c30_29 : Cap x30 y29 4 := equal false c31_30
theorem c33_35 : Cap x33 y35 1 := equal false c34_36
theorem c32_36 : Cap x32 y36 0 := emptyR x32
theorem c32_35 : Cap x32 y35 1 := diff (a := true) (b := false) (by decide) c33_35 c32_36 (by decide) (by decide)
theorem c32_34 : Cap x32 y34 1 := diff (a := true) (b := false) (by decide) c33_34 c32_35 (by decide) (by decide)
theorem c31_33 : Cap x31 y33 2 := equal true c32_34
theorem c31_32 : Cap x31 y32 2 := diff (a := true) (b := false) (by decide) c32_32 c31_33 (by decide) (by decide)
theorem c30_31 : Cap x30 y31 3 := equal false c31_32
theorem c29_30 : Cap x29 y30 4 := equal true c30_31
theorem c29_29 : Cap x29 y29 4 := diff (a := true) (b := false) (by decide) c30_29 c29_30 (by decide) (by decide)
theorem c29_28 : Cap x29 y28 4 := diff (a := true) (b := false) (by decide) c30_28 c29_29 (by decide) (by decide)
theorem c28_27 : Cap x28 y27 5 := equal true c29_28
theorem c28_26 : Cap x28 y26 5 := diff (a := true) (b := false) (by decide) c29_26 c28_27 (by decide) (by decide)
theorem c27_25 : Cap x27 y25 6 := equal false c28_26
theorem c26_24 : Cap x26 y24 7 := equal true c27_25
theorem c26_23 : Cap x26 y23 7 := diff (a := true) (b := false) (by decide) c27_23 c26_24 (by decide) (by decide)
theorem c26_22 : Cap x26 y22 7 := diff (a := true) (b := false) (by decide) c27_22 c26_23 (by decide) (by decide)
theorem c25_21 : Cap x25 y21 8 := equal true c26_22
theorem c24_20 : Cap x24 y20 9 := equal false c25_21
theorem c24_19 : Cap x24 y19 9 := diff (a := false) (b := true) (by decide) c25_19 c24_20 (by decide) (by decide)
theorem c23_18 : Cap x23 y18 10 := equal true c24_19
theorem c23_17 : Cap x23 y17 11 := diff (a := true) (b := false) (by decide) c24_17 c23_18 (by decide) (by decide)
theorem c23_16 : Cap x23 y16 11 := diff (a := true) (b := false) (by decide) c24_16 c23_17 (by decide) (by decide)
theorem c22_15 : Cap x22 y15 12 := equal true c23_16
theorem c21_14 : Cap x21 y14 13 := equal false c22_15
theorem c21_13 : Cap x21 y13 13 := diff (a := false) (b := true) (by decide) c22_13 c21_14 (by decide) (by decide)
theorem c20_12 : Cap x20 y12 14 := equal true c21_13
theorem c19_11 : Cap x19 y11 15 := equal false c20_12
theorem c19_10 : Cap x19 y10 15 := diff (a := false) (b := true) (by decide) c20_10 c19_11 (by decide) (by decide)
theorem c19_9 : Cap x19 y9 15 := diff (a := false) (b := true) (by decide) c20_9 c19_10 (by decide) (by decide)
theorem c18_8 : Cap x18 y8 16 := equal false c19_9
theorem c20_13 : Cap x20 y13 14 := equal true c21_14
theorem c23_19 : Cap x23 y19 10 := equal true c24_20
theorem c22_18 : Cap x22 y18 11 := equal true c23_19
theorem c22_17 : Cap x22 y17 11 := diff (a := true) (b := false) (by decide) c23_17 c22_18 (by decide) (by decide)
theorem c21_16 : Cap x21 y16 12 := equal false c22_17
theorem c20_15 : Cap x20 y15 13 := equal true c21_16
theorem c19_14 : Cap x19 y14 14 := equal false c20_15
theorem c19_13 : Cap x19 y13 14 := diff (a := false) (b := true) (by decide) c20_13 c19_14 (by decide) (by decide)
theorem c19_12 : Cap x19 y12 14 := diff (a := false) (b := true) (by decide) c20_12 c19_13 (by decide) (by decide)
theorem c18_11 : Cap x18 y11 15 := equal false c19_12
theorem c18_10 : Cap x18 y10 15 := diff (a := false) (b := true) (by decide) c19_10 c18_11 (by decide) (by decide)
theorem c17_9 : Cap x17 y9 16 := equal true c18_10
theorem c17_8 : Cap x17 y8 16 := diff (a := true) (b := false) (by decide) c18_8 c17_9 (by decide) (by decide)
theorem c16_7 : Cap x16 y7 17 := equal true c17_8
theorem c17_10 : Cap x17 y10 16 := equal true c18_11
theorem c16_9 : Cap x16 y9 17 := equal true c17_10
theorem c15_8 : Cap x15 y8 18 := equal false c16_9
theorem c15_7 : Cap x15 y7 18 := diff (a := false) (b := true) (by decide) c16_7 c15_8 (by decide) (by decide)
theorem c14_6 : Cap x14 y6 19 := equal true c15_7
theorem c14_7 : Cap x14 y7 19 := equal true c15_8
theorem c21_17 : Cap x21 y17 12 := equal false c22_18
theorem c27_26 : Cap x27 y26 6 := equal false c28_27
theorem c30_32 : Cap x30 y32 3 := equal false c31_33
theorem c31_36 : Cap x31 y36 0 := emptyR x31
theorem c31_35 : Cap x31 y35 1 := diff (a := true) (b := false) (by decide) c32_35 c31_36 (by decide) (by decide)
theorem c30_34 : Cap x30 y34 2 := equal false c31_35
theorem c29_33 : Cap x29 y33 3 := equal true c30_34
theorem c29_32 : Cap x29 y32 3 := diff (a := true) (b := false) (by decide) c30_32 c29_33 (by decide) (by decide)
theorem c29_31 : Cap x29 y31 3 := diff (a := true) (b := false) (by decide) c30_31 c29_32 (by decide) (by decide)
theorem c28_30 : Cap x28 y30 4 := equal true c29_31
theorem c28_29 : Cap x28 y29 4 := diff (a := true) (b := false) (by decide) c29_29 c28_30 (by decide) (by decide)
theorem c27_28 : Cap x27 y28 5 := equal false c28_29
theorem c26_27 : Cap x26 y27 6 := equal true c27_28
theorem c26_26 : Cap x26 y26 6 := diff (a := true) (b := false) (by decide) c27_26 c26_27 (by decide) (by decide)
theorem c26_25 : Cap x26 y25 6 := diff (a := true) (b := false) (by decide) c27_25 c26_26 (by decide) (by decide)
theorem c25_24 : Cap x25 y24 7 := equal true c26_25
theorem c25_23 : Cap x25 y23 7 := diff (a := true) (b := false) (by decide) c26_23 c25_24 (by decide) (by decide)
theorem c24_22 : Cap x24 y22 8 := equal false c25_23
theorem c23_21 : Cap x23 y21 9 := equal true c24_22
theorem c23_20 : Cap x23 y20 9 := diff (a := true) (b := false) (by decide) c24_20 c23_21 (by decide) (by decide)
theorem c22_19 : Cap x22 y19 10 := equal true c23_20
theorem c24_23 : Cap x24 y23 8 := equal false c25_24
theorem c27_29 : Cap x27 y29 5 := equal false c28_30
theorem c30_35 : Cap x30 y35 1 := equal false c31_36
theorem c29_36 : Cap x29 y36 0 := emptyR x29
theorem c29_35 : Cap x29 y35 1 := diff (a := true) (b := false) (by decide) c30_35 c29_36 (by decide) (by decide)
theorem c29_34 : Cap x29 y34 2 := diff (a := true) (b := false) (by decide) c30_34 c29_35 (by decide) (by decide)
theorem c28_33 : Cap x28 y33 3 := equal true c29_34
theorem c28_32 : Cap x28 y32 3 := diff (a := true) (b := false) (by decide) c29_32 c28_33 (by decide) (by decide)
theorem c27_31 : Cap x27 y31 4 := equal false c28_32
theorem c26_30 : Cap x26 y30 5 := equal true c27_31
theorem c26_29 : Cap x26 y29 5 := diff (a := true) (b := false) (by decide) c27_29 c26_30 (by decide) (by decide)
theorem c26_28 : Cap x26 y28 5 := diff (a := true) (b := false) (by decide) c27_28 c26_29 (by decide) (by decide)
theorem c25_27 : Cap x25 y27 6 := equal true c26_28
theorem c25_26 : Cap x25 y26 6 := diff (a := true) (b := false) (by decide) c26_26 c25_27 (by decide) (by decide)
theorem c24_25 : Cap x24 y25 7 := equal false c25_26
theorem c23_24 : Cap x23 y24 8 := equal true c24_25
theorem c23_23 : Cap x23 y23 8 := diff (a := true) (b := false) (by decide) c24_23 c23_24 (by decide) (by decide)
theorem c23_22 : Cap x23 y22 8 := diff (a := true) (b := false) (by decide) c24_22 c23_23 (by decide) (by decide)
theorem c22_21 : Cap x22 y21 9 := equal true c23_22
theorem c21_20 : Cap x21 y20 10 := equal false c22_21
theorem c21_19 : Cap x21 y19 10 := diff (a := false) (b := true) (by decide) c22_19 c21_20 (by decide) (by decide)
theorem c20_18 : Cap x20 y18 11 := equal true c21_19
theorem c20_17 : Cap x20 y17 12 := diff (a := true) (b := false) (by decide) c21_17 c20_18 (by decide) (by decide)
theorem c19_16 : Cap x19 y16 13 := equal false c20_17
theorem c19_15 : Cap x19 y15 13 := diff (a := false) (b := true) (by decide) c20_15 c19_16 (by decide) (by decide)
theorem c18_14 : Cap x18 y14 14 := equal false c19_15
theorem c18_13 : Cap x18 y13 14 := diff (a := false) (b := true) (by decide) c19_13 c18_14 (by decide) (by decide)
theorem c17_12 : Cap x17 y12 15 := equal true c18_13
theorem c17_11 : Cap x17 y11 15 := diff (a := true) (b := false) (by decide) c18_11 c17_12 (by decide) (by decide)
theorem c16_10 : Cap x16 y10 16 := equal true c17_11
theorem c17_13 : Cap x17 y13 15 := equal true c18_14
theorem c16_12 : Cap x16 y12 16 := equal true c17_13
theorem c15_11 : Cap x15 y11 17 := equal false c16_12
theorem c15_10 : Cap x15 y10 17 := diff (a := false) (b := true) (by decide) c16_10 c15_11 (by decide) (by decide)
theorem c14_9 : Cap x14 y9 18 := equal true c15_10
theorem c13_8 : Cap x13 y8 19 := equal false c14_9
theorem c13_7 : Cap x13 y7 19 := diff (a := false) (b := true) (by decide) c14_7 c13_8 (by decide) (by decide)
theorem c13_6 : Cap x13 y6 19 := diff (a := false) (b := true) (by decide) c14_6 c13_7 (by decide) (by decide)
theorem c12_5 : Cap x12 y5 20 := equal false c13_6
theorem c11_4 : Cap x11 y4 21 := equal true c12_5
theorem c14_10 : Cap x14 y10 18 := equal true c15_11
theorem c19_17 : Cap x19 y17 12 := equal false c20_18
theorem c18_16 : Cap x18 y16 13 := equal false c19_17
theorem c17_15 : Cap x17 y15 14 := equal true c18_16
theorem c17_14 : Cap x17 y14 14 := diff (a := true) (b := false) (by decide) c18_14 c17_15 (by decide) (by decide)
theorem c16_13 : Cap x16 y13 15 := equal true c17_14
theorem c20_19 : Cap x20 y19 11 := equal true c21_20
theorem c24_26 : Cap x24 y26 7 := equal false c25_27
theorem c27_32 : Cap x27 y32 4 := equal false c28_33
theorem c28_36 : Cap x28 y36 0 := emptyR x28
theorem c28_35 : Cap x28 y35 1 := diff (a := true) (b := false) (by decide) c29_35 c28_36 (by decide) (by decide)
theorem c27_34 : Cap x27 y34 2 := equal false c28_35
theorem c26_33 : Cap x26 y33 3 := equal true c27_34
theorem c26_32 : Cap x26 y32 4 := diff (a := true) (b := false) (by decide) c27_32 c26_33 (by decide) (by decide)
theorem c26_31 : Cap x26 y31 4 := diff (a := true) (b := false) (by decide) c27_31 c26_32 (by decide) (by decide)
theorem c25_30 : Cap x25 y30 5 := equal true c26_31
theorem c25_29 : Cap x25 y29 5 := diff (a := true) (b := false) (by decide) c26_29 c25_30 (by decide) (by decide)
theorem c24_28 : Cap x24 y28 6 := equal false c25_29
theorem c23_27 : Cap x23 y27 7 := equal true c24_28
theorem c23_26 : Cap x23 y26 7 := diff (a := true) (b := false) (by decide) c24_26 c23_27 (by decide) (by decide)
theorem c23_25 : Cap x23 y25 7 := diff (a := true) (b := false) (by decide) c24_25 c23_26 (by decide) (by decide)
theorem c22_24 : Cap x22 y24 8 := equal true c23_25
theorem c22_23 : Cap x22 y23 8 := diff (a := true) (b := false) (by decide) c23_23 c22_24 (by decide) (by decide)
theorem c21_22 : Cap x21 y22 9 := equal false c22_23
theorem c20_21 : Cap x20 y21 10 := equal true c21_22
theorem c19_20 : Cap x19 y20 11 := equal false c20_21
theorem c19_19 : Cap x19 y19 11 := diff (a := false) (b := true) (by decide) c20_19 c19_20 (by decide) (by decide)
theorem c19_18 : Cap x19 y18 11 := diff (a := false) (b := true) (by decide) c20_18 c19_19 (by decide) (by decide)
theorem c18_17 : Cap x18 y17 12 := equal false c19_18
theorem c21_23 : Cap x21 y23 9 := equal false c22_24
theorem c24_29 : Cap x24 y29 6 := equal false c25_30
theorem c27_35 : Cap x27 y35 1 := equal false c28_36
theorem c26_36 : Cap x26 y36 0 := emptyR x26
theorem c26_35 : Cap x26 y35 1 := diff (a := true) (b := false) (by decide) c27_35 c26_36 (by decide) (by decide)
theorem c26_34 : Cap x26 y34 2 := diff (a := true) (b := false) (by decide) c27_34 c26_35 (by decide) (by decide)
theorem c25_33 : Cap x25 y33 3 := equal true c26_34
theorem c25_32 : Cap x25 y32 4 := diff (a := true) (b := false) (by decide) c26_32 c25_33 (by decide) (by decide)
theorem c24_31 : Cap x24 y31 5 := equal false c25_32
theorem c23_30 : Cap x23 y30 6 := equal true c24_31
theorem c23_29 : Cap x23 y29 6 := diff (a := true) (b := false) (by decide) c24_29 c23_30 (by decide) (by decide)
theorem c23_28 : Cap x23 y28 6 := diff (a := true) (b := false) (by decide) c24_28 c23_29 (by decide) (by decide)
theorem c22_27 : Cap x22 y27 7 := equal true c23_28
theorem c22_26 : Cap x22 y26 7 := diff (a := true) (b := false) (by decide) c23_26 c22_27 (by decide) (by decide)
theorem c21_25 : Cap x21 y25 8 := equal false c22_26
theorem c20_24 : Cap x20 y24 9 := equal true c21_25
theorem c20_23 : Cap x20 y23 9 := diff (a := true) (b := false) (by decide) c21_23 c20_24 (by decide) (by decide)
theorem c19_22 : Cap x19 y22 10 := equal false c20_23
theorem c19_21 : Cap x19 y21 10 := diff (a := false) (b := true) (by decide) c20_21 c19_22 (by decide) (by decide)
theorem c18_20 : Cap x18 y20 11 := equal false c19_21
theorem c18_19 : Cap x18 y19 11 := diff (a := false) (b := true) (by decide) c19_19 c18_20 (by decide) (by decide)
theorem c17_18 : Cap x17 y18 12 := equal true c18_19
theorem c17_17 : Cap x17 y17 12 := diff (a := true) (b := false) (by decide) c18_17 c17_18 (by decide) (by decide)
theorem c17_16 : Cap x17 y16 13 := diff (a := true) (b := false) (by decide) c18_16 c17_17 (by decide) (by decide)
theorem c16_15 : Cap x16 y15 14 := equal true c17_16
theorem c15_14 : Cap x15 y14 15 := equal false c16_15
theorem c15_13 : Cap x15 y13 15 := diff (a := false) (b := true) (by decide) c16_13 c15_14 (by decide) (by decide)
theorem c14_12 : Cap x14 y12 16 := equal true c15_13
theorem c13_11 : Cap x13 y11 17 := equal false c14_12
theorem c13_10 : Cap x13 y10 18 := diff (a := false) (b := true) (by decide) c14_10 c13_11 (by decide) (by decide)
theorem c13_9 : Cap x13 y9 18 := diff (a := false) (b := true) (by decide) c14_9 c13_10 (by decide) (by decide)
theorem c12_8 : Cap x12 y8 19 := equal false c13_9
theorem c12_7 : Cap x12 y7 19 := diff (a := false) (b := true) (by decide) c13_7 c12_8 (by decide) (by decide)
theorem c11_6 : Cap x11 y6 20 := equal true c12_7
theorem c10_5 : Cap x10 y5 21 := equal false c11_6
theorem c10_4 : Cap x10 y4 21 := diff (a := false) (b := true) (by decide) c11_4 c10_5 (by decide) (by decide)
theorem c11_7 : Cap x11 y7 20 := equal true c12_8
theorem c14_13 : Cap x14 y13 16 := equal true c15_14
theorem c17_19 : Cap x17 y19 12 := equal true c18_20
theorem c16_18 : Cap x16 y18 13 := equal true c17_19
theorem c16_17 : Cap x16 y17 13 := diff (a := true) (b := false) (by decide) c17_17 c16_18 (by decide) (by decide)
theorem c15_16 : Cap x15 y16 14 := equal false c16_17
theorem c14_15 : Cap x14 y15 15 := equal true c15_16
theorem c13_14 : Cap x13 y14 16 := equal false c14_15
theorem c13_13 : Cap x13 y13 16 := diff (a := false) (b := true) (by decide) c14_13 c13_14 (by decide) (by decide)
theorem c13_12 : Cap x13 y12 16 := diff (a := false) (b := true) (by decide) c14_12 c13_13 (by decide) (by decide)
theorem c12_11 : Cap x12 y11 17 := equal false c13_12
theorem c12_10 : Cap x12 y10 18 := diff (a := false) (b := true) (by decide) c13_10 c12_11 (by decide) (by decide)
theorem c11_9 : Cap x11 y9 19 := equal true c12_10
theorem c10_8 : Cap x10 y8 20 := equal false c11_9
theorem c10_7 : Cap x10 y7 20 := diff (a := false) (b := true) (by decide) c11_7 c10_8 (by decide) (by decide)
theorem c10_6 : Cap x10 y6 20 := diff (a := false) (b := true) (by decide) c11_6 c10_7 (by decide) (by decide)
theorem c9_5 : Cap x9 y5 21 := equal false c10_6
theorem c9_4 : Cap x9 y4 21 := diff (a := false) (b := true) (by decide) c10_4 c9_5 (by decide) (by decide)
theorem c8_3 : Cap x8 y3 22 := equal true c9_4
theorem c8_4 : Cap x8 y4 22 := equal true c9_5
theorem c11_10 : Cap x11 y10 18 := equal true c12_11
theorem c15_17 : Cap x15 y17 14 := equal false c16_18
theorem c19_23 : Cap x19 y23 10 := equal false c20_24
theorem c18_22 : Cap x18 y22 11 := equal false c19_23
theorem c17_21 : Cap x17 y21 12 := equal true c18_22
theorem c17_20 : Cap x17 y20 12 := diff (a := true) (b := false) (by decide) c18_20 c17_21 (by decide) (by decide)
theorem c16_19 : Cap x16 y19 13 := equal true c17_20
theorem c21_26 : Cap x21 y26 8 := equal false c22_27
theorem c24_32 : Cap x24 y32 4 := equal false c25_33
theorem c25_36 : Cap x25 y36 0 := emptyR x25
theorem c25_35 : Cap x25 y35 1 := diff (a := true) (b := false) (by decide) c26_35 c25_36 (by decide) (by decide)
theorem c24_34 : Cap x24 y34 2 := equal false c25_35
theorem c23_33 : Cap x23 y33 3 := equal true c24_34
theorem c23_32 : Cap x23 y32 4 := diff (a := true) (b := false) (by decide) c24_32 c23_33 (by decide) (by decide)
theorem c23_31 : Cap x23 y31 5 := diff (a := true) (b := false) (by decide) c24_31 c23_32 (by decide) (by decide)
theorem c22_30 : Cap x22 y30 6 := equal true c23_31
theorem c22_29 : Cap x22 y29 6 := diff (a := true) (b := false) (by decide) c23_29 c22_30 (by decide) (by decide)
theorem c21_28 : Cap x21 y28 7 := equal false c22_29
theorem c20_27 : Cap x20 y27 8 := equal true c21_28
theorem c20_26 : Cap x20 y26 8 := diff (a := true) (b := false) (by decide) c21_26 c20_27 (by decide) (by decide)
theorem c19_25 : Cap x19 y25 9 := equal false c20_26
theorem c19_24 : Cap x19 y24 9 := diff (a := false) (b := true) (by decide) c20_24 c19_25 (by decide) (by decide)
theorem c18_23 : Cap x18 y23 10 := equal false c19_24
theorem c19_26 : Cap x19 y26 9 := equal false c20_27
theorem c18_25 : Cap x18 y25 10 := equal false c19_26
theorem c17_24 : Cap x17 y24 11 := equal true c18_25
theorem c17_23 : Cap x17 y23 11 := diff (a := true) (b := false) (by decide) c18_23 c17_24 (by decide) (by decide)
theorem c17_22 : Cap x17 y22 11 := diff (a := true) (b := false) (by decide) c18_22 c17_23 (by decide) (by decide)
theorem c16_21 : Cap x16 y21 12 := equal true c17_22
theorem c15_20 : Cap x15 y20 13 := equal false c16_21
theorem c15_19 : Cap x15 y19 13 := diff (a := false) (b := true) (by decide) c16_19 c15_20 (by decide) (by decide)
theorem c14_18 : Cap x14 y18 14 := equal true c15_19
theorem c14_17 : Cap x14 y17 14 := diff (a := true) (b := false) (by decide) c15_17 c14_18 (by decide) (by decide)
theorem c13_16 : Cap x13 y16 15 := equal false c14_17
theorem c13_15 : Cap x13 y15 15 := diff (a := false) (b := true) (by decide) c14_15 c13_16 (by decide) (by decide)
theorem c12_14 : Cap x12 y14 16 := equal false c13_15
theorem c12_13 : Cap x12 y13 16 := diff (a := false) (b := true) (by decide) c13_13 c12_14 (by decide) (by decide)
theorem c11_12 : Cap x11 y12 17 := equal true c12_13
theorem c10_11 : Cap x10 y11 18 := equal false c11_12
theorem c10_10 : Cap x10 y10 18 := diff (a := false) (b := true) (by decide) c11_10 c10_11 (by decide) (by decide)
theorem c10_9 : Cap x10 y9 19 := diff (a := false) (b := true) (by decide) c11_9 c10_10 (by decide) (by decide)
theorem c9_8 : Cap x9 y8 20 := equal false c10_9
theorem c9_7 : Cap x9 y7 20 := diff (a := false) (b := true) (by decide) c10_7 c9_8 (by decide) (by decide)
theorem c8_6 : Cap x8 y6 21 := equal true c9_7
theorem c7_5 : Cap x7 y5 22 := equal false c8_6
theorem c7_4 : Cap x7 y4 22 := diff (a := false) (b := true) (by decide) c8_4 c7_5 (by decide) (by decide)
theorem c7_3 : Cap x7 y3 22 := diff (a := false) (b := true) (by decide) c8_3 c7_4 (by decide) (by decide)
theorem c6_2 : Cap x6 y2 23 := equal false c7_3
theorem c5_1 : Cap x5 y1 24 := equal true c6_2
theorem c8_7 : Cap x8 y7 21 := equal true c9_8
theorem c11_13 : Cap x11 y13 17 := equal true c12_14
theorem c13_17 : Cap x13 y17 15 := equal false c14_18
theorem c12_16 : Cap x12 y16 16 := equal false c13_17
theorem c11_15 : Cap x11 y15 17 := equal true c12_16
theorem c10_14 : Cap x10 y14 18 := equal false c11_15
theorem c10_13 : Cap x10 y13 18 := diff (a := false) (b := true) (by decide) c11_13 c10_14 (by decide) (by decide)
theorem c10_12 : Cap x10 y12 18 := diff (a := false) (b := true) (by decide) c11_12 c10_13 (by decide) (by decide)
theorem c9_11 : Cap x9 y11 19 := equal false c10_12
theorem c9_10 : Cap x9 y10 19 := diff (a := false) (b := true) (by decide) c10_10 c9_11 (by decide) (by decide)
theorem c8_9 : Cap x8 y9 20 := equal true c9_10
theorem c7_8 : Cap x7 y8 21 := equal false c8_9
theorem c7_7 : Cap x7 y7 21 := diff (a := false) (b := true) (by decide) c8_7 c7_8 (by decide) (by decide)
theorem c7_6 : Cap x7 y6 21 := diff (a := false) (b := true) (by decide) c8_6 c7_7 (by decide) (by decide)
theorem c6_5 : Cap x6 y5 22 := equal false c7_6
theorem c6_4 : Cap x6 y4 22 := diff (a := false) (b := true) (by decide) c7_4 c6_5 (by decide) (by decide)
theorem c5_3 : Cap x5 y3 23 := equal true c6_4
theorem c4_2 : Cap x4 y2 24 := equal false c5_3
theorem c4_1 : Cap x4 y1 24 := diff (a := false) (b := true) (by decide) c5_1 c4_2 (by decide) (by decide)
theorem c5_4 : Cap x5 y4 23 := equal true c6_5
theorem c8_10 : Cap x8 y10 20 := equal true c9_11
theorem c14_19 : Cap x14 y19 14 := equal true c15_20
theorem c21_29 : Cap x21 y29 7 := equal false c22_30
theorem c24_35 : Cap x24 y35 1 := equal false c25_36
theorem c23_36 : Cap x23 y36 0 := emptyR x23
theorem c23_35 : Cap x23 y35 1 := diff (a := true) (b := false) (by decide) c24_35 c23_36 (by decide) (by decide)
theorem c23_34 : Cap x23 y34 2 := diff (a := true) (b := false) (by decide) c24_34 c23_35 (by decide) (by decide)
theorem c22_33 : Cap x22 y33 3 := equal true c23_34
theorem c22_32 : Cap x22 y32 4 := diff (a := true) (b := false) (by decide) c23_32 c22_33 (by decide) (by decide)
theorem c21_31 : Cap x21 y31 5 := equal false c22_32
theorem c20_30 : Cap x20 y30 6 := equal true c21_31
theorem c20_29 : Cap x20 y29 7 := diff (a := true) (b := false) (by decide) c21_29 c20_30 (by decide) (by decide)
theorem c19_28 : Cap x19 y28 8 := equal false c20_29
theorem c19_27 : Cap x19 y27 8 := diff (a := false) (b := true) (by decide) c20_27 c19_28 (by decide) (by decide)
theorem c18_26 : Cap x18 y26 9 := equal false c19_27
theorem c19_29 : Cap x19 y29 7 := equal false c20_30
theorem c18_28 : Cap x18 y28 8 := equal false c19_29
theorem c17_27 : Cap x17 y27 9 := equal true c18_28
theorem c17_26 : Cap x17 y26 9 := diff (a := true) (b := false) (by decide) c18_26 c17_27 (by decide) (by decide)
theorem c17_25 : Cap x17 y25 10 := diff (a := true) (b := false) (by decide) c18_25 c17_26 (by decide) (by decide)
theorem c16_24 : Cap x16 y24 11 := equal true c17_25
theorem c16_23 : Cap x16 y23 11 := diff (a := true) (b := false) (by decide) c17_23 c16_24 (by decide) (by decide)
theorem c15_22 : Cap x15 y22 12 := equal false c16_23
theorem c14_21 : Cap x14 y21 13 := equal true c15_22
theorem c13_20 : Cap x13 y20 14 := equal false c14_21
theorem c13_19 : Cap x13 y19 14 := diff (a := false) (b := true) (by decide) c14_19 c13_20 (by decide) (by decide)
theorem c13_18 : Cap x13 y18 14 := diff (a := false) (b := true) (by decide) c14_18 c13_19 (by decide) (by decide)
theorem c12_17 : Cap x12 y17 15 := equal false c13_18
theorem c15_23 : Cap x15 y23 12 := equal false c16_24
theorem c21_32 : Cap x21 y32 4 := equal false c22_33
theorem c22_36 : Cap x22 y36 0 := emptyR x22
theorem c22_35 : Cap x22 y35 1 := diff (a := true) (b := false) (by decide) c23_35 c22_36 (by decide) (by decide)
theorem c21_34 : Cap x21 y34 2 := equal false c22_35
theorem c20_33 : Cap x20 y33 3 := equal true c21_34
theorem c20_32 : Cap x20 y32 4 := diff (a := true) (b := false) (by decide) c21_32 c20_33 (by decide) (by decide)
theorem c19_31 : Cap x19 y31 5 := equal false c20_32
theorem c19_30 : Cap x19 y30 6 := diff (a := false) (b := true) (by decide) c20_30 c19_31 (by decide) (by decide)
theorem c18_29 : Cap x18 y29 7 := equal false c19_30
theorem c19_32 : Cap x19 y32 4 := equal false c20_33
theorem c18_31 : Cap x18 y31 5 := equal false c19_32
theorem c17_30 : Cap x17 y30 6 := equal true c18_31
theorem c17_29 : Cap x17 y29 7 := diff (a := true) (b := false) (by decide) c18_29 c17_30 (by decide) (by decide)
theorem c17_28 : Cap x17 y28 8 := diff (a := true) (b := false) (by decide) c18_28 c17_29 (by decide) (by decide)
theorem c16_27 : Cap x16 y27 9 := equal true c17_28
theorem c16_26 : Cap x16 y26 9 := diff (a := true) (b := false) (by decide) c17_26 c16_27 (by decide) (by decide)
theorem c15_25 : Cap x15 y25 10 := equal false c16_26
theorem c14_24 : Cap x14 y24 11 := equal true c15_25
theorem c14_23 : Cap x14 y23 12 := diff (a := true) (b := false) (by decide) c15_23 c14_24 (by decide) (by decide)
theorem c13_22 : Cap x13 y22 13 := equal false c14_23
theorem c13_21 : Cap x13 y21 13 := diff (a := false) (b := true) (by decide) c14_21 c13_22 (by decide) (by decide)
theorem c12_20 : Cap x12 y20 14 := equal false c13_21
theorem c12_19 : Cap x12 y19 14 := diff (a := false) (b := true) (by decide) c13_19 c12_20 (by decide) (by decide)
theorem c11_18 : Cap x11 y18 15 := equal true c12_19
theorem c11_17 : Cap x11 y17 15 := diff (a := true) (b := false) (by decide) c12_17 c11_18 (by decide) (by decide)
theorem c10_16 : Cap x10 y16 16 := equal false c11_17
theorem c10_15 : Cap x10 y15 17 := diff (a := false) (b := true) (by decide) c11_15 c10_16 (by decide) (by decide)
theorem c9_14 : Cap x9 y14 18 := equal false c10_15
theorem c9_13 : Cap x9 y13 18 := diff (a := false) (b := true) (by decide) c10_13 c9_14 (by decide) (by decide)
theorem c8_12 : Cap x8 y12 19 := equal true c9_13
theorem c7_11 : Cap x7 y11 20 := equal false c8_12
theorem c7_10 : Cap x7 y10 20 := diff (a := false) (b := true) (by decide) c8_10 c7_11 (by decide) (by decide)
theorem c7_9 : Cap x7 y9 20 := diff (a := false) (b := true) (by decide) c8_9 c7_10 (by decide) (by decide)
theorem c6_8 : Cap x6 y8 21 := equal false c7_9
theorem c6_7 : Cap x6 y7 21 := diff (a := false) (b := true) (by decide) c7_7 c6_8 (by decide) (by decide)
theorem c5_6 : Cap x5 y6 22 := equal true c6_7
theorem c4_5 : Cap x4 y5 23 := equal false c5_6
theorem c4_4 : Cap x4 y4 23 := diff (a := false) (b := true) (by decide) c5_4 c4_5 (by decide) (by decide)
theorem c4_3 : Cap x4 y3 23 := diff (a := false) (b := true) (by decide) c5_3 c4_4 (by decide) (by decide)
theorem c3_2 : Cap x3 y2 24 := equal false c4_3
theorem c3_1 : Cap x3 y1 24 := diff (a := false) (b := true) (by decide) c4_1 c3_2 (by decide) (by decide)
theorem c2_0 : Cap x2 y0 25 := equal true c3_1
theorem c2_1 : Cap x2 y1 25 := equal true c3_2
theorem c5_7 : Cap x5 y7 22 := equal true c6_8
theorem c8_13 : Cap x8 y13 19 := equal true c9_14
theorem c10_17 : Cap x10 y17 16 := equal false c11_18
theorem c9_16 : Cap x9 y16 17 := equal false c10_17
theorem c8_15 : Cap x8 y15 18 := equal true c9_16
theorem c7_14 : Cap x7 y14 19 := equal false c8_15
theorem c7_13 : Cap x7 y13 19 := diff (a := false) (b := true) (by decide) c8_13 c7_14 (by decide) (by decide)
theorem c7_12 : Cap x7 y12 19 := diff (a := false) (b := true) (by decide) c8_12 c7_13 (by decide) (by decide)
theorem c6_11 : Cap x6 y11 20 := equal false c7_12
theorem c6_10 : Cap x6 y10 20 := diff (a := false) (b := true) (by decide) c7_10 c6_11 (by decide) (by decide)
theorem c5_9 : Cap x5 y9 21 := equal true c6_10
theorem c4_8 : Cap x4 y8 22 := equal false c5_9
theorem c4_7 : Cap x4 y7 22 := diff (a := false) (b := true) (by decide) c5_7 c4_8 (by decide) (by decide)
theorem c4_6 : Cap x4 y6 22 := diff (a := false) (b := true) (by decide) c5_6 c4_7 (by decide) (by decide)
theorem c3_5 : Cap x3 y5 23 := equal false c4_6
theorem c3_4 : Cap x3 y4 23 := diff (a := false) (b := true) (by decide) c4_4 c3_5 (by decide) (by decide)
theorem c2_3 : Cap x2 y3 24 := equal true c3_4
theorem c1_2 : Cap x1 y2 25 := equal false c2_3
theorem c1_1 : Cap x1 y1 25 := diff (a := false) (b := true) (by decide) c2_1 c1_2 (by decide) (by decide)
theorem c1_0 : Cap x1 y0 25 := diff (a := false) (b := true) (by decide) c2_0 c1_1 (by decide) (by decide)
theorem c2_4 : Cap x2 y4 24 := equal true c3_5
theorem c5_10 : Cap x5 y10 21 := equal true c6_11
theorem c11_19 : Cap x11 y19 15 := equal true c12_20
theorem c13_23 : Cap x13 y23 12 := equal false c14_24
theorem c12_22 : Cap x12 y22 13 := equal false c13_23
theorem c11_21 : Cap x11 y21 14 := equal true c12_22
theorem c10_20 : Cap x10 y20 15 := equal false c11_21
theorem c10_19 : Cap x10 y19 15 := diff (a := false) (b := true) (by decide) c11_19 c10_20 (by decide) (by decide)
theorem c10_18 : Cap x10 y18 15 := diff (a := false) (b := true) (by decide) c11_18 c10_19 (by decide) (by decide)
theorem c9_17 : Cap x9 y17 16 := equal false c10_18
theorem c15_26 : Cap x15 y26 10 := equal false c16_27
theorem c21_35 : Cap x21 y35 1 := equal false c22_36
theorem c20_36 : Cap x20 y36 0 := emptyR x20
theorem c20_35 : Cap x20 y35 1 := diff (a := true) (b := false) (by decide) c21_35 c20_36 (by decide) (by decide)
theorem c19_34 : Cap x19 y34 2 := equal false c20_35
theorem c19_33 : Cap x19 y33 3 := diff (a := false) (b := true) (by decide) c20_33 c19_34 (by decide) (by decide)
theorem c18_32 : Cap x18 y32 4 := equal false c19_33
theorem c19_35 : Cap x19 y35 1 := equal false c20_36
theorem c18_34 : Cap x18 y34 2 := equal false c19_35
theorem c17_33 : Cap x17 y33 3 := equal true c18_34
theorem c17_32 : Cap x17 y32 4 := diff (a := true) (b := false) (by decide) c18_32 c17_33 (by decide) (by decide)
theorem c17_31 : Cap x17 y31 5 := diff (a := true) (b := false) (by decide) c18_31 c17_32 (by decide) (by decide)
theorem c16_30 : Cap x16 y30 6 := equal true c17_31
theorem c16_29 : Cap x16 y29 7 := diff (a := true) (b := false) (by decide) c17_29 c16_30 (by decide) (by decide)
theorem c15_28 : Cap x15 y28 8 := equal false c16_29
theorem c14_27 : Cap x14 y27 9 := equal true c15_28
theorem c14_26 : Cap x14 y26 10 := diff (a := true) (b := false) (by decide) c15_26 c14_27 (by decide) (by decide)
theorem c13_25 : Cap x13 y25 11 := equal false c14_26
theorem c13_24 : Cap x13 y24 11 := diff (a := false) (b := true) (by decide) c14_24 c13_25 (by decide) (by decide)
theorem c12_23 : Cap x12 y23 12 := equal false c13_24
theorem c13_26 : Cap x13 y26 10 := equal false c14_27
theorem c12_25 : Cap x12 y25 11 := equal false c13_26
theorem c11_24 : Cap x11 y24 12 := equal true c12_25
theorem c11_23 : Cap x11 y23 12 := diff (a := true) (b := false) (by decide) c12_23 c11_24 (by decide) (by decide)
theorem c10_22 : Cap x10 y22 13 := equal false c11_23
theorem c10_21 : Cap x10 y21 14 := diff (a := false) (b := true) (by decide) c11_21 c10_22 (by decide) (by decide)
theorem c9_20 : Cap x9 y20 15 := equal false c10_21
theorem c9_19 : Cap x9 y19 15 := diff (a := false) (b := true) (by decide) c10_19 c9_20 (by decide) (by decide)
theorem c8_18 : Cap x8 y18 16 := equal true c9_19
theorem c8_17 : Cap x8 y17 16 := diff (a := true) (b := false) (by decide) c9_17 c8_18 (by decide) (by decide)
theorem c7_16 : Cap x7 y16 17 := equal false c8_17
theorem c7_15 : Cap x7 y15 18 := diff (a := false) (b := true) (by decide) c8_15 c7_16 (by decide) (by decide)
theorem c6_14 : Cap x6 y14 19 := equal false c7_15
theorem c6_13 : Cap x6 y13 19 := diff (a := false) (b := true) (by decide) c7_13 c6_14 (by decide) (by decide)
theorem c5_12 : Cap x5 y12 20 := equal true c6_13
theorem c4_11 : Cap x4 y11 21 := equal false c5_12
theorem c4_10 : Cap x4 y10 21 := diff (a := false) (b := true) (by decide) c5_10 c4_11 (by decide) (by decide)
theorem c4_9 : Cap x4 y9 21 := diff (a := false) (b := true) (by decide) c5_9 c4_10 (by decide) (by decide)
theorem c3_8 : Cap x3 y8 22 := equal false c4_9
theorem c3_7 : Cap x3 y7 22 := diff (a := false) (b := true) (by decide) c4_7 c3_8 (by decide) (by decide)
theorem c2_6 : Cap x2 y6 23 := equal true c3_7
theorem c1_5 : Cap x1 y5 24 := equal false c2_6
theorem c1_4 : Cap x1 y4 24 := diff (a := false) (b := true) (by decide) c2_4 c1_5 (by decide) (by decide)
theorem c1_3 : Cap x1 y3 24 := diff (a := false) (b := true) (by decide) c2_3 c1_4 (by decide) (by decide)
theorem c0_2 : Cap x0 y2 25 := equal false c1_3
theorem c0_1 : Cap x0 y1 25 := diff (a := false) (b := true) (by decide) c1_1 c0_2 (by decide) (by decide)
theorem c0_0 : Cap x0 y0 25 := diff (a := false) (b := true) (by decide) c1_0 c0_1 (by decide) (by decide)

theorem exactPair (w : Word) (e : exception w = true) :
    w.length = 36 ∧ clean w = true ∧ Has w 25 ∧
    ∀ k, Has w k → k ≤ 25 := by
  have xh : Has x0 25 := by
    have H := score (show Valid x0 (x0.foldr grow .nil) from by
      have allRows (l : Word) : Valid l (l.foldr grow .nil) := by
        induction l with
        | nil => exact .nil
        | cons a l ih => exact growValid a ih
      exact allRows x0)
    have E : val (x0.foldr grow .nil) = 25 := by decide
    rwa [E] at H
  have yh : Has y0 25 := by
    obtain ⟨p,h,pal,len⟩ := xh
    have s := h.reverse
    rw [pal] at s
    exact ⟨p,s,pal,len⟩
  simp [exception] at e
  rcases e with rfl | rfl
  · exact ⟨rfl,by decide,xh,palCap x0 c0_0⟩
  · have rev : Cap y0 x0 25 := fun p h g => c0_0 p g h
    exact ⟨rfl,by decide,yh,palCap y0 rev⟩

#print axioms exactPair
end Shortest

