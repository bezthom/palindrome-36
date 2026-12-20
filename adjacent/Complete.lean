import Proof
namespace Adjacent
-- The separate executable reports whether the finite premise holds.
theorem scanResult (h : allOK = true) : test 5 7 five = true ∧ test 4 11 four = true := by
  simpa only [allOK, Bool.and_eq_true] using h
theorem fourCase (passed : allOK = true) (w : Word) (len : w.length ≤ 40) (bd : within w 4)
    (hw : clean w = true) : Good 4 11 four w :=
  classification (scanResult passed).2 w len bd hw
theorem fiveCase (passed : allOK = true) (w : Word) (len : w.length ≤ 37) (bd : within w 5)
    (hw : clean w = true) : Good 5 7 five w :=
  classification (scanResult passed).1 w len bd hw
#print axioms scanResult
#print axioms fourCase
#print axioms fiveCase
end Adjacent
