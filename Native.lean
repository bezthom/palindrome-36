import Main

open Shortest

set_option maxHeartbeats 0 in
theorem scan_passes : checkAll = true := by native_decide

theorem classified (w : Word) (len : w.length ≤ 36) (hw : clean w = true) :
    Good w := classification scan_passes w len hw

#print axioms classified
