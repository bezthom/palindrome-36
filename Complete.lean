import Native
import Result

open Shortest

theorem finalClassification (w : Word) (len : w.length ≤ 36) (hw : clean w = true) :
    Violates w ↔ w = witness ∨ w = witness.map (!·) :=
  shortestPair scan_passes w len hw

#print axioms finalClassification
