import Witness

namespace Shortest

-- Add six to avoid a subtraction on naturals. This expresses strict failure
-- of the linear bound, including the cases of lengths zero and one.
def Violates (w : Word) : Prop :=
  ∀ k, Has w k → 4*k+6 < 3*w.length

theorem shortestPair (pass : checkAll = true) (w : Word)
    (len : w.length ≤ 36) (hw : clean w = true) :
    Violates w ↔ w = witness ∨ w = witness.map (!·) := by
  constructor
  · intro h
    rcases classification pass w len hw with e | ⟨k,hk,hge⟩
    · simpa [exception] using e
    · have := h k hk
      omega
  · intro e k hk
    have exc : exception w = true := by simpa [exception] using e
    obtain ⟨l,_,_,bound⟩ := exactPair w exc
    have := bound k hk
    omega

#print axioms shortestPair
end Shortest
