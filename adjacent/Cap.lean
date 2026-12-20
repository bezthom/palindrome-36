import Search

namespace Adjacent

-- The bound on a common subsequence of two suffixes.
def Cap (x y : Word) (k : Nat) :=
  ∀ p : Word, p.Sublist x → p.Sublist y → p.length ≤ k

theorem emptyL (y : Word) : Cap [] y 0 := by
  intro p h _
  exact h.length_le

theorem emptyR (x : Word) : Cap x [] 0 := by
  intro p _ h
  exact h.length_le

theorem equal {x y : Word} {k : Nat} (a : Nat)
    (diag : Cap x y k) : Cap (a::x) (a::y) (k+1) := by
  intro p hx hy
  have := diag p.tail hx.tail hy.tail
  simp at this
  omega

theorem diff {x y : Word} {a b : Nat} {i j k : Nat}
    (ne : a ≠ b) (down : Cap x (b::y) i) (right : Cap (a::x) y j)
    (hi : i ≤ k) (hj : j ≤ k) : Cap (a::x) (b::y) k := by
  intro p hx hy
  rcases List.sublist_cons_iff.mp hx with h|⟨q,rfl,_⟩
  · exact Nat.le_trans (down _ h hy) hi
  rcases List.sublist_cons_iff.mp hy with h|⟨q',e,_⟩
  · exact Nat.le_trans (right _ hx h) hj
  exact False.elim (ne (List.cons.inj e).1)

-- Map a palindromic subsequence to a common subsequence of the word and its reverse.
theorem palCap {limit : Nat} (w : Word) (h : Cap w w.reverse limit) (k : Nat) (p : Has w k) : k ≤ limit := by
  obtain ⟨q,sub,pal,rfl⟩ := p
  apply h _ sub
  have rev := sub.reverse
  rwa [pal] at rev
end Adjacent

