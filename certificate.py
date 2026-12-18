"""Generate a small DAG of Lean proofs for the common subsequence bound."""
from functools import lru_cache

x = '001'*5 + '011001' + '011'*5
y = x[::-1]
assert y == ''.join(str(1-int(b)) for b in x)
print('import Cap\nnamespace Shortest')
for key, w in [('x', x), ('y', y)]:
    print(f'def {key}36 : Word := []')
    for i in reversed(range(36)):
        print(f'def {key}{i} : Word := {str(w[i]=="1").lower()} :: {key}{i+1}')


@lru_cache(None)
def proof(i, j):
    if i == 36:
        k, term = 0, f'emptyL y{j}'
    elif j == 36:
        k, term = 0, f'emptyR x{i}'
    elif x[i] == y[j]:
        k = proof(i+1, j+1) + 1
        term = f'equal {str(x[i]=="1").lower()} c{i+1}_{j+1}'
    else:
        k = max(proof(i+1, j), proof(i, j+1))
        term = (f'diff (a := {str(x[i]=="1").lower()}) (b := {str(y[j]=="1").lower()}) '
                f'(by decide) c{i+1}_{j} c{i}_{j+1} (by decide) (by decide)')
    print(f'theorem c{i}_{j} : Cap x{i} y{j} {k} := {term}')
    return k


assert proof(0, 0) == 25
print("""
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
""")
