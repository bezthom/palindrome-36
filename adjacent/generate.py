"""Generate a small DAG of Lean proofs for the common subsequence bound."""
from functools import lru_cache

import sys
name, word, cap = sys.argv[1:]
x, y, limit = word, word[::-1], int(cap)
print(f'import Cap\nnamespace Adjacent.{name}Check\nset_option maxRecDepth 8192\nset_option maxHeartbeats 4000000')
for key, w in [('x', x), ('y', y)]:
    print(f'def {key}{len(x)} : Word := []')
    for i in reversed(range(len(x))):
        print(f'def {key}{i} : Word := {w[i]} :: {key}{i+1}')


@lru_cache(None)
def proof(i, j):
    if i == len(x):
        k, term = 0, f'emptyL y{j}'
    elif j == len(x):
        k, term = 0, f'emptyR x{i}'
    elif x[i] == y[j]:
        k = proof(i+1, j+1) + 1
        term = f'equal {x[i]} c{i+1}_{j+1}'
    else:
        k = max(proof(i+1, j), proof(i, j+1))
        term = (f'diff (a := {x[i]}) (b := {y[j]}) '
                f'(by decide) c{i+1}_{j} c{i}_{j+1} (by decide) (by decide)')
    print(f'theorem c{i}_{j} : Cap x{i} y{j} {k} := {term}')
    return k



assert proof(0,0) == limit
print(f"""
theorem exactWord : {name}.length = {len(x)} ∧ clean {name} = true ∧
    Has {name} {limit} ∧ ∀ n, Has {name} n → n ≤ {limit} := by
  refine ⟨rfl,by decide,?_,palCap x0 c0_0⟩
  have allRows (l : Word) : Valid l (l.foldr grow .nil) := by
    induction l with
    | nil => exact .nil
    | cons a l ih => exact growValid a ih
  have H := score (allRows x0)
  have E : val (x0.foldr grow .nil) = {limit} := by decide
  rwa [E] at H
#print axioms exactWord
end Adjacent.{name}Check
""")
