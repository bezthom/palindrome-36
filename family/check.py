"""Finite cross-checks independent of the Lean proof. Python 3.10+."""
from itertools import product


def interval(w):
    # Before each update, row[j] refers to [i+1, j], diagonal to [i+1, j-1].
    row = [0] * len(w)
    for i in reversed(range(len(w))):
        diagonal = 0
        row[i] = 1
        for j in range(i + 1, len(w)):
            old = row[j]
            row[j] = diagonal + 2 if w[i] == w[j] else max(old, row[j - 1])
            diagonal = old
    return row[-1] if w else 0


def bit_lcs(w):
    # Bit-parallel longest common subsequence length against the reversed word.
    masks = {"0": 0, "1": 0}
    for i, c in enumerate(reversed(w)):
        masks[c] |= 1 << i
    row = 0
    for c in w:
        union = masks[c] | row
        row = union & ~(union - ((row << 1) | 1))
    return row.bit_count()


def brute(w):
    best = 0
    for bits in product((False, True), repeat=len(w)):
        s = ''.join(c for c, keep in zip(w, bits) if keep)
        if s == s[::-1]:
            best = max(best, len(s))
    return best


def check(m):
    k = 4*m + 1
    w = "110"*k + "100110"*m + "100"*k
    assert len(w) == 30*m + 6 and '000' not in w and '111' not in w
    half = "110"*(2*m) + "1" + "01101"*m
    witness = half + "0" + half[::-1]
    stream = iter(w)
    assert all(c in stream for c in witness)
    length = bit_lcs(w)
    if m <= 30:
        assert interval(w) == length
    assert length == len(witness) == 22*m + 3
    assert 3*(len(w)-2) - 4*length == 2*m
    if m in (1, 2, 20, 21, 100, 1000):
        print(f"m={m}  n={len(w)}  LPS={length}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for n in range(9):
        for digits in product("01", repeat=n):
            w = ''.join(digits)
            assert brute(w) == bit_lcs(w) == interval(w)
    for m in range(1, 101):
        check(m)
    check(1000)
    print("All finite checks passed.")
