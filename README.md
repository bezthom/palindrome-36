# The two shortest counterexamples to a palindrome bound

**Thomas Bezabeh** · 18 December 2026 · AI-assisted research note

Start with a string of zeros and ones. Never use the same digit three times in a row. You can cross out any digits you like, keeping the others in order. How many can you keep so the result reads the same forwards and backwards?

Müllner and Ryzhikov [conjectured](https://arxiv.org/pdf/1901.07502#page=6) that you could always keep at least 3(n − 2)/4 of the n digits. They checked through length 30. [Tyler B. Hughes's Math Discoveries](https://mathdiscoveries.org/results/arxiv-1901-07502-palindromic-subseq-no-triple) gave a length-36 counterexample, leaving minimality unsettled.

**The follow-up result here is minimality and uniqueness up to swapping the digits.** Every allowed linear word of length at most 35 satisfies the bound. At length 36 exactly two fail. They are reversals of one another as well as complements.

```text
001001001001001011001011011011011011
110110110110110100110100100100100100
```

The second word is the existing Math Discoveries example. Both have a longest palindromic subsequence of length 25. The conjecture requires at least 25.5, hence at least 26. For instance, the first word contains `1101101011011101101011011`. Triple avoidance applies to the starting word only.

## What was checked

| Length | Allowed words | Minimum longest palindrome | Words attaining it | Violations |
|---:|---:|---:|---:|---:|
| 31 | 4,356,618 | 22 | 8 | 0 |
| 32 | 7,049,156 | 23 | 122 | 0 |
| 33 | 11,405,774 | 24 | 312 | 0 |
| 34 | 18,454,930 | 24 | 14 | 0 |
| 35 | 29,860,704 | 25 | 96 | 0 |
| 36 | 48,315,634 | 25 | 2 | 2 |

[The full table](table.csv) covers all 126,491,968 allowed nonempty words through length 36, counting both choices of first letter. It is an external computation. Read the final column as text to preserve leading zeros.

### Lean 4 proof and trust boundary

1. [Main.lean](Main.lean) grows a word one letter at a time. Each score is the length of an actual palindromic subsequence. Equal ends can wrap a palindrome of the interior. Otherwise a palindrome from either shorter interval still works. A score of 26 covers every possible extension through length 36, so that branch can stop. The proof of `classification` shows that a successful scan leaves only the named pair as possible violations.
2. [Cap.lean](Cap.lean) and [Witness.lean](Witness.lean) check the pair separately. Any palindrome is common to its word and the reversed word. A table of common-subsequence upper bounds gives 25, and the score argument supplies matching subsequences. Lean checks the generated proof terms, so the Python generator is outside the trusted base. The theorem `exactPair` uses only propext and Quot.sound.
3. [Result.lean](Result.lean) proves `shortestPair` assuming the Boolean scan returns true. Its axiom list is propext, Classical.choice and Quot.sound. [Native.lean](Native.lean) discharges the scan using `native_decide`. [Complete.lean](Complete.lean) combines the two. The full classification therefore also trusts **Lean.ofReduceBool** and the native evaluation path. The exhaustive evaluation is not a pure kernel reduction. No custom mathematical axioms or unfinished proofs are used.

### Independent computations

[search.cpp](search.cpp) extends every legal prefix, storing longest palindrome lengths for half-open intervals. Every palindrome either skips an endpoint or matches both ends around a palindrome in the interior. These cases are exhaustive.

[audit.cpp](audit.cpp) instead lists compositions into runs of one or two, starting with zero and using complement symmetry. It computes the longest common subsequence of the word and its reversal using bit vectors. The length agrees with the palindrome optimum. To see the reverse inequality, align a common subsequence with increasing positions in the original and decreasing positions in the same word. Before the two position sequences cross, matched pairs give nested equal letters. The pairs after the crossing give another such nesting in reverse order. Use the larger group and place any equality at the center. This gives a palindrome at least as long as the alignment.

## Reproduce

Use the pinned Lean 4.19.0 toolchain with its bundled Std and leanc, Python 3.9+, a POSIX shell and GCC or Clang with C++17. Run from the repository root.

```sh
sh check.sh --native
```

This regenerates and compares the witness certificate, checks the Lean proofs, runs the compiled scan, compares both C++ outputs byte for byte with the CSV and prints the final axiom list. The native decision can take several minutes. For the conditional proof with a separate executable scan, run `sh check.sh` without the flag.

## Sources and limits

- Clemens Müllner and Andrew Ryzhikov, [Palindromic Subsequences in Finite Words](https://arxiv.org/abs/1901.07502), Conjecture 15 on page 6 of v1, 2019.
- Tyler B. Hughes, [Math Discoveries, edition 4](https://doi.org/10.5281/zenodo.25368982), 2026. Credit for the counterexample and its original verification belongs there.
- L. Allison and T. I. Dix, [A Bit-String Longest-Common-Subsequence Algorithm](https://doi.org/10.1016/0020-0190(86)90091-8), 1986.

This addresses the shortest failures of the linear bound. It gives no general formula beyond length 36. Searches for prior minimality and uniqueness results did not establish priority. This note has not been peer reviewed. OpenAI ChatGPT generated the search programs, formalization, checks and exposition for this project at Thomas Bezabeh's direction.
