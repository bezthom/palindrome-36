# How many digits can you keep? An exact answer for Hughes’s family

**Project initiated by Thomas Bezabeh · 18 December 2026.** Thomas asked ChatGPT to look for a useful contribution. ChatGPT identified this question, developed the proof, wrote the Lean and Python files and this note, and ran the checks. No independent human review or claim of priority.

Start with a string of zeros and ones. Cross out any digits you like, without rearranging the rest. The goal is to keep as many digits as possible while making the result read the same forwards and backwards. For instance, deleting the last digit of `01101` leaves `0110`. The maximum number you can keep is the **longest palindromic subsequence length**, or LPS.

[Müllner and Ryzhikov, Conjecture 15](https://arxiv.org/pdf/1901.07502#page=6) proposed that if no three consecutive digits are equal, you can always keep at least $3(n-2)/4$ digits. [Tyler B. Hughes](https://mathdiscoveries.org/results/arxiv-1901-07502-palindromic-subseq-no-triple) gave a 36-digit counterexample. In [§4.2 of his December 17 preprint, edition 5](https://mathdiscoveries.org/static/papers/arxiv-1901-07502-palindromic-subseq-no-triple/2026-12-17-v5/arxiv-1901-07502-palindromic-subseq-no-triple-2026-12-17-v5-paper.pdf#page=5), he described a family and reported the pattern below for the first 20 cases.

**The contribution here is a proof for every positive integer $m$.** The family and observed formula are Hughes’s. The [earlier note](../) on the shortest counterexamples is separate.

## Theorem checked in Lean 4

An exponent means repeat the block that many times. For $m\ge 1$ set

$$W_m=(110)^{4m+1}(100110)^m(100)^{4m+1}.$$

This word avoids both `000` and `111`, has length $30m+6$, and satisfies

$$\operatorname{LPS}(W_m)=22m+3.$$

In [Family.lean](Family.lean), `Family.hughes` uses exactly these blocks, with true for 1. It proves the length and triple condition, constructs a palindrome of the stated length, and proves every palindromic subsequence is at most that long and strictly below the proposed bound. Lean's `List.Sublist` allows deletions anywhere.

| m | Digits in the word | Most digits you can keep | Proposed lower bound |
|---:|---:|---:|---:|
| 1 | 36 | 25 | 25.5 |
| 20 | 606 | 443 | 453 |
| 21 | 636 | 465 | 475.5 |
| 1,000 | 30,006 | 22,003 | 22,503 |

**Consequences by ordinary arithmetic, outside the Lean statement.** The shortfall is exactly $m/2$. The fraction kept tends to $11/15$, so no fixed constant $K$ can make $cn-K$ a universal lower bound when $c>11/15$. Whether $11/15$ itself works with a fixed additive loss remains unresolved here.

## How the proof works

Swap zeros and ones throughout. This preserves palindromes and deletions. Write $A=001$, $B=011$, $C=BA=011001$ and $k=4m+1$. We now have three regions $A^k$, $C^m$, $B^k$. Each block starts with 0 and ends with 1, so a triple cannot cross a block boundary.

### Reaching the target

Let $p=A^{2m}0$ and $q=(10010)^m$. Keep

$$p\ q\ 1\ \operatorname{rev}(q)\ \operatorname{rev}(p).$$

* The left region equals $p\ 0\ (100100)^m\ 1$. Skip the extra 0 and the last digit of each six-digit block.
* Each middle block `011001` contains `01001`, the reverse of `10010`.
* The right region equals $0\ (110110)^{2m}\ 11$. Each `110110` contains `100`, so we can take the reverse of $p$.

This gives $2(6m+1+5m)+1=22m+3$ digits.

### Why a longer palindrome is impossible

Read a chosen palindrome from both ends, pairing equal digits. Reversing the entire host and swapping the bits returns the same host. We can therefore assume at least as many digits were chosen on the left as on the right.

1. Match all chosen right digits backwards against the start of the left region. This aligns a prefix of the repeating stream $X=001\ldots$ with the entire reversed right region, from the repeating stream $Y=110\ldots$.
2. Now pair the remaining left selections with the middle selections read backwards, from the repeating stream $Z=100110\ldots$. Stop when one side's selections run out. In case 1 we use the whole reversed middle region and leave a suffix of the left. In case 2 we use the whole remaining left region and leave a suffix of the reversed middle. The remaining selections in that suffix form a palindrome.

To bound the number of matches, give each pair 12 points and each digit kept in the final suffix 6 points. The total is six times the palindrome length. Charge each consumed position the rates below, including skipped positions.

| Final suffix | First alignment, rates for X and Y | Second alignment, rates for X and Z |
|---|---|---|
| Left | 6 and 3, table G₁ | 6 and 4, table F₁ |
| Reversed middle | 4 and 4, table G₂ | 4 and 6, table F₂ |

The four small tables in [Family.lean](Family.lean) give a potential $P$ at each pair of positions modulo the block lengths, indexed from zero. For rates $a,b$, advancing only the first stream increases $P$ by at most $a$, and advancing only the second increases it by at most $b$. When the letters agree, advancing both satisfies $12+P_{new}\le P_{old}+a+b$. Lean checks every table entry against these rules. Adding along the alignment cancels all intermediate potentials.

Three endpoint details give the required constant term.

* The first digits differ, so a skip is necessary. For each G table the potential immediately after that skip is at most its cost plus 6. Hence the first alignment gets an initial allowance of only 6.
* At the switch, $G(i,0)\ge F(i,0)$ for every left phase $i$. No extra allowance is needed.
* For a remaining suffix of length $u$ with $s$ kept digits, $6s+12\le 6u+P_{end}$. Indeed the terminal values $F_1(i,0)$ and $F_2(0,j)$ are at least 12 except at left phase 1 or middle phases 3 and 4, where they are 6. In those exceptions the suffix is nonempty and its two ends differ, forcing at least one deletion.

The net allowance is therefore $6-12=-6$. Both outer regions have length $12m+3$ and the middle has length $6m$. In case 1 the score is at most $9(12m+3)+4(6m)-6=132m+21$. In case 2 it is at most $8(12m+3)+6(6m)-6=132m+18$. Divide by 6 and round down in either case to obtain $22m+3$.

## Reproduce

From the repository root with Lean 4.19.0 (pinned for elan) and Python 3.10 or later, run

```sh
cd family
sh check.sh
```

* **Proof.** Lean uses only its bundled Std library. The file prints the axioms for both bounds, admissibility and the two combined theorems. The combined proofs use only `propext`, `Classical.choice` and `Quot.sound`. There are no proof gaps, custom axioms or `native_decide` calls.
* **Finite tests.** [check.py](check.py) compares interval dynamic programming and a bit-parallel longest common subsequence calculation against exhaustive deletion for all 511 binary words through length 8. It runs both methods for $m=1$ through 30, and the bit method and direct witness check for $m=1$ through 100 and $m=1000$. The Lean proof does not depend on these tests.
