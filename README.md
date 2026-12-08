# Standalone Lean 4 Formalizations of OEIS Conjectures

**Author:** Yufeng Wu (2026)  
**Toolchain:** Lean `4.36.0` (standard `Init` only — **zero external dependencies**, no Mathlib)

This repository contains self-contained elementary proofs and machine-checked **Lean 4.36.0** formalizations for several conjectures from the [On-Line Encyclopedia of Integer Sequences (OEIS)](https://oeis.org/).

## Contents

| OEIS Entry | Conjecture / Result | Proof Document | Lean 4 Source | Axioms (`#print axioms`) |
| :--- | :--- | :--- | :--- | :--- |
| **[A071685](https://oeis.org/A071685)** | Complete proof of Harvey P. Dale's Dec 13 2017 conjecture ($n \bmod 100 \in \{1, 12, 78, 89\}$), plus quotient $\in \{4, 9\}$ and infinitude of all four residues | [A071685/README.md](A071685/README.md) | [OEIS_A071685_Proof.lean](A071685/OEIS_A071685_Proof.lean) | `[propext, Quot.sound]` (purely constructive) |
| **[A008578](https://oeis.org/A008578)** | Complete proof of Irina Gerasimova's Jun 08 2013 conjecture ($\sigma(k) > k\,\Omega(k) \iff k = 1$ or $k$ is prime) | [A008578/README.md](A008578/README.md) | [OEIS_A008578_Proof.lean](A008578/OEIS_A008578_Proof.lean) | `[propext, Classical.choice, Quot.sound]` |
| **[A077866](https://oeis.org/A077866)** | Complete proof of Clark Kimberling's Sep 27 2022 conjecture (published on OEIS A077866 on Dec 3, 2026) | [A077866/README.md](A077866/README.md) | [OEIS_A077866_Proof.lean](A077866/OEIS_A077866_Proof.lean) | `[propext, Classical.choice, Quot.sound]` |
| **[A000224](https://oeis.org/A000224)** | Partial results on Thomas Ordowski's Jun 08 2017 conjecture (Stangl's formulas from scratch + all odd primes, evens, prime powers $p^k$, semiprimes $pq$, and $p^2 q$; general $\omega(n)$ remains open) | [A000224/README.md](A000224/README.md) | [OEIS_A000224_Proof.lean](A000224/OEIS_A000224_Proof.lean) | `[propext, Classical.choice, Quot.sound]` |

## Independent Verification

Every `.lean` file is completely self-contained and requires only a standard Lean 4 (`v4.36.0`) installation with no external packages or `lake` build configuration:

```bash
lean A071685/OEIS_A071685_Proof.lean
lean A008578/OEIS_A008578_Proof.lean
lean A077866/OEIS_A077866_Proof.lean
lean A000224/OEIS_A000224_Proof.lean
```

Each command exits with status `0` (zero errors, zero warnings) and prints `#print axioms` confirming that **no `sorryAx`, no `Lean.ofReduceBool`, and no custom axioms** are used.

## AI Assistance & Verification Disclosure

In accordance with the OEIS policy on AI-assisted contributions, please note that AI tools (Gemini / Antigravity) were used to assist in exploring proof strategies, drafting the English expositions, and constructing the Lean 4 formalizations. Every theorem in this repository has been independently machine-checked from scratch by the Lean 4.36.0 kernel with zero external dependencies and audited via `#print axioms`.
