# Partial Results on Thomas Ordowski's Conjecture (OEIS A000224)

**Author:** Yufeng Wu (2026)  
**OEIS Entry:** [A000224](https://oeis.org/A000224)  
**Lean 4 Formalization:** [`OEIS_A000224_Proof.lean`](OEIS_A000224_Proof.lean)

---

## 1. Statement & Scope

Let $a(n) = \mathrm{A000224}(n)$ be the number of distinct squares modulo $n$ ($|\{x^2 \bmod n : 0 \le x < n\}|$, with $a(0) = 1$).

**Conjecture (Thomas Ordowski, Jun 08 2017):**  
For every $n > 1$,
$$a(n)\,(a(n) - 1) \mid (n^2 - 1) \iff n \text{ is an odd prime.}$$

**Scope of results proved here:**  
The general case for odd composite $n$ with arbitrarily many distinct prime factors $\omega(n)$ remains open. Starting from the raw definition of $a(n)$ (proving Stangl's 1996 CRT multiplicativity and odd prime-power formulas from scratch), we formally prove:
1. **Odd primes (`ordowski_of_odd_prime`):** Every odd prime $p$ satisfies $a(p)(a(p) - 1) \mid (p^2 - 1)$.
2. **All even integers (`ordowski_not_even`):** No even $n \ge 2$ satisfies the divisibility.
3. **All prime powers (`ordowski_not_prime_pow`):** No prime power $p^k$ ($k \ge 2$) satisfies the divisibility.
4. **All semiprimes (`ordowski_not_semiprime`):** No $n = p q$ ($p, q$ arbitrary primes) satisfies the divisibility.
5. **All $p^2 q$ (`ordowski_not_prime_sq_mul_prime`):** No $n = p^2 q$ ($p, q$ arbitrary primes) satisfies the divisibility.

---

## 2. Lean 4 Machine Verification

File: [`OEIS_A000224_Proof.lean`](OEIS_A000224_Proof.lean)

- **Compiler:** Lean `4.36.0` (zero external dependencies; standard `Init` only)
- **Command:**
  ```bash
  lean A000224/OEIS_A000224_Proof.lean
  ```
- **Result:** Exit code `0` (0 errors, 0 warnings)
- **Axiom Audit (`#print axioms`):** All 9 theorems depend only on `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`).

---

## 3. AI Assistance Disclosure

AI tools (Gemini / Antigravity) assisted in developing the proof arguments and constructing the Lean 4 formalization. All theorems are completely verified from scratch by the Lean 4.36.0 kernel.
