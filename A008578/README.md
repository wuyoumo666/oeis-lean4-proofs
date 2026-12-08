# Proof of Irina Gerasimova's Conjecture on OEIS A008578

**Author:** Yufeng Wu (2026)  
**OEIS Entry:** [A008578](https://oeis.org/A008578)  
**Lean 4 Formalization:** [`OEIS_A008578_Proof.lean`](OEIS_A008578_Proof.lean)

---

## 1. Statement

Sequence **A008578** consists of $1$ together with the prime numbers: $1, 2, 3, 5, 7, 11, 13, 17, 19, \dots$

**Conjecture (Irina Gerasimova, Jun 08 2013):**  
A positive integer $k \ge 1$ belongs to A008578 if and only if
$$\sigma(k) > k \cdot \Omega(k),$$
where $\sigma(k) = \sum_{d \mid k} d$ is the sum of positive divisors of $k$ and $\Omega(k)$ is the number of prime factors of $k$ counted with multiplicity.

---

## 2. Elementary Proof

For $k = 1$, $\sigma(1) = 1 > 0 = 1 \cdot \Omega(1)$; for any prime $p$, $\sigma(p) = p + 1 > p = p \cdot \Omega(p)$. Thus it suffices to prove that for every composite integer $k$ (i.e., $\Omega(k) \ge 2$),
$$\sigma(k) \le k \cdot \Omega(k).$$

### Lemma 1 (Submultiplicativity of $\sigma$)
For all positive integers $a, b \ge 1$, every divisor $d \mid ab$ can be written as $d = g \cdot (d/g)$ with $g = \gcd(d, a) \mid a$ and $(d/g) \mid b$. Hence
$$\sigma(ab) \le \sigma(a)\,\sigma(b).$$

### Lemma 2 (Smooth-Number Telescoping Bound)
For any integer $B \ge 2$ and any positive integer $k \ge 1$ whose prime divisors are all $\le B$,
$$\sigma(k) < B \cdot k.$$

**Proof (by induction on $B \ge 2$):**
- *Base case $B = 2$:* $k = 2^e$ for some $e \ge 0$, so $\sigma(2^e) = 2^{e+1} - 1 < 2 \cdot 2^e = 2k$.
- *Induction step $B = m \to m + 1$ ($m \ge 2$):*
  - If $m + 1$ is composite, every prime divisor of $k$ is $\le m$, so by the induction hypothesis $\sigma(k) < m k < (m + 1) k$.
  - If $q = m + 1$ is prime, write $k = q^e u$ with $q \nmid u$ ($u \ge 1$). Then every prime divisor of $u$ is $\le m = q - 1$, so $\sigma(u) < m u$ by the induction hypothesis. Since $(q - 1)\,\sigma(q^e) = q^{e+1} - 1 < q \cdot q^e$ and $m = q - 1$,
    $$m\,\sigma(k) = m\,\sigma(q^e)\,\sigma(u) < (q \cdot q^e)(m u) = m\,(q k),$$
    and dividing by $m > 0$ gives $\sigma(k) < q k = (m + 1) k$. $\square$

### Main Theorem (by induction on $m = \Omega(k) \ge 2$)
- *Base case $m = 2$:*
  - If $k = p^2$ ($p \ge 2$), then $\sigma(p^2) = 1 + p + p^2 \le 2p^2$ since $p + 1 \le 2p \le p^2$.
  - If $k = pq$ with distinct primes $p \neq q$, then $(p - 1)(q - 1) \ge 2$, so $\sigma(pq) = (p + 1)(q + 1) = pq + p + q + 1 \le 2pq$.
- *Induction step $m = r \to r + 1$ ($r \ge 2$):* Let $p$ be the largest prime divisor of $k$, and write $k = p n$ with $\Omega(n) = r \ge 2$.
  - **Case 1 ($p \ge r$):** By Lemma 1 and the induction hypothesis $\sigma(n) \le r n$,
    $$\sigma(k) \le \sigma(p)\,\sigma(n) \le (p + 1) r n = p r n + r n \le p r n + p n = (r + 1) p n = m k.$$
  - **Case 2 ($p < r$):** Every prime divisor of $k$ is $\le p$, so Lemma 2 with $B = p$ directly gives
    $$\sigma(k) < p k < (r + 1) k = m k.$$

This completes the proof for all composite $k$. $\blacksquare$

---

## 3. Lean 4 Machine Verification

File: [`OEIS_A008578_Proof.lean`](OEIS_A008578_Proof.lean)

- **Compiler:** Lean `4.36.0` (zero external dependencies; standard `Init` only)
- **Command:**
  ```bash
  lean A008578/OEIS_A008578_Proof.lean
  ```
- **Result:** Exit code `0` (0 errors, 0 warnings)
- **Axiom Audit (`#print axioms`):**
  ```text
  'OEIS_A008578.bigOmega_mul' depends on axioms: [propext, Quot.sound]
  'OEIS_A008578.sigma_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
  'OEIS_A008578.sigma_lt_of_prime_factors_le' depends on axioms: [propext, Classical.choice, Quot.sound]
  'OEIS_A008578.sigma_le_mul_bigOmega_of_composite' depends on axioms: [propext, Classical.choice, Quot.sound]
  'OEIS_A008578.gerasimova_conjecture_A008578' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
  Zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms.

---

## 4. AI Assistance Disclosure

AI tools (Gemini / Antigravity) assisted in finding and drafting the proof and constructing the Lean 4 formalization. All theorems are completely verified from scratch by the Lean 4.36.0 kernel.
