# Proof of Clark Kimberling's Conjecture on OEIS A077866

**Author:** Yufeng Wu (2026)  
**OEIS Entry:** [A077866](https://oeis.org/A077866) (published on OEIS on Dec 3, 2026)  
**Lean 4 Formalization:** [`OEIS_A077866_Proof.lean`](OEIS_A077866_Proof.lean)

---

## 1. Statement

**Conjecture (Clark Kimberling, Sep 27 2022):**  
Let $b(n)$ be the number of subsets $S \subseteq \{1, 2, \dots, n\}$ having more than one element such that the sum of the two least elements of $S$ equals $\max(S)$. Then $b(0) = b(1) = b(2) = 0$ and $b(n + 3) = a(n)$ for all $n \ge 0$, where $a(n)$ is the expansion of $(1 - x)^{-1} / (1 - x - 2x^2 + 2x^3)$.

---

## 2. Elementary Proof

Let $S \subseteq \{1, \dots, n\}$ with $|S| \ge 2$ have least two elements $x < y$ and maximum $m = x + y \le n$. Since $x \ge 1$, we have $x < y < m \le n$, so $|S| \ge 3$ and $b(0) = b(1) = b(2) = 0$.

For fixed $m \ge 1$ and $1 \le x \le \lfloor (m - 1)/2 \rfloor$, $y = m - x$ is uniquely determined and the remaining elements of $S$ form an arbitrary subset of $\{y + 1, \dots, m - 1\}$ (of size $x - 1$), yielding $2^{x - 1}$ subsets. Summing over $x$ gives
$$d(k) := b(k + 1) - b(k) = \sum_{x=1}^{\lfloor k/2 \rfloor} 2^{x - 1} = 2^{\lfloor k/2 \rfloor} - 1 \qquad (k \ge 0).$$

Since $d(k + 2) - 2 d(k) = 1$ for all $k \ge 0$, setting $e(n) = d(n + 2) = b(n + 3) - b(n + 2)$ gives $e(0) = 1$, $e(1) = 1$, $e(2) = 3$, and
$$e(n) - e(n - 1) - 2 e(n - 2) + 2 e(n - 3) = 0 \qquad (n \ge 3).$$
Hence $\sum_{n \ge 0} e(n)\,x^n = (1 - x - 2x^2 + 2x^3)^{-1}$ and therefore
$$\sum_{n \ge 0} b(n + 3)\,x^n = \frac{(1 - x)^{-1}}{1 - x - 2x^2 + 2x^3}. \quad \blacksquare$$

---

## 3. Lean 4 Machine Verification

File: [`OEIS_A077866_Proof.lean`](OEIS_A077866_Proof.lean)

- **Compiler:** Lean `4.36.0` (zero external dependencies; standard `Init` only)
- **Command:**
  ```bash
  lean A077866/OEIS_A077866_Proof.lean
  ```
- **Result:** Exit code `0` (0 errors, 0 warnings)
- **Axiom Audit (`#print axioms`):**
  ```text
  'OEIS_A077866.allSubsets_length' depends on axioms: [propext]
  'OEIS_A077866.allSubsets_valid_elements' depends on axioms: [propext, Classical.choice, Quot.sound]
  'OEIS_A077866.allSubsets_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
  'OEIS_A077866.kimberling_conjecture_A077866' depends on axioms: [propext, Classical.choice, Quot.sound]
  'OEIS_A077866.kimberling_generating_function' depends on axioms: [propext, Classical.choice, Quot.sound]
  'OEIS_A077866.b_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

---

## 4. AI Assistance Disclosure

AI tools (Gemini / Antigravity) assisted in drafting the proof and constructing the Lean 4 formalization. All theorems are completely verified from scratch by the Lean 4.36.0 kernel.
