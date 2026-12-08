# Proof of Harvey P. Dale's Conjecture on OEIS A071685

**Author:** Yufeng Wu (2026)  
**OEIS Entry:** [A071685](https://oeis.org/A071685)  
**Lean 4 Formalization:** [`OEIS_A071685_Proof.lean`](OEIS_A071685_Proof.lean)

---

## 1. Statement

Sequence **A071685** consists of all positive integers $n$ not divisible by $10$ and not palindromic such that either $n \mid R(n)$ or $R(n) \mid n$, where $R(n)$ is the base-$10$ digit reversal of $n$.

**Conjecture (Harvey P. Dale, Dec 13 2017):**  
Every term $n \in \mathrm{A071685}$ satisfies
$$n \bmod 100 \in \{1,\; 12,\; 78,\; 89\}.$$

We prove this conjecture completely, together with three companion results:
1. **Quotient uniqueness (`a071685_quotient`):** For every $n \in \mathrm{A071685}$, the quotient $R(n)/n$ or $n/R(n)$ is always $4$ or $9$.
2. **Exact prefix/suffix classification (`a071685_div_rev_exact`):** If $n \in \mathrm{A071685}$ and $n \mid R(n)$, then $n \ge 1089$ and either:
   - $R(n) = 4n$, with $n \equiv 78 \pmod{100}$ and $R(n) \equiv 12 \pmod{100}$; or
   - $R(n) = 9n$, with $n \equiv 89 \pmod{100}$ and $R(n) \equiv 1 \pmod{100}$.
3. **Harvey P. Dale's conjecture (`a071685_dale_conjecture`):** Every $n \in \mathrm{A071685}$ satisfies $n \ge 1089$ and $n \bmod 100 \in \{1, 12, 78, 89\}$.
4. **Sharpness / infinitude (`a071685_all_four_residues_infinite`):** Each of the four residues $1, 12, 78, 89 \pmod{100}$ occurs infinitely often in A071685 (witnessed by $98\underbrace{9\cdots9}_{m}01$, $87\underbrace{9\cdots9}_{m}12$, $21\underbrace{9\cdots9}_{m}78$, and $10\underbrace{9\cdots9}_{m}89$ for $m \ge 0$).

*(Historical note: reverse multiples in base 10—the 1089 and 2178 families—were classically studied by Sutcliffe (1966), Klosinski & Smolarski (1969), and Sloane (2013, arXiv:1307.0453). Here we give a short self-contained elementary proof and a purely constructive standalone Lean 4.36.0 formalization.)*

---

## 2. Elementary Proof

Since $10 \nmid n$, the reversal $R(n)$ has the same number of decimal digits $L$ as $n$, $10 \nmid R(n)$, and $R(R(n)) = n$. Suppose first that $n \mid R(n)$, and write $R(n) = k n$. Because $n$ is non-palindromic, $k \neq 1$, so $k \ge 2$; since $R(n) < 10^L \le 10 n$, we have $2 \le k \le 9$.

### Step 1: Determining $(k, a, b)$
Let $a, b \in \{1, \dots, 9\}$ be the first (most significant) and last (units) digits of $n$, so $R(n)$ has first digit $b$ and last digit $a$. Comparing leading digits via $a \cdot 10^{L-1} \le n < (a+1) \cdot 10^{L-1}$ and $b \cdot 10^{L-1} \le R(n) < (b+1) \cdot 10^{L-1}$ yields
$$k a \le b < k (a + 1),$$
and comparing units digits gives
$$k b \equiv a \pmod{10}.$$
Checking all $k \in \{2, \dots, 9\}$ and $a, b \in \{1, \dots, 9\}$ leaves only two solutions:
$$(k, a, b) = (4, 2, 8) \qquad \text{or} \qquad (k, a, b) = (9, 1, 9).$$
In particular, the quotient $k$ is always $4$ or $9$.

### Step 2: Ruling out $L \le 3$
- **$L = 1$:** Every 1-digit number is palindromic.
- **$L = 2$:** $4 \cdot 28 = 112 \neq 82$ and $9 \cdot 19 = 171 \neq 91$.
- **$L = 3$:** Neither $4(208 + 10c) = 802 + 10c$ nor $9(109 + 10c) = 901 + 10c$ has a solution $c \in \{0, \dots, 9\}$ (they reduce to $30c + 30 = 0$ and $80c + 80 = 0$, respectively).

Hence $L \ge 4$.

### Step 3: Determining the second and penultimate digits $(c, d)$
Because $L \ge 4$, let $c, d \in \{0, \dots, 9\}$ be the second and penultimate digits of $n$. Then $n$ begins with $10a + c$ and ends with $10d + b$, while $R(n)$ begins with $10b + d$ and ends with $10c + a$. Comparing the first two digits gives
$$k (10a + c) \le 10b + d,$$
and reducing $R(n) = k n$ modulo $100$ gives
$$k (10d + b) \equiv 10c + a \pmod{100}.$$

- **Case $(k, a, b) = (4, 2, 8)$:** The leading inequality gives $4(20 + c) \le 80 + d$, i.e., $4c \le d \le 9$, so $c \in \{0, 1, 2\}$. Modulo $100$, $40d + 32 \equiv 10c + 2 \pmod{100}$ reduces to $4d + 3 \equiv c \pmod{10}$. Since $4d + 3$ is odd, $c$ must be odd, forcing $c = 1$. Then $4d \equiv 8 \pmod{10}$ together with $d \ge 4c = 4$ forces $d = 7$. Thus $n \equiv 78 \pmod{100}$ and $R(n) \equiv 12 \pmod{100}$.
- **Case $(k, a, b) = (9, 1, 9)$:** The leading inequality gives $9(10 + c) \le 90 + d$, i.e., $9c \le d \le 9$, so $c \in \{0, 1\}$. Modulo $100$, $90d + 81 \equiv 10c + 1 \pmod{100}$ reduces to $9d + 8 \equiv c \pmod{10}$. If $c = 1$, then $d = 9$, giving $9 \cdot 9 + 8 = 89 \equiv 9 \not\equiv 1 \pmod{10}$, contradiction. Thus $c = 0$ and $d = 8$, giving $n \equiv 89 \pmod{100}$ and $R(n) \equiv 1 \pmod{100}$.

Finally, if instead $R(n) \mid n$, setting $m = R(n)$ gives $m \in \mathrm{A071685}$ with $m \mid R(m) = n$, so $n = R(m) \equiv 1$ or $12 \pmod{100}$. Therefore every term of A071685 satisfies $n \bmod 100 \in \{1, 12, 78, 89\}$. $\blacksquare$

---

## 3. Lean 4 Machine Verification

File: [`OEIS_A071685_Proof.lean`](OEIS_A071685_Proof.lean)

- **Compiler:** Lean `4.36.0` (zero external dependencies; standard `Init` only)
- **Command:**
  ```bash
  lean A071685/OEIS_A071685_Proof.lean
  ```
- **Result:** Exit code `0` (0 errors, 0 warnings)
- **Axiom Audit (`#print axioms`):**
  ```text
  'OEIS_A071685.a071685_quotient' depends on axioms: [propext, Quot.sound]
  'OEIS_A071685.a071685_dale_conjecture' depends on axioms: [propext, Quot.sound]
  'OEIS_A071685.a071685_div_rev_exact' depends on axioms: [propext, Quot.sound]
  'OEIS_A071685.a071685_all_four_residues_infinite' depends on axioms: [propext, Quot.sound]
  ```
  Purely constructive (does not even depend on `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`).

---

## 4. AI Assistance Disclosure

AI tools (Gemini / Antigravity) assisted in drafting the exposition and constructing the Lean 4 formalization. All theorems are completely verified from scratch by the Lean 4.36.0 kernel.
