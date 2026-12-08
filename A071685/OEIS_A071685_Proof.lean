/-
  OEIS A071685 — Harvey P. Dale's Reverse-Divisibility Conjecture (Dec 13, 2017)
  Complete, Self-Contained, Machine-Verified Proof in Pure Lean 4 (Zero External Dependencies)

  OEIS A071685 Definition:
    Non-palindromic positive integers n, not divisible by 10, such that either
    n divides R(n) or R(n) divides n, where R(n) is the base-10 digit reversal of n.

  Conjecture (Harvey P. Dale, Dec 13, 2017):
    Every term n ∈ A071685 satisfies n mod 100 ∈ {1, 12, 78, 89}.

  Additional Results Proved Here:
    1. Exact Quotient Theorem (`a071685_quotient`):
       For every n ∈ A071685, the ratio R(n)/n or n/R(n) is ALWAYS 4 or 9.
    2. Exact Two-Digit Classification (`a071685_div_rev_exact`):
       If n ∈ A071685 and n ∣ R(n), then n has ≥ 4 digits and either
         (R(n) = 4 * n ∧ n % 100 = 78 ∧ R(n) % 100 = 12)  or
         (R(n) = 9 * n ∧ n % 100 = 89 ∧ R(n) % 100 = 1).
    3. Harvey P. Dale's Conjecture (`a071685_dale_conjecture`):
       Every n ∈ A071685 satisfies n % 100 ∈ {1, 12, 78, 89}, and n ≥ 1089.
    4. Exactness / Sharpness (`a071685_all_four_residues_infinite`):
       All four residues {1, 12, 78, 89} occur infinitely often in A071685
       (via the explicit families 109...989, 219...978, 879...912, 989...901).
-/

namespace OEIS_A071685

-- ============================================================================
-- Section 1: Base-10 Digits and Digit Reversal
-- ============================================================================

/-- Base-10 digits of a natural number, least-significant digit first (`digits10 0 = []`). -/
def digits10 : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) % 10 :: digits10 ((n + 1) / 10)
termination_by n => n

/-- Value of a least-significant-digit-first base-10 digit list. -/
def ofDigits10 : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * ofDigits10 ds

/-- Base-10 digit reversal `R(n)`. -/
def rev10 (n : Nat) : Nat :=
  ofDigits10 (digits10 n).reverse

/-- Official membership predicate for OEIS A071685:
    Non-palindromic positive integers `n`, not divisible by 10, such that
    either `n ∣ rev10 n` or `rev10 n ∣ n`. -/
def InA071685 (n : Nat) : Prop :=
  0 < n ∧ n % 10 ≠ 0 ∧ rev10 n ≠ n ∧ (n ∣ rev10 n ∨ rev10 n ∣ n)

theorem getLast?_append_of_ne_nil {α : Type} :
    ∀ (l₁ : List α) {l₂ : List α}, l₂ ≠ [] → (l₁ ++ l₂).getLast? = l₂.getLast?
  | [], _, _ => rfl
  | a :: t, l₂, hne => by
    simp only [List.cons_append]
    have hne' : t ++ l₂ ≠ [] := by
      intro h; exact hne (List.append_eq_nil_iff.mp h).2
    rw [List.getLast?_cons_of_ne_nil hne']
    exact getLast?_append_of_ne_nil t hne

theorem digits10_zero : digits10 0 = [] := by
  unfold digits10; rfl

theorem digits10_pos {n : Nat} (h : 0 < n) :
    digits10 n = n % 10 :: digits10 (n / 10) := by
  cases n with
  | zero => omega
  | succ m => rw [digits10]

theorem ofDigits10_digits10 : ∀ n : Nat, ofDigits10 (digits10 n) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [digits10_zero, ofDigits10]
    | succ m =>
      rw [digits10_pos (Nat.succ_pos m), ofDigits10, ih ((m + 1) / 10) (by omega)]
      omega

theorem digits10_lt_ten : ∀ n : Nat, ∀ d ∈ digits10 n, d < 10 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => intro d hd; rw [digits10_zero] at hd; cases hd
    | succ m =>
      intro d hd
      rw [digits10_pos (Nat.succ_pos m)] at hd
      rcases List.mem_cons.mp hd with rfl | ht
      · omega
      · exact ih ((m + 1) / 10) (by omega) d ht

theorem digits10_ne_nil_of_pos {n : Nat} (h : 0 < n) : digits10 n ≠ [] := by
  rw [digits10_pos h]; simp

theorem ofDigits10_append : ∀ (l₁ l₂ : List Nat),
    ofDigits10 (l₁ ++ l₂) = ofDigits10 l₁ + 10 ^ l₁.length * ofDigits10 l₂
  | [], l₂ => by simp [ofDigits10]
  | d :: t, l₂ => by
    simp only [List.cons_append, ofDigits10, List.length_cons, ofDigits10_append t l₂,
      Nat.pow_succ]
    have hmul : 10 * (ofDigits10 t + 10 ^ t.length * ofDigits10 l₂) =
        10 * ofDigits10 t + (10 ^ t.length * 10) * ofDigits10 l₂ := by
      rw [Nat.mul_add]
      have : 10 * (10 ^ t.length * ofDigits10 l₂) = (10 ^ t.length * 10) * ofDigits10 l₂ := by
        rw [← Nat.mul_assoc, Nat.mul_comm 10 (10 ^ t.length)]
      rw [this]
    omega

theorem ofDigits10_lt_pow : ∀ (l : List Nat), (∀ d ∈ l, d < 10) →
    ofDigits10 l < 10 ^ l.length
  | [], _ => by simp [ofDigits10]
  | d :: t, h => by
    have hd : d < 10 := h d (List.mem_cons_self ..)
    have ht : ofDigits10 t < 10 ^ t.length :=
      ofDigits10_lt_pow t (fun x hx => h x (List.mem_cons_of_mem d hx))
    simp only [ofDigits10, List.length_cons, Nat.pow_succ]
    omega

theorem digits10_ofDigits10 : ∀ (l : List Nat),
    (∀ d ∈ l, d < 10) →
    (∀ x, l.getLast? = some x → x ≠ 0) →
    digits10 (ofDigits10 l) = l
  | [], _, _ => by simp [ofDigits10, digits10_zero]
  | [d], hlt, hlast => by
    have hd : d < 10 := hlt d (List.mem_cons_self ..)
    have hne : d ≠ 0 := hlast d rfl
    have hval : ofDigits10 [d] = d := by simp [ofDigits10]
    rw [hval, digits10_pos (by omega)]
    have hdiv : d / 10 = 0 := Nat.div_eq_of_lt hd
    have hmod : d % 10 = d := Nat.mod_eq_of_lt hd
    rw [hdiv, hmod, digits10_zero]
  | d :: e :: t, hlt, hlast => by
    have hd : d < 10 := hlt d (List.mem_cons_self ..)
    have hlt' : ∀ x ∈ e :: t, x < 10 := fun x hx => hlt x (List.mem_cons_of_mem d hx)
    have hlast' : ∀ x, (e :: t).getLast? = some x → x ≠ 0 := by
      intro x hx
      refine hlast x ?_
      rw [List.getLast?_cons_of_ne_nil (by simp)]
      exact hx
    have ih := digits10_ofDigits10 (e :: t) hlt' hlast'
    have htail_pos : 0 < ofDigits10 (e :: t) := by
      cases hval : ofDigits10 (e :: t) with
      | zero =>
        rw [hval, digits10_zero] at ih
        cases ih
      | succ _ => exact Nat.succ_pos _
    have hpos : 0 < ofDigits10 (d :: e :: t) := by
      change 0 < d + 10 * ofDigits10 (e :: t); omega
    rw [digits10_pos hpos]
    have hmod : ofDigits10 (d :: e :: t) % 10 = d := by
      change (d + 10 * ofDigits10 (e :: t)) % 10 = d; omega
    have hdiv : ofDigits10 (d :: e :: t) / 10 = ofDigits10 (e :: t) := by
      change (d + 10 * ofDigits10 (e :: t)) / 10 = ofDigits10 (e :: t); omega
    rw [hmod, hdiv, ih]

theorem digits10_rev10 {n : Nat} (hpos : 0 < n) (hndiv : n % 10 ≠ 0) :
    digits10 (rev10 n) = (digits10 n).reverse := by
  unfold rev10
  refine digits10_ofDigits10 (digits10 n).reverse ?_ ?_
  · intro d hd
    exact digits10_lt_ten n d (List.mem_reverse.mp hd)
  · intro x hx
    rw [digits10_pos hpos, List.reverse_cons, getLast?_append_of_ne_nil _ (by simp)] at hx
    simp only [List.getLast?_singleton, Option.some.injEq] at hx
    subst hx; exact hndiv

theorem rev10_rev10 {n : Nat} (hpos : 0 < n) (hndiv : n % 10 ≠ 0) :
    rev10 (rev10 n) = n := by
  change ofDigits10 (digits10 (rev10 n)).reverse = n
  rw [digits10_rev10 hpos hndiv, List.reverse_reverse, ofDigits10_digits10]

theorem rev10_pos {n : Nat} (hpos : 0 < n) (hndiv : n % 10 ≠ 0) : 0 < rev10 n := by
  cases h : rev10 n with
  | zero =>
    have hrev := digits10_rev10 hpos hndiv
    rw [h, digits10_zero] at hrev
    have hnil : digits10 n = [] := by
      have := congrArg List.reverse hrev
      simpa using this
    exact absurd hnil (digits10_ne_nil_of_pos hpos)
  | succ _ => exact Nat.succ_pos _

theorem digits10_last_ne_zero : ∀ {n : Nat} {x : Nat},
    (digits10 n).getLast? = some x → x ≠ 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx
    cases n with
    | zero => rw [digits10_zero] at hx; cases hx
    | succ m =>
      rw [digits10_pos (Nat.succ_pos m)] at hx
      cases hdiv : (m + 1) / 10 with
      | zero =>
        rw [hdiv, digits10_zero] at hx
        simp only [List.getLast?_singleton, Option.some.injEq] at hx
        omega
      | succ q =>
        have hne : digits10 (q + 1) ≠ [] := digits10_ne_nil_of_pos (Nat.succ_pos q)
        rw [hdiv, List.getLast?_cons_of_ne_nil hne] at hx
        exact ih (q + 1) (by omega) hx

theorem rev10_mod_ten_ne_zero {n : Nat} (hpos : 0 < n) (hndiv : n % 10 ≠ 0) :
    rev10 n % 10 ≠ 0 := by
  have hrev := digits10_rev10 hpos hndiv
  have hposR := rev10_pos hpos hndiv
  rw [digits10_pos hposR] at hrev
  have hlast : (digits10 n).getLast? = some (rev10 n % 10) := by
    have := congrArg List.head? hrev
    rw [List.head?_reverse] at this
    simpa using this.symm
  exact digits10_last_ne_zero hlast

-- ============================================================================
-- Section 2: Finite Arithmetic Constraints (1-Digit & 2-Digit Elimination)
-- ============================================================================

/-- Leading & trailing digit constraint forces `(k, a, b) ∈ {(4, 2, 8), (9, 1, 9)}`. -/
theorem leading_trailing_cases {k a b : Nat}
    (hk2 : 2 ≤ k) (hk9 : k ≤ 9)
    (ha1 : 1 ≤ a) (ha9 : a ≤ 9)
    (hb1 : 1 ≤ b) (hb9 : b ≤ 9)
    (hlo : k * a ≤ b)
    (hhi : b < k * (a + 1))
    (hmod : (k * b) % 10 = a) :
    (k = 4 ∧ a = 2 ∧ b = 8) ∨ (k = 9 ∧ a = 1 ∧ b = 9) := by
  -- Exhaustive decidable check on the 8 × 9 × 9 = 648 cases
  have hcheck : ∀ k' : Fin 10, ∀ a' : Fin 10, ∀ b' : Fin 10,
      2 ≤ k'.val → 1 ≤ a'.val → 1 ≤ b'.val →
      k'.val * a'.val ≤ b'.val → b'.val < k'.val * (a'.val + 1) →
      (k'.val * b'.val) % 10 = a'.val →
      (k'.val = 4 ∧ a'.val = 2 ∧ b'.val = 8) ∨ (k'.val = 9 ∧ a'.val = 1 ∧ b'.val = 9) := by
    decide
  exact hcheck ⟨k, by omega⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ hk2 ha1 hb1 hlo hhi hmod

/-- Two-digit constraint for `k = 4, a = 2, b = 8` uniquely forces `c = 1, d = 7`. -/
theorem two_digit_case_four {c d : Nat}
    (hc : c ≤ 9) (hd : d ≤ 9)
    (hlo : 4 * (20 + c) ≤ 80 + d)
    (hmod : (4 * (10 * d + 8)) % 100 = 10 * c + 2) :
    c = 1 ∧ d = 7 := by
  have hcheck : ∀ c' : Fin 10, ∀ d' : Fin 10,
      4 * (20 + c'.val) ≤ 80 + d'.val →
      (4 * (10 * d'.val + 8)) % 100 = 10 * c'.val + 2 →
      c'.val = 1 ∧ d'.val = 7 := by
    decide
  exact hcheck ⟨c, by omega⟩ ⟨d, by omega⟩ hlo hmod

/-- Two-digit constraint for `k = 9, a = 1, b = 9` uniquely forces `c = 0, d = 8`. -/
theorem two_digit_case_nine {c d : Nat}
    (hc : c ≤ 9) (hd : d ≤ 9)
    (hlo : 9 * (10 + c) ≤ 90 + d)
    (hmod : (9 * (10 * d + 9)) % 100 = 10 * c + 1) :
    c = 0 ∧ d = 8 := by
  have hcheck : ∀ c' : Fin 10, ∀ d' : Fin 10,
      9 * (10 + c'.val) ≤ 90 + d'.val →
      (9 * (10 * d'.val + 9)) % 100 = 10 * c'.val + 1 →
      c'.val = 0 ∧ d'.val = 8 := by
    decide
  exact hcheck ⟨c, by omega⟩ ⟨d, by omega⟩ hlo hmod

-- ============================================================================
-- Section 3: List Decomposition Helpers for Digit Strings
-- ============================================================================

theorem exists_init_last {α : Type} : ∀ {l : List α}, l ≠ [] →
    ∃ init x, l = init ++ [x]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | a :: b :: t, _ => by
    rcases exists_init_last (l := b :: t) (by simp) with ⟨init, x, heq⟩
    exact ⟨a :: init, x, by rw [heq]; rfl⟩

theorem exists_two_ends {α : Type} {l : List α} (h : 4 ≤ l.length) :
    ∃ b d mid c a, l = [b, d] ++ mid ++ [c, a] := by
  cases l with
  | nil => simp at h
  | cons b t1 =>
    cases t1 with
    | nil => simp at h
    | cons d t2 =>
      have ht2 : 2 ≤ t2.length := by simp at h; omega
      have hne1 : t2 ≠ [] := by intro he; rw [he] at ht2; simp at ht2
      rcases exists_init_last hne1 with ⟨t3, a, ht3⟩
      have ht3len : 1 ≤ t3.length := by
        rw [ht3, List.length_append, List.length_singleton] at ht2; omega
      have hne2 : t3 ≠ [] := by intro he; rw [he] at ht3len; simp at ht3len
      rcases exists_init_last hne2 with ⟨mid, c, hmid⟩
      refine ⟨b, d, mid, c, a, ?_⟩
      rw [ht3, hmid]
      simp [List.append_assoc]

-- ============================================================================
-- Section 4: Core Classification Theorem for `n ∣ rev10 n`
-- ============================================================================

theorem a071685_div_rev_exact {n : Nat}
    (hpos : 0 < n) (hndiv : n % 10 ≠ 0) (hnpal : rev10 n ≠ n) (hdvd : n ∣ rev10 n) :
    1089 ≤ n ∧
    ((rev10 n = 4 * n ∧ n % 100 = 78 ∧ rev10 n % 100 = 12) ∨
     (rev10 n = 9 * n ∧ n % 100 = 89 ∧ rev10 n % 100 = 1)) := by
  rcases hdvd with ⟨k, hk_eq⟩
  -- Rewrite as rev10 n = k * n
  have hkn : rev10 n = k * n := by rw [Nat.mul_comm]; exact hk_eq
  -- Step 1: Show 2 ≤ k ≤ 9
  have hk_ne_zero : k ≠ 0 := by
    intro h0; subst h0; simp at hkn
    have := rev10_pos hpos hndiv; omega
  have hk_ne_one : k ≠ 1 := by
    intro h1; subst h1; simp at hkn; exact hnpal hkn
  have hk2 : 2 ≤ k := by omega
  let ds := digits10 n
  have hds_ne : ds ≠ [] := digits10_ne_nil_of_pos hpos
  have hds_lt : ∀ d ∈ ds, d < 10 := digits10_lt_ten n
  have hn_eq : ofDigits10 ds = n := ofDigits10_digits10 n
  have hrev_eq : ofDigits10 ds.reverse = rev10 n := rfl
  -- Decompose ds = init ++ [a] (where a is the most significant digit)
  rcases exists_init_last hds_ne with ⟨init, a, hinit⟩
  -- Also ds = b :: tail (where b = n % 10 is the least significant digit)
  have hds_head : ds = n % 10 :: digits10 (n / 10) := digits10_pos hpos
  let b := n % 10
  have ha_lt : a < 10 := hds_lt a (hinit ▸ List.mem_append_right init (List.mem_singleton_self a))
  have ha_pos : 1 ≤ a := by
    have hlast : ds.getLast? = some a := by
      rw [hinit, getLast?_append_of_ne_nil _ (by simp)]; rfl
    have hne0 := digits10_last_ne_zero hlast
    omega
  have hb_lt : b < 10 := Nat.mod_lt n (by decide)
  have hb_pos : 1 ≤ b := by omega
  -- Bounds on n from leading digit a: a * 10^init.length ≤ n < (a + 1) * 10^init.length
  let P := 10 ^ init.length
  have hP_pos : 0 < P := Nat.pow_pos (by decide)
  have hn_lo : a * P ≤ n := by
    rw [← hn_eq, hinit, ofDigits10_append]
    simp only [ofDigits10, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mul_comm]
    exact Nat.le_add_left _ _
  have hn_hi : n < (a + 1) * P := by
    rw [← hn_eq, hinit, ofDigits10_append]
    simp only [ofDigits10, Nat.mul_zero, Nat.add_zero]
    have hinit_lt : ofDigits10 init < P :=
      ofDigits10_lt_pow init (fun x hx => hds_lt x (hinit ▸ List.mem_append_left [a] hx))
    have hmul : (a + 1) * P = P * a + P := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a P]
    change ofDigits10 init + P * a < (a + 1) * P
    omega
  -- Bounds on rev10 n from its leading digit b: b * P ≤ rev10 n < (b + 1) * P
  have hlen_tail : (digits10 (n / 10)).length = init.length := by
    have h1 : ds.length = init.length + 1 := by rw [hinit, List.length_append, List.length_singleton]
    have h2 : ds.length = (digits10 (n / 10)).length + 1 := by rw [hds_head, List.length_cons]
    omega
  have hrev_decomp : ds.reverse = (digits10 (n / 10)).reverse ++ [b] := by
    rw [hds_head, List.reverse_cons]
  have hR_lo : b * P ≤ rev10 n := by
    rw [← hrev_eq, hrev_decomp, ofDigits10_append, List.length_reverse, hlen_tail]
    simp only [ofDigits10, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mul_comm]
    exact Nat.le_add_left _ _
  have hR_hi : rev10 n < (b + 1) * P := by
    rw [← hrev_eq, hrev_decomp, ofDigits10_append, List.length_reverse, hlen_tail]
    simp only [ofDigits10, Nat.mul_zero, Nat.add_zero]
    have ht_lt : ofDigits10 (digits10 (n / 10)).reverse < P := by
      have hlt' : ∀ x ∈ (digits10 (n / 10)).reverse, x < 10 := by
        intro x hx
        exact digits10_lt_ten (n / 10) x (List.mem_reverse.mp hx)
      have := ofDigits10_lt_pow _ hlt'
      rwa [List.length_reverse, hlen_tail] at this
    have hmul : (b + 1) * P = P * b + P := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm b P]
    change ofDigits10 (digits10 (n / 10)).reverse + P * b < (b + 1) * P
    omega
  -- Deduce k ≤ 9, k * a ≤ b, b < k * (a + 1), and (k * b) % 10 = a
  have hk9 : k ≤ 9 := by
    have h1 : k * P ≤ k * (a * P) :=
      Nat.mul_le_mul_left k (by
        calc P = 1 * P := (Nat.one_mul P).symm
          _ ≤ a * P := Nat.mul_le_mul_right P ha_pos)
    have h2 : k * (a * P) ≤ k * n := Nat.mul_le_mul_left k hn_lo
    have h3 : k * n < 10 * P := by
      rw [← hkn]
      exact Nat.lt_of_lt_of_le hR_hi (Nat.mul_le_mul_right P (by omega))
    have h4 : k * P < 10 * P := Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) h3
    by_cases hle : k ≤ 9
    · exact hle
    · exfalso
      have : 10 * P ≤ k * P := Nat.mul_le_mul_right P (by omega)
      omega
  have hlo1 : k * a ≤ b := by
    have h1 : (k * a) * P < (b + 1) * P := by
      calc (k * a) * P = k * (a * P) := Nat.mul_assoc k a P
        _ ≤ k * n := Nat.mul_le_mul_left k hn_lo
        _ = rev10 n := hkn.symm
        _ < (b + 1) * P := hR_hi
    by_cases hle : k * a ≤ b
    · exact hle
    · exfalso
      have : (b + 1) * P ≤ (k * a) * P := Nat.mul_le_mul_right P (by omega)
      omega
  have hhi1 : b < k * (a + 1) := by
    have h1 : b * P < (k * (a + 1)) * P := by
      calc b * P ≤ rev10 n := hR_lo
        _ = k * n := hkn
        _ < k * ((a + 1) * P) := Nat.mul_lt_mul_of_pos_left hn_hi (by omega)
        _ = (k * (a + 1)) * P := (Nat.mul_assoc k (a + 1) P).symm
    by_cases hlt : b < k * (a + 1)
    · exact hlt
    · exfalso
      have : (k * (a + 1)) * P ≤ b * P := Nat.mul_le_mul_right P (by omega)
      omega
  have hR_mod10 : rev10 n % 10 = a := by
    rw [← hrev_eq, hinit, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, ofDigits10]
    omega
  have hmod1 : (k * b) % 10 = a := by
    have h1 : (k * n) % 10 = a := by rw [← hkn]; exact hR_mod10
    have h2 : (k * n) % 10 = (k * (n % 10)) % 10 := by
      rw [Nat.mul_mod, Nat.mul_mod k (n % 10), Nat.mod_mod]
    rw [h2] at h1
    exact h1
  -- Step 2: Apply 1-digit elimination -> (k, a, b) = (4, 2, 8) or (9, 1, 9)
  have hkab := leading_trailing_cases hk2 hk9 ha_pos (by omega) hb_pos (by omega) hlo1 hhi1 hmod1
  -- Step 3: Rule out ds.length ≤ 3 (so ds.length ≥ 4!)
  have hlen4 : 4 ≤ ds.length := by
    cases hds0 : ds with
    | nil => exact absurd hds0 hds_ne
    | cons d0 t0 =>
      cases t0 with
      | nil =>
        -- 1-digit number is a palindrome!
        have hpal : rev10 n = n := by
          rw [← hrev_eq, ← hn_eq, hds0]; rfl
        exact absurd hpal hnpal
      | cons d1 t1 =>
        cases t1 with
        | nil =>
          -- 2-digit number: n = d0 + 10*d1, rev10 n = d1 + 10*d0
          have hd0 : d0 = b := by
            have := congrArg List.head? (hds0.symm.trans hds_head)
            simpa using this
          have hd1 : d1 = a := by
            have hlast : [d0, d1].getLast? = some a := by
              rw [← hds0, hinit, getLast?_append_of_ne_nil _ (by simp)]; rfl
            simpa using hlast
          have hn2 : n = d0 + 10 * d1 := by
            rw [← hn_eq, hds0]; simp [ofDigits10]
          have hR2 : rev10 n = d1 + 10 * d0 := by
            rw [← hrev_eq, hds0]; simp [ofDigits10]
          rcases hkab with ⟨rfl, rfl, hb8⟩ | ⟨rfl, rfl, hb9⟩ <;> omega
        | cons d2 t2 =>
          cases t2 with
          | nil =>
            -- 3-digit number: n = d0 + 10*d1 + 100*d2, rev10 n = d2 + 10*d1 + 100*d0
            have hd0 : d0 = b := by
              have := congrArg List.head? (hds0.symm.trans hds_head)
              simpa using this
            have hd2 : d2 = a := by
              have hlast : [d0, d1, d2].getLast? = some a := by
                rw [← hds0, hinit, getLast?_append_of_ne_nil _ (by simp)]; rfl
              simpa using hlast
            have hn3 : n = d0 + 10 * d1 + 100 * d2 := by
              rw [← hn_eq, hds0]; simp [ofDigits10]; omega
            have hR3 : rev10 n = d2 + 10 * d1 + 100 * d0 := by
              rw [← hrev_eq, hds0]; simp [ofDigits10]; omega
            rcases hkab with ⟨rfl, rfl, hb8⟩ | ⟨rfl, rfl, hb9⟩ <;> omega
          | cons d3 t3 =>
            simp
  -- Step 4: Decompose ds = [b', d] ++ mid ++ [c, a'] and run 2-digit elimination!
  rcases exists_two_ends hlen4 with ⟨b', d, mid, c, a', hds4⟩
  have hb'_eq : b' = b := by
    have := congrArg List.head? (hds4.symm.trans hds_head)
    simpa using this
  have ha'_eq : a' = a := by
    have h1 : ds.getLast? = some a' := by
      rw [hds4, getLast?_append_of_ne_nil _ (by simp)]; rfl
    have h2 : ds.getLast? = some a := by
      rw [hinit, getLast?_append_of_ne_nil _ (by simp)]; rfl
    rw [h1] at h2; injection h2
  rw [hb'_eq, ha'_eq] at hds4
  have hc_lt : c < 10 := by
    apply hds_lt c; rw [hds4]; simp
  have hd_lt : d < 10 := by
    apply hds_lt d; rw [hds4]; simp
  let Q := 10 ^ (mid.length + 2)
  have hQ_pos : 0 < Q := Nat.pow_pos (by decide)
  have hlen_prefix : ([b, d] ++ mid).length = mid.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hlen_rev_prefix : ([a, c] ++ mid.reverse).length = mid.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse]; omega
  -- Bounds on n from top 2 digits (10 * a + c)
  have hn_lo2 : (10 * a + c) * Q ≤ n := by
    rw [← hn_eq, hds4, ofDigits10_append, hlen_prefix]
    simp only [ofDigits10, Nat.mul_zero, Nat.add_zero]
    have : (10 * a + c) * Q = Q * (c + 10 * a) := by
      rw [Nat.mul_comm, Nat.add_comm]
    change (10 * a + c) * Q ≤ ofDigits10 ([b, d] ++ mid) + Q * (c + 10 * a)
    omega
  -- Bounds on rev10 n from top 2 digits (10 * b + d)
  have hds4_rev : ds.reverse = ([a, c] ++ mid.reverse) ++ [d, b] := by
    rw [hds4]
    simp [List.reverse_append, List.append_assoc]
  have hR_hi2 : rev10 n < (10 * b + d + 1) * Q := by
    rw [← hrev_eq, hds4_rev, ofDigits10_append, hlen_rev_prefix]
    simp only [ofDigits10, Nat.mul_zero, Nat.add_zero]
    have hlt_pre : ofDigits10 ([a, c] ++ mid.reverse) < Q := by
      have hsub : ∀ x ∈ [a, c] ++ mid.reverse, x < 10 := by
        intro x hx
        apply hds_lt x
        rw [hds4]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx ⊢
        rcases hx with (rfl | rfl) | hm
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr hm)
      have := ofDigits10_lt_pow _ hsub
      rwa [hlen_rev_prefix] at this
    have hmul : (10 * b + d + 1) * Q = Q * (d + 10 * b) + Q := by
      have : 10 * b + d + 1 = (d + 10 * b) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_comm (d + 10 * b) Q]
    change ofDigits10 ([a, c] ++ mid.reverse) + Q * (d + 10 * b) < (10 * b + d + 1) * Q
    omega
  -- Deduce k * (10 * a + c) ≤ 10 * b + d
  have hlo2 : k * (10 * a + c) ≤ 10 * b + d := by
    have h1 : (k * (10 * a + c)) * Q < (10 * b + d + 1) * Q := by
      calc (k * (10 * a + c)) * Q = k * ((10 * a + c) * Q) := Nat.mul_assoc ..
        _ ≤ k * n := Nat.mul_le_mul_left k hn_lo2
        _ = rev10 n := hkn.symm
        _ < (10 * b + d + 1) * Q := hR_hi2
    by_cases hle : k * (10 * a + c) ≤ 10 * b + d
    · exact hle
    · exfalso
      have : (10 * b + d + 1) * Q ≤ (k * (10 * a + c)) * Q := Nat.mul_le_mul_right Q (by omega)
      omega
  -- Mod 100 values of n and rev10 n
  have hn_mod100 : n % 100 = 10 * d + b := by
    rw [← hn_eq, hds4]
    simp only [List.cons_append, List.nil_append, ofDigits10]
    omega
  have hR_mod100 : rev10 n % 100 = 10 * c + a := by
    rw [← hrev_eq, hds4_rev]
    simp only [List.cons_append, List.nil_append, ofDigits10]
    omega
  have hmod2 : (k * (10 * d + b)) % 100 = 10 * c + a := by
    have h1 : (k * n) % 100 = 10 * c + a := by rw [← hkn]; exact hR_mod100
    have h2 : (k * n) % 100 = (k * (n % 100)) % 100 := by
      rw [Nat.mul_mod, Nat.mul_mod k (n % 100), Nat.mod_mod]
    rw [h2, hn_mod100] at h1
    exact h1
  -- Solve both cases (k, a, b) = (4, 2, 8) and (9, 1, 9)!
  have hQ_ge : 100 ≤ Q := by
    have h1 : 10 ^ 2 ≤ 10 ^ (mid.length + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact h1
  rcases hkab with ⟨rfl, rfl, hb8⟩ | ⟨rfl, rfl, hb9⟩
  · rw [hb8] at hlo2 hmod2 hn_mod100
    have ⟨hc1, hd7⟩ := two_digit_case_four (by omega) (by omega) hlo2 hmod2
    subst hc1; subst hd7
    have hn_ge : 1089 ≤ n := by
      have : 21 * 100 ≤ 21 * Q := Nat.mul_le_mul_left 21 hQ_ge
      omega
    exact ⟨hn_ge, Or.inl ⟨hkn, hn_mod100, hR_mod100⟩⟩
  · rw [hb9] at hlo2 hmod2 hn_mod100
    have ⟨hc0, hd8⟩ := two_digit_case_nine (by omega) (by omega) hlo2 hmod2
    subst hc0; subst hd8
    have hn_ge : 1089 ≤ n := by
      have h1000 : 1000 ≤ n := by
        have : 10 * 100 ≤ 10 * Q := Nat.mul_le_mul_left 10 hQ_ge
        omega
      omega
    exact ⟨hn_ge, Or.inr ⟨hkn, hn_mod100, hR_mod100⟩⟩

-- ============================================================================
-- Section 5: Main Theorems for OEIS A071685
-- ============================================================================

/-- **OEIS A071685 Quotient Theorem**:
    For every term `n ∈ A071685`, the ratio between `n` and `R(n)` is ALWAYS 4 or 9. -/
theorem a071685_quotient {n : Nat} (h : InA071685 n) :
    rev10 n = 4 * n ∨ rev10 n = 9 * n ∨ n = 4 * rev10 n ∨ n = 9 * rev10 n := by
  rcases h with ⟨hpos, hndiv, hnpal, hdvd | hdvd⟩
  · rcases (a071685_div_rev_exact hpos hndiv hnpal hdvd).2 with ⟨h4, _, _⟩ | ⟨h9, _, _⟩
    · exact Or.inl h4
    · exact Or.inr (Or.inl h9)
  · let m := rev10 n
    have hm_pos : 0 < m := rev10_pos hpos hndiv
    have hm_ndiv : m % 10 ≠ 0 := rev10_mod_ten_ne_zero hpos hndiv
    have hm_rev : rev10 m = n := rev10_rev10 hpos hndiv
    have hm_npal : rev10 m ≠ m := by rw [hm_rev]; exact hnpal.symm
    have hm_dvd : m ∣ rev10 m := by rw [hm_rev]; exact hdvd
    rcases (a071685_div_rev_exact hm_pos hm_ndiv hm_npal hm_dvd).2 with ⟨h4, _, _⟩ | ⟨h9, _, _⟩
    · rw [hm_rev] at h4; exact Or.inr (Or.inr (Or.inl h4))
    · rw [hm_rev] at h9; exact Or.inr (Or.inr (Or.inr h9))

/-- **Harvey P. Dale's Conjecture (OEIS A071685, Dec 13, 2017)**:
    Every term `n ∈ A071685` satisfies `n % 100 ∈ {1, 12, 78, 89}` (and `n ≥ 1089`). -/
theorem a071685_dale_conjecture {n : Nat} (h : InA071685 n) :
    1089 ≤ n ∧ (n % 100 = 1 ∨ n % 100 = 12 ∨ n % 100 = 78 ∨ n % 100 = 89) := by
  rcases h with ⟨hpos, hndiv, hnpal, hdvd | hdvd⟩
  · rcases a071685_div_rev_exact hpos hndiv hnpal hdvd with ⟨hge, ⟨_, h78, _⟩ | ⟨_, h89, _⟩⟩
    · exact ⟨hge, Or.inr (Or.inr (Or.inl h78))⟩
    · exact ⟨hge, Or.inr (Or.inr (Or.inr h89))⟩
  · let m := rev10 n
    have hm_pos : 0 < m := rev10_pos hpos hndiv
    have hm_ndiv : m % 10 ≠ 0 := rev10_mod_ten_ne_zero hpos hndiv
    have hm_rev : rev10 m = n := rev10_rev10 hpos hndiv
    have hm_npal : rev10 m ≠ m := by rw [hm_rev]; exact hnpal.symm
    have hm_dvd : m ∣ rev10 m := by rw [hm_rev]; exact hdvd
    rcases a071685_div_rev_exact hm_pos hm_ndiv hm_npal hm_dvd with
      ⟨hm_ge, ⟨h4, _, h12⟩ | ⟨h9, _, h1⟩⟩
    · rw [hm_rev] at h4 h12
      exact ⟨by omega, Or.inr (Or.inl h12)⟩
    · rw [hm_rev] at h9 h1
      exact ⟨by omega, Or.inl h1⟩

-- ============================================================================
-- Section 6: Sharpness — All Four Residues {1, 12, 78, 89} Occur Infinitely Often
-- ============================================================================

/-- `rep9 m` is the list of `m` copies of the digit `9`. -/
def rep9 : Nat → List Nat
  | 0 => []
  | m + 1 => 9 :: rep9 m

theorem rep9_length : ∀ m, (rep9 m).length = m
  | 0 => rfl
  | m + 1 => by simp [rep9, rep9_length m]

theorem rep9_reverse : ∀ m, (rep9 m).reverse = rep9 m
  | 0 => rfl
  | m + 1 => by
    have hlast : ∀ k, rep9 k ++ [9] = 9 :: rep9 k := by
      intro k; induction k with
      | zero => rfl
      | succ j ih => simp only [rep9, List.cons_append, ih]
    simp only [rep9, List.reverse_cons, rep9_reverse m, hlast m]

theorem ofDigits10_rep9 : ∀ m, ofDigits10 (rep9 m) + 1 = 10 ^ m
  | 0 => rfl
  | m + 1 => by
    have ih := ofDigits10_rep9 m
    simp only [rep9, ofDigits10, Nat.pow_succ]
    omega

theorem rep9_lt_ten : ∀ m d, d ∈ rep9 m → d < 10
  | 0, _, h => by cases h
  | m + 1, d, h => by
    rcases List.mem_cons.mp h with rfl | ht
    · decide
    · exact rep9_lt_ten m d ht

/-- Family 1 (`109...989`, residue `89`) and Family 4 (`989...901`, residue `1`):
    for every `m : Nat`, `n = ofDigits10 ([9, 8] ++ rep9 m ++ [0, 1])` satisfies `rev10 n = 9 * n`. -/
theorem family_1089_exact (m : Nat) :
    let A := ofDigits10 ([9, 8] ++ rep9 m ++ [0, 1])
    let D := ofDigits10 ([1, 0] ++ rep9 m ++ [8, 9])
    InA071685 A ∧ A % 100 = 89 ∧ 10 ^ (m + 3) ≤ A ∧
    InA071685 D ∧ D % 100 = 1  ∧ 10 ^ (m + 3) ≤ D := by
  intro A D
  have hA_digits : digits10 A = [9, 8] ++ rep9 m ++ [0, 1] := by
    refine digits10_ofDigits10 _ ?_ ?_
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ((rfl | rfl) | hm) | (rfl | rfl)
      · decide
      · decide
      · exact rep9_lt_ten m x hm
      · decide
      · decide
    · intro x hx
      rw [getLast?_append_of_ne_nil _ (by simp)] at hx
      change some 1 = some x at hx
      injection hx with h; omega
  have hrevA : rev10 A = D := by
    unfold rev10
    rw [hA_digits]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, rep9_reverse,
      List.nil_append, List.cons_append, List.append_assoc]
    rfl
  have hA_val : A + 11 = 11 * 10 ^ (m + 2) := by
    dsimp only [A]
    rw [ofDigits10_append, ofDigits10_append]
    have hrep := ofDigits10_rep9 m
    simp only [ofDigits10, List.length_append, List.length_cons, List.length_nil, rep9_length]
    have hpow : 10 ^ (2 + m) = 10 ^ (m + 2) := by rw [Nat.add_comm]
    have hpow2 : 10 ^ (m + 2) = 100 * 10 ^ m := by
      rw [Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    omega
  have hD_val : D + 99 = 99 * 10 ^ (m + 2) := by
    dsimp only [D]
    rw [ofDigits10_append, ofDigits10_append]
    have hrep := ofDigits10_rep9 m
    simp only [ofDigits10, List.length_append, List.length_cons, List.length_nil, rep9_length]
    have hpow : 10 ^ (2 + m) = 10 ^ (m + 2) := by rw [Nat.add_comm]
    have hpow2 : 10 ^ (m + 2) = 100 * 10 ^ m := by
      rw [Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    omega
  have hD_eq : D = 9 * A := by omega
  have hpow_ge : 100 ≤ 10 ^ (m + 2) :=
    show 10 ^ 2 ≤ 10 ^ (m + 2) from Nat.pow_le_pow_right (by decide) (by omega)
  have hpow3 : 10 ^ (m + 3) = 10 * 10 ^ (m + 2) := by
    rw [show m + 3 = (m + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hA_mod100 : A % 100 = 89 := by
    dsimp only [A]; simp only [List.cons_append, List.nil_append, ofDigits10]; omega
  have hD_mod100 : D % 100 = 1 := by
    dsimp only [D]; simp only [List.cons_append, List.nil_append, ofDigits10]; omega
  have hA_pos : 0 < A := by omega
  have hA_ndiv : A % 10 ≠ 0 := by omega
  have hrevD : rev10 D = A := by rw [← hrevA]; exact rev10_rev10 hA_pos hA_ndiv
  refine ⟨⟨hA_pos, hA_ndiv, by omega, Or.inl ⟨9, by omega⟩⟩, hA_mod100, by omega,
          ⟨by omega, by omega, by omega, Or.inr ⟨9, by omega⟩⟩, hD_mod100, by omega⟩

/-- Family 2 (`219...978`, residue `78`) and Family 3 (`879...912`, residue `12`):
    for every `m : Nat`, `n = ofDigits10 ([8, 7] ++ rep9 m ++ [1, 2])` satisfies `rev10 n = 4 * n`. -/
theorem family_2178_exact (m : Nat) :
    let B := ofDigits10 ([8, 7] ++ rep9 m ++ [1, 2])
    let C := ofDigits10 ([2, 1] ++ rep9 m ++ [7, 8])
    InA071685 B ∧ B % 100 = 78 ∧ 10 ^ (m + 3) ≤ B ∧
    InA071685 C ∧ C % 100 = 12 ∧ 10 ^ (m + 3) ≤ C := by
  intro B C
  have hB_digits : digits10 B = [8, 7] ++ rep9 m ++ [1, 2] := by
    refine digits10_ofDigits10 _ ?_ ?_
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ((rfl | rfl) | hm) | (rfl | rfl)
      · decide
      · decide
      · exact rep9_lt_ten m x hm
      · decide
      · decide
    · intro x hx
      rw [getLast?_append_of_ne_nil _ (by simp)] at hx
      change some 2 = some x at hx
      injection hx with h; omega
  have hrevB : rev10 B = C := by
    unfold rev10
    rw [hB_digits]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, rep9_reverse,
      List.nil_append, List.cons_append, List.append_assoc]
    rfl
  have hB_val : B + 22 = 22 * 10 ^ (m + 2) := by
    dsimp only [B]
    rw [ofDigits10_append, ofDigits10_append]
    have hrep := ofDigits10_rep9 m
    simp only [ofDigits10, List.length_append, List.length_cons, List.length_nil, rep9_length]
    have hpow : 10 ^ (2 + m) = 10 ^ (m + 2) := by rw [Nat.add_comm]
    have hpow2 : 10 ^ (m + 2) = 100 * 10 ^ m := by
      rw [Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    omega
  have hC_val : C + 88 = 88 * 10 ^ (m + 2) := by
    dsimp only [C]
    rw [ofDigits10_append, ofDigits10_append]
    have hrep := ofDigits10_rep9 m
    simp only [ofDigits10, List.length_append, List.length_cons, List.length_nil, rep9_length]
    have hpow : 10 ^ (2 + m) = 10 ^ (m + 2) := by rw [Nat.add_comm]
    have hpow2 : 10 ^ (m + 2) = 100 * 10 ^ m := by
      rw [Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    omega
  have hC_eq : C = 4 * B := by omega
  have hpow_ge : 100 ≤ 10 ^ (m + 2) :=
    show 10 ^ 2 ≤ 10 ^ (m + 2) from Nat.pow_le_pow_right (by decide) (by omega)
  have hpow3 : 10 ^ (m + 3) = 10 * 10 ^ (m + 2) := by
    rw [show m + 3 = (m + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hB_mod100 : B % 100 = 78 := by
    dsimp only [B]; simp only [List.cons_append, List.nil_append, ofDigits10]; omega
  have hC_mod100 : C % 100 = 12 := by
    dsimp only [C]; simp only [List.cons_append, List.nil_append, ofDigits10]; omega
  have hB_pos : 0 < B := by omega
  have hB_ndiv : B % 10 ≠ 0 := by omega
  have hrevC : rev10 C = B := by rw [← hrevB]; exact rev10_rev10 hB_pos hB_ndiv
  refine ⟨⟨hB_pos, hB_ndiv, by omega, Or.inl ⟨4, by omega⟩⟩, hB_mod100, by omega,
          ⟨by omega, by omega, by omega, Or.inr ⟨4, by omega⟩⟩, hC_mod100, by omega⟩

/-- **Sharpness Theorem**: For any bound `M` and each residue `r ∈ {1, 12, 78, 89}`,
    there exists a term `n ∈ A071685` with `n ≥ M` and `n % 100 = r`. -/
theorem a071685_all_four_residues_infinite (M : Nat) :
    (∃ n, M ≤ n ∧ InA071685 n ∧ n % 100 = 1) ∧
    (∃ n, M ≤ n ∧ InA071685 n ∧ n % 100 = 12) ∧
    (∃ n, M ≤ n ∧ InA071685 n ∧ n % 100 = 78) ∧
    (∃ n, M ≤ n ∧ InA071685 n ∧ n % 100 = 89) := by
  have hpowM : ∀ k, k ≤ 10 ^ k := by
    intro k; induction k with
    | zero => decide
    | succ j ih =>
      have hpos : 1 ≤ 10 ^ j := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
  have hM : M ≤ 10 ^ (M + 3) := Nat.le_trans (by omega) (hpowM (M + 3))
  have ⟨hA, hA89, hAge, hD, hD1, hDge⟩ := family_1089_exact M
  have ⟨hB, hB78, hBge, hC, hC12, hCge⟩ := family_2178_exact M
  exact ⟨⟨_, Nat.le_trans hM hDge, hD, hD1⟩,
         ⟨_, Nat.le_trans hM hCge, hC, hC12⟩,
         ⟨_, Nat.le_trans hM hBge, hB, hB78⟩,
         ⟨_, Nat.le_trans hM hAge, hA, hA89⟩⟩

end OEIS_A071685

-- Axiom Audit: verify zero sorryAx and only standard Lean 4 axioms
#print axioms OEIS_A071685.a071685_quotient
#print axioms OEIS_A071685.a071685_dale_conjecture
#print axioms OEIS_A071685.a071685_div_rev_exact
#print axioms OEIS_A071685.a071685_all_four_residues_infinite
