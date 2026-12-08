/-!
# Formal Proof of Irina Gerasimova's Conjecture on OEIS A008578

**Conjecture (Irina Gerasimova, OEIS A008578, Jun 8 2013):**
For every positive integer `k ≥ 1`,
  `σ(k) > k · Ω(k)  ↔  k = 1 ∨ k is prime`,
where `σ(k)` is the sum of all positive divisors of `k`, and `Ω(k)` (`BigOmega(k)`)
is the total number of prime factors of `k` counted with multiplicity.

Equivalently, for every composite integer `k` (i.e., `Ω(k) ≥ 2`), `σ(k) ≤ k · Ω(k)`.

This file is a **100% self-contained, dependency-free Lean 4 proof**
(zero external packages, zero custom axioms, zero `sorry`).
-/

namespace OEIS_A008578

/-! ## 1. Standard definitions: Primes, `σ(n)`, and `Ω(n)` -/

/-- A natural number `p` is prime iff `p ≥ 2` and its only divisors are `1` and `p`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- List of all positive divisors of `n`. -/
def divisors (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun d => decide (0 < d ∧ d ∣ n))

/-- Sum-of-divisors function: `σ(n) = ∑_{d | n} d`. -/
def sigma (n : Nat) : Nat :=
  listSum (divisors n)

/-- Helper to search for the smallest divisor `≥ d` of `n`. -/
def minFactorAux (n d : Nat) : Nat → Nat
  | 0 => n
  | fuel + 1 => if n % d = 0 then d else minFactorAux n (d + 1) fuel

/-- Smallest divisor `≥ 2` of `n` (prime whenever `n ≥ 2`). -/
def minFactor (n : Nat) : Nat :=
  if n < 2 then n else minFactorAux n 2 n

/-! ## 2. Basic arithmetic & Euclid's Lemma -/

theorem minFactorAux_props (n d fuel : Nat) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hcover : n < d + fuel)
    (hno : ∀ t, 2 ≤ t → t < d → ¬ t ∣ n) :
    2 ≤ minFactorAux n d fuel ∧
    minFactorAux n d fuel ∣ n ∧
    ∀ t, 2 ≤ t → t < minFactorAux n d fuel → ¬ t ∣ n := by
  induction fuel generalizing d with
  | zero =>
    exfalso
    exact hno n hn (by omega) (Nat.dvd_refl n)
  | succ k ih =>
    unfold minFactorAux
    by_cases hdiv : n % d = 0
    · simp only [hdiv, ↓reduceIte]
      exact ⟨hd, Nat.dvd_of_mod_eq_zero hdiv, hno⟩
    · simp only [hdiv, ↓reduceIte]
      apply ih (d + 1) (by omega) (by omega)
      intro t ht1 ht2
      by_cases hteq : t = d
      · subst hteq
        intro htd
        exact hdiv (Nat.mod_eq_zero_of_dvd htd)
      · exact hno t ht1 (by omega)

theorem minFactor_prime {n : Nat} (hn : 2 ≤ n) :
    IsPrime (minFactor n) ∧ minFactor n ∣ n := by
  have hlt : ¬ (n < 2) := by omega
  unfold minFactor
  simp only [hlt, ↓reduceIte]
  have ⟨hge, hdvd, hmin⟩ := minFactorAux_props n 2 n hn (by omega) (by omega) (by intro t h1 h2; omega)
  refine ⟨⟨hge, ?_⟩, hdvd⟩
  intro d hdp
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdp (by omega)
  have hd_le : d ≤ minFactorAux n 2 n := Nat.le_of_dvd (by omega) hdp
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases heq : d = minFactorAux n 2 n
    · exact Or.inr heq
    · exfalso
      exact hmin d (by omega) (by omega) (Nat.dvd_trans hdp hdvd)

/-- Euclid's Lemma: if `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    rcases hp.2 _ hgd with hg1 | hgp
    · have h1 : p ∣ Nat.gcd (p * b) (a * b) :=
        Nat.dvd_gcd (Nat.dvd_mul_right p b) h
      rw [Nat.gcd_mul_right, hg1, Nat.one_mul] at h1
      exact h1
    · exfalso
      have hga : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
      rw [hgp] at hga
      exact ha hga

theorem IsPrime.dvd_pow {p q e : Nat} (hp : IsPrime p) (h : p ∣ q ^ e) : p ∣ q := by
  induction e with
  | zero =>
    have : p ≤ 1 := Nat.le_of_dvd (by omega) h
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact ih h1
    · exact h2

theorem IsPrime.eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) : p = q := by
  rcases hq.2 p h with h1 | h2
  · have := hp.1; omega
  · exact h2

/-- Coprime cancellation for divisibility: if `gcd d a = 1` and `d ∣ a * b`, then `d ∣ b`. -/
theorem dvd_of_gcd_one_mul {a b d : Nat} (hcop : Nat.gcd d a = 1) (hd : d ∣ a * b) :
    d ∣ b := by
  have h1 : d ∣ Nat.gcd (d * b) (a * b) := Nat.dvd_gcd (Nat.dvd_mul_right d b) hd
  rw [Nat.gcd_mul_right, hcop, Nat.one_mul] at h1
  exact h1

/-! ## 3. `bigOmega` (`Ω(n)`): definition and complete additivity -/

/-- Total number of prime factors of `n` counted with multiplicity (`Ω(n)`). -/
def bigOmega (n : Nat) : Nat :=
  if h : 2 ≤ n then
    let p := minFactor n
    have hp_ge : 2 ≤ p := (minFactor_prime h).1.1
    have hlt : n / p < n := Nat.div_lt_self (by omega) (by omega)
    1 + bigOmega (n / p)
  else 0
termination_by n

theorem bigOmega_zero : bigOmega 0 = 0 := by rw [bigOmega]; simp
theorem bigOmega_one : bigOmega 1 = 0 := by rw [bigOmega]; simp

theorem bigOmega_unfold {n : Nat} (hn : 2 ≤ n) :
    bigOmega n = 1 + bigOmega (n / minFactor n) := by
  rw [bigOmega]
  simp only [hn, ↓reduceDIte]

theorem bigOmega_prime {p : Nat} (hp : IsPrime p) : bigOmega p = 1 := by
  have h2 : 2 ≤ p := hp.1
  rw [bigOmega_unfold h2]
  have ⟨hm_p, hm_d⟩ := minFactor_prime h2
  have heq : minFactor p = p := hm_p.eq_of_dvd hp hm_d
  rw [heq, Nat.div_self (by omega), bigOmega_one]

/-- Key structural property: `Ω(p * n) = 1 + Ω(n)` for any prime `p` and `n ≥ 1`. -/
theorem bigOmega_prime_mul : ∀ n : Nat, 1 ≤ n → ∀ p : Nat, IsPrime p →
    bigOmega (p * n) = 1 + bigOmega n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn p hp
    have hp2 : 2 ≤ p := hp.1
    have hpn2 : 2 ≤ p * n := Nat.le_trans hp2 (Nat.le_mul_of_pos_right p (by omega))
    rw [bigOmega_unfold hpn2]
    let q := minFactor (p * n)
    have ⟨hq_p, hq_d⟩ := minFactor_prime hpn2
    change 1 + bigOmega (p * n / q) = 1 + bigOmega n
    by_cases hqp : q = p
    · rw [hqp, Nat.mul_div_cancel_left n (by omega)]
    · have hqn : q ∣ n := by
        rcases hq_p.dvd_mul hq_d with h1 | h2
        · exfalso; exact hqp (hq_p.eq_of_dvd hp h1)
        · exact h2
      have hq2 : 2 ≤ q := hq_p.1
      have hdiv_lt : n / q < n := Nat.div_lt_self (by omega) (by omega)
      have hdiv_pos : 1 ≤ n / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqn) (by omega)
      have hmul_div : p * n / q = p * (n / q) := Nat.mul_div_assoc p hqn
      rw [hmul_div, ih (n / q) hdiv_lt hdiv_pos p hp]
      have hnq : q * (n / q) = n := Nat.mul_div_cancel' hqn
      have hbn := ih (n / q) hdiv_lt hdiv_pos q hq_p
      rw [hnq] at hbn
      omega

/-- Faithfulness check: `Ω` is completely additive (`Ω(a * b) = Ω(a) + Ω(b)` for `a, b ≥ 1`). -/
theorem bigOmega_mul : ∀ a b : Nat, 1 ≤ a → 1 ≤ b →
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hb
    by_cases ha1 : a = 1
    · subst ha1; simp [bigOmega_one]
    · have ha2 : 2 ≤ a := by omega
      have ⟨hp, hpa⟩ := minFactor_prime ha2
      let p := minFactor a
      have hp2 : 2 ≤ p := hp.1
      have hdiv_lt : a / p < a := Nat.div_lt_self (by omega) (by omega)
      have hdiv_pos : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpa) (by omega)
      have ha_eq : p * (a / p) = a := Nat.mul_div_cancel' hpa
      have hab_pos : 1 ≤ (a / p) * b := Nat.mul_pos hdiv_pos hb
      calc bigOmega (a * b)
          = bigOmega (p * ((a / p) * b)) := by rw [← Nat.mul_assoc, ha_eq]
        _ = 1 + bigOmega ((a / p) * b) := bigOmega_prime_mul _ hab_pos p hp
        _ = 1 + (bigOmega (a / p) + bigOmega b) := by rw [ih (a / p) hdiv_lt b hdiv_pos hb]
        _ = (1 + bigOmega (a / p)) + bigOmega b := by omega
        _ = bigOmega a + bigOmega b := by
            have := bigOmega_prime_mul (a / p) hdiv_pos p hp
            rw [ha_eq] at this
            omega

theorem bigOmega_eq_zero_iff {n : Nat} (hn : 1 ≤ n) : bigOmega n = 0 ↔ n = 1 := by
  constructor
  · intro h0
    by_cases h1 : n = 1
    · exact h1
    · have h2 : 2 ≤ n := by omega
      rw [bigOmega_unfold h2] at h0
      omega
  · intro h1; subst h1; exact bigOmega_one

theorem bigOmega_eq_one_iff {n : Nat} (hn : 1 ≤ n) : bigOmega n = 1 ↔ IsPrime n := by
  constructor
  · intro h1
    have hne1 : n ≠ 1 := by intro h; subst h; simp [bigOmega_one] at h1
    have h2 : 2 ≤ n := by omega
    have ⟨hp, hpd⟩ := minFactor_prime h2
    let p := minFactor n
    have hp2 : 2 ≤ p := hp.1
    have hdiv_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) (by omega)
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpd
    have hbo := bigOmega_prime_mul (n / p) hdiv_pos p hp
    rw [hmul, h1] at hbo
    have hdiv1 : n / p = 1 := (bigOmega_eq_zero_iff hdiv_pos).mp (by omega)
    rw [hdiv1, Nat.mul_one] at hmul
    rw [← hmul]
    exact hp
  · exact bigOmega_prime

/-! ## 4. List sum & divisor sum (`sigma`) lemmas -/

theorem listSum_append (l1 l2 : List Nat) :
    listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  induction l1 with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem listSum_map_mul (c : Nat) (l : List Nat) :
    listSum (l.map (c * ·)) = c * listSum l := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.mul_add]

theorem listSum_flatMap_mul (l1 l2 : List Nat) :
    listSum (l1.flatMap (fun x => l2.map (x * ·))) = listSum l1 * listSum l2 := by
  induction l1 with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [List.flatMap_cons, listSum_append, listSum_map_mul, listSum, ih, Nat.add_mul]

/-- If `l1` has no duplicates and every element of `l1` appears in `l2`,
    then `listSum l1 ≤ listSum l2`. -/
theorem listSum_le_of_subset {l1 l2 : List Nat} (hnodup : l1.Nodup)
    (hsub : ∀ x ∈ l1, x ∈ l2) : listSum l1 ≤ listSum l2 := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnodup
    have hx : x ∈ l2 := hsub x List.mem_cons_self
    have ⟨a, b, hab⟩ := List.append_of_mem hx
    subst hab
    have hsub' : ∀ y ∈ xs, y ∈ a ++ b := by
      intro y hy
      have hym : y ∈ a ++ x :: b := hsub y (List.mem_cons_of_mem x hy)
      simp only [List.mem_append, List.mem_cons] at hym ⊢
      rcases hym with h1 | rfl | h2
      · exact Or.inl h1
      · exfalso; exact hnodup.1 hy
      · exact Or.inr h2
    have hle := ih hnodup.2 hsub'
    simp only [listSum, listSum_append] at hle ⊢
    omega

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons, List.mem_filter]
      exact ⟨fun ⟨hx, _⟩ => h.1 hx, ih h.2⟩

theorem mem_divisors_iff {n d : Nat} (hn : 1 ≤ n) :
    d ∈ divisors n ↔ 0 < d ∧ d ∣ n := by
  unfold divisors
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · intro ⟨_, h⟩; exact h
  · intro ⟨hpos, hdvd⟩
    have hle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
    exact ⟨by omega, hpos, hdvd⟩

theorem divisors_nodup (n : Nat) : (divisors n).Nodup := by
  unfold divisors
  exact nodup_filter _ List.nodup_range

theorem sigma_one : sigma 1 = 1 := by decide

theorem sigma_prime {p : Nat} (hp : IsPrime p) : sigma p = p + 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hle1 : listSum (divisors p) ≤ listSum [1, p] := by
    apply listSum_le_of_subset (divisors_nodup p)
    intro d hd
    have ⟨_, hdp⟩ := (mem_divisors_iff (by omega)).mp hd
    rcases hp.2 d hdp with rfl | rfl <;> simp
  have hnd : ([1, p] : List Nat).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    exact ⟨by omega, id⟩
  have hle2 : listSum [1, p] ≤ listSum (divisors p) := by
    apply listSum_le_of_subset hnd
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h1 | hpeq
    · rw [h1]; exact (mem_divisors_iff (by omega)).mpr ⟨by omega, Nat.one_dvd p⟩
    · rw [hpeq]; exact (mem_divisors_iff (by omega)).mpr ⟨by omega, Nat.dvd_refl p⟩
  unfold sigma
  simp [listSum] at hle1 hle2
  omega

/-- Sub-multiplicativity of `σ`: for all `a, b ≥ 1`, `σ(a * b) ≤ σ(a) * σ(b)`. -/
theorem sigma_mul_le {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    sigma (a * b) ≤ sigma a * sigma b := by
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  unfold sigma
  rw [← listSum_flatMap_mul]
  apply listSum_le_of_subset (divisors_nodup (a * b))
  intro d hd
  have ⟨hd_pos, hd_dvd⟩ := (mem_divisors_iff hab).mp hd
  let g := Nat.gcd d a
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d a
  have hg_dvd_a : g ∣ a := Nat.gcd_dvd_right d a
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_d hd_pos
  have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' hg_dvd_d
  have ha_eq : g * (a / g) = a := Nat.mul_div_cancel' hg_dvd_a
  have hcop : Nat.gcd (d / g) (a / g) = 1 := by
    have hmul : g * Nat.gcd (d / g) (a / g) = g * 1 := by
      rw [← Nat.gcd_mul_left, hd_eq, ha_eq, Nat.mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hdiv_dvd_mul : (d / g) ∣ (a / g) * b := by
    rcases hd_dvd with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h1 : g * ((a / g) * b) = g * ((d / g) * t) := by
      rw [← Nat.mul_assoc, ha_eq, ← Nat.mul_assoc, hd_eq, ht]
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  have hdg_dvd_b : (d / g) ∣ b := dvd_of_gcd_one_mul hcop hdiv_dvd_mul
  have hdg_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd_pos hg_dvd_d) hg_pos
  rw [List.mem_flatMap]
  refine ⟨g, (mem_divisors_iff ha).mpr ⟨hg_pos, hg_dvd_a⟩, ?_⟩
  rw [List.mem_map]
  exact ⟨d / g, (mem_divisors_iff hb).mpr ⟨hdg_pos, hdg_dvd_b⟩, hd_eq⟩

/-! ## 5. Prime-power bound & telescoping smooth-number bound -/

/-- Geometric sum of powers `1 + q + q² + ... + qᵉ`. -/
def geomSum (q : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => geomSum q e + q ^ (e + 1)

theorem geomSum_identity (q e : Nat) (hq : 1 ≤ q) :
    (q - 1) * geomSum q e + 1 = q ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [geomSum, Nat.mul_one, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    omega
  | succ k ih =>
    simp only [geomSum, Nat.mul_add]
    have hstep : (q - 1) * q ^ (k + 1) + q ^ (k + 1) = q ^ (k + 1 + 1) := by
      cases q with
      | zero => omega
      | succ m =>
        rw [Nat.pow_succ (m + 1) (k + 1)]
        simp only [Nat.add_sub_cancel, Nat.mul_succ]
        rw [Nat.mul_comm]
    omega

theorem listSum_map_pow (q e : Nat) :
    listSum ((List.range (e + 1)).map (q ^ ·)) = geomSum q e := by
  induction e with
  | zero => simp [geomSum, listSum]
  | succ k ih =>
    rw [List.range_succ, List.map_append, listSum_append, ih]
    simp [geomSum, listSum]

theorem dvd_prime_pow_iff {q e d : Nat} (hq : IsPrime q) (hd : 0 < d) (h : d ∣ q ^ e) :
    ∃ j ≤ e, d = q ^ j := by
  induction e generalizing d with
  | zero =>
    simp only [Nat.pow_zero] at h
    have hd1 : d = 1 := by
      have := Nat.le_of_dvd (by omega) h
      omega
    exact ⟨0, Nat.le_refl 0, by simp [hd1]⟩
  | succ k ih =>
    by_cases h1 : d = 1
    · exact ⟨0, Nat.zero_le _, by simp [h1]⟩
    · have hq2 : 2 ≤ q := hq.1
      have hd2 : 2 ≤ d := by omega
      have ⟨hp, hpd⟩ := minFactor_prime hd2
      have hpq : minFactor d ∣ q := hp.dvd_pow (Nat.dvd_trans hpd h)
      have hpeq : minFactor d = q := hp.eq_of_dvd hq hpq
      have hqd : q ∣ d := hpeq ▸ hpd
      have hdk : d / q ∣ q ^ k := by
        rcases h with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have hmul : q * (d / q) = d := Nat.mul_div_cancel' hqd
        rw [Nat.pow_succ, Nat.mul_comm (q ^ k) q] at ht
        have h1 : q * q ^ k = q * ((d / q) * t) := by rw [ht, ← Nat.mul_assoc, hmul]
        exact Nat.eq_of_mul_eq_mul_left (by omega) h1
      have hdp : 0 < d / q := Nat.div_pos (Nat.le_of_dvd hd hqd) (by omega)
      have ⟨j, hj, hjeq⟩ := ih hdp hdk
      refine ⟨j + 1, by omega, ?_⟩
      have hmul : q * (d / q) = d := Nat.mul_div_cancel' hqd
      rw [← hmul, hjeq, Nat.pow_succ, Nat.mul_comm]

/-- For any prime `q` and exponent `e`, `(q - 1) * σ(q^e) < q * q^e`. -/
theorem prime_pow_sigma_lt {q : Nat} (hq : IsPrime q) (e : Nat) :
    (q - 1) * sigma (q ^ e) < q * q ^ e := by
  have hq2 : 2 ≤ q := hq.1
  have hpos : 1 ≤ q ^ e := Nat.one_le_pow e q (by omega)
  have hle : sigma (q ^ e) ≤ geomSum q e := by
    rw [← listSum_map_pow]
    apply listSum_le_of_subset (divisors_nodup (q ^ e))
    intro d hd
    have ⟨hd_pos, hd_dvd⟩ := (mem_divisors_iff hpos).mp hd
    have ⟨j, hj, hjeq⟩ := dvd_prime_pow_iff hq hd_pos hd_dvd
    rw [List.mem_map]
    exact ⟨j, List.mem_range.mpr (by omega), hjeq.symm⟩
  have hid := geomSum_identity q e (by omega)
  have hmul : (q - 1) * sigma (q ^ e) ≤ (q - 1) * geomSum q e := Nat.mul_le_mul_left _ hle
  rw [Nat.pow_succ, Nat.mul_comm (q ^ e) q] at hid
  omega

/-- Factor out the highest power of `q` from `k ≥ 1`. -/
theorem extract_prime_pow {q : Nat} (hq : 2 ≤ q) :
    ∀ k : Nat, 1 ≤ k → ∃ e u : Nat, 1 ≤ u ∧ ¬ q ∣ u ∧ k = q ^ e * u := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hd : q ∣ k
    · have hlt : k / q < k := Nat.div_lt_self (by omega) (by omega)
      have hpos : 1 ≤ k / q := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
      have ⟨e, u, hu, hnd, heq⟩ := ih (k / q) hlt hpos
      refine ⟨e + 1, u, hu, hnd, ?_⟩
      have hmul : q * (k / q) = k := Nat.mul_div_cancel' hd
      rw [← hmul, heq, Nat.pow_succ, Nat.mul_comm (q ^ e) q, Nat.mul_assoc]
    · exact ⟨0, k, hk, hd, by simp⟩

/-- **Key Telescoping Smooth-Number Theorem:**
    For every `B ≥ 2` and every `k ≥ 1`, if every prime divisor of `k` is `≤ B`,
    then `σ(k) < B * k`. -/
theorem sigma_lt_of_prime_factors_le :
    ∀ B : Nat, 2 ≤ B → ∀ k : Nat, 1 ≤ k →
      (∀ q : Nat, IsPrime q → q ∣ k → q ≤ B) →
      sigma k < B * k := by
  intro B hB
  induction B with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm
      -- Base case B = 2: only prime ≤ 2 is 2, so k = 2^e
      intro k hk hall
      have ⟨e, u, hu, hnd2, heq⟩ := extract_prime_pow (q := 2) (by omega) k hk
      have hu1 : u = 1 := by
        by_cases h1 : u = 1
        · exact h1
        · have hu2 : 2 ≤ u := by omega
          have ⟨hp, hpu⟩ := minFactor_prime hu2
          have hpk : minFactor u ∣ k := by
            rw [heq]; exact Nat.dvd_trans hpu (Nat.dvd_mul_left u (2 ^ e))
          have hle2 : minFactor u ≤ 2 := hall _ hp hpk
          have hge2 : 2 ≤ minFactor u := hp.1
          have heq2 : minFactor u = 2 := by omega
          rw [heq2] at hpu
          exact False.elim (hnd2 hpu)
      subst hu1
      rw [Nat.mul_one] at heq
      subst heq
      have hp2 : IsPrime 2 := by
        refine ⟨by omega, ?_⟩
        intro d hd
        have hd_le : d ≤ 2 := Nat.le_of_dvd (by omega) hd
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
        omega
      have hlt := prime_pow_sigma_lt hp2 e
      simpa using hlt
    · -- Inductive step m ≥ 2 → m + 1
      have hm2 : 2 ≤ m := by omega
      intro k hk hall
      by_cases hpm : IsPrime (m + 1)
      · -- q = m + 1 is prime: factor k = q^e * u where all prime factors of u are ≤ m
        let q := m + 1
        have ⟨e, u, hu, hndq, heq⟩ := extract_prime_pow (q := q) (by omega) k hk
        have hall_u : ∀ r : Nat, IsPrime r → r ∣ u → r ≤ m := by
          intro r hr hru
          have hrk : r ∣ k := by rw [heq]; exact Nat.dvd_trans hru (Nat.dvd_mul_left u (q ^ e))
          have hrle : r ≤ q := hall r hr hrk
          have hrne : r ≠ q := by intro h; subst h; exact hndq hru
          omega
        have hsu : sigma u < m * u := ih hm2 u hu hall_u
        have hsq : m * sigma (q ^ e) < q * q ^ e := by
          have := prime_pow_sigma_lt hpm e
          simpa [q] using this
        have hpow_pos : 1 ≤ q ^ e := Nat.one_le_pow e q (by omega)
        have hmul_le : sigma k ≤ sigma (q ^ e) * sigma u := by
          rw [heq]; exact sigma_mul_le hpow_pos hu
        have hstep1 : m * sigma k ≤ (m * sigma (q ^ e)) * sigma u := by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left m hmul_le
        have hsu_le : sigma u ≤ m * u := Nat.le_of_lt hsu
        have hsu_pos : 0 < sigma u := by
          have : 1 ≤ sigma u := by
            have h1 : 1 ∈ divisors u := (mem_divisors_iff hu).mpr ⟨by omega, Nat.one_dvd u⟩
            have hle1 : listSum [1] ≤ listSum (divisors u) := by
              apply listSum_le_of_subset (by simp)
              intro x hx; simp at hx; subst hx; exact h1
            simpa [sigma, listSum] using hle1
          omega
        have hstep2 : (m * sigma (q ^ e)) * sigma u < (q * q ^ e) * sigma u :=
          Nat.mul_lt_mul_of_pos_right hsq hsu_pos
        have hstep3 : (q * q ^ e) * sigma u ≤ (q * q ^ e) * (m * u) :=
          Nat.mul_le_mul_left _ hsu_le
        have hstep4 : (q * q ^ e) * (m * u) = m * (q * k) := by
          rw [heq]
          calc (q * q ^ e) * (m * u)
              = m * ((q * q ^ e) * u) := by rw [Nat.mul_left_comm]
            _ = m * (q * (q ^ e * u)) := by rw [Nat.mul_assoc q (q ^ e) u]
        have hlt_m : m * sigma k < m * (q * k) :=
          Nat.lt_of_le_of_lt hstep1 (Nat.lt_of_lt_of_le hstep2 (hstep4 ▸ hstep3))
        exact Nat.lt_of_mul_lt_mul_left hlt_m
      · -- m + 1 is not prime: all prime factors of k are ≤ m
        have hall_m : ∀ r : Nat, IsPrime r → r ∣ k → r ≤ m := by
          intro r hr hrk
          have hrle : r ≤ m + 1 := hall r hr hrk
          have hrne : r ≠ m + 1 := by intro h; subst h; exact hpm hr
          omega
        have hlt_m : sigma k < m * k := ih hm2 k hk hall_m
        have hmk : m * k ≤ (m + 1) * k := Nat.mul_le_mul_right k (by omega)
        exact Nat.lt_of_lt_of_le hlt_m hmk

/-! ## 6. Maximum prime factor & Main Theorem (Gerasimova's Conjecture) -/

/-- Every integer `k ≥ 2` has a largest prime factor `p`:
    `IsPrime p ∧ p ∣ k ∧ ∀ q, IsPrime q → q ∣ k → q ≤ p`. -/
theorem exists_max_prime_factor : ∀ k : Nat, 2 ≤ k →
    ∃ p : Nat, IsPrime p ∧ p ∣ k ∧ ∀ q : Nat, IsPrime q → q ∣ k → q ≤ p := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have ⟨hp, hpk⟩ := minFactor_prime hk
    let p := minFactor k
    by_cases heq : k / p = 1
    · have hkp : k = p := by
        have hmul : p * (k / p) = k := Nat.mul_div_cancel' hpk
        rw [heq, Nat.mul_one] at hmul
        exact hmul.symm
      refine ⟨p, hp, hpk, ?_⟩
      intro q hq hqk
      rw [hkp] at hqk
      have := hq.eq_of_dvd hp hqk
      omega
    · have hp2 : 2 ≤ p := hp.1
      have hdiv_pos : 1 ≤ k / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpk) (by omega)
      have hdiv2 : 2 ≤ k / p := by omega
      have hdiv_lt : k / p < k := Nat.div_lt_self (by omega) (by omega)
      have ⟨r, hr, hrd, hrmax⟩ := ih (k / p) hdiv_lt hdiv2
      have hmul : p * (k / p) = k := Nat.mul_div_cancel' hpk
      have hrk : r ∣ k := by rw [← hmul]; exact Nat.dvd_trans hrd (Nat.dvd_mul_left (k / p) p)
      by_cases hpr : p ≤ r
      · refine ⟨r, hr, hrk, ?_⟩
        intro q hq hqk
        rw [← hmul] at hqk
        rcases hq.dvd_mul hqk with h1 | h2
        · have := hq.eq_of_dvd hp h1; omega
        · exact hrmax q hq h2
      · refine ⟨p, hp, hpk, ?_⟩
        intro q hq hqk
        rw [← hmul] at hqk
        rcases hq.dvd_mul hqk with h1 | h2
        · have := hq.eq_of_dvd hp h1; omega
        · have := hrmax q hq h2; omega

theorem semiprime_distinct_bound {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hne : p ≠ q) :
    (p + 1) * (q + 1) ≤ (p * q) * 2 := by
  have h1 : 2 ≤ (p - 1) * (q - 1) := by
    by_cases hp3 : 3 ≤ p
    · exact Nat.le_trans (by omega : 2 ≤ 2 * 1) (Nat.mul_le_mul (by omega) (by omega))
    · exact Nat.le_trans (by omega : 2 ≤ 1 * 2) (Nat.mul_le_mul (by omega) (by omega))
  have hexp : (p - 1) * (q - 1) + p + q = p * q + 1 := by
    cases p with
    | zero => omega
    | succ a =>
      cases q with
      | zero => omega
      | succ b =>
        simp only [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ]
        omega
  have hprod : (p + 1) * (q + 1) = p * q + p + q + 1 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  omega

/-- **Core Theorem (Composite Upper Bound):**
    For every composite integer `k ≥ 1` (i.e., `Ω(k) ≥ 2`), `σ(k) ≤ k · Ω(k)`. -/
theorem sigma_le_mul_bigOmega_of_composite :
    ∀ m : Nat, 2 ≤ m → ∀ k : Nat, 1 ≤ k → bigOmega k = m → sigma k ≤ k * m := by
  intro m hm
  induction m with
  | zero => omega
  | succ r ih =>
    by_cases hr : r = 1
    · -- Base case m = 2: k = p * q (semiprime)
      subst hr
      intro k hk hbo
      have hne1 : k ≠ 1 := by intro h; subst h; simp [bigOmega_one] at hbo
      have hk2 : 2 ≤ k := by omega
      have ⟨hp, hpk⟩ := minFactor_prime hk2
      generalize hp_def : minFactor k = p at hp hpk
      have hp2 : 2 ≤ p := hp.1
      have hdiv_pos : 1 ≤ k / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpk) (by omega)
      have hmul : p * (k / p) = k := Nat.mul_div_cancel' hpk
      have hbo_mul := bigOmega_prime_mul (k / p) hdiv_pos p hp
      rw [hmul, hbo] at hbo_mul
      have hq_prime : IsPrime (k / p) := (bigOmega_eq_one_iff hdiv_pos).mp (by omega)
      generalize hq_def : k / p = q at hdiv_pos hmul hq_prime
      by_cases hpq : p = q
      · -- k = p^2: σ(p^2) ≤ 1 + p + p^2 ≤ 2 * p^2 since p ≥ 2
        have hsq : k = p ^ 2 := by
          rw [← hmul, ← hpq, Nat.pow_succ, Nat.pow_one]
        have hle : sigma (p ^ 2) ≤ geomSum p 2 := by
          rw [← listSum_map_pow]
          apply listSum_le_of_subset (divisors_nodup (p ^ 2))
          intro d hd
          have hpos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (by omega)
          have ⟨hd_pos, hd_dvd⟩ := (mem_divisors_iff hpos).mp hd
          have ⟨j, hj, hjeq⟩ := dvd_prime_pow_iff hp hd_pos hd_dvd
          rw [List.mem_map]
          exact ⟨j, List.mem_range.mpr (by omega), hjeq.symm⟩
        have hgs : geomSum p 2 = 1 + p + p * p := by
          simp [geomSum, Nat.pow_succ, Nat.pow_zero]
        rw [hsq]
        have hpow2 : p ^ 2 = p * p := by simp [Nat.pow_succ, Nat.pow_zero]
        have hbound : 1 + p + p * p ≤ (p * p) * 2 := by
          have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
          omega
        omega
      · -- p ≠ q: (p + 1)(q + 1) ≤ 2pq
        have hle : sigma k ≤ sigma p * sigma q := by
          rw [← hmul]; exact sigma_mul_le (by omega) hdiv_pos
        rw [sigma_prime hp, sigma_prime hq_prime] at hle
        have hbd := semiprime_distinct_bound hp2 hq_prime.1 hpq
        rw [hmul] at hbd
        exact Nat.le_trans hle hbd
    · -- Inductive step r ≥ 2 → r + 1
      have hr2 : 2 ≤ r := by omega
      intro k hk hbo
      have hne1 : k ≠ 1 := by intro h; subst h; simp [bigOmega_one] at hbo
      have hk2 : 2 ≤ k := by omega
      have ⟨p, hp, hpk, hpmax⟩ := exists_max_prime_factor k hk2
      by_cases hpr : r ≤ p
      · -- Case 1: max prime factor p ≥ r → σ(p * n) ≤ (p + 1) * σ(n) ≤ (p + 1) * r * n ≤ (r + 1) * p * n
        let n := k / p
        have hp2 : 2 ≤ p := hp.1
        have hn_pos : 1 ≤ n := Nat.div_pos (Nat.le_of_dvd (by omega) hpk) (by omega)
        have hmul : p * n = k := Nat.mul_div_cancel' hpk
        have hbo_n : bigOmega n = r := by
          have := bigOmega_prime_mul n hn_pos p hp
          rw [hmul, hbo] at this
          omega
        have hsn : sigma n ≤ n * r := ih hr2 n hn_pos hbo_n
        have hsk : sigma k ≤ sigma p * sigma n := by
          rw [← hmul]; exact sigma_mul_le (by omega) hn_pos
        rw [sigma_prime hp] at hsk
        have h1 : (p + 1) * sigma n ≤ (p + 1) * (n * r) := Nat.mul_le_mul_left _ hsn
        have h2 : (p + 1) * (n * r) ≤ (p * n) * (r + 1) := by
          have hpr_n : r * n ≤ p * n := Nat.mul_le_mul_right n hpr
          calc (p + 1) * (n * r)
              = p * (n * r) + n * r := by rw [Nat.add_mul, Nat.one_mul]
            _ = (p * n) * r + r * n := by rw [Nat.mul_assoc, Nat.mul_comm n r]
            _ ≤ (p * n) * r + p * n := Nat.add_le_add_left hpr_n _
            _ = (p * n) * (r + 1) := by rw [Nat.mul_add, Nat.mul_one]
        rw [hmul] at h2
        exact Nat.le_trans hsk (Nat.le_trans h1 h2)
      · -- Case 2: max prime factor p < r → all prime factors of k are ≤ p, so σ(k) < p * k < (r + 1) * k!
        have hlt : sigma k < p * k := sigma_lt_of_prime_factors_le p hp.1 k hk hpmax
        have hpk_le : p * k ≤ k * (r + 1) := by
          rw [Nat.mul_comm p k]
          exact Nat.mul_le_mul_left k (by omega)
        exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hpk_le)

/-- **Main Theorem (Irina Gerasimova's Conjecture on OEIS A008578, Jun 8 2013):**
    For every positive integer `k ≥ 1`,
    `σ(k) > k · Ω(k)` holds if and only if `k = 1` or `k` is prime. -/
theorem gerasimova_conjecture_A008578 (k : Nat) (hk : 1 ≤ k) :
    sigma k > k * bigOmega k ↔ k = 1 ∨ IsPrime k := by
  constructor
  · intro hgt
    by_cases h0 : bigOmega k = 0
    · exact Or.inl ((bigOmega_eq_zero_iff hk).mp h0)
    · by_cases h1 : bigOmega k = 1
      · exact Or.inr ((bigOmega_eq_one_iff hk).mp h1)
      · exfalso
        have hge2 : 2 ≤ bigOmega k := by omega
        have hle := sigma_le_mul_bigOmega_of_composite (bigOmega k) hge2 k hk rfl
        omega
  · intro h
    rcases h with rfl | hp
    · simp [sigma_one, bigOmega_one]
    · rw [sigma_prime hp, bigOmega_prime hp, Nat.mul_one]
      omega

end OEIS_A008578

-- Verify zero `sorryAx` and zero custom axioms on every main theorem
#print axioms OEIS_A008578.bigOmega_mul
#print axioms OEIS_A008578.sigma_mul_le
#print axioms OEIS_A008578.sigma_lt_of_prime_factors_le
#print axioms OEIS_A008578.sigma_le_mul_bigOmega_of_composite
#print axioms OEIS_A008578.gerasimova_conjecture_A008578
