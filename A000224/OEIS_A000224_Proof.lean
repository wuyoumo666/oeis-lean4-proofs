/-
  OEIS A000224 — Thomas Ordowski's Conjecture (2017)
  Partial Resolution for Infinite Families in Standalone Pure Lean 4.36.0 (Zero Dependencies)

  Sequence A000224: a(n) = number of distinct squares modulo n,
    i.e., |{y in {0, ..., n-1} : exists x < n, x^2 mod n = y}| (with a(0) = 1).

  Ordowski's Conjecture (OEIS A000224):
    For every n > 1,  a(n) * (a(n) - 1) | (n^2 - 1)  <=>  n is an odd prime.

  What this standalone Lean 4 file proves from scratch (zero Mathlib, standard Lean 4 kernel axioms
  [propext, Classical.choice, Quot.sound] only, zero sorryAx, zero Lean.ofReduceBool):
    1. Exact raw definition `a n` matching OEIS A000224 and DeepMind FormalConjectures/OEIS/224.lean.
    2. Complete self-contained proofs of Stangl's theory (1996):
       - CRT multiplicativity: gcd(m, n) = 1 -> a(m * n) = a(m) * a(n)
       - Odd prime formula: a(p) = (p + 1) / 2
       - Odd prime power recurrence: a(p^(k+2)) = ((p - 1) / 2) * p^(k+1) + a(p^k)
       - Closed forms:
           2 * (p + 1) * a(p^(2*m))     = p^(2*m + 1) + p + 2
           2 * (p + 1) * a(p^(2*m + 1)) = p^(2*m + 2) + 2*p + 1
    3. Main Theorems on Ordowski's Conjecture:
       - `ordowski_of_odd_prime`: Every odd prime p satisfies a(p)*(a(p)-1) | (p^2 - 1).
       - `ordowski_not_even`: No even n >= 2 satisfies a(n)*(a(n)-1) | (n^2 - 1).
       - `ordowski_not_prime_pow`: No prime power p^k (k >= 2) satisfies the divisibility.
       - `ordowski_not_semiprime`: No semiprime p * q (p, q arbitrary primes) satisfies the divisibility.
       - `ordowski_not_prime_sq_mul_prime`: No integer p^2 * q (p, q arbitrary primes) satisfies the divisibility.
-/

namespace OEIS_A000224

-- ============================================================
-- Section 1: Basic List Counting & Pigeonhole Bijection Engine
-- ============================================================

theorem nodup_filter {l : List α} (p : α → Bool) (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      exact ih h.2
    · simp only [List.filter_cons, hp, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hmem
      rw [List.mem_filter] at hmem
      exact h.1 hmem.1

theorem nodup_length_le_and_mem [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) →
      l₁.length ≤ l₂.length ∧ (l₁.length = l₂.length → ∀ x ∈ l₂, x ∈ l₁)
  | [], l₂, _, _ => by
    refine ⟨Nat.zero_le _, fun h x hx => ?_⟩
    cases l₂ with
    | nil => contradiction
    | cons _ _ => simp at h
  | a :: t, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (by simp)
    have hperm : l₂.Perm (a :: l₂.erase a) := List.perm_cons_erase ha
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      have hx2 : x ∈ l₂ := hsub x (by simp [hx])
      have hx3 : x ∈ a :: l₂.erase a := hperm.mem_iff.mp hx2
      rcases List.mem_cons.mp hx3 with rfl | hx4
      · exact absurd rfl hne
      · exact hx4
    have ih := nodup_length_le_and_mem t (l₂.erase a) hnd.2 hsub'
    have hlen_l2 : l₂.length = (l₂.erase a).length + 1 := by
      simpa using hperm.length_eq
    refine ⟨by simp only [List.length_cons]; omega, fun heq x hx => ?_⟩
    have hteq : t.length = (l₂.erase a).length := by simp only [List.length_cons] at heq; omega
    have hx' : x ∈ a :: l₂.erase a := hperm.mem_iff.mp hx
    rcases List.mem_cons.mp hx' with rfl | hx4
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem a (ih.2 hteq x hx4)

theorem nodup_length_eq_of_mem_iff [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length := by
  have hle1 := (nodup_length_le_and_mem l₁ l₂ h1 (fun x hx => (hiff x).mp hx)).1
  have hle2 := (nodup_length_le_and_mem l₂ l₁ h2 (fun x hx => (hiff x).mpr hx)).1
  omega

theorem nodup_map_of_injOn [DecidableEq α] [DecidableEq β] (f : α → β) {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    have := hinj y (by simp [hy]) a (by simp) hfy
    subst this
    exact hnd.1 hy

theorem length_eq_of_bijection [DecidableEq α] [DecidableEq β]
    (l₁ : List α) (l₂ : List β) (f : α → β)
    (hnd1 : l₁.Nodup) (hnd2 : l₂.Nodup)
    (hmap : ∀ x ∈ l₁, f x ∈ l₂)
    (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, f x = f y → x = y)
    (hsurj : ∀ y ∈ l₂, ∃ x ∈ l₁, f x = y) :
    l₁.length = l₂.length := by
  have hndm : (l₁.map f).Nodup := nodup_map_of_injOn f hnd1 hinj
  have hiff : ∀ y, y ∈ l₁.map f ↔ y ∈ l₂ := by
    intro y
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hmap x hx
    · exact hsurj y
  have := nodup_length_eq_of_mem_iff hndm hnd2 hiff
  simpa using this

theorem length_filter_split (l : List α) (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [hp] <;> omega

theorem length_flatMap_const (l₁ : List α) (l₂ : List β) (g : α → β → γ) :
    (l₁.flatMap (fun x => l₂.map (g x))).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    simp [List.flatMap_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem nodup_flatMap_pair [DecidableEq α] [DecidableEq β] {l₁ : List α} {l₂ : List β}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) :
    (l₁.flatMap (fun x => l₂.map (fun y => (x, y)))).Nodup := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih h1.2, ?_⟩
    · exact nodup_map_of_injOn (fun y => (a, y)) h2 (fun _ _ _ _ h => (Prod.mk.inj h).2)
    · intro p hp1 p' hp2 heq
      subst heq
      rw [List.mem_map] at hp1
      rw [List.mem_flatMap] at hp2
      rcases hp1 with ⟨y, _, rfl⟩
      rcases hp2 with ⟨x, hx, hmem⟩
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y', _, hpair⟩
      have : x = a := (Prod.mk.inj hpair).1
      subst this
      exact h1.1 hx

-- ============================================================
-- Section 2: Elementary Number Theory (Primes, Coprime, CRT)
-- ============================================================

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem dvd_mul_of_dvd_left {a b c : Nat} (h : a ∣ b) : a ∣ b * c :=
  Nat.dvd_trans h (Nat.dvd_mul_right b c)

theorem dvd_mul_of_dvd_right {a b c : Nat} (h : a ∣ c) : a ∣ b * c :=
  Nat.dvd_trans h (Nat.dvd_mul_left c b)

theorem dvd_of_coprime_mul_left {a b c : Nat} (hg : Nat.gcd a b = 1) (h : a ∣ b * c) : a ∣ c := by
  have h1 : Nat.gcd (a * c) (b * c) = c := by
    rw [Nat.gcd_mul_right, hg, Nat.one_mul]
  rw [← h1]
  exact Nat.dvd_gcd (Nat.dvd_mul_right a c) h

theorem mul_dvd_of_coprime {a b c : Nat} (hg : Nat.gcd a b = 1) (ha : a ∣ c) (hb : b ∣ c) :
    a * b ∣ c := by
  rcases ha with ⟨k, rfl⟩
  have hbk : b ∣ k := dvd_of_coprime_mul_left (by rw [Nat.gcd_comm]; exact hg) hb
  rcases hbk with ⟨m, rfl⟩
  exact ⟨m, by rw [Nat.mul_assoc]⟩

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with hg | hg
  · right; exact dvd_of_coprime_mul_left hg h
  · left; rw [← hg]; exact Nat.gcd_dvd_right p a

theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (h : ¬ p ∣ a) : Nat.gcd p a = 1 := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with hg | hg
  · exact hg
  · exfalso; apply h; rw [← hg]; exact Nat.gcd_dvd_right p a

theorem coprime_pow_left {a b k : Nat} (h : Nat.gcd a b = 1) : Nat.gcd (a ^ k) b = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have hd : ∀ d, d ∣ a ^ k * a → d ∣ b → d = 1 := by
      intro d hd1 hd2
      have hg1 : Nat.gcd d a = 1 := by
        have hgd : Nat.gcd d a ∣ Nat.gcd b a :=
          Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d a) hd2) (Nat.gcd_dvd_right d a)
        rw [Nat.gcd_comm b a, h] at hgd
        exact Nat.eq_one_of_dvd_one hgd
      have hd3 : d ∣ a ^ k := dvd_of_coprime_mul_left hg1 (by rw [Nat.mul_comm]; exact hd1)
      have hd4 : d ∣ Nat.gcd (a ^ k) b := Nat.dvd_gcd hd3 hd2
      rw [ih] at hd4
      exact Nat.eq_one_of_dvd_one hd4
    exact hd (Nat.gcd (a ^ k * a) b) (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

theorem dvd_sub_of_mod_eq {m x y : Nat} (hle : x ≤ y) (h : x % m = y % m) : m ∣ (y - x) := by
  have hx := Nat.div_add_mod x m
  have hy := Nat.div_add_mod y m
  have hq : x / m ≤ y / m := Nat.div_le_div_right hle
  refine ⟨y / m - x / m, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

/-- Chinese Remainder Theorem via finite pigeonhole bijection on `List.range (m * n)`. -/
theorem crt_unique {m n x y : Nat} (hg : Nat.gcd m n = 1)
    (hx : x < m * n) (hy : y < m * n)
    (hm : x % m = y % m) (hn : x % n = y % n) : x = y := by
  by_cases hxy : x ≤ y
  · have hdm : m ∣ (y - x) := dvd_sub_of_mod_eq hxy hm
    have hdn : n ∣ (y - x) := dvd_sub_of_mod_eq hxy hn
    have hdmn : m * n ∣ (y - x) := mul_dvd_of_coprime hg hdm hdn
    rcases hdmn with ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k =>
      have : m * n ≤ y - x := by rw [hk]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      omega
  · have hyx : y ≤ x := by omega
    have hdm : m ∣ (x - y) := dvd_sub_of_mod_eq hyx hm.symm
    have hdn : n ∣ (x - y) := dvd_sub_of_mod_eq hyx hn.symm
    have hdmn : m * n ∣ (x - y) := mul_dvd_of_coprime hg hdm hdn
    rcases hdmn with ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k =>
      have : m * n ≤ x - y := by rw [hk]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      omega

theorem crt_exists {m n r s : Nat} (hg : Nat.gcd m n = 1) (hr : r < m) (hs : s < n) :
    ∃ x < m * n, x % m = r ∧ x % n = s := by
  let L₁ := (List.range (m * n)).map (fun x => (x % m, x % n))
  let L₂ := (List.range m).flatMap (fun u => (List.range n).map (fun v => (u, v)))
  have hnd1 : L₁.Nodup := by
    apply nodup_map_of_injOn _ List.nodup_range
    intro x hx y hy hpair
    rw [List.mem_range] at hx hy
    exact crt_unique hg hx hy (Prod.mk.inj hpair).1 (Prod.mk.inj hpair).2
  have hsub : ∀ p ∈ L₁, p ∈ L₂ := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨x, _, rfl⟩
    rw [List.mem_flatMap]
    refine ⟨x % m, List.mem_range.mpr (Nat.mod_lt x (by omega)), ?_⟩
    rw [List.mem_map]
    exact ⟨x % n, List.mem_range.mpr (Nat.mod_lt x (by omega)), rfl⟩
  have hlen : L₁.length = L₂.length := by
    dsimp only [L₁, L₂]
    rw [List.length_map, List.length_range, length_flatMap_const, List.length_range, List.length_range]
  have hmem2 : (r, s) ∈ L₂ := by
    rw [List.mem_flatMap]
    refine ⟨r, List.mem_range.mpr hr, ?_⟩
    rw [List.mem_map]
    exact ⟨s, List.mem_range.mpr hs, rfl⟩
  have hmem1 : (r, s) ∈ L₁ := (nodup_length_le_and_mem L₁ L₂ hnd1 hsub).2 hlen (r, s) hmem2
  rw [List.mem_map] at hmem1
  rcases hmem1 with ⟨x, hx, hpair⟩
  exact ⟨x, List.mem_range.mp hx, (Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2⟩

-- ============================================================
-- Section 3: Exact Definition of OEIS A000224
-- ============================================================

def isSqModBool (n y : Nat) : Bool :=
  (List.range n).any (fun x => (x * x) % n == y)

theorem isSqModBool_eq_true (n y : Nat) :
    isSqModBool n y = true ↔ ∃ x < n, (x * x) % n = y := by
  simp [isSqModBool, List.any_eq_true, List.mem_range]

/-- OEIS A000224: number of distinct squares modulo `n` (with `a 0 = 1`).
    Directly counts `{y ∈ {0, ..., n-1} | ∃ x < n, x^2 mod n = y}`. -/
def a (n : Nat) : Nat :=
  if n = 0 then 1
  else ((List.range n).filter (isSqModBool n)).length

theorem a_eq_filter_length {n : Nat} (hn : 0 < n) :
    a n = ((List.range n).filter (isSqModBool n)).length := by
  have hne : n ≠ 0 := by omega
  simp only [a, hne, ↓reduceIte]

-- Sanity checks on initial terms of OEIS A000224
theorem a_0 : a 0 = 1 := by decide
theorem a_1 : a 1 = 1 := by decide
theorem a_2 : a 2 = 2 := by decide
theorem a_3 : a 3 = 2 := by decide
theorem a_4 : a 4 = 2 := by decide
theorem a_5 : a 5 = 3 := by decide
theorem a_9 : a 9 = 4 := by decide
theorem a_21 : a 21 = 8 := by decide
theorem a_27 : a 27 = 11 := by decide

-- ============================================================
-- Section 4: Stangl's Theory (CRT Multiplicativity & Prime Powers)
-- ============================================================

theorem sq_mod_eq_of_mod_eq {m x y : Nat} (h : x % m = y % m) :
    (x * x) % m = (y * y) % m := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

theorem mod_mul_left_mod (x m n : Nat) : (x % (m * n)) % m = x % m :=
  Nat.mod_mul_right_mod x m n

theorem mod_mul_right_mod (x m n : Nat) : (x % (m * n)) % n = x % n :=
  Nat.mod_mul_left_mod x m n

/-- CRT Multiplicativity of A000224: `gcd m n = 1 -> a (m * n) = a m * a n`. -/
theorem a_mul_coprime {m n : Nat} (hm : 0 < m) (hn : 0 < n) (hg : Nat.gcd m n = 1) :
    a (m * n) = a m * a n := by
  rw [a_eq_filter_length (Nat.mul_pos hm hn), a_eq_filter_length hm, a_eq_filter_length hn]
  let S_mn := (List.range (m * n)).filter (isSqModBool (m * n))
  let S_m := (List.range m).filter (isSqModBool m)
  let S_n := (List.range n).filter (isSqModBool n)
  let P := S_m.flatMap (fun u => S_n.map (fun v => (u, v)))
  have hlenP : P.length = S_m.length * S_n.length := length_flatMap_const S_m S_n Prod.mk
  rw [← hlenP]
  apply length_eq_of_bijection S_mn P (fun z => (z % m, z % n))
  · exact nodup_filter _ List.nodup_range
  · exact nodup_flatMap_pair (nodup_filter _ List.nodup_range) (nodup_filter _ List.nodup_range)
  · intro z hz
    simp only [S_mn, List.mem_filter, List.mem_range, isSqModBool_eq_true] at hz
    rcases hz with ⟨_, x, _, rfl⟩
    rw [List.mem_flatMap]
    refine ⟨((x * x) % (m * n)) % m, ?_, ?_⟩
    · simp only [S_m, List.mem_filter, List.mem_range, isSqModBool_eq_true]
      refine ⟨Nat.mod_lt _ hm, x % m, Nat.mod_lt _ hm, ?_⟩
      rw [mod_mul_left_mod, ← Nat.mul_mod]
    · rw [List.mem_map]
      refine ⟨((x * x) % (m * n)) % n, ?_, rfl⟩
      simp only [S_n, List.mem_filter, List.mem_range, isSqModBool_eq_true]
      refine ⟨Nat.mod_lt _ hn, x % n, Nat.mod_lt _ hn, ?_⟩
      rw [mod_mul_right_mod, ← Nat.mul_mod]
  · intro x hx y hy hpair
    simp only [S_mn, List.mem_filter, List.mem_range] at hx hy
    exact crt_unique hg hx.1 hy.1 (Prod.mk.inj hpair).1 (Prod.mk.inj hpair).2
  · intro pair hpair
    rw [List.mem_flatMap] at hpair
    rcases hpair with ⟨u, hu, hmem⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨v, hv, rfl⟩
    simp only [S_m, List.mem_filter, List.mem_range, isSqModBool_eq_true] at hu
    simp only [S_n, List.mem_filter, List.mem_range, isSqModBool_eq_true] at hv
    rcases hu with ⟨hum, xu, _, hxu⟩
    rcases hv with ⟨hvn, xv, _, hxv⟩
    rcases crt_exists hg hum hvn with ⟨z, hzlt, hzm, hzn⟩
    rcases crt_exists hg (Nat.mod_lt xu hm) (Nat.mod_lt xv hn) with ⟨x, hxlt, hxm, hxn⟩
    refine ⟨z, ?_, Prod.ext hzm hzn⟩
    simp only [S_mn, List.mem_filter, List.mem_range, isSqModBool_eq_true]
    refine ⟨hzlt, x, hxlt, ?_⟩
    apply crt_unique hg (Nat.mod_lt _ (Nat.mul_pos hm hn)) hzlt
    · rw [mod_mul_left_mod, sq_mod_eq_of_mod_eq hxm, hxu, hzm]
    · rw [mod_mul_right_mod, sq_mod_eq_of_mod_eq hxn, hxv, hzn]

/-- Key helper for odd prime powers: `x^2 ≡ y^2 (mod p^m)` for units `x, y < p^m` implies `x = y ∨ x + y = p^m`. -/
theorem odd_prime_pow_sq_eq {p m x y : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hm : 1 ≤ m)
    (hx : x < p ^ m) (hy : y < p ^ m) (hnx : ¬ p ∣ x)
    (hsq : (x * x) % (p ^ m) = (y * y) % (p ^ m)) :
    x = y ∨ x + y = p ^ m := by
  have hdvd_diff : ∀ a b, a ≤ b → a < p ^ m → b < p ^ m → ¬ p ∣ a →
      (a * a) % (p ^ m) = (b * b) % (p ^ m) → a = b ∨ a + b = p ^ m := by
    intro a b hab ha hb hna hsq'
    have h1 : p ^ m ∣ (b * b - a * a) := dvd_sub_of_mod_eq (Nat.mul_le_mul hab hab) hsq'
    have hfac : b * b - a * a = (b - a) * (b + a) := by
      have : b * b = (b - a) * (b + a) + a * a := by
        rw [Nat.mul_add, Nat.sub_mul, Nat.sub_mul]
        have hba : a * b ≤ b * b := Nat.mul_le_mul_right b hab
        have haa : a * a ≤ a * b := Nat.mul_le_mul_left a hab
        have hba' : a * b = b * a := Nat.mul_comm a b
        omega
      omega
    rw [hfac] at h1
    by_cases hpd : p ∣ (b - a)
    · have hnp : ¬ p ∣ (b + a) := by
        intro hps
        have h2a : p ∣ (b + a) - (b - a) := Nat.dvd_sub hps hpd
        have heq : (b + a) - (b - a) = 2 * a := by omega
        rw [heq] at h2a
        rcases prime_dvd_mul hp h2a with h2 | ha'
        · have : p ≤ 2 := Nat.le_of_dvd (by decide) h2
          have := hp.1
          omega
        · exact hna ha'
      have hcop : Nat.gcd (p ^ m) (b + a) = 1 :=
        coprime_pow_left (prime_coprime_of_not_dvd hp hnp)
      have hdiv : p ^ m ∣ (b - a) :=
        dvd_of_coprime_mul_left hcop (by rw [Nat.mul_comm]; exact h1)
      rcases hdiv with ⟨k, hk⟩
      cases k with
      | zero => left; omega
      | succ k =>
        have : p ^ m ≤ b - a := by rw [hk]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        omega
    · have hcop : Nat.gcd (p ^ m) (b - a) = 1 :=
        coprime_pow_left (prime_coprime_of_not_dvd hp hpd)
      have hdiv : p ^ m ∣ (b + a) := dvd_of_coprime_mul_left hcop h1
      rcases hdiv with ⟨k, hk⟩
      cases k with
      | zero =>
        have : a = 0 := by omega
        subst this
        exact absurd (Nat.dvd_zero p) hna
      | succ k =>
        cases k with
        | zero => right; omega
        | succ k =>
          have : 2 * p ^ m ≤ b + a := by
            rw [hk]
            have : 2 ≤ k + 2 := by omega
            have := Nat.mul_le_mul_left (p ^ m) this
            rw [Nat.mul_comm] at this
            exact this
          omega
  by_cases hxy : x ≤ y
  · exact hdvd_diff x y hxy hx hy hnx hsq
  · have hny : ¬ p ∣ y := by
      intro hpy
      have hpx2 : p ∣ x * x := by
        have hpm : p ∣ p ^ m := by
          cases m with
          | zero => omega
          | succ m' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _
        have hpy2 : p ∣ y * y := dvd_mul_of_dvd_left hpy
        have hmod : (y * y) % p = 0 := Nat.mod_eq_zero_of_dvd hpy2
        have hmodx : (x * x) % p = (y * y) % p := by
          have h1 := Nat.mod_mod_of_dvd (x * x) hpm
          have h2 := Nat.mod_mod_of_dvd (y * y) hpm
          rw [← h1, hsq, h2]
        exact Nat.dvd_of_mod_eq_zero (hmodx.trans hmod)
      rcases prime_dvd_mul hp hpx2 with h1 | h2 <;> exact hnx ‹_›
    rcases hdvd_diff y x (by omega) hy hx hny hsq.symm with h | h
    · left; exact h.symm
    · right; omega

theorem odd_pow_odd {p m : Nat} (hodd : p % 2 = 1) : (p ^ m) % 2 = 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hodd]

theorem neg_sq_mod {M x : Nat} (hx : x ≤ M) :
    ((M - x) * (M - x)) % M = (x * x) % M := by
  have h1 : (M - x) * (M - x) + M * (2 * x) = M * M + x * x := by
    have hM : M = (M - x) + x := by omega
    have hMM : M * M = (M - x) * (M - x) + 2 * ((M - x) * x) + x * x := by
      conv => lhs; rw [hM]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : x * (M - x) = (M - x) * x := Nat.mul_comm _ _
      omega
    have hMx : M * (2 * x) = 2 * ((M - x) * x) + 2 * (x * x) := by
      conv => lhs; rw [hM]
      rw [Nat.add_mul, ← Nat.mul_assoc, Nat.mul_comm (M - x) 2, Nat.mul_assoc 2,
          ← Nat.mul_assoc x 2 x, Nat.mul_comm x 2, Nat.mul_assoc 2]
    omega
  have h2 : ((M - x) * (M - x) + M * (2 * x)) % M = (M * M + x * x) % M := by
    rw [h1]
  rw [Nat.add_mul_mod_self_left, Nat.mul_add_mod_self_left] at h2
  exact h2

/-- Count of units in `{0 .. p^m - 1}` is `(p - 1) * p^(m - 1)`. -/
theorem count_units_prime_pow {p m : Nat} (hp : IsPrime p) (hm : 1 ≤ m) :
    ((List.range (p ^ m)).filter (fun x => decide (x % p != 0))).length =
      (p - 1) * p ^ (m - 1) := by
  have hpm : p ^ m = p * p ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ m' => simp [Nat.pow_succ, Nat.mul_comm]
  have hsplit := length_filter_split (List.range (p ^ m)) (fun x => decide (x % p != 0))
  rw [List.length_range] at hsplit
  have hmult : ((List.range (p ^ m)).filter (fun x => !decide (x % p != 0))).length = p ^ (m - 1) := by
    symm
    have := length_eq_of_bijection (List.range (p ^ (m - 1)))
      ((List.range (p ^ m)).filter (fun x => !decide (x % p != 0)))
      (fun t => p * t)
      List.nodup_range (nodup_filter _ List.nodup_range)
      (by
        intro t ht
        rw [List.mem_range] at ht
        rw [List.mem_filter, List.mem_range]
        refine ⟨?_, by simp [Nat.mul_mod_right]⟩
        rw [hpm]
        exact Nat.mul_lt_mul_of_pos_left ht (by have := hp.1; omega))
      (by
        intro x _ y _ hxy
        exact Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) hxy)
      (by
        intro y hy
        rw [List.mem_filter, List.mem_range] at hy
        have hmod0 : y % p = 0 := by simpa using hy.2
        refine ⟨y / p, List.mem_range.mpr ?_, ?_⟩
        · have hlt : p * (y / p) < p * p ^ (m - 1) := by
            have := Nat.div_add_mod y p
            rw [hmod0, Nat.add_zero] at this
            rw [this, ← hpm]; exact hy.1
          exact Nat.lt_of_mul_lt_mul_left hlt
        · have := Nat.div_add_mod y p
          omega)
    simpa using this
  have hsub : (p - 1) * p ^ (m - 1) + p ^ (m - 1) = p ^ m := by
    rw [Nat.sub_mul, Nat.one_mul, ← hpm]
    have : p ^ (m - 1) ≤ p ^ m := by
      rw [hpm]
      exact Nat.le_mul_of_pos_left _ (by have := hp.1; omega)
    omega
  omega

/-- Number of unit squares modulo `p^m` (for odd prime `p`, `m ≥ 1`) equals `((p - 1) / 2) * p^(m - 1)`. -/
theorem count_unit_squares_prime_pow {p m : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hm : 1 ≤ m) :
    ((List.range (p ^ m)).filter (fun y => isSqModBool (p ^ m) y && decide (y % p != 0))).length =
      ((p - 1) / 2) * p ^ (m - 1) := by
  let M := p ^ m
  have hModd : M % 2 = 1 := odd_pow_odd hodd
  have hMpos : 0 < M := Nat.pow_pos (by have := hp.1; omega)
  let H := M / 2
  have h2H : M = 2 * H + 1 := by omega
  let U_lo := (List.range (H + 1)).filter (fun x => decide (x % p != 0))
  let U_hi := (List.range M).filter (fun x => decide (x % p != 0) && decide (H < x))
  let U_all := (List.range M).filter (fun x => decide (x % p != 0))
  let Sq_u := (List.range M).filter (fun y => isSqModBool M y && decide (y % p != 0))
  have hpm : p ∣ M := by
    cases m with
    | zero => omega
    | succ m' => dsimp only [M]; rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _
  -- Step 1: 2 * U_lo.length = U_all.length via x <-> M - x
  have hlo_eq_hi : U_lo.length = U_hi.length := by
    apply length_eq_of_bijection U_lo U_hi (fun x => M - x)
    · exact nodup_filter _ List.nodup_range
    · exact nodup_filter _ List.nodup_range
    · intro x hx
      simp only [U_lo, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq, decide_eq_true_eq] at hx
      simp only [U_hi, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
      have hxpos : 0 < x := by
        by_cases h0 : x = 0
        · subst h0; simp at hx
        · omega
      refine ⟨by omega, ?_, by omega⟩
      intro hdiv
      have hd1 : p ∣ M - x := Nat.dvd_of_mod_eq_zero hdiv
      have hd2 : p ∣ M - (M - x) := Nat.dvd_sub hpm hd1
      have : M - (M - x) = x := by omega
      rw [this] at hd2
      exact hx.2 (Nat.mod_eq_zero_of_dvd hd2)
    · intro x hx y hy hxy
      simp only [U_lo, List.mem_filter, List.mem_range] at hx hy
      omega
    · intro y hy
      simp only [U_hi, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hy
      refine ⟨M - y, ?_, by omega⟩
      simp only [U_lo, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      intro hdiv
      have hd1 : p ∣ M - y := Nat.dvd_of_mod_eq_zero hdiv
      have hd2 : p ∣ M - (M - y) := Nat.dvd_sub hpm hd1
      have : M - (M - y) = y := by omega
      rw [this] at hd2
      exact hy.2.1 (Nat.mod_eq_zero_of_dvd hd2)
  have hall_split : U_all.length = U_lo.length + U_hi.length := by
    have hsp := length_filter_split U_all (fun x => decide (H < x))
    have h1 : (U_all.filter (fun x => decide (H < x))).length = U_hi.length := by
      apply nodup_length_eq_of_mem_iff
      · exact nodup_filter _ (nodup_filter _ List.nodup_range)
      · exact nodup_filter _ List.nodup_range
      · intro x; simp [U_all, U_hi, Bool.and_eq_true, And.comm]
    have h2 : (U_all.filter (fun x => !decide (H < x))).length = U_lo.length := by
      apply nodup_length_eq_of_mem_iff
      · exact nodup_filter _ (nodup_filter _ List.nodup_range)
      · exact nodup_filter _ List.nodup_range
      · intro x
        simp only [U_all, U_lo, List.mem_filter, List.mem_range, Bool.not_eq_true',
          decide_eq_false_iff_not, Nat.not_lt]
        constructor
        · rintro ⟨⟨_, hx2⟩, hx3⟩; exact ⟨by omega, hx2⟩
        · rintro ⟨hx1, hx2⟩; exact ⟨⟨by omega, hx2⟩, by omega⟩
    omega
  have hUlo_len : U_lo.length = ((p - 1) / 2) * p ^ (m - 1) := by
    have hall := count_units_prime_pow hp hm
    have heven : 2 * ((p - 1) / 2) = p - 1 := by omega
    have h2u : 2 * U_lo.length = (p - 1) * p ^ (m - 1) := by
      change U_all.length = (p - 1) * p ^ (m - 1) at hall
      omega
    have h2u' : 2 * U_lo.length = 2 * (((p - 1) / 2) * p ^ (m - 1)) := by
      rw [h2u, ← Nat.mul_assoc, heven]
    omega
  -- Step 2: Bijection U_lo -> Sq_u via x ↦ (x * x) % M
  rw [← hUlo_len]
  symm
  apply length_eq_of_bijection U_lo Sq_u (fun x => (x * x) % M)
  · exact nodup_filter _ List.nodup_range
  · exact nodup_filter _ List.nodup_range
  · intro x hx
    simp only [U_lo, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq, decide_eq_true_eq] at hx
    simp only [Sq_u, List.mem_filter, List.mem_range, Bool.and_eq_true, isSqModBool_eq_true,
      bne_iff_ne, ne_eq, decide_eq_true_eq]
    refine ⟨Nat.mod_lt _ hMpos, ⟨x, by omega, rfl⟩, ?_⟩
    intro hdiv
    have hmodp : (x * x) % p = 0 := by
      rw [← Nat.mod_mod_of_dvd (x * x) hpm, hdiv]
    rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero hmodp) with h1 | h2 <;>
      exact hx.2 (Nat.mod_eq_zero_of_dvd ‹_›)
  · intro x hx y hy hsq
    simp only [U_lo, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq, decide_eq_true_eq] at hx hy
    have hnx : ¬ p ∣ x := fun hd => hx.2 (Nat.mod_eq_zero_of_dvd hd)
    rcases odd_prime_pow_sq_eq hp hodd hm (by omega) (by omega) hnx hsq with h | h
    · exact h
    · omega
  · intro y hy
    simp only [Sq_u, List.mem_filter, List.mem_range, Bool.and_eq_true, isSqModBool_eq_true,
      bne_iff_ne, ne_eq, decide_eq_true_eq] at hy
    rcases hy with ⟨_, ⟨z, hzlt, rfl⟩, hndiv⟩
    have hznd : z % p ≠ 0 := by
      intro hz0
      have hzp : p ∣ z := Nat.dvd_of_mod_eq_zero hz0
      have hz2p : p ∣ z * z := dvd_mul_of_dvd_left hzp
      have : ((z * z) % M) % p = 0 := by
        rw [Nat.mod_mod_of_dvd (z * z) hpm]
        exact Nat.mod_eq_zero_of_dvd hz2p
      exact hndiv this
    by_cases hle : z ≤ H
    · refine ⟨z, ?_, rfl⟩
      simp only [U_lo, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact ⟨by omega, hznd⟩
    · refine ⟨M - z, ?_, neg_sq_mod (by omega)⟩
      simp only [U_lo, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      intro hdiv
      have hd1 : p ∣ M - z := Nat.dvd_of_mod_eq_zero hdiv
      have hd2 : p ∣ M - (M - z) := Nat.dvd_sub hpm hd1
      have : M - (M - z) = z := by omega
      rw [this] at hd2
      exact hznd (Nat.mod_eq_zero_of_dvd hd2)

/-- Formula for odd prime `p`: `a p = (p + 1) / 2`. -/
theorem a_odd_prime {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    a p = (p + 1) / 2 := by
  have hppos : 0 < p := by have := hp.1; omega
  rw [a_eq_filter_length hppos]
  let S := (List.range p).filter (isSqModBool p)
  have hsp : S.length = (S.filter (fun y => decide (y % p != 0))).length +
      (S.filter (fun y => !decide (y % p != 0))).length :=
    length_filter_split S (fun y => decide (y % p != 0))
  have hunit : (S.filter (fun y => decide (y % p != 0))).length = (p - 1) / 2 := by
    have h1 := count_unit_squares_prime_pow (m := 1) hp hodd (by decide)
    simp only [Nat.pow_one, Nat.sub_self, Nat.pow_zero, Nat.mul_one] at h1
    rw [← h1]
    apply nodup_length_eq_of_mem_iff
    · exact nodup_filter _ (nodup_filter _ List.nodup_range)
    · exact nodup_filter _ List.nodup_range
    · intro y; simp [S, Bool.and_eq_true, And.comm]
  have hzero : (S.filter (fun y => !decide (y % p != 0))).length = 1 := by
    have hlen : (S.filter (fun y => !decide (y % p != 0))).length = ([0] : List Nat).length := by
      apply nodup_length_eq_of_mem_iff
      · exact nodup_filter _ (nodup_filter _ List.nodup_range)
      · simp
      · intro y
        simp only [S, List.mem_filter, List.mem_range, Bool.not_eq_true', bne_iff_ne,
          decide_eq_false_iff_not, Decidable.not_not, isSqModBool_eq_true, List.mem_singleton]
        constructor
        · rintro ⟨⟨hylt, _⟩, hy0⟩
          rw [Nat.mod_eq_of_lt hylt] at hy0
          exact hy0
        · rintro rfl
          exact ⟨⟨hppos, ⟨0, hppos, by simp⟩⟩, by simp⟩
    simpa using hlen
  have := hp.1
  change S.length = (p + 1) / 2
  omega

/-- Stangl's 2-step recurrence for odd prime powers: `a (p^(k+2)) = ((p - 1) / 2) * p^(k+1) + a (p^k)`. -/
theorem a_odd_prime_pow_step {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (k : Nat) :
    a (p ^ (k + 2)) = ((p - 1) / 2) * p ^ (k + 1) + a (p ^ k) := by
  have hppos : 0 < p := by have := hp.1; omega
  have hpkpos : 0 < p ^ k := Nat.pow_pos hppos
  have hpk2pos : 0 < p ^ (k + 2) := Nat.pow_pos hppos
  have hp2pos : 0 < p * p := Nat.mul_pos hppos hppos
  have hpk2_eq : p ^ (k + 2) = (p * p) * p ^ k := by
    rw [Nat.pow_succ, Nat.pow_succ]
    rw [Nat.mul_assoc, Nat.mul_comm (p ^ k) (p * p)]
  rw [a_eq_filter_length hpk2pos, a_eq_filter_length hpkpos]
  let S := (List.range (p ^ (k + 2))).filter (isSqModBool (p ^ (k + 2)))
  have hsp : S.length = (S.filter (fun y => decide (y % p != 0))).length +
      (S.filter (fun y => !decide (y % p != 0))).length :=
    length_filter_split S (fun y => decide (y % p != 0))
  have hunit : (S.filter (fun y => decide (y % p != 0))).length = ((p - 1) / 2) * p ^ (k + 1) := by
    have h1 := count_unit_squares_prime_pow (m := k + 2) hp hodd (by omega)
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub] at h1
    rw [← h1]
    apply nodup_length_eq_of_mem_iff
    · exact nodup_filter _ (nodup_filter _ List.nodup_range)
    · exact nodup_filter _ List.nodup_range
    · intro y; simp [S, Bool.and_eq_true, And.comm]
  have hnonunit : (S.filter (fun y => !decide (y % p != 0))).length =
      ((List.range (p ^ k)).filter (isSqModBool (p ^ k))).length := by
    symm
    apply length_eq_of_bijection
      ((List.range (p ^ k)).filter (isSqModBool (p ^ k)))
      (S.filter (fun y => !decide (y % p != 0)))
      (fun w => (p * p) * w)
      (nodup_filter _ List.nodup_range)
      (nodup_filter _ (nodup_filter _ List.nodup_range))
    · intro w hw
      simp only [List.mem_filter, List.mem_range, isSqModBool_eq_true] at hw
      rcases hw with ⟨hwlt, t, htlt, rfl⟩
      simp only [S, List.mem_filter, List.mem_range, Bool.not_eq_true', bne_iff_ne,
        decide_eq_false_iff_not, Decidable.not_not, isSqModBool_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hpk2_eq]; exact Nat.mul_lt_mul_of_pos_left hwlt hp2pos
      · refine ⟨p * t, ?_, ?_⟩
        · have h1 : p * t < p * p ^ k := Nat.mul_lt_mul_of_pos_left htlt hppos
          have h2 : p * p ^ k < p * (p * p ^ k) := by
            have := hp.1
            have : 1 * (p * p ^ k) < p * (p * p ^ k) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hppos hpkpos)
            simpa using this
          rw [hpk2_eq, Nat.mul_assoc]; omega
        · have heq1 : (p * t) * (p * t) = (p * p) * (t * t) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm t p t, ← Nat.mul_assoc]
          rw [heq1, hpk2_eq, Nat.mul_mod_mul_left]
      · rw [Nat.mul_assoc, Nat.mul_mod_right]
    · intro w₁ _ w₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hp2pos h
    · intro y hy
      simp only [S, List.mem_filter, List.mem_range, Bool.not_eq_true', bne_iff_ne,
        decide_eq_false_iff_not, Decidable.not_not, isSqModBool_eq_true] at hy
      rcases hy with ⟨⟨_, ⟨x, _, rfl⟩⟩, hy0⟩
      have hp_dvd_pk2 : p ∣ p ^ (k + 2) := by
        rw [Nat.pow_succ]; exact Nat.dvd_mul_left p _
      have hx2_mod : (x * x) % p = 0 := by
        rw [← Nat.mod_mod_of_dvd (x * x) hp_dvd_pk2, hy0]
      have hpx : p ∣ x := by
        rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero hx2_mod) with h | h <;> exact h
      rcases hpx with ⟨t, rfl⟩
      have heq1 : (p * t) * (p * t) = (p * p) * (t * t) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm t p t, ← Nat.mul_assoc]
      refine ⟨(t * t) % (p ^ k), ?_, ?_⟩
      · simp only [List.mem_filter, List.mem_range, isSqModBool_eq_true]
        refine ⟨Nat.mod_lt _ hpkpos, t % (p ^ k), Nat.mod_lt _ hpkpos, ?_⟩
        rw [← Nat.mul_mod]
      · rw [heq1, hpk2_eq, Nat.mul_mod_mul_left]
  change S.length = ((p - 1) / 2) * p ^ (k + 1) + ((List.range (p ^ k)).filter (isSqModBool (p ^ k))).length
  omega

/-- Closed form for even odd-prime powers: `2 * (p + 1) * a (p ^ (2 * m)) = p ^ (2 * m + 1) + p + 2`. -/
theorem a_odd_prime_pow_even {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (m : Nat) :
    2 * (p + 1) * a (p ^ (2 * m)) = p ^ (2 * m + 1) + p + 2 := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.zero_add, Nat.pow_one, a_1]
    omega
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, a_odd_prime_pow_step hp hodd (2 * m)]
    have heven : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hmul : 2 * (p + 1) * (((p - 1) / 2) * p ^ (2 * m + 1)) = (p * p - 1) * p ^ (2 * m + 1) := by
      have h1 : 2 * (p + 1) * (((p - 1) / 2) * p ^ (2 * m + 1)) =
          ((p + 1) * (2 * ((p - 1) / 2))) * p ^ (2 * m + 1) := by
        rw [Nat.mul_comm 2 (p + 1), Nat.mul_assoc (p + 1) 2, ← Nat.mul_assoc 2 ((p - 1) / 2),
            ← Nat.mul_assoc (p + 1)]
      rw [h1, heven]
      have hp1 : 1 ≤ p := by have := hp.1; omega
      have hdiff : (p + 1) * (p - 1) = p * p - 1 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_one]
        have : p ≤ p * p := Nat.le_mul_of_pos_right p hp1
        omega
      rw [hdiff]
    rw [Nat.mul_add, hmul, ih]
    have hpow : p ^ (2 * m + 3) = p * p * p ^ (2 * m + 1) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (p ^ (2 * m + 1)) (p * p)]
    have hle : p ^ (2 * m + 1) ≤ p * p * p ^ (2 * m + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by have := hp.1; omega) (by have := hp.1; omega))
    have hsub : (p * p - 1) * p ^ (2 * m + 1) = p ^ (2 * m + 3) - p ^ (2 * m + 1) := by
      rw [Nat.sub_mul, Nat.one_mul, hpow]
    have h2m3 : 2 * m + 2 + 1 = 2 * m + 3 := by omega
    rw [hsub, h2m3]
    omega

/-- Closed form for odd odd-prime powers: `2 * (p + 1) * a (p ^ (2 * m + 1)) = p ^ (2 * m + 2) + 2 * p + 1`. -/
theorem a_odd_prime_pow_odd {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (m : Nat) :
    2 * (p + 1) * a (p ^ (2 * m + 1)) = p ^ (2 * m + 2) + 2 * p + 1 := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_one, a_odd_prime hp hodd]
    have h2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    have h1 : 2 * (p + 1) * ((p + 1) / 2) = (p + 1) * (2 * ((p + 1) / 2)) := by
      rw [Nat.mul_comm 2 (p + 1), Nat.mul_assoc]
    rw [h1, h2, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  | succ m ih =>
    have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h2, a_odd_prime_pow_step hp hodd (2 * m + 1)]
    have heven : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hmul : 2 * (p + 1) * (((p - 1) / 2) * p ^ (2 * m + 2)) = (p * p - 1) * p ^ (2 * m + 2) := by
      have h1 : 2 * (p + 1) * (((p - 1) / 2) * p ^ (2 * m + 2)) =
          ((p + 1) * (2 * ((p - 1) / 2))) * p ^ (2 * m + 2) := by
        rw [Nat.mul_comm 2 (p + 1), Nat.mul_assoc (p + 1) 2, ← Nat.mul_assoc 2 ((p - 1) / 2),
            ← Nat.mul_assoc (p + 1)]
      rw [h1, heven]
      have hp1 : 1 ≤ p := by have := hp.1; omega
      have hdiff : (p + 1) * (p - 1) = p * p - 1 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_one]
        have : p ≤ p * p := Nat.le_mul_of_pos_right p hp1
        omega
      rw [hdiff]
    rw [Nat.mul_add, hmul, ih]
    have hpow : p ^ (2 * m + 4) = p * p * p ^ (2 * m + 2) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (p ^ (2 * m + 2)) (p * p)]
    have hle : p ^ (2 * m + 2) ≤ p * p * p ^ (2 * m + 2) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by have := hp.1; omega) (by have := hp.1; omega))
    have hsub : (p * p - 1) * p ^ (2 * m + 2) = p ^ (2 * m + 4) - p ^ (2 * m + 2) := by
      rw [Nat.sub_mul, Nat.one_mul, hpow]
    have h2m4 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    rw [hsub, h2m4]
    omega

-- ============================================================
-- Section 5: Theorems 1, 2, 3 (Primes, Evens, All Prime Powers)
-- ============================================================

theorem a_ge_two {n : Nat} (hn : 2 ≤ n) : 2 ≤ a n := by
  rw [a_eq_filter_length (by omega)]
  have h0 : 0 ∈ (List.range n).filter (isSqModBool n) := by
    rw [List.mem_filter, List.mem_range, isSqModBool_eq_true]
    exact ⟨by omega, 0, by omega, by simp⟩
  have h1 : 1 ∈ (List.range n).filter (isSqModBool n) := by
    rw [List.mem_filter, List.mem_range, isSqModBool_eq_true]
    refine ⟨by omega, 1, by omega, ?_⟩
    simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hle := (nodup_length_le_and_mem [0, 1] ((List.range n).filter (isSqModBool n))
    (by decide) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)).1
  simpa using hle

/-- Theorem 1 ("if" direction): Every odd prime `p` satisfies `a(p)*(a(p)-1) | (p^2 - 1)`. -/
theorem ordowski_of_odd_prime {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    a p * (a p - 1) ∣ p ^ 2 - 1 := by
  rw [a_odd_prime hp hodd]
  refine ⟨4, ?_⟩
  have h1 : 2 * ((p + 1) / 2) = p + 1 := by omega
  have h2 : 2 * ((p + 1) / 2 - 1) = p - 1 := by have := hp.1; omega
  have hmul : ((p + 1) / 2) * ((p + 1) / 2 - 1) * 4 =
      (2 * ((p + 1) / 2)) * (2 * ((p + 1) / 2 - 1)) := by
    let ha := (p + 1) / 2
    let hb := (p + 1) / 2 - 1
    change ha * hb * 4 = (2 * ha) * (2 * hb)
    have : (4 : Nat) = 2 * 2 := rfl
    rw [this]
    calc ha * hb * (2 * 2) = (ha * 2) * (hb * 2) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm hb 2 2, ← Nat.mul_assoc]
      _ = (2 * ha) * (2 * hb) := by rw [Nat.mul_comm ha 2, Nat.mul_comm hb 2]
  rw [hmul, h1, h2, Nat.pow_two, Nat.add_mul, Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_one]
  have := hp.1
  have : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
  omega

/-- Theorem 2: No even `n >= 2` satisfies `a(n)*(a(n)-1) | (n^2 - 1)`. -/
theorem ordowski_not_even {n : Nat} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    ¬ (a n * (a n - 1) ∣ n ^ 2 - 1) := by
  intro hdvd
  have h2dvd : 2 ∣ a n * (a n - 1) := by
    by_cases hpar : a n % 2 = 0
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hpar)
    · have : (a n - 1) % 2 = 0 := by have := a_ge_two hn; omega
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero this)
  have h2n : 2 ∣ n ^ 2 - 1 := Nat.dvd_trans h2dvd hdvd
  have hn2even : (n ^ 2) % 2 = 0 := by rw [Nat.pow_two, Nat.mul_mod, heven]
  have hn2pos : 1 ≤ n ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_pos (by omega) (by omega)
  have : (n ^ 2 - 1) % 2 = 1 := by omega
  have := Nat.mod_eq_zero_of_dvd h2n
  omega

/-- Helper: `gcd(p^(2m+2) - 1, p^(4m+2) - 1) ∣ (p^2 - 1)`. -/
theorem dvd_p2_sub_one_of_odd_pow_div {p m d : Nat} (hp : 2 ≤ p) (_hm : 1 ≤ m)
    (h1 : d ∣ p ^ (2 * m + 2) - 1) (h2 : d ∣ p ^ (4 * m + 2) - 1) :
    d ∣ p ^ 2 - 1 := by
  have hpow : p ^ (4 * m + 4) = p ^ (2 * m + 2) * p ^ (2 * m + 2) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpow2 : p ^ (4 * m + 4) = p ^ 2 * p ^ (4 * m + 2) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h1le : 1 ≤ p ^ (2 * m + 2) := Nat.pow_pos (by omega)
  have h2le : 1 ≤ p ^ (4 * m + 2) := Nat.pow_pos (by omega)
  have hfac : p ^ (4 * m + 4) - 1 = (p ^ (2 * m + 2) - 1) * (p ^ (2 * m + 2) + 1) := by
    rw [hpow, Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
    have : p ^ (2 * m + 2) ≤ p ^ (2 * m + 2) * p ^ (2 * m + 2) :=
      Nat.le_mul_of_pos_right _ h1le
    omega
  have hd_4m4 : d ∣ p ^ (4 * m + 4) - 1 := by
    rw [hfac]; exact dvd_mul_of_dvd_left h1
  have hd_p2_4m2 : d ∣ p ^ 2 * (p ^ (4 * m + 2) - 1) := dvd_mul_of_dvd_right h2
  have hsub_eq : (p ^ (4 * m + 4) - 1) - p ^ 2 * (p ^ (4 * m + 2) - 1) = p ^ 2 - 1 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow2]
    have : p ^ 2 ≤ p ^ (4 * m + 4) := by
      rw [hpow2]; exact Nat.le_mul_of_pos_right _ h2le
    omega
  rw [← hsub_eq]
  exact Nat.dvd_sub hd_4m4 hd_p2_4m2

/-- Theorem 3: No prime power `p^k` (`k >= 2`) satisfies `a(p^k)*(a(p^k)-1) | ((p^k)^2 - 1)`. -/
theorem ordowski_not_prime_pow {p k : Nat} (hp : IsPrime p) (hk : 2 ≤ k) :
    ¬ (a (p ^ k) * (a (p ^ k) - 1) ∣ (p ^ k) ^ 2 - 1) := by
  by_cases hev : p % 2 = 0
  · apply ordowski_not_even
    · have hp2 : 2 ≤ p := hp.1
      have : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
      have : 4 ≤ p ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hp2 hp2
      omega
    · cases k with
      | zero => omega
      | succ k' => rw [Nat.pow_succ, Nat.mul_mod, hev]; simp
  · have hodd : p % 2 = 1 := by omega
    have hp3 : 3 ≤ p := by have := hp.1; omega
    intro hdvd
    have ham1_dvd : a (p ^ k) - 1 ∣ (p ^ k) ^ 2 - 1 :=
      Nat.dvd_trans (Nat.dvd_mul_left _ _) hdvd
    by_cases hkpar : k % 2 = 0
    · -- Even k = 2 * m (m >= 1): p ∣ (a(p^(2m)) - 1), contradicting p ∣ (p^(4m) - 1)
      have hm : 1 ≤ k / 2 := by omega
      have hk_eq : k = 2 * (k / 2) := by omega
      rw [hk_eq] at ham1_dvd
      have hform := a_odd_prime_pow_even hp hodd (k / 2)
      have hge1 : 1 ≤ a (p ^ (2 * (k / 2))) := by
        have h2 : 2 ≤ p ^ (2 * (k / 2)) := by
          have : p ^ 1 ≤ p ^ (2 * (k / 2)) := Nat.pow_le_pow_right (by omega) (by omega)
          simp at this; omega
        have := a_ge_two h2; omega
      have h1 : 2 * (p + 1) * (a (p ^ (2 * (k / 2))) - 1) = p ^ (2 * (k / 2) + 1) - p := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, hform]
        omega
      have hp_dvd_rhs : p ∣ p ^ (2 * (k / 2) + 1) - p := by
        rw [Nat.pow_succ]
        have : p ^ (2 * (k / 2)) * p - p = (p ^ (2 * (k / 2)) - 1) * p := by
          rw [Nat.sub_mul, Nat.one_mul]
        rw [this]
        exact Nat.dvd_mul_left p _
      rw [← h1] at hp_dvd_rhs
      have hcop1 : Nat.gcd p 2 = 1 := prime_coprime_of_not_dvd hp (by
        intro h; have : p ≤ 2 := Nat.le_of_dvd (by decide) h; omega)
      have hcop2 : Nat.gcd p (p + 1) = 1 := prime_coprime_of_not_dvd hp (by
        intro h; have hsub1 : p ∣ (p + 1) - p := Nat.dvd_sub h (Nat.dvd_refl p)
        simp only [Nat.add_sub_cancel_left] at hsub1
        have := Nat.le_of_dvd (by decide : 0 < 1) hsub1; omega)
      have hp_dvd_1 : p ∣ (p + 1) * (a (p ^ (2 * (k / 2))) - 1) := by
        rw [Nat.mul_assoc] at hp_dvd_rhs
        exact dvd_of_coprime_mul_left hcop1 hp_dvd_rhs
      have hp_dvd_am1 : p ∣ a (p ^ (2 * (k / 2))) - 1 :=
        dvd_of_coprime_mul_left hcop2 hp_dvd_1
      have hp_dvd_n2m1 : p ∣ (p ^ (2 * (k / 2))) ^ 2 - 1 := Nat.dvd_trans hp_dvd_am1 ham1_dvd
      have hp_dvd_n2 : p ∣ (p ^ (2 * (k / 2))) ^ 2 := by
        rw [← Nat.pow_mul]
        have : 2 * (k / 2) * 2 = (2 * (k / 2) * 2 - 1) + 1 := by omega
        rw [this, Nat.pow_succ]
        exact Nat.dvd_mul_left p _
      have hp_dvd_1' : p ∣ (p ^ (2 * (k / 2))) ^ 2 - ((p ^ (2 * (k / 2))) ^ 2 - 1) :=
        Nat.dvd_sub hp_dvd_n2 hp_dvd_n2m1
      have hpos : 1 ≤ (p ^ (2 * (k / 2))) ^ 2 := by
        rw [Nat.pow_two]
        exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      have : (p ^ (2 * (k / 2))) ^ 2 - ((p ^ (2 * (k / 2))) ^ 2 - 1) = 1 := by omega
      rw [this] at hp_dvd_1'
      have := Nat.le_of_dvd (by decide) hp_dvd_1'
      omega
    · -- Odd k = 2 * m + 1 (m >= 1): a(p^k) - 1 divides both p^(2m+2)-1 and p^(4m+2)-1,
      -- hence divides p^2 - 1, contradicting a(p^k) - 1 > p^2 - 1!
      let m := k / 2
      have hm : 1 ≤ m := by omega
      have hk_eq : k = 2 * m + 1 := by omega
      rw [hk_eq] at ham1_dvd
      have hform := a_odd_prime_pow_odd hp hodd m
      have hge1 : 1 ≤ a (p ^ (2 * m + 1)) := by
        have h2 : 2 ≤ p ^ (2 * m + 1) := by
          have : p ^ 1 ≤ p ^ (2 * m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          simp at this; omega
        have := a_ge_two h2; omega
      have h1 : 2 * (p + 1) * (a (p ^ (2 * m + 1)) - 1) = p ^ (2 * m + 2) - 1 := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, hform]
        omega
      have hd1 : a (p ^ (2 * m + 1)) - 1 ∣ p ^ (2 * m + 2) - 1 :=
        ⟨2 * (p + 1), by rw [Nat.mul_comm (a (p ^ (2 * m + 1)) - 1) (2 * (p + 1))]; exact h1.symm⟩
      have hpow_sq : (p ^ (2 * m + 1)) ^ 2 = p ^ (4 * m + 2) := by
        rw [← Nat.pow_mul]; congr 1; omega
      rw [hpow_sq] at ham1_dvd
      have hd_p2 : a (p ^ (2 * m + 1)) - 1 ∣ p ^ 2 - 1 :=
        dvd_p2_sub_one_of_odd_pow_div hp.1 hm hd1 ham1_dvd
      have hp2_pos : 0 < p ^ 2 - 1 := by
        have : 9 ≤ p ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hp3 hp3
        omega
      have hle : a (p ^ (2 * m + 1)) - 1 ≤ p ^ 2 - 1 := Nat.le_of_dvd hp2_pos hd_p2
      have hge_p4 : p ^ 4 ≤ p ^ (2 * m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul_le : p ^ 4 - 1 ≤ 2 * (p + 1) * (p ^ 2 - 1) := by
        have := Nat.mul_le_mul_left (2 * (p + 1)) hle
        rw [h1] at this
        omega
      have hstrict : 2 * (p + 1) * (p ^ 2 - 1) < p ^ 4 - 1 := by
        have hp4 : p ^ 4 = p ^ 2 * p ^ 2 := by rw [← Nat.pow_add]
        have hp2_ge : 2 * (p + 1) < p ^ 2 + 1 := by
          rw [Nat.pow_two]
          have : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
          omega
        have hfac4 : p ^ 4 - 1 = (p ^ 2 + 1) * (p ^ 2 - 1) := by
          rw [hp4, Nat.add_mul, Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_one]
          have : p ^ 2 ≤ p ^ 2 * p ^ 2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
          omega
        rw [hfac4]
        exact Nat.mul_lt_mul_of_pos_right hp2_ge hp2_pos
      omega

-- ============================================================
-- Section 6: Kernel-Reducible Integer Square Root Witness Tools
-- ============================================================

def isqrtAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, lo, _ => lo
  | fuel + 1, n, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then isqrtAux fuel n mid hi
      else isqrtAux fuel n lo mid

def isqrtFast (n : Nat) : Nat :=
  isqrtAux 64 n 0 (n + 1)

theorem ne_sq_of_between {y s D : Nat} (h1 : s * s < D) (h2 : D < (s + 1) * (s + 1)) :
    y * y ≠ D := by
  intro heq
  by_cases hle : y ≤ s
  · have : y * y ≤ s * s := Nat.mul_le_mul hle hle
    omega
  · have : s + 1 ≤ y := by omega
    have : (s + 1) * (s + 1) ≤ y * y := Nat.mul_le_mul this this
    omega

theorem eq_of_sq_eq {y s D : Nat} (hy : y * y = D) (hs : s * s = D) : y = s := by
  by_cases hlt : y < s
  · have : y * y < s * s := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega
  · by_cases hgt : s < y
    · have : s * s < y * y := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
      omega
    · omega

/-- Completing the square in `Nat`: `A * q^2 = B * q + C` implies `(2*A*q - B)^2 = B^2 + 4*A*C`. -/
theorem quad_disc_sq {A B C q : Nat} (hquad : A * (q * q) = B * q + C) (hq : 1 ≤ q) :
    B ≤ 2 * A * q ∧ (2 * A * q - B) * (2 * A * q - B) = B * B + 4 * A * C := by
  have hB_le : B ≤ 2 * A * q := by
    have h1 : B * q ≤ (A * q) * q := by rw [Nat.mul_assoc]; omega
    have h2 : B ≤ A * q := Nat.le_of_mul_le_mul_right h1 (by omega)
    have h3 : A * q ≤ 2 * A * q := Nat.mul_le_mul_right q (by omega)
    omega
  refine ⟨hB_le, ?_⟩
  let Y := 2 * A * q - B
  have hYB : Y + B = 2 * A * q := by dsimp only [Y]; omega
  have hid : Y * Y + 2 * ((Y + B) * B) = (Y + B) * (Y + B) + B * B := by
    rw [Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h1 : B * Y = Y * B := Nat.mul_comm B Y
    omega
  rw [hYB] at hid
  have h4ABq : 2 * (2 * A * q * B) = 4 * A * (B * q) := by
    have h4 : (4 : Nat) = 2 * 2 := rfl
    rw [h4]
    calc 2 * (2 * A * q * B)
        = (2 * (2 * A)) * (q * B) := by rw [Nat.mul_assoc (2 * A) q B, Nat.mul_assoc 2 (2 * A)]
      _ = (2 * 2 * A) * (B * q) := by rw [← Nat.mul_assoc 2 2 A, Nat.mul_comm q B]
  have hsq : (2 * A * q) * (2 * A * q) = 4 * A * (A * (q * q)) := by
    have h4 : (4 : Nat) = 2 * 2 := rfl
    rw [h4]
    calc (2 * A * q) * (2 * A * q)
        = ((2 * A) * (2 * A)) * (q * q) := by
            rw [Nat.mul_assoc (2 * A) q, Nat.mul_left_comm q (2 * A) q, ← Nat.mul_assoc (2 * A)]
      _ = (2 * 2 * A) * (A * (q * q)) := by
            rw [← Nat.mul_assoc (2 * A) 2 A, Nat.mul_right_comm 2 A 2,
                Nat.mul_assoc (2 * 2 * A) A (q * q)]
  rw [h4ABq, hsq, hquad, Nat.mul_add] at hid
  change Y * Y = B * B + 4 * A * C
  omega

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else (List.range n).all (fun d => d < 2 || n % d != 0)

theorem isPrimeBool_of_isPrime {p : Nat} (hp : IsPrime p) : isPrimeBool p = true := by
  have hp2 : ¬ p < 2 := by have := hp.1; omega
  simp only [isPrimeBool, hp2, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq]
  intro d hd
  rw [List.mem_range] at hd
  by_cases hd2 : d < 2
  · left; exact hd2
  · right
    intro h0
    rcases hp.2 d (Nat.dvd_of_mod_eq_zero h0) with rfl | rfl <;> omega

-- ============================================================
-- Section 7: Theorem 4 (All Semiprimes n = p * q)
-- ============================================================

/-- Kernel-reducible discriminant check for semiprimes `n = p * q` (`3 <= p < q`, `p <= 59`, `1 <= Q <= 15`). -/
def checkSemiprimePair (p Q : Nat) : Bool :=
  if 16 * p * p ≤ Q * (p + 1) * (p + 1) then true
  else
    let A := 16 * p * p - Q * (p + 1) * (p + 1)
    let B := 2 * Q * (p * p - 1)
    let C := Q * ((p - 1) * (p - 1) - 4) + 16
    let D := B * B + 4 * A * C
    let s := isqrtFast D
    (decide (s * s < D) && decide (D < (s + 1) * (s + 1))) ||
      (decide (s * s == D) && decide (B + s ≤ 2 * A * p))

theorem semiprime_finite_check :
    (List.range 60).all (fun p =>
      !isPrimeBool p || p == 2 ||
      (List.range 16).all (fun Q => Q == 0 || checkSemiprimePair p Q)) = true := by
  decide

theorem no_semiprime_lt {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hlt : p < q) :
    ¬ (a (p * q) * (a (p * q) - 1) ∣ (p * q) ^ 2 - 1) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hq5 : 5 ≤ q := by omega
  have hcop : Nat.gcd p q = 1 := prime_coprime_of_not_dvd hp (fun hd => by
    rcases hq.2 p hd with h | h <;> omega)
  have hapq : a (p * q) = ((p + 1) / 2) * ((q + 1) / 2) := by
    rw [a_mul_coprime (by omega) (by omega) hcop, a_odd_prime hp hpodd, a_odd_prime hq hqodd]
  have h4a : 4 * a (p * q) = (p + 1) * (q + 1) := by
    rw [hapq]
    have hp2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    have hq2 : 2 * ((q + 1) / 2) = q + 1 := by omega
    calc 4 * (((p + 1) / 2) * ((q + 1) / 2))
        = (2 * ((p + 1) / 2)) * (2 * ((q + 1) / 2)) := by
          have : 4 = 2 * 2 := rfl
          rw [this, Nat.mul_assoc 2 2, Nat.mul_left_comm 2 ((p + 1) / 2), ← Nat.mul_assoc]
      _ = (p + 1) * (q + 1) := by rw [hp2, hq2]
  have h16a : 16 * (a (p * q) * (a (p * q) - 1)) = ((p + 1) * q + (p - 1)) ^ 2 - 4 := by
    have hge1 : 1 ≤ a (p * q) := by
      have := a_ge_two (n := p * q) (by have : 3 * 5 ≤ p * q := Nat.mul_le_mul hp3 hq5; omega)
      omega
    have h4am1 : 4 * (a (p * q) - 1) = (p + 1) * (q + 1) - 4 := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, h4a]
    have h16 : 16 * (a (p * q) * (a (p * q) - 1)) = (4 * a (p * q)) * (4 * (a (p * q) - 1)) := by
      have : 16 = 4 * 4 := rfl
      rw [this, Nat.mul_assoc 4 4, Nat.mul_left_comm 4 (a (p * q)), ← Nat.mul_assoc]
    rw [h16, h4a, h4am1]
    let X := (p + 1) * q + (p - 1)
    have hexp : (p + 1) * (q + 1) = X + 2 := by
      dsimp only [X]; rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hexp]
    have hX2 : 2 ≤ X := by
      dsimp only [X]
      have : 4 * 5 ≤ (p + 1) * q := Nat.mul_le_mul (by omega) hq5
      omega
    have hsub : X + 2 - 4 = X - 2 := by omega
    rw [hsub]
    change (X + 2) * (X - 2) = X ^ 2 - 4
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    have h2X : 2 * X ≤ X * X := Nat.mul_le_mul_right X hX2
    have hX2' : X * 2 = 2 * X := Nat.mul_comm X 2
    rw [hX2']
    omega
  intro hdvd
  rcases hdvd with ⟨Q, hQ⟩
  have hQeq : Q * (((p + 1) * q + (p - 1)) ^ 2 - 4) = 16 * ((p * q) ^ 2 - 1) := by
    calc Q * (((p + 1) * q + (p - 1)) ^ 2 - 4)
        = Q * (16 * (a (p * q) * (a (p * q) - 1))) := by rw [← h16a]
      _ = 16 * (a (p * q) * (a (p * q) - 1) * Q) := by
          rw [Nat.mul_left_comm, Nat.mul_comm Q]
      _ = 16 * ((p * q) ^ 2 - 1) := by rw [← hQ]
  -- Step 1: 1 <= Q <= 15
  have hQpos : 1 ≤ Q := by
    by_cases h0 : Q = 0
    · subst h0
      have h15 : 15 ≤ p * q := Nat.mul_le_mul hp3 hq5
      have h225 : 225 ≤ (p * q) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul h15 h15
      simp at hQeq; omega
    · omega
  have hXgt : (p * q) ^ 2 < ((p + 1) * q + (p - 1)) ^ 2 - 4 := by
    have h1 : p * q + 3 ≤ (p + 1) * q + (p - 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (p * q + 3) ^ 2 ≤ ((p + 1) * q + (p - 1)) ^ 2 :=
      Nat.pow_le_pow_left h1 2
    have h3 : (p * q + 3) ^ 2 = (p * q) ^ 2 + 6 * (p * q) + 9 := by
      rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : 3 * (p * q) = (p * q) * 3 := Nat.mul_comm _ _
      omega
    omega
  have hQle15 : Q ≤ 15 := by
    by_cases h16 : Q ≤ 15
    · exact h16
    · have hQ16 : 16 ≤ Q := by omega
      have h1 : 16 * ((p * q) ^ 2 + 1) ≤ Q * (((p + 1) * q + (p - 1)) ^ 2 - 4) :=
        Nat.mul_le_mul hQ16 hXgt
      omega
  -- Step 2: p <= 59
  have hple59 : p < 60 := by
    by_cases hp60 : p < 60
    · exact hp60
    · have hp61 : 61 ≤ p := by omega
      have hXlt : (p + 1) * q + (p - 1) < (p + 2) * q := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have hX2lt : ((p + 1) * q + (p - 1)) ^ 2 - 4 < ((p + 2) * q) ^ 2 := by
        have : ((p + 1) * q + (p - 1)) ^ 2 < ((p + 2) * q) ^ 2 := by
          rw [Nat.pow_two, Nat.pow_two]
          exact Nat.mul_lt_mul_of_lt_of_lt hXlt hXlt
        omega
      have h15 : 16 * ((p * q) ^ 2 - 1) < 15 * ((p + 2) * q) ^ 2 := by
        have h1 : Q * (((p + 1) * q + (p - 1)) ^ 2 - 4) < 15 * ((p + 2) * q) ^ 2 := by
          calc Q * (((p + 1) * q + (p - 1)) ^ 2 - 4)
              ≤ 15 * (((p + 1) * q + (p - 1)) ^ 2 - 4) := Nat.mul_le_mul_right _ hQle15
            _ < 15 * ((p + 2) * q) ^ 2 := Nat.mul_lt_mul_of_pos_left hX2lt (by decide)
        omega
      have hpow_pq : (p * q) ^ 2 = p * p * (q * q) := by
        rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm q p q, ← Nat.mul_assoc]
      have hpow_p2q : ((p + 2) * q) ^ 2 = (p + 2) * (p + 2) * (q * q) := by
        rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm q (p + 2) q, ← Nat.mul_assoc]
      rw [hpow_pq, hpow_p2q] at h15
      have hcoef : 15 * ((p + 2) * (p + 2)) + 1 ≤ 16 * (p * p) := by
        have h1 : (p + 2) * (p + 2) = p * p + 4 * p + 4 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        rw [h1]
        have h2 : 61 * p ≤ p * p := Nat.mul_le_mul_right p hp61
        omega
      have hq2 : 25 ≤ q * q := Nat.mul_le_mul hq5 hq5
      have h3 : (15 * ((p + 2) * (p + 2)) + 1) * (q * q) ≤ 16 * (p * p) * (q * q) :=
        Nat.mul_le_mul_right (q * q) hcoef
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 15, Nat.mul_assoc 16] at h3
      omega
  -- Step 3: Finite discriminant verification for p < 60, 1 <= Q <= 15
  have hchk := semiprime_finite_check
  rw [List.all_eq_true] at hchk
  have hchk_p := hchk p (List.mem_range.mpr hple59)
  have hpb : isPrimeBool p = true := isPrimeBool_of_isPrime hp
  have hpne2 : (p == 2) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; omega
  simp only [hpb, Bool.not_true, hpne2, Bool.false_or, List.all_eq_true] at hchk_p
  have hchk_Q := hchk_p Q (List.mem_range.mpr (by omega))
  have hQne0 : (Q == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
  simp only [hQne0, Bool.false_or] at hchk_Q
  have hexp_lhs : ((p + 1) * q + (p - 1)) ^ 2 - 4 =
      (p + 1) * (p + 1) * (q * q) + 2 * (p * p - 1) * q + ((p - 1) * (p - 1) - 4) := by
    have hpm : (p + 1) * (p - 1) = p * p - 1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_one]
      have : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
      omega
    have h4le : 4 ≤ (p - 1) * (p - 1) := Nat.mul_le_mul (by omega : 2 ≤ p - 1) (by omega : 2 ≤ p - 1)
    have hsq : ((p + 1) * q + (p - 1)) ^ 2 =
        (p + 1) * (p + 1) * (q * q) + 2 * ((p + 1) * (p - 1)) * q + (p - 1) * (p - 1) := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1 : (p + 1) * q * ((p + 1) * q) = (p + 1) * (p + 1) * (q * q) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm q (p + 1) q, ← Nat.mul_assoc]
      have h2 : (p + 1) * q * (p - 1) = (p + 1) * (p - 1) * q := by
        rw [Nat.mul_assoc, Nat.mul_comm q (p - 1), ← Nat.mul_assoc]
      have h3 : (p - 1) * ((p + 1) * q) = (p + 1) * (p - 1) * q := by
        rw [← Nat.mul_assoc, Nat.mul_comm (p - 1) (p + 1)]
      rw [h1, h2, h3]
      have : 2 * ((p + 1) * (p - 1)) * q = (p + 1) * (p - 1) * q + (p + 1) * (p - 1) * q := by
        rw [Nat.two_mul, Nat.add_mul]
      omega
    rw [hsq, hpm]; omega
  have hpow_pq : (p * q) ^ 2 = p * p * (q * q) := by
    rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm q p q, ← Nat.mul_assoc]
  rw [hexp_lhs, hpow_pq] at hQeq
  by_cases hA0 : 16 * p * p ≤ Q * (p + 1) * (p + 1)
  · have h1 : 16 * (p * p * (q * q)) ≤ Q * ((p + 1) * (p + 1) * (q * q)) := by
      rw [← Nat.mul_assoc 16, ← Nat.mul_assoc 16, ← Nat.mul_assoc Q, ← Nat.mul_assoc Q]
      exact Nat.mul_le_mul_right (q * q) hA0
    have hmid : 0 < Q * (2 * (p * p - 1) * q) := by
      have : 8 ≤ p * p - 1 := by
        have : 9 ≤ p * p := Nat.mul_le_mul hp3 hp3; omega
      exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    rw [Nat.mul_add, Nat.mul_add] at hQeq
    omega
  · simp only [checkSemiprimePair, hA0, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hchk_Q
    let A := 16 * p * p - Q * (p + 1) * (p + 1)
    let B := 2 * Q * (p * p - 1)
    let C := Q * ((p - 1) * (p - 1) - 4) + 16
    let D := B * B + 4 * A * C
    have hApos : 0 < A := by omega
    have hquad : A * (q * q) = B * q + C := by
      rw [Nat.mul_add, Nat.mul_add] at hQeq
      have h16 : 16 * (p * p * (q * q) - 1) = 16 * p * p * (q * q) - 16 := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc 16 (p * p) (q * q), ← Nat.mul_assoc 16 p p]
      have hQ1 : Q * ((p + 1) * (p + 1) * (q * q)) = Q * (p + 1) * (p + 1) * (q * q) := by
        rw [← Nat.mul_assoc Q ((p + 1) * (p + 1)) (q * q), ← Nat.mul_assoc Q (p + 1) (p + 1)]
      have hQ2 : Q * (2 * (p * p - 1) * q) = B * q := by
        dsimp only [B]
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm Q 2]
      rw [h16, hQ1, hQ2] at hQeq
      have hsubA : A * (q * q) = 16 * p * p * (q * q) - Q * (p + 1) * (p + 1) * (q * q) := by
        dsimp only [A]; rw [Nat.sub_mul]
      have hle_pq : 16 ≤ 16 * p * p * (q * q) := by
        have hpos : 1 ≤ p * p * (q * q) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
        have heq16 : 16 * p * p * (q * q) = 16 * (p * p * (q * q)) := by
          rw [Nat.mul_assoc 16 p p, Nat.mul_assoc 16 (p * p) (q * q)]
        rw [heq16]
        exact Nat.le_mul_of_pos_right 16 hpos
      omega
    have ⟨hB_le, hsqD⟩ := quad_disc_sq hquad (by omega)
    rcases hchk_Q with ⟨hs1, hs2⟩ | ⟨hseq, hle_p⟩
    · exact ne_sq_of_between hs1 hs2 hsqD
    · have hy : 2 * A * q - B = isqrtFast D := eq_of_sq_eq hsqD hseq
      have hle_p' : B + isqrtFast D ≤ 2 * A * p := hle_p
      have h2Aq : 2 * A * q ≤ 2 * A * p := by omega
      have hqlep : q ≤ p := Nat.le_of_mul_le_mul_left h2Aq (by omega)
      omega

/-- Theorem 4: No semiprime `p * q` (for ANY primes `p, q`) satisfies Ordowski's divisibility. -/
theorem ordowski_not_semiprime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) :
    ¬ (a (p * q) * (a (p * q) - 1) ∣ (p * q) ^ 2 - 1) := by
  by_cases hp2 : p % 2 = 0
  · apply ordowski_not_even
    · have hp' := hp.1; have hq' := hq.1; have : 2 * 2 ≤ p * q := Nat.mul_le_mul hp' hq'; omega
    · rw [Nat.mul_mod, hp2]; simp
  · by_cases hq2 : q % 2 = 0
    · apply ordowski_not_even
      · have hp' := hp.1; have hq' := hq.1; have : 2 * 2 ≤ p * q := Nat.mul_le_mul hp' hq'; omega
      · rw [Nat.mul_mod, hq2]; simp
    · have hpodd : p % 2 = 1 := by omega
      have hqodd : q % 2 = 1 := by omega
      by_cases heq : p = q
      · subst heq
        rw [← Nat.pow_two]
        exact ordowski_not_prime_pow hp (by decide)
      · by_cases hlt : p < q
        · exact no_semiprime_lt hp hq hpodd hqodd hlt
        · rw [Nat.mul_comm p q]
          exact no_semiprime_lt hq hp hqodd hpodd (by omega)

-- ============================================================
-- Section 8: Theorem 5 (All n = p^2 * q for arbitrary primes p, q)
-- ============================================================

/-- Kernel-reducible discriminant check for `n = p^2 * q` when `Q in 17..20` (`p <= 31`). -/
def checkP2Q_HighQ (p Q : Nat) : Bool :=
  let M := p * p - p + 2
  if 16 * p * p * p * p ≤ Q * M * M then true
  else
    let A := 16 * p * p * p * p - Q * M * M
    let B := Q * (2 * M * M - 4 * M)
    let C := Q * (M * M - 4 * M) + 16
    let D := B * B + 4 * A * C
    let s := isqrtFast D
    (decide (s * s < D) && decide (D < (s + 1) * (s + 1))) ||
      (decide (s * s == D) && decide ((B + s) % (2 * A) != 0))

theorem p2q_highQ_check :
    (List.range 35).all (fun p =>
      !isPrimeBool p || p == 2 ||
      [17, 18, 19, 20].all (fun Q => checkP2Q_HighQ p Q)) = true := by
  decide

/-- Binary-splitting range check (O(log n) recursion depth so kernel `decide` never hits `maxRecDepth`). -/
def allRangeAux : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _, _ => false
  | fuel + 1, lo, hi, f =>
    if hi ≤ lo then true
    else if lo + 1 = hi then f lo
    else
      let mid := (lo + hi) / 2
      allRangeAux fuel lo mid f && allRangeAux fuel mid hi f

theorem allRangeAux_true : ∀ (fuel lo hi : Nat) (f : Nat → Bool),
    allRangeAux fuel lo hi f = true → ∀ x, lo ≤ x → x < hi → f x = true
  | 0, _, _, _, h, _, _, _ => by simp [allRangeAux] at h
  | fuel + 1, lo, hi, f, h, x, hlo, hhi => by
    unfold allRangeAux at h
    split at h
    · omega
    · split at h
      · have : x = lo := by omega
        subst this; exact h
      · rw [Bool.and_eq_true] at h
        let mid := (lo + hi) / 2
        by_cases hxm : x < mid
        · exact allRangeAux_true fuel lo mid f h.1 x hlo hxm
        · exact allRangeAux_true fuel mid hi f h.2 x (by omega) hhi

/-- Kernel-reducible finite check for `n = p^2 * q` when `Q in 1..15` (`q <= 29`, `p != q`). -/
def checkP2Q_LowQ (q Q : Nat) : Bool :=
  if Q * (q + 1) * (q + 1) ≤ 16 * q * q then true
  else
    let d := Q * (q + 1) * (q + 1) - 16 * q * q
    let pmax := (2 * Q * (q + 1) * (q + 1)) / d + 2
    allRangeAux 12 0 pmax (fun p =>
      p < 3 || p == q ||
      let a4 := (p * p - p + 2) * (q + 1)
      decide (Q * a4 * (a4 - 4) != 16 * (p * p * p * p * q * q - 1)))

theorem p2q_lowQ_check :
    (List.range 31).all (fun q =>
      !isPrimeBool q || q == 2 ||
      (List.range 16).all (fun Q => Q == 0 || checkP2Q_LowQ q Q)) = true := by
  decide

/-- Theorem 5: No integer of the form `p^2 * q` (for ANY primes `p, q`) satisfies Ordowski's divisibility. -/
theorem ordowski_not_prime_sq_mul_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) :
    ¬ (a (p ^ 2 * q) * (a (p ^ 2 * q) - 1) ∣ (p ^ 2 * q) ^ 2 - 1) := by
  by_cases hp2 : p % 2 = 0
  · apply ordowski_not_even
    · have hp' := hp.1; have hq' := hq.1
      have hp2ge : 4 ≤ p ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hp' hp'
      have : 4 * 2 ≤ p ^ 2 * q := Nat.mul_le_mul hp2ge hq'
      omega
    · rw [Nat.mul_mod, Nat.pow_two, Nat.mul_mod p p, hp2]; simp
  · by_cases hq2 : q % 2 = 0
    · apply ordowski_not_even
      · have hp' := hp.1; have hq' := hq.1
        have hp2ge : 4 ≤ p ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hp' hp'
        have : 4 * 2 ≤ p ^ 2 * q := Nat.mul_le_mul hp2ge hq'
        omega
      · rw [Nat.mul_mod, hq2]; simp
    · have hpodd : p % 2 = 1 := by omega
      have hqodd : q % 2 = 1 := by omega
      have hp3 : 3 ≤ p := by have := hp.1; omega
      have hq3 : 3 ≤ q := by have := hq.1; omega
      by_cases heq : p = q
      · subst heq
        have h3 : p ^ 2 * p = p ^ 3 := by rfl
        rw [h3]
        exact ordowski_not_prime_pow hp (by decide)
      · have hcop_pq : Nat.gcd p q = 1 := prime_coprime_of_not_dvd hp (fun hd => by
          rcases hq.2 p hd with h | h <;> omega)
        have hcop : Nat.gcd (p ^ 2) q = 1 := coprime_pow_left hcop_pq
        have hap2 : 2 * a (p ^ 2) = p * p - p + 2 := by
          have hform := a_odd_prime_pow_even hp hpodd 1
          have hpow3 : p ^ 3 + p + 2 = (p + 1) * (p * p - p + 2) := by
            have : p ^ 3 = p * (p * p) := by rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm]
            rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_sub_left_distrib]
            have : p * p ≤ p * (p * p) := Nat.le_mul_of_pos_left _ (by omega)
            have : p ≤ p * p := Nat.le_mul_of_pos_left _ (by omega)
            omega
          simp only [Nat.mul_one] at hform
          rw [hpow3] at hform
          have h1 : (p + 1) * (2 * a (p ^ 2)) = (p + 1) * (p * p - p + 2) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (p + 1) 2, hform]
          exact Nat.eq_of_mul_eq_mul_left (by omega) h1
        have h4a : 4 * a (p ^ 2 * q) = (p * p - p + 2) * (q + 1) := by
          rw [a_mul_coprime (Nat.pow_pos (by omega)) (by omega) hcop, a_odd_prime hq hqodd]
          have hq2' : 2 * ((q + 1) / 2) = q + 1 := by omega
          calc 4 * (a (p ^ 2) * ((q + 1) / 2))
              = (2 * a (p ^ 2)) * (2 * ((q + 1) / 2)) := by
                have : 4 = 2 * 2 := rfl
                rw [this, Nat.mul_assoc 2 2, Nat.mul_left_comm 2 (a (p ^ 2)), ← Nat.mul_assoc]
            _ = (p * p - p + 2) * (q + 1) := by rw [hap2, hq2']
        let M := p * p - p + 2
        have hMge8 : 8 ≤ M := by
          have : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
          dsimp only [M]; omega
        have hMlt : M < p * p := by dsimp only [M]; omega
        have hp2q_ge : 27 ≤ p ^ 2 * q := by
          have : 9 ≤ p ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hp3 hp3
          exact Nat.mul_le_mul this hq3
        have h16a : 16 * (a (p ^ 2 * q) * (a (p ^ 2 * q) - 1)) = M * (q + 1) * (M * (q + 1) - 4) := by
          have hge1 : 1 ≤ a (p ^ 2 * q) := by
            have := a_ge_two (n := p ^ 2 * q) (by omega); omega
          have h4am1 : 4 * (a (p ^ 2 * q) - 1) = M * (q + 1) - 4 := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, h4a]
          have h16 : 16 * (a (p ^ 2 * q) * (a (p ^ 2 * q) - 1)) =
              (4 * a (p ^ 2 * q)) * (4 * (a (p ^ 2 * q) - 1)) := by
            have : 16 = 4 * 4 := rfl
            rw [this, Nat.mul_assoc 4 4, Nat.mul_left_comm 4 (a (p ^ 2 * q)), ← Nat.mul_assoc]
          rw [h16, h4a, h4am1]
        intro hdvd
        rcases hdvd with ⟨Q, hQ⟩
        have hpow_n2 : (p ^ 2 * q) ^ 2 = p * p * p * p * q * q := by
          rw [Nat.pow_two, Nat.pow_two]
          calc (p * p * q) * (p * p * q)
              = (p * p) * (p * p) * (q * q) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm q (p * p) q, ← Nat.mul_assoc]
            _ = p * p * p * p * q * q := by
                rw [← Nat.mul_assoc (p * p) p p, ← Nat.mul_assoc (p * p * p * p) q q]
        have hQeq : Q * (M * (q + 1) * (M * (q + 1) - 4)) = 16 * (p * p * p * p * q * q - 1) := by
          calc Q * (M * (q + 1) * (M * (q + 1) - 4))
              = Q * (16 * (a (p ^ 2 * q) * (a (p ^ 2 * q) - 1))) := by rw [← h16a]
            _ = 16 * (a (p ^ 2 * q) * (a (p ^ 2 * q) - 1) * Q) := by
                rw [Nat.mul_left_comm, Nat.mul_comm Q]
            _ = 16 * ((p ^ 2 * q) ^ 2 - 1) := by rw [← hQ]
            _ = 16 * (p * p * p * p * q * q - 1) := by rw [hpow_n2]
        have hQpos : 1 ≤ Q := by
          by_cases h0 : Q = 0
          · subst h0
            have h27 : 27 * 27 ≤ (p ^ 2 * q) ^ 2 := by
              rw [Nat.pow_two]; exact Nat.mul_le_mul hp2q_ge hp2q_ge
            rw [hpow_n2] at h27
            simp at hQeq; omega
          · omega
        have hlb : M * M * (q * q) < M * (q + 1) * (M * (q + 1) - 4) := by
          have h1 : M * q < M * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          have h2 : M * q < M * (q + 1) - 4 := by rw [Nat.mul_add, Nat.mul_one]; omega
          have h3 : (M * q) * (M * q) = M * M * (q * q) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm q M q, ← Nat.mul_assoc]
          rw [← h3]
          exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
        by_cases hQ16 : Q = 16
        · -- Case Q = 16: pure algebra
          subst hQ16
          have h16eq : M * (q + 1) * (M * (q + 1) - 4) = p * p * p * p * q * q - 1 :=
            Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) hQeq
          let N := p * p * q
          have hN2 : N * N = p * p * p * p * q * q := by
            dsimp only [N]
            calc (p * p * q) * (p * p * q)
                = (p * p) * (p * p) * (q * q) := by
                  rw [Nat.mul_assoc, Nat.mul_left_comm q (p * p) q, ← Nat.mul_assoc]
              _ = p * p * p * p * q * q := by
                  rw [← Nat.mul_assoc (p * p) p p, ← Nat.mul_assoc (p * p * p * p) q q]
          rw [← hN2] at h16eq
          by_cases hqp : q < p
          · have hqle : q + 2 ≤ p := by omega
            have hMgeN : N + 5 ≤ M * (q + 1) := by
              dsimp only [M, N]
              have h1 : (p * p - p + 2) * (q + 1) = p * p * q + p * p + 2 * q + 2 - (p * q + p) := by
                rw [Nat.add_mul, Nat.sub_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
                have : p * q ≤ p * p * q := Nat.mul_le_mul_right q (Nat.le_mul_of_pos_right p (by omega))
                have : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
                omega
              have h2 : p * (q + 2) ≤ p * p := Nat.mul_le_mul_left p hqle
              rw [Nat.mul_add] at h2
              omega
            have hgt : N * N < M * (q + 1) * (M * (q + 1) - 4) :=
              Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
            omega
          · have hqge : p + 2 ≤ q := by omega
            by_cases hp3q5 : p = 3 ∧ q = 5
            · rcases hp3q5 with ⟨rfl, rfl⟩
              dsimp only [M, N] at h16eq
              omega
            · have hMleN1 : M * (q + 1) ≤ N + 1 := by
                dsimp only [M, N]
                have h1 : (p * p - p + 2) * (q + 1) + (p * q + p) = p * p * q + p * p + 2 * q + 2 := by
                  rw [Nat.add_mul, Nat.sub_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
                  have : p * q ≤ p * p * q := Nat.mul_le_mul_right q (Nat.le_mul_of_pos_right p (by omega))
                  have : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
                  omega
                by_cases hp3' : p = 3
                · subst hp3'
                  have hq7 : 7 ≤ q := by omega
                  omega
                · have hp5 : 5 ≤ p := by omega
                  have hmul : (p - 2) * (q - p) ≥ (p - 2) * 2 :=
                    Nat.mul_le_mul_left (p - 2) (by omega)
                  have hexp : (p - 2) * (q - p) + (p * p + 2 * q) = p * q + 2 * p := by
                    have hle1 : 2 * (q - p) ≤ p * (q - p) := Nat.mul_le_mul_right (q - p) (by omega)
                    rw [Nat.sub_mul, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
                    have h1' : p * p ≤ p * q := Nat.mul_le_mul_left p (by omega)
                    have h2' : 2 * p ≤ 2 * q := Nat.mul_le_mul_left 2 (by omega)
                    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at hle1
                    omega
                  omega
              have hNge : 27 ≤ N := by
                dsimp only [N]; rw [← Nat.pow_two]; exact hp2q_ge
              have hlt' : M * (q + 1) * (M * (q + 1) - 4) < N * N - 1 := by
                have h1 : M * (q + 1) * (M * (q + 1) - 4) ≤ (N + 1) * (N - 3) :=
                  Nat.mul_le_mul hMleN1 (by omega)
                have h2 : (N + 1) * (N - 3) + 2 * N + 3 = N * N := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub_left_distrib]
                  have : 3 * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
                  have : N * 3 = 3 * N := Nat.mul_comm N 3
                  omega
                omega
              omega
        · by_cases hQle15 : Q ≤ 15
          · -- Case 1 <= Q <= 15: forces q <= 29
            have hqle30 : q < 31 := by
              by_cases hq31 : q < 31
              · exact hq31
              · have hq31' : 31 ≤ q := by omega
                have hub : M * (q + 1) * (M * (q + 1) - 4) < p * p * p * p * ((q + 1) * (q + 1)) := by
                  have h1 : M * (q + 1) < p * p * (q + 1) :=
                    Nat.mul_lt_mul_of_pos_right hMlt (by omega)
                  have h2 : M * (q + 1) - 4 < p * p * (q + 1) := by omega
                  have h3 : (p * p * (q + 1)) * (p * p * (q + 1)) = p * p * p * p * ((q + 1) * (q + 1)) := by
                    rw [Nat.mul_assoc (p * p), Nat.mul_left_comm (q + 1) (p * p), ← Nat.mul_assoc,
                        ← Nat.mul_assoc (p * p) p p]
                  rw [← h3]
                  exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
                have h15 : 16 * (p * p * p * p * q * q - 1) < 15 * (p * p * p * p * ((q + 1) * (q + 1))) := by
                  calc 16 * (p * p * p * p * q * q - 1)
                      = Q * (M * (q + 1) * (M * (q + 1) - 4)) := hQeq.symm
                    _ ≤ 15 * (M * (q + 1) * (M * (q + 1) - 4)) := Nat.mul_le_mul_right _ hQle15
                    _ < 15 * (p * p * p * p * ((q + 1) * (q + 1))) := Nat.mul_lt_mul_of_pos_left hub (by decide)
                have hqcoef : 15 * ((q + 1) * (q + 1)) + 1 ≤ 16 * (q * q) := by
                  have : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
                    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
                  rw [this]
                  have : 31 * q ≤ q * q := Nat.mul_le_mul_right q hq31'
                  omega
                have hp4ge : 81 ≤ p * p * p * p := by
                  have h9 : 9 ≤ p * p := Nat.mul_le_mul hp3 hp3
                  have := Nat.mul_le_mul h9 h9
                  rw [← Nat.mul_assoc] at this; exact this
                have h3 : (15 * ((q + 1) * (q + 1)) + 1) * (p * p * p * p) ≤ 16 * (q * q) * (p * p * p * p) :=
                  Nat.mul_le_mul_right _ hqcoef
                rw [Nat.add_mul, Nat.one_mul] at h3
                have h4 : 15 * ((q + 1) * (q + 1)) * (p * p * p * p) = 15 * (p * p * p * p * ((q + 1) * (q + 1))) := by
                  rw [Nat.mul_assoc, Nat.mul_comm ((q + 1) * (q + 1))]
                have h5 : 16 * (q * q) * (p * p * p * p) = 16 * (p * p * p * p * q * q) := by
                  rw [Nat.mul_assoc 16, Nat.mul_comm (q * q), ← Nat.mul_assoc (p * p * p * p) q q]
                rw [h4, h5] at h3
                omega
            by_cases hlead : Q * (q + 1) * (q + 1) ≤ 16 * q * q
            · have hMle : M ≤ p * p - 1 := by dsimp only [M]; omega
              have hMq_ge : 32 ≤ M * (q + 1) := Nat.mul_le_mul hMge8 (by omega : 4 ≤ q + 1)
              have h1 : M * (q + 1) ≤ (p * p - 1) * (q + 1) := Nat.mul_le_mul_right (q + 1) hMle
              have h2 : M * (q + 1) - 4 < (p * p - 1) * (q + 1) := by omega
              have h3' : M * (q + 1) * (M * (q + 1) - 4) < (p * p - 1) * (p * p - 1) * ((q + 1) * (q + 1)) := by
                have hsq : ((p * p - 1) * (q + 1)) * ((p * p - 1) * (q + 1)) =
                    (p * p - 1) * (p * p - 1) * ((q + 1) * (q + 1)) := by
                  rw [Nat.mul_assoc, Nat.mul_left_comm (q + 1) (p * p - 1), ← Nat.mul_assoc]
                rw [← hsq]
                calc M * (q + 1) * (M * (q + 1) - 4)
                    < M * (q + 1) * ((p * p - 1) * (q + 1)) :=
                      Nat.mul_lt_mul_of_pos_left h2 (Nat.mul_pos (by omega) (by omega))
                  _ ≤ (p * p - 1) * (q + 1) * ((p * p - 1) * (q + 1)) :=
                      Nat.mul_le_mul_right _ h1
              have h4 : Q * (M * (q + 1) * (M * (q + 1) - 4)) < 16 * q * q * ((p * p - 1) * (p * p - 1)) := by
                calc Q * (M * (q + 1) * (M * (q + 1) - 4))
                    < Q * ((p * p - 1) * (p * p - 1) * ((q + 1) * (q + 1))) :=
                      Nat.mul_lt_mul_of_pos_left h3' (by omega)
                  _ = Q * (q + 1) * (q + 1) * ((p * p - 1) * (p * p - 1)) := by
                      rw [Nat.mul_comm ((p * p - 1) * (p * p - 1)), ← Nat.mul_assoc Q ((q + 1) * (q + 1)),
                          ← Nat.mul_assoc Q (q + 1) (q + 1)]
                  _ ≤ 16 * q * q * ((p * p - 1) * (p * p - 1)) :=
                      Nat.mul_le_mul_right _ hlead
              have h5 : (p * p - 1) * (p * p - 1) + 1 ≤ p * p * p * p := by
                let P2 := p * p
                have h9 : 9 ≤ P2 := Nat.mul_le_mul hp3 hp3
                have hP4 : P2 * P2 = p * p * p * p := by dsimp only [P2]; rw [← Nat.mul_assoc]
                have hsq' : (P2 - 1) * (P2 - 1) + 2 * P2 - 1 = P2 * P2 := by
                  rw [Nat.sub_mul, Nat.mul_sub_left_distrib, Nat.one_mul, Nat.mul_one]
                  have h2P2 : 2 * P2 ≤ P2 * P2 := Nat.mul_le_mul_right P2 (by omega)
                  omega
                change (P2 - 1) * (P2 - 1) + 1 ≤ p * p * p * p
                omega
              have h6 : 16 * q * q * ((p * p - 1) * (p * p - 1)) + 16 * q * q ≤ 16 * (p * p * p * p * q * q) := by
                have := Nat.mul_le_mul_left (16 * q * q) h5
                rw [Nat.mul_add, Nat.mul_one] at this
                have hcomm : 16 * q * q * (p * p * p * p) = 16 * (p * p * p * p * q * q) := by
                  rw [Nat.mul_assoc 16 q q, Nat.mul_assoc 16 (q * q), Nat.mul_comm (q * q),
                      ← Nat.mul_assoc (p * p * p * p) q q]
                rw [← hcomm]; exact this
              have h16q2 : 16 ≤ 16 * q * q := by
                have : 9 ≤ q * q := Nat.mul_le_mul hq3 hq3
                rw [Nat.mul_assoc 16]; exact Nat.le_mul_of_pos_right 16 (by omega)
              omega
            · let d := Q * (q + 1) * (q + 1) - 16 * q * q
              have hdpos : 0 < d := by omega
              let pmax := (2 * Q * (q + 1) * (q + 1)) / d + 2
              have hplt : p < pmax := by
                by_cases hge : p < pmax
                · exact hge
                · have hpge : 2 * Q * (q + 1) * (q + 1) < d * p := by
                    have hdiv := Nat.div_add_mod (2 * Q * (q + 1) * (q + 1)) d
                    have hmod := Nat.mod_lt (2 * Q * (q + 1) * (q + 1)) hdpos
                    have h1 : d * ((2 * Q * (q + 1) * (q + 1)) / d + 1) ≤ d * p :=
                      Nat.mul_le_mul_left d (by omega)
                    rw [Nat.mul_add, Nat.mul_one] at h1
                    omega
                  have h1 : (p * p - p) * (q + 1) < M * (q + 1) :=
                    Nat.mul_lt_mul_of_pos_right (by dsimp only [M]; omega) (by omega)
                  have h2 : (p * p - p) * (q + 1) < M * (q + 1) - 4 := by
                    dsimp only [M]
                    rw [Nat.add_mul]
                    have : 4 < 2 * (q + 1) := by omega
                    omega
                  have h3 : Q * (q + 1) * (q + 1) * ((p * p - p) * (p * p - p)) <
                      Q * (M * (q + 1) * (M * (q + 1) - 4)) := by
                    have hsq : ((p * p - p) * (q + 1)) * ((p * p - p) * (q + 1)) =
                        (q + 1) * (q + 1) * ((p * p - p) * (p * p - p)) := by
                      rw [Nat.mul_assoc, Nat.mul_left_comm (q + 1) (p * p - p), ← Nat.mul_assoc,
                          Nat.mul_comm ((p * p - p) * (p * p - p))]
                    have hmul := Nat.mul_lt_mul_of_lt_of_lt h1 h2
                    rw [hsq] at hmul
                    have := Nat.mul_lt_mul_of_pos_left hmul (by omega : 0 < Q)
                    rw [← Nat.mul_assoc Q ((q + 1) * (q + 1)), ← Nat.mul_assoc Q (q + 1) (q + 1)] at this
                    exact this
                  have hpp : (p * p - p) * (p * p - p) + 2 * (p * p * p) = p * p * p * p + p * p := by
                    let A2 := p * p
                    have hA2ge : 3 * p ≤ A2 := Nat.mul_le_mul_right p hp3
                    have hA2p : 2 * (A2 * p) ≤ A2 * A2 := by
                      have : 2 * p ≤ A2 := by omega
                      have := Nat.mul_le_mul_left A2 this
                      rwa [← Nat.mul_assoc, Nat.mul_comm A2 2, Nat.mul_assoc 2 A2 p] at this
                    have hid : (A2 - p) * (A2 - p) + 2 * (A2 * p) = A2 * A2 + p * p := by
                      rw [Nat.sub_mul, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
                      have hpA : p * A2 = A2 * p := Nat.mul_comm p A2
                      have hpp_le : p * p ≤ A2 * p := Nat.mul_le_mul_right p (by omega)
                      rw [hpA]; omega
                    change (A2 - p) * (A2 - p) + 2 * (A2 * p) = p * p * p * p + p * p
                    have hP4 : A2 * A2 = p * p * p * p := by dsimp only [A2]; rw [← Nat.mul_assoc]
                    omega
                  have hdp3 : 2 * Q * (q + 1) * (q + 1) * (p * p * p) < d * (p * p * p * p) := by
                    have := Nat.mul_lt_mul_of_pos_right hpge
                      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega) : 0 < p * p * p)
                    have hcomm : d * p * (p * p * p) = d * (p * p * p * p) := by
                      rw [Nat.mul_assoc d p (p * p * p)]
                      congr 1
                      rw [← Nat.mul_assoc p (p * p) p, ← Nat.mul_assoc p p p]
                    rwa [hcomm] at this
                  have hQsplit : Q * (q + 1) * (q + 1) = 16 * q * q + d := by dsimp only [d]; omega
                  have h4 : 16 * (p * p * p * p * q * q) < Q * (q + 1) * (q + 1) * ((p * p - p) * (p * p - p)) := by
                    have hA : Q * (q + 1) * (q + 1) * ((p * p - p) * (p * p - p)) +
                        2 * Q * (q + 1) * (q + 1) * (p * p * p) =
                        Q * (q + 1) * (q + 1) * (p * p * p * p) + Q * (q + 1) * (q + 1) * (p * p) := by
                      have hmul := congrArg (fun t => Q * (q + 1) * (q + 1) * t) hpp
                      rw [Nat.mul_add (Q * (q + 1) * (q + 1)), Nat.mul_add (Q * (q + 1) * (q + 1))] at hmul
                      have h2comm : Q * (q + 1) * (q + 1) * (2 * (p * p * p)) = 2 * Q * (q + 1) * (q + 1) * (p * p * p) := by
                        rw [← Nat.mul_assoc (Q * (q + 1) * (q + 1)) 2 (p * p * p),
                            Nat.mul_comm (Q * (q + 1) * (q + 1)) 2,
                            ← Nat.mul_assoc 2 (Q * (q + 1)) (q + 1), ← Nat.mul_assoc 2 Q (q + 1)]
                      rwa [h2comm] at hmul
                    have hB : Q * (q + 1) * (q + 1) * (p * p * p * p) =
                        16 * (p * p * p * p * q * q) + d * (p * p * p * p) := by
                      rw [hQsplit, Nat.add_mul]
                      have : 16 * q * q * (p * p * p * p) = 16 * (p * p * p * p * q * q) := by
                        rw [Nat.mul_assoc 16 q q, Nat.mul_assoc 16 (q * q), Nat.mul_comm (q * q),
                            ← Nat.mul_assoc (p * p * p * p) q q]
                      rw [this]
                    omega
                  omega
              have hchk := p2q_lowQ_check
              rw [List.all_eq_true] at hchk
              have hchk_q := hchk q (List.mem_range.mpr hqle30)
              have hqb : isPrimeBool q = true := isPrimeBool_of_isPrime hq
              have hqne2 : (q == 2) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
              simp only [hqb, Bool.not_true, hqne2, Bool.false_or, List.all_eq_true] at hchk_q
              have hchk_Q := hchk_q Q (List.mem_range.mpr (by omega))
              have hQne0 : (Q == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
              simp only [hQne0, Bool.false_or, checkP2Q_LowQ, hlead, ↓reduceIte] at hchk_Q
              have hchk_p := allRangeAux_true 12 0 pmax _ hchk_Q p (Nat.zero_le p) hplt
              have hp3' : ¬ p < 3 := by omega
              have hpneq : (p == q) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact heq
              simp only [hp3', decide_false, hpneq, Bool.false_or, bne_iff_ne, ne_eq, decide_eq_true_eq] at hchk_p
              apply hchk_p
              simpa [M, Nat.mul_assoc] using hQeq
          · -- Case Q >= 17: forces Q <= 20 and p <= 34
            have hQ17 : 17 ≤ Q := by omega
            have hQbound : Q * (M * M) < 16 * (p * p * p * p) := by
              have h1 : Q * (M * M * (q * q)) < 16 * (p * p * p * p * q * q) := by
                have := Nat.mul_lt_mul_of_pos_left hlb (by omega : 0 < Q)
                omega
              have h2 : (Q * (M * M)) * (q * q) < (16 * (p * p * p * p)) * (q * q) := by
                rw [Nat.mul_assoc Q, Nat.mul_assoc 16, ← Nat.mul_assoc (p * p * p * p) q q] at *
                exact h1
              exact Nat.lt_of_mul_lt_mul_right h2
            have hQle20 : Q ≤ 20 := by
              have h78 : 7 * (p * p) ≤ 8 * M := by
                dsimp only [M]
                by_cases hp4 : p ≤ 4
                · have : p = 3 := by omega
                  subst this; decide
                · have : (p - 4) * (p - 4) + 8 * p = p * p + 16 := by
                    rw [Nat.sub_mul, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_comm p 4]
                    have hp5 : 5 ≤ p := by omega
                    have h1 : 4 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
                    have h2 : 8 * p - 16 ≤ p * p := by
                      have : 5 * p ≤ p * p := Nat.mul_le_mul_right p hp5
                      -- For p >= 5, (p-4)^2 >= 1 => 8*p - 16 <= p^2? Wait p=5: 40-16=24 <= 25!
                      -- Just prove 4 * p - 16 <= p * p - 4 * p directly: 8 * p <= p * p + 16!
                      -- Wait: (p - 4) * 4 <= (p - 4) * p
                      have hle' : 4 * (p - 4) ≤ p * (p - 4) := Nat.mul_le_mul_right (p - 4) (by omega)
                      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_comm p 4] at hle'
                      omega
                    have h3 : 4 * 4 ≤ 4 * p := Nat.mul_le_mul_left 4 (by omega)
                    omega
                  omega
              have hsq78 : 49 * (p * p * p * p) ≤ 64 * (M * M) := by
                have := Nat.mul_le_mul h78 h78
                have hL : (7 * (p * p)) * (7 * (p * p)) = 49 * (p * p * p * p) := by
                  rw [Nat.mul_assoc 7, Nat.mul_left_comm (p * p) 7, ← Nat.mul_assoc 7 7,
                      ← Nat.mul_assoc (p * p) p p]
                have hR : (8 * M) * (8 * M) = 64 * (M * M) := by
                  rw [Nat.mul_assoc 8, Nat.mul_left_comm M 8, ← Nat.mul_assoc 8 8]
                rwa [hL, hR] at this
              by_cases h21 : Q ≤ 20
              · exact h21
              · have hQ21 : 21 ≤ Q := by omega
                have h1 : 21 * (64 * (M * M)) < 64 * (16 * (p * p * p * p)) := by
                  have := Nat.mul_lt_mul_of_pos_left hQbound (by decide : 0 < 64)
                  have hle : 21 * (64 * (M * M)) ≤ 64 * (Q * (M * M)) := by
                    rw [Nat.mul_left_comm 21 64]; exact Nat.mul_le_mul_left 64 (Nat.mul_le_mul_right _ hQ21)
                  exact Nat.lt_of_le_of_lt hle this
                have h2 : 21 * (49 * (p * p * p * p)) ≤ 21 * (64 * (M * M)) := Nat.mul_le_mul_left 21 hsq78
                omega
            have hple34 : p < 35 := by
              by_cases hp35 : p < 35
              · exact hp35
              · have hp35' : 35 ≤ p := by omega
                have h34 : 34 * (p * p) ≤ 35 * M := by
                  dsimp only [M]
                  have : 35 * p ≤ p * p := Nat.mul_le_mul_right p hp35'
                  omega
                have hsq34 : 1156 * (p * p * p * p) ≤ 1225 * (M * M) := by
                  have := Nat.mul_le_mul h34 h34
                  have hL : (34 * (p * p)) * (34 * (p * p)) = 1156 * (p * p * p * p) := by
                    rw [Nat.mul_assoc 34, Nat.mul_left_comm (p * p) 34, ← Nat.mul_assoc 34 34,
                        ← Nat.mul_assoc (p * p) p p]
                  have hR : (35 * M) * (35 * M) = 1225 * (M * M) := by
                    rw [Nat.mul_assoc 35, Nat.mul_left_comm M 35, ← Nat.mul_assoc 35 35]
                  rwa [hL, hR] at this
                have h1 : 17 * (1225 * (M * M)) < 1225 * (16 * (p * p * p * p)) := by
                  have := Nat.mul_lt_mul_of_pos_left hQbound (by decide : 0 < 1225)
                  have hle : 17 * (1225 * (M * M)) ≤ 1225 * (Q * (M * M)) := by
                    rw [Nat.mul_left_comm 17 1225]; exact Nat.mul_le_mul_left 1225 (Nat.mul_le_mul_right _ hQ17)
                  exact Nat.lt_of_le_of_lt hle this
                have h2 : 17 * (1156 * (p * p * p * p)) ≤ 17 * (1225 * (M * M)) := Nat.mul_le_mul_left 17 hsq34
                omega
            have hchk := p2q_highQ_check
            rw [List.all_eq_true] at hchk
            have hchk_p := hchk p (List.mem_range.mpr hple34)
            have hpb : isPrimeBool p = true := isPrimeBool_of_isPrime hp
            have hpne2 : (p == 2) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
            simp only [hpb, Bool.not_true, hpne2, Bool.false_or, List.all_eq_true] at hchk_p
            have hQin : Q ∈ [17, 18, 19, 20] := by simp; omega
            have hchk_Q := hchk_p Q hQin
            have hnotle : ¬ (16 * p * p * p * p ≤ Q * (p * p - p + 2) * (p * p - p + 2)) := by
              change ¬ (16 * p * p * p * p ≤ Q * M * M)
              rw [Nat.mul_assoc Q M M]
              have h16p : 16 * p * p * p * p = 16 * (p * p * p * p) := by
                rw [Nat.mul_assoc 16 p p, Nat.mul_assoc 16 (p * p) p, Nat.mul_assoc 16 (p * p * p) p]
              omega
            simp only [checkP2Q_HighQ, hnotle, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
              beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hchk_Q
            let A := 16 * p * p * p * p - Q * M * M
            let B := Q * (2 * M * M - 4 * M)
            let C := Q * (M * M - 4 * M) + 16
            let D := B * B + 4 * A * C
            have hApos : 0 < A := by dsimp only [A, M]; omega
            have h4Mle : 4 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
            have hquad : A * (q * q) = B * q + C := by
              have hexp : M * (q + 1) * (M * (q + 1) - 4) =
                  M * M * (q * q) + (2 * M * M - 4 * M) * q + (M * M - 4 * M) := by
                have h1 : M * (q + 1) = M * q + M := by rw [Nat.mul_add, Nat.mul_one]
                rw [h1]
                have h2 : (M * q + M) * (M * q + M - 4) = (M * q + M) * (M * q + (M - 4)) := by
                  congr 1; omega
                rw [h2, Nat.add_mul, Nat.mul_add, Nat.mul_add]
                have h3 : M * q * (M * q) = M * M * (q * q) := by
                  rw [Nat.mul_assoc, Nat.mul_left_comm q M q, ← Nat.mul_assoc]
                have h4 : M * q * (M - 4) = (M * M - 4 * M) * q := by
                  rw [Nat.mul_right_comm, Nat.mul_sub_left_distrib, Nat.mul_comm M 4]
                have h5 : M * (M * q) = M * M * q := by rw [← Nat.mul_assoc]
                have h6 : M * (M - 4) = M * M - 4 * M := by
                  rw [Nat.mul_sub_left_distrib, Nat.mul_comm M 4]
                rw [h3, h4, h5, h6]
                have h7 : (2 * M * M - 4 * M) * q = (M * M - 4 * M) * q + M * M * q := by
                  rw [← Nat.add_mul]
                  congr 1; rw [Nat.mul_assoc 2 M M]; omega
                omega
              rw [hexp, Nat.mul_add, Nat.mul_add] at hQeq
              have h16 : 16 * (p * p * p * p * q * q - 1) = 16 * p * p * p * p * (q * q) - 16 := by
                rw [Nat.mul_sub_left_distrib, Nat.mul_one]
                congr 1
                rw [Nat.mul_assoc (p * p * p * p) q q, ← Nat.mul_assoc 16 (p * p * p * p) (q * q),
                    ← Nat.mul_assoc 16 (p * p * p) p, ← Nat.mul_assoc 16 (p * p) p, ← Nat.mul_assoc 16 p p]
              have hQ1 : Q * (M * M * (q * q)) = Q * M * M * (q * q) := by
                rw [← Nat.mul_assoc Q (M * M) (q * q), ← Nat.mul_assoc Q M M]
              have hQ2 : Q * ((2 * M * M - 4 * M) * q) = B * q := by
                dsimp only [B]; rw [← Nat.mul_assoc]
              rw [h16, hQ1, hQ2] at hQeq
              have hsubA : A * (q * q) = 16 * p * p * p * p * (q * q) - Q * M * M * (q * q) := by
                dsimp only [A]; rw [Nat.sub_mul]
              have h16le : 16 ≤ 16 * p * p * p * p * (q * q) := by
                have hpos : 1 ≤ p * p * p * p * (q * q) :=
                  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
                    (Nat.mul_pos (by omega) (by omega))
                have heq16 : 16 * p * p * p * p * (q * q) = 16 * (p * p * p * p * (q * q)) := by
                  rw [Nat.mul_assoc 16 p p, Nat.mul_assoc 16 (p * p) p,
                      Nat.mul_assoc 16 (p * p * p) p, Nat.mul_assoc 16 (p * p * p * p) (q * q)]
                rw [heq16]; exact Nat.le_mul_of_pos_right 16 hpos
              omega
            have ⟨hB_le, hsqD⟩ := quad_disc_sq hquad (by omega)
            rcases hchk_Q with ⟨hs1, hs2⟩ | ⟨hseq, hndiv⟩
            · exact ne_sq_of_between hs1 hs2 hsqD
            · have hy : 2 * A * q - B = isqrtFast D := eq_of_sq_eq hsqD hseq
              have hsum : B + isqrtFast D = (2 * A) * q := by omega
              rw [hsum, Nat.mul_mod_right] at hndiv
              exact hndiv rfl

end OEIS_A000224

-- Axiom Audit
#print axioms OEIS_A000224.a_mul_coprime
#print axioms OEIS_A000224.a_odd_prime
#print axioms OEIS_A000224.a_odd_prime_pow_even
#print axioms OEIS_A000224.a_odd_prime_pow_odd
#print axioms OEIS_A000224.ordowski_of_odd_prime
#print axioms OEIS_A000224.ordowski_not_even
#print axioms OEIS_A000224.ordowski_not_prime_pow
#print axioms OEIS_A000224.ordowski_not_semiprime
#print axioms OEIS_A000224.ordowski_not_prime_sq_mul_prime
