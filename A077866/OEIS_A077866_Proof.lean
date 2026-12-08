/-!
# Formal Proof of Clark Kimberling's Conjecture on OEIS A077866

**Conjecture (Clark Kimberling, OEIS A077866, Sep 27 2022):**
Let `b(n)` be the number of subsets `S` of `{1, 2, ..., n}` having more than one element
such that `(sum of least two elements of S) = max(S)`.
Then `b(0) = b(1) = b(2) = 0` and `b(n + 3) = a(n)` for all `n ≥ 0`,
where `a(n)` is OEIS A077866: the power series expansion of
`(1 - x)⁻¹ / (1 - x - 2*x² + 2*x³)`.

This file is a **100% self-contained, dependency-free Lean 4 proof**
(zero external packages, zero custom axioms, zero `sorry`).
-/

namespace OEIS_A077866

/-! ## 1. Subset enumeration of `{1, ..., n}` and faithfulness lemmas -/

/-- `[lo, lo + 1, ..., lo + len - 1]`. -/
def rangeI : Nat → Nat → List Nat
  | _, 0 => []
  | lo, k + 1 => lo :: rangeI (lo + 1) k

/-- All order-preserving subsequences (subsets) of a list. -/
def subseqs : List α → List (List α)
  | [] => [[]]
  | a :: xs => subseqs xs ++ (subseqs xs).map (a :: ·)

/-- All subsets of `{1, 2, ..., n}`, represented as strictly increasing lists. -/
def allSubsets (n : Nat) : List (List Nat) :=
  subseqs (rangeI 1 n)

theorem rangeI_length (lo len : Nat) : (rangeI lo len).length = len := by
  induction len generalizing lo with
  | zero => rfl
  | succ k ih => simp [rangeI, ih]

theorem rangeI_append_singleton (lo len : Nat) :
    rangeI lo (len + 1) = rangeI lo len ++ [lo + len] := by
  induction len generalizing lo with
  | zero => simp [rangeI]
  | succ k ih =>
    change lo :: rangeI (lo + 1) (k + 1) = lo :: (rangeI (lo + 1) k ++ [lo + (k + 1)])
    rw [ih (lo + 1), show lo + 1 + k = lo + (k + 1) by omega]

theorem subseqs_length (xs : List α) : (subseqs xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [subseqs, ih, Nat.pow_succ, Nat.mul_two]

/-- Faithfulness check 1: `allSubsets n` contains exactly `2^n` subsets. -/
theorem allSubsets_length (n : Nat) : (allSubsets n).length = 2 ^ n := by
  rw [allSubsets, subseqs_length, rangeI_length]

theorem mem_rangeI_bounds {lo len z : Nat} (h : z ∈ rangeI lo len) :
    lo ≤ z ∧ z < lo + len := by
  induction len generalizing lo with
  | zero => simp [rangeI] at h
  | succ k ih =>
    simp only [rangeI, List.mem_cons] at h
    rcases h with rfl | h'
    · omega
    · have ⟨h1, h2⟩ := ih h'
      omega

theorem mem_subseqs_subset {xs s : List α} (hs : s ∈ subseqs xs) :
    ∀ z ∈ s, z ∈ xs := by
  induction xs generalizing s with
  | nil =>
    simp only [subseqs, List.mem_singleton] at hs
    subst hs
    intro z hz
    simp at hz
  | cons a xs ih =>
    simp only [subseqs, List.mem_append, List.mem_map] at hs
    rcases hs with h1 | ⟨t, ht, rfl⟩
    · intro z hz
      exact List.mem_cons_of_mem a (ih h1 z hz)
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih ht z hz')

/-- Strictly increasing predicate on lists of natural numbers. -/
def StrictlyInc : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ StrictlyInc (y :: rest)

theorem strictlyInc_cons {a : Nat} {t : List Nat}
    (hbound : ∀ z ∈ t, a < z) (ht : StrictlyInc t) : StrictlyInc (a :: t) := by
  cases t with
  | nil => trivial
  | cons y rest =>
    exact ⟨hbound y List.mem_cons_self, ht⟩

theorem mem_subseqs_strictlyInc {lo len : Nat} {s : List Nat}
    (hs : s ∈ subseqs (rangeI lo len)) : StrictlyInc s := by
  induction len generalizing lo s with
  | zero =>
    simp only [rangeI, subseqs, List.mem_singleton] at hs
    subst hs; trivial
  | succ k ih =>
    simp only [rangeI, subseqs, List.mem_append, List.mem_map] at hs
    rcases hs with h1 | ⟨t, ht, rfl⟩
    · exact ih h1
    · refine strictlyInc_cons ?_ (ih ht)
      intro z hz
      have hmem := mem_subseqs_subset ht z hz
      have ⟨hge, _⟩ := mem_rangeI_bounds hmem
      omega

/-- Faithfulness check 2: every element of `allSubsets n` is strictly increasing
    with all elements in `{1, ..., n}`. -/
theorem allSubsets_valid_elements {n : Nat} {s : List Nat} (hs : s ∈ allSubsets n) :
    StrictlyInc s ∧ ∀ z ∈ s, 1 ≤ z ∧ z ≤ n := by
  refine ⟨mem_subseqs_strictlyInc hs, ?_⟩
  intro z hz
  have ⟨h1, h2⟩ := mem_rangeI_bounds (mem_subseqs_subset hs z hz)
  omega

theorem nodup_map_cons {a : α} {ls : List (List α)} (h : ls.Nodup) :
    (ls.map (a :: ·)).Nodup := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons, List.map_cons, List.mem_map] at h ⊢
    exact ⟨fun ⟨y, hy, heq⟩ => h.1 ((List.cons.inj heq).2 ▸ hy), ih h.2⟩

theorem subseqs_nodup {lo len : Nat} : (subseqs (rangeI lo len)).Nodup := by
  induction len generalizing lo with
  | zero => simp [rangeI, subseqs]
  | succ k ih =>
    simp only [rangeI, subseqs]
    rw [List.nodup_append]
    refine ⟨ih, nodup_map_cons ih, ?_⟩
    intro s hs t ht hEq
    subst hEq
    rw [List.mem_map] at ht
    rcases ht with ⟨u, _, hu⟩
    subst hu
    have hmem := mem_subseqs_subset hs lo List.mem_cons_self
    have ⟨hge, _⟩ := mem_rangeI_bounds hmem
    omega

/-- Faithfulness check 3: `allSubsets n` has no duplicate subsets. -/
theorem allSubsets_nodup (n : Nat) : (allSubsets n).Nodup :=
  subseqs_nodup

/-! ## 2. Kimberling's subset condition and `b(n)` -/

/-- For a strictly increasing list `S` (representing a subset of `{1, ..., n}`),
    `isValidSubset S` holds iff `S` has at least 2 elements and
    `(least element) + (second-least element) = (maximum element)`. -/
def isValidSubset : List Nat → Bool
  | x :: y :: rest => x + y == (y :: rest).getLast (List.cons_ne_nil y rest)
  | _ => false

/-- `b(n)` is the number of subsets `S ⊆ {1, ..., n}` with `|S| ≥ 2` such that
    the sum of the least two elements of `S` equals `max(S)`. -/
def b (n : Nat) : Nat :=
  ((allSubsets n).filter isValidSubset).length

/-! ## 3. Core combinatorial counting proof -/

/-- General filter-length decomposition when appending one new element to a list. -/
theorem filter_subseqs_append_length (p : List α → Bool) (xs : List α) (a : α) :
    ((subseqs (xs ++ [a])).filter p).length =
      ((subseqs xs).filter p).length +
      ((subseqs xs).filter (fun s => p (s ++ [a]))).length := by
  induction xs generalizing p with
  | nil =>
    cases h1 : p [] <;> cases h2 : p [a] <;> simp [subseqs, h1, h2]
  | cons x xs ih =>
    simp only [List.cons_append, subseqs, List.filter_append, List.length_append,
      List.filter_map, List.length_map]
    have h1 := ih p
    have h2 := ih (fun s => p (x :: s))
    have hcomp : (p ∘ (x :: ·)) = (fun s => p (x :: s)) := rfl
    have hcomp2 : ((fun s => p (s ++ [a])) ∘ (x :: ·)) = (fun s => p (x :: (s ++ [a]))) := by
      funext s; simp
    rw [hcomp, hcomp2]
    omega

/-- Number of subsequences of `xs` whose head element equals `y`. -/
def countHead (y : Nat) (xs : List Nat) : Nat :=
  ((subseqs xs).filter (fun s => match s with | h :: _ => h == y | [] => false)).length

theorem countHead_cons (y a : Nat) (xs : List Nat) :
    countHead y (a :: xs) = countHead y xs + if a = y then 2 ^ xs.length else 0 := by
  simp only [countHead, subseqs, List.filter_append, List.length_append, List.filter_map,
    List.length_map]
  congr 1
  by_cases h : a = y
  · subst h
    have hfilt : (subseqs xs).filter ((fun s => match s with | h :: _ => h == a | [] => false) ∘ (a :: ·)) = subseqs xs := by
      apply List.filter_eq_self.mpr
      intro s _; simp
    rw [hfilt, subseqs_length]
    simp
  · have hfilt : (subseqs xs).filter ((fun s => match s with | h :: _ => h == y | [] => false) ∘ (a :: ·)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s _; simp [h]
    rw [hfilt]
    simp [h]

theorem countHead_rangeI (y lo len : Nat) :
    countHead y (rangeI lo len) =
      if lo ≤ y ∧ y < lo + len then 2 ^ (lo + len - 1 - y) else 0 := by
  induction len generalizing lo with
  | zero =>
    simp [countHead, rangeI, subseqs]
    omega
  | succ k ih =>
    rw [rangeI, countHead_cons, ih (lo + 1), rangeI_length]
    by_cases heq : lo = y
    · subst heq
      have hnot : ¬ (lo + 1 ≤ lo ∧ lo < lo + 1 + k) := by omega
      have hyes : lo ≤ lo ∧ lo < lo + (k + 1) := by omega
      simp [hnot, hyes]
    · by_cases h1 : lo + 1 ≤ y ∧ y < lo + 1 + k
      · have h2 : lo ≤ y ∧ y < lo + (k + 1) := by omega
        simp [heq, h1, h2]
      · have h2 : ¬ (lo ≤ y ∧ y < lo + (k + 1)) := by omega
        simp [heq, h1, h2]

/-- Number of subsequences of `xs` with at least 2 elements whose first two elements sum to `m`. -/
def countPairSum (m : Nat) (xs : List Nat) : Nat :=
  ((subseqs xs).filter (fun s => match s with | x :: y :: _ => x + y == m | _ => false)).length

theorem countPairSum_cons (m a : Nat) (xs : List Nat) :
    countPairSum m (a :: xs) =
      countPairSum m xs + if a ≤ m then countHead (m - a) xs else 0 := by
  simp only [countPairSum, subseqs, List.filter_append, List.length_append, List.filter_map,
    List.length_map]
  congr 1
  by_cases h : a ≤ m
  · simp only [h, ↓reduceIte, countHead]
    congr 1
    apply List.filter_congr
    intro s _
    cases s with
    | nil => rfl
    | cons y rest =>
      simp only [Function.comp_apply]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      omega
  · simp only [h, ↓reduceIte]
    have hnil : (subseqs xs).filter ((fun s => match s with | x :: y :: _ => x + y == m | _ => false) ∘ (a :: ·)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s _
      cases s with
      | nil => simp
      | cons y rest =>
        simp only [Function.comp_apply, beq_iff_eq]
        omega
    rw [hnil]
    rfl

theorem two_pow_pred_add (k : Nat) (hk : 1 ≤ k) :
    2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ m =>
    simp [Nat.pow_succ, Nat.mul_two]

/-- Exact telescoping evaluation of `countPairSum (n + 1)` on the suffix `{lo, ..., n}`. -/
theorem countPairSum_suffix (n : Nat) :
    ∀ len lo, lo + len = n + 1 → 1 ≤ lo →
      countPairSum (n + 1) (rangeI lo len) =
        if 2 * lo ≤ n then 2 ^ (n / 2) - 2 ^ (lo - 1) else 0 := by
  intro len
  induction len with
  | zero =>
    intro lo hsum _
    have hgt : ¬ (2 * lo ≤ n) := by omega
    simp [countPairSum, rangeI, subseqs, hgt]
  | succ k ih =>
    intro lo hsum hlo
    rw [rangeI, countPairSum_cons]
    have hih := ih (lo + 1) (by omega) (by omega)
    have hle : lo ≤ n + 1 := by omega
    rw [hih]
    simp only [hle, ↓reduceIte, countHead_rangeI]
    by_cases h2 : 2 * lo ≤ n
    · have hcond : lo + 1 ≤ n + 1 - lo ∧ n + 1 - lo < lo + 1 + k := by omega
      have hexp : lo + 1 + k - 1 - (n + 1 - lo) = lo - 1 := by omega
      simp only [h2, hcond, hexp, and_self, ↓reduceIte]
      by_cases hnext : 2 * (lo + 1) ≤ n
      · simp only [hnext, ↓reduceIte]
        have hsub : lo + 1 - 1 = lo := by omega
        rw [hsub]
        have hpow_le : 2 ^ lo ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have hpow_step := two_pow_pred_add lo hlo
        rw [hpow_step] at hpow_le ⊢
        generalize 2 ^ (n / 2) = A at hpow_le ⊢
        generalize 2 ^ (lo - 1) = B at hpow_le ⊢
        omega
      · simp only [hnext, ↓reduceIte, Nat.zero_add]
        have hmid : n / 2 = lo := by omega
        rw [hmid, two_pow_pred_add lo hlo]
        exact (Nat.add_sub_cancel _ _).symm
    · have hnext : ¬ (2 * (lo + 1) ≤ n) := by omega
      have hcond : ¬ (lo + 1 ≤ n + 1 - lo ∧ n + 1 - lo < lo + 1 + k) := by omega
      simp [h2, hnext, hcond]

/-- Number of subsets of `{1, ..., n + 1}` with maximum `n + 1` satisfying Kimberling's condition
    equals `2 ^ (n / 2) - 1`. -/
theorem countPairSum_full (n : Nat) :
    countPairSum (n + 1) (rangeI 1 n) = 2 ^ (n / 2) - 1 := by
  have h := countPairSum_suffix n n 1 (by omega) (by omega)
  rw [h]
  by_cases h2 : 2 ≤ n
  · have h2' : 2 * 1 ≤ n := by omega
    simp [h2']
  · have h2' : ¬ (2 * 1 ≤ n) := by omega
    have hdiv : n / 2 = 0 := by omega
    simp [h2', hdiv]

theorem getLast_append_singleton (xs : List α) (a : α) :
    (xs ++ [a]).getLast (List.append_ne_nil_of_right_ne_nil xs (List.cons_ne_nil a [])) = a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append]
    rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil xs (List.cons_ne_nil a []))]
    exact ih

/-- Fundamental step recurrence for Kimberling's sequence: `b(n + 1) = b(n) + (2^(n / 2) - 1)`. -/
theorem b_succ (n : Nat) : b (n + 1) = b n + (2 ^ (n / 2) - 1) := by
  unfold b allSubsets
  rw [rangeI_append_singleton, show 1 + n = n + 1 by omega]
  rw [filter_subseqs_append_length]
  congr 1
  rw [← countPairSum_full n, countPairSum]
  congr 1
  apply List.filter_congr
  intro s hs
  cases s with
  | nil => simp [isValidSubset]
  | cons x t =>
    cases t with
    | nil =>
      have ⟨hge, _⟩ := mem_rangeI_bounds (mem_subseqs_subset hs x List.mem_cons_self)
      simp only [List.singleton_append, isValidSubset, List.getLast_singleton]
      exact beq_false_of_ne (by omega)
    | cons y rest =>
      simp only [List.cons_append, isValidSubset]
      have hlast : (y :: (rest ++ [n + 1])).getLast (List.cons_ne_nil y _) = n + 1 := by
        simpa [List.cons_append] using getLast_append_singleton (y :: rest) (n + 1)
      rw [hlast]

/-! ## 4. Closed forms, recurrence, and generating function of OEIS A077866 -/

/-- Base cases of Kimberling's conjecture: `b(0) = b(1) = b(2) = 0`. -/
theorem kimberling_base_cases : b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [b_succ]; rfl
  · simp [b_succ]; rfl

/-- Exact closed-form formulas for even and odd indices (matching OEIS A077866 / Gregory Simay). -/
theorem b_closed_form (k : Nat) :
    b (2 * k + 3) + (2 * k + 5) = 3 * 2 ^ (k + 1) ∧
    b (2 * k + 4) + (2 * k + 6) = 2 ^ (k + 3) := by
  induction k with
  | zero =>
    have hb0 : b 0 = 0 := rfl
    have hb1 : b 1 = 0 := by rw [b_succ, hb0]
    have hb2 : b 2 = 0 := by rw [b_succ, hb1]
    have hb3 : b 3 = 1 := by rw [b_succ, hb2]
    have hb4 : b 4 = 2 := by rw [b_succ, hb3]
    simp [hb3, hb4]
  | succ k ih =>
    have ⟨heven, hodd⟩ := ih
    have hstep1 : b (2 * (k + 1) + 3) = b (2 * k + 4) + (2 ^ (k + 2) - 1) := by
      have := b_succ (2 * k + 4)
      have hdiv : (2 * k + 4) / 2 = k + 2 := by omega
      rw [hdiv] at this
      simpa [show 2 * (k + 1) + 3 = 2 * k + 4 + 1 by omega] using this
    have hstep2 : b (2 * (k + 1) + 4) = b (2 * (k + 1) + 3) + (2 ^ (k + 2) - 1) := by
      have := b_succ (2 * k + 5)
      have hdiv : (2 * k + 5) / 2 = k + 2 := by omega
      rw [hdiv] at this
      simpa [show 2 * (k + 1) + 4 = 2 * k + 5 + 1 by omega,
             show 2 * (k + 1) + 3 = 2 * k + 5 by omega] using this
    have hp1 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
    have hp0 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hp2 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hp3 : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hp_even : 2 ^ (k + 1 + 1) = 2 ^ (k + 2) := rfl
    omega

/-- Four-term step recurrence satisfied by `b(n + 3)` directly matching OEIS A077866:
    `a(n + 4) = 2*a(n + 3) + a(n + 2) - 4*a(n + 1) + 2*a(n)` (stated without Nat truncation). -/
theorem b_recurrence (n : Nat) :
    b (n + 7) + 4 * b (n + 4) = 2 * b (n + 6) + b (n + 5) + 2 * b (n + 3) := by
  have h1 : b (n + 7) = b (n + 6) + (2 ^ ((n + 4) / 2) * 2 - 1) := by
    have := b_succ (n + 6)
    have hd : (n + 6) / 2 = (n + 4) / 2 + 1 := by omega
    rw [hd, Nat.pow_succ] at this
    exact this
  have h2 : b (n + 6) = b (n + 5) + (2 ^ ((n + 3) / 2) * 2 - 1) := by
    have := b_succ (n + 5)
    have hd : (n + 5) / 2 = (n + 3) / 2 + 1 := by omega
    rw [hd, Nat.pow_succ] at this
    exact this
  have h3 : b (n + 5) = b (n + 4) + (2 ^ ((n + 4) / 2) - 1) := b_succ (n + 4)
  have h4 : b (n + 4) = b (n + 3) + (2 ^ ((n + 3) / 2) - 1) := b_succ (n + 3)
  have hp1 : 1 ≤ 2 ^ ((n + 4) / 2) := Nat.one_le_pow _ _ (by omega)
  have hp2 : 1 ≤ 2 ^ ((n + 3) / 2) := Nat.one_le_pow _ _ (by omega)
  omega

/-- Canonical definition of OEIS A077866 via its linear recurrence over `Int`
    (equivalent to `(1 - x)⁻¹ / (1 - x - 2*x² + 2*x³)`). -/
def A077866 : Nat → Int
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 8
  | n + 4 => 2 * A077866 (n + 3) + A077866 (n + 2) - 4 * A077866 (n + 1) + 2 * A077866 n

/-- **Main Theorem 1 (Clark Kimberling's Conjecture, recurrence form):**
    `b(0) = b(1) = b(2) = 0` and for every `n : Nat`, `(b (n + 3) : Int) = A077866 n`. -/
theorem kimberling_conjecture_A077866 :
    b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 0 ∧ ∀ n : Nat, (b (n + 3) : Int) = A077866 n := by
  refine ⟨kimberling_base_cases.1, kimberling_base_cases.2.1, kimberling_base_cases.2.2, ?_⟩
  intro n
  have hstrong : ∀ m : Nat, ∀ k ≤ m, (b (k + 3) : Int) = A077866 k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hb3 : b 3 = 1 := by rw [b_succ, kimberling_base_cases.2.2]
      simp [hb3, A077866]
    | succ m ih =>
      intro k hk
      by_cases hle : k ≤ m
      · exact ih k hle
      · have hkeq : k = m + 1 := by omega
        subst hkeq
        match m with
        | 0 =>
          have hb3 : b 3 = 1 := by rw [b_succ, kimberling_base_cases.2.2]
          have hb4 : b 4 = 2 := by rw [b_succ, hb3]
          simp [hb4, A077866]
        | 1 =>
          have hb3 : b 3 = 1 := by rw [b_succ, kimberling_base_cases.2.2]
          have hb4 : b 4 = 2 := by rw [b_succ, hb3]
          have hb5 : b 5 = 5 := by rw [b_succ, hb4]
          simp [hb5, A077866]
        | 2 =>
          have hb3 : b 3 = 1 := by rw [b_succ, kimberling_base_cases.2.2]
          have hb4 : b 4 = 2 := by rw [b_succ, hb3]
          have hb5 : b 5 = 5 := by rw [b_succ, hb4]
          have hb6 : b 6 = 8 := by rw [b_succ, hb5]
          simp [hb6, A077866]
        | j + 3 =>
          have h0 : (b (j + 3) : Int) = A077866 j := ih j (by omega)
          have h1 : (b (j + 4) : Int) = A077866 (j + 1) := by
            simpa [show j + 1 + 3 = j + 4 by omega] using ih (j + 1) (by omega)
          have h2 : (b (j + 5) : Int) = A077866 (j + 2) := by
            simpa [show j + 2 + 3 = j + 5 by omega] using ih (j + 2) (by omega)
          have h3 : (b (j + 6) : Int) = A077866 (j + 3) := by
            simpa [show j + 3 + 3 = j + 6 by omega] using ih (j + 3) (by omega)
          have hrec := b_recurrence j
          have hidx : j + 3 + 1 + 3 = j + 7 := by omega
          rw [hidx]
          simp only [A077866]
          omega
  exact hstrong n n (Nat.le_refl n)

/-! ## 5. Direct formal power series (generating function) verification -/

/-- Cauchy product (multiplication in the formal power series ring `ℤ[[x]]`). -/
def fpsMul (f g : Nat → Int) (k : Nat) : Int :=
  (List.range (k + 1)).foldl (fun acc j => acc + f j * g (k - j)) 0

/-- The factor `1 - x` in `ℤ[[x]]`. -/
def polyOneMinusX : Nat → Int
  | 0 => 1
  | 1 => -1
  | _ => 0

/-- The factor `1 - x - 2*x² + 2*x³` in `ℤ[[x]]`. -/
def polyCubic : Nat → Int
  | 0 => 1
  | 1 => -1
  | 2 => -2
  | 3 => 2
  | _ => 0

/-- The product `(1 - x) * (1 - x - 2*x² + 2*x³) = 1 - 2*x - x² + 4*x³ - 2*x⁴`. -/
def denomPoly : Nat → Int :=
  fpsMul polyOneMinusX polyCubic

theorem denomPoly_eval :
    denomPoly 0 = 1 ∧ denomPoly 1 = -2 ∧ denomPoly 2 = -1 ∧
    denomPoly 3 = 4 ∧ denomPoly 4 = -2 ∧ ∀ j ≥ 5, denomPoly j = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro j hj
  unfold denomPoly fpsMul
  have hfold : ∀ (m : Nat) (acc : Int),
      (List.range m).foldl (fun a i => a + polyOneMinusX i * polyCubic (j - i)) acc = acc := by
    intro m
    induction m with
    | zero => intro acc; rfl
    | succ m ihm =>
      intro acc
      rw [List.range_succ, List.foldl_append, ihm]
      simp only [List.foldl_cons, List.foldl_nil]
      have hterm : polyOneMinusX m * polyCubic (j - m) = 0 := by
        match m with
        | 0 =>
          match hjm : j - 0 with
          | 0 | 1 | 2 | 3 => omega
          | _ + 4 => simp [polyCubic]
        | 1 =>
          match hjm : j - 1 with
          | 0 | 1 | 2 | 3 => omega
          | _ + 4 => simp [polyCubic]
        | _ + 2 => simp [polyOneMinusX]
      rw [hterm, Int.add_zero]
  exact hfold (j + 1) 0

/-- **Main Theorem 2 (Exact Generating Function Identity in `ℤ[[x]]`):**
    `(1 - x) * (1 - x - 2*x² + 2*x³) * (∑_{n≥0} b(n + 3) xⁿ) = 1`. -/
theorem kimberling_generating_function (k : Nat) :
    fpsMul (fpsMul polyOneMinusX polyCubic) (fun n => (b (n + 3) : Int)) k =
      if k = 0 then 1 else 0 := by
  have hb2 : b 2 = 0 := kimberling_base_cases.2.2
  have hb3 : b 3 = 1 := by rw [b_succ, hb2]
  have hb4 : b 4 = 2 := by rw [b_succ, hb3]
  have hb5 : b 5 = 5 := by rw [b_succ, hb4]
  have hb6 : b 6 = 8 := by rw [b_succ, hb5]
  have ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := denomPoly_eval
  change fpsMul denomPoly (fun n => (b (n + 3) : Int)) k = if k = 0 then 1 else 0
  match k with
  | 0 =>
    simp [fpsMul, hd0, hb3]
  | 1 =>
    simp [fpsMul, List.range_succ, hd0, hd1, hb3, hb4]
  | 2 =>
    simp [fpsMul, List.range_succ, hd0, hd1, hd2, hb3, hb4, hb5]
  | 3 =>
    simp [fpsMul, List.range_succ, hd0, hd1, hd2, hd3, hb3, hb4, hb5, hb6]
  | n + 4 =>
    have hne : n + 4 ≠ 0 := Nat.succ_ne_zero _
    simp only [hne, ↓reduceIte]
    unfold fpsMul
    have htail : ∀ (r : Nat) (acc : Int),
        (List.range (r + 5)).foldl (fun a j => a + denomPoly j * (b (n + 4 - j + 3) : Int)) acc =
        (List.range 5).foldl (fun a j => a + denomPoly j * (b (n + 4 - j + 3) : Int)) acc := by
      intro r
      induction r with
      | zero => intro acc; rfl
      | succ r ihr =>
        intro acc
        rw [show r + 1 + 5 = (r + 5) + 1 by omega, List.range_succ, List.foldl_append, ihr]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [hd5 (r + 5) (by omega)]
        simp
    have hsplit := htail n 0
    rw [show n + 4 + 1 = n + 5 by omega, hsplit]
    simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hd0, hd1, hd2, hd3, hd4]
    have hrec := b_recurrence n
    have ha4 : n + 4 - 0 + 3 = n + 7 := by omega
    have ha3 : n + 4 - 1 + 3 = n + 6 := by omega
    have ha2 : n + 4 - 2 + 3 = n + 5 := by omega
    have ha1 : n + 4 - 3 + 3 = n + 4 := by omega
    have ha0 : n + 4 - 4 + 3 = n + 3 := by omega
    rw [ha4, ha3, ha2, ha1, ha0]
    omega

end OEIS_A077866

-- Print all axioms used by the main theorems (verifying zero `sorryAx` and zero custom axioms)
#print axioms OEIS_A077866.allSubsets_length
#print axioms OEIS_A077866.allSubsets_valid_elements
#print axioms OEIS_A077866.allSubsets_nodup
#print axioms OEIS_A077866.kimberling_conjecture_A077866
#print axioms OEIS_A077866.kimberling_generating_function
#print axioms OEIS_A077866.b_closed_form
