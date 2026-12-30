import Mathlib

namespace V22_LB4_E1_10

/-! LB-4 (Lean bench): request E1-10 (X34+, X64-X68), finite claims R1-R5, source lanes/E1/E1-10/PROOFS.md.
b(N), q(N) exactly as in the E1-8 request (LB-3/E1_8.lean): b(N) = 2 (N ≤ 7), 3 (N ≤ 20), 5 (N ≤ 148), 7 (N ≤ 1096), else 11;
q(N) = least prime r ≥ b(N) with ¬ r ∣ N (predicate IsQ N (b N) r; existence and uniqueness proved);
qs(N) = least prime not dividing N (predicate IsQ N 0 r).
Method (LB-1/LB-3): Bool certificate checkers, decide +kernel, bridges to Nat.Prime via ptest (trial division by 2..79, < 6400).
Not for circulation: J.S. decides. -/

namespace LB4E110

def ptest (n : ℕ) : Bool :=
  2 ≤ n && (List.range 78).all (fun j => n < (j + 2) * (j + 2) || n % (j + 2) != 0)

theorem ptest_iff (n : ℕ) (h : n < 6400) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
    have h80 : m < 80 := by nlinarith
    have hm : m - 2 + 2 = m := by omega
    rcases hall (m - 2) (by omega) with h' | h'
    · rw [hm] at h'; omega
    · rw [hm] at h'; exact h' (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, hall⟩
    refine ⟨h2, fun j _ => ?_⟩
    by_cases hlt : n < (j + 2) * (j + 2)
    · exact Or.inl hlt
    · right
      intro hmod
      exact hall (j + 2) (by omega) (Nat.le_sqrt.mpr (by omega)) (Nat.dvd_of_mod_eq_zero hmod)

def b (N : ℕ) : ℕ := if N ≤ 7 then 2 else if N ≤ 20 then 3 else if N ≤ 148 then 5 else if N ≤ 1096 then 7 else 11

/-- r is the least prime ≥ lo not dividing N -/
def IsQ (N lo r : ℕ) : Prop :=
  r.Prime ∧ lo ≤ r ∧ ¬ r ∣ N ∧ ∀ r', r'.Prime → lo ≤ r' → ¬ r' ∣ N → r ≤ r'

/-- ∃ p prime, N < 2p, p < N, Q (N - p) -/
def Ex (N : ℕ) (Q : ℕ → Prop) : Prop := ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Q (N - p)

/-! ### computable versions -/

def qB (N lo : ℕ) : ℕ :=
  ((List.range 100).find? (fun r => decide (lo ≤ r) && ptest r && N % r != 0)).getD 100

def qOK (N lo : ℕ) : Bool :=
  let q := qB N lo
  decide (q < 100) && decide (lo ≤ q) && ptest q && N % q != 0 &&
    (List.range q).all (fun r => !(decide (lo ≤ r) && ptest r) || N % r == 0)

/-- downward scan p = N-1, N-2, ..., 0 -/
def exB (N : ℕ) (c : ℕ → Bool) : Bool :=
  (List.range N).any (fun i => ptest (N - 1 - i) && decide (N < 2 * (N - 1 - i)) && c (N - (N - 1 - i)))

/-! ### bridges -/

theorem qOK_spec (N lo : ℕ) (h : qOK N lo = true) :
    IsQ N lo (qB N lo) ∧ ∀ r, IsQ N lo r → r = qB N lo := by
  simp only [qOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hq100, hbq⟩, hpq⟩, hnd⟩, hmin⟩ := h
  have hqP : (qB N lo).Prime := (ptest_iff _ (by omega)).mp hpq
  have hQ : IsQ N lo (qB N lo) := by
    refine ⟨hqP, hbq, fun hd => hnd (Nat.mod_eq_zero_of_dvd hd), fun r' hr' hb' hnd' => ?_⟩
    by_contra hlt
    push Not at hlt
    rcases hmin r' hlt with h | h
    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
      rcases h with h | h
      · exact h hb'
      · rw [(ptest_iff r' (by omega)).mpr hr'] at h; exact absurd h (by simp)
    · exact hnd' (Nat.dvd_of_mod_eq_zero h)
  exact ⟨hQ, fun r hr =>
    le_antisymm (hr.2.2.2 _ hQ.1 hQ.2.1 hQ.2.2.1) (hQ.2.2.2 _ hr.1 hr.2.1 hr.2.2.1)⟩

theorem exB_iff (N : ℕ) (hN : N < 6400) (Q : ℕ → Prop) (c : ℕ → Bool) (hc : ∀ n, Q n ↔ c n = true) :
    Ex N Q ↔ exB N c = true := by
  unfold Ex exB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, hp, h1, h2, h3⟩
    refine ⟨N - 1 - p, List.mem_range.mpr (by omega), ?_⟩
    rw [show N - 1 - (N - 1 - p) = p by omega]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨(ptest_iff p (by omega)).mpr hp, h1⟩, (hc _).mp h3⟩
  · rintro ⟨i, hi, hb⟩
    have hi' := List.mem_range.mp hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact ⟨N - 1 - i, (ptest_iff _ (by omega)).mp hb.1.1, hb.1.2, by omega, (hc _).mpr hb.2⟩

lemma contains_iff (L : List ℕ) (N : ℕ) : L.contains N = true ↔ N ∈ L := List.contains_iff_mem

/-- generic: a pointwise Bool check over a range gives the statement for every N in it -/
lemma of_all {B : ℕ} {c : ℕ → Bool} (h : (List.range (B + 1)).all c = true) (N : ℕ) (hN : N ≤ B) :
    c N = true := List.all_eq_true.mp h N (List.mem_range.mpr (by omega))

/-- an `Ex` statement with a q-type modulus, from one Bool fact -/
lemma ex_of_bool {N : ℕ} (hN : N < 6400) {Q : ℕ → Prop} {c : ℕ → Bool} (hc : ∀ n, Q n ↔ c n = true)
    {L : List ℕ} (h : (exB N c == !(L.contains N)) = true) : Ex N Q ↔ N ∉ L := by
  rw [exB_iff N hN Q c hc, ← contains_iff]
  simp only [beq_iff_eq] at h
  rw [h]; cases L.contains N <;> simp

/-! ### R1: odd N, 5 ≤ N ≤ 2000, q(N) | N - p -/

def L1 : List ℕ := [9, 11, 15, 25, 31, 35, 37, 59]

def chk1 (N : ℕ) : Bool :=
  N % 2 == 0 || N < 5 || (qOK N (b N) && (exB N (fun n => n % qB N (b N) == 0) == !(L1.contains N)))

theorem chk1_all : (List.range 2001).all chk1 = true := by decide +kernel

theorem E1_10_R1 (N : ℕ) (h5 : 5 ≤ N) (h2 : N ≤ 2000) (ho : N % 2 = 1) :
    (∃ r, IsQ N (b N) r) ∧ ∀ r, IsQ N (b N) r → (Ex N (fun m => r ∣ m) ↔ N ∉ L1) := by
  have hc := of_all chk1_all N h2
  simp only [chk1, show (N % 2 == 0) = false by simp; omega, show decide (N < 5) = false by simp; omega,
    Bool.false_or, Bool.and_eq_true] at hc
  obtain ⟨hq, hx⟩ := qOK_spec N _ hc.1
  refine ⟨⟨_, hq⟩, fun r hr => ?_⟩
  rw [hx r hr]
  exact ex_of_bool (by omega) (fun n => by simp [Nat.dvd_iff_mod_eq_zero]) hc.2

/-! ### R2: even N, 4 ≤ N ≤ 2000, qs(N) | N - p -/

def L2 : List ℕ := [4, 6]

def chk2 (N : ℕ) : Bool :=
  N % 2 == 1 || N < 4 || (qOK N 0 && (exB N (fun n => n % qB N 0 == 0) == !(L2.contains N)))

theorem chk2_all : (List.range 2001).all chk2 = true := by decide +kernel

theorem E1_10_R2 (N : ℕ) (h4 : 4 ≤ N) (h2 : N ≤ 2000) (he : N % 2 = 0) :
    (∃ r, IsQ N 0 r) ∧ ∀ r, IsQ N 0 r → (Ex N (fun m => r ∣ m) ↔ N ∉ L2) := by
  have hc := of_all chk2_all N h2
  simp only [chk2, show (N % 2 == 1) = false by simp; omega, show decide (N < 4) = false by simp; omega,
    Bool.false_or, Bool.and_eq_true] at hc
  obtain ⟨hq, hx⟩ := qOK_spec N _ hc.1
  refine ⟨⟨_, hq⟩, fun r hr => ?_⟩
  rw [hx r hr]
  exact ex_of_bool (by omega) (fun n => by simp [Nat.dvd_iff_mod_eq_zero]) hc.2

/-! ### R3: even N, 4 ≤ N ≤ 2000, ¬ q(N) | N - p -/

def L3 : List ℕ := [10]

def chk3 (N : ℕ) : Bool :=
  N % 2 == 1 || N < 4 || (qOK N (b N) && (exB N (fun n => n % qB N (b N) != 0) == !(L3.contains N)))

theorem chk3_all : (List.range 2001).all chk3 = true := by decide +kernel

theorem E1_10_R3 (N : ℕ) (h4 : 4 ≤ N) (h2 : N ≤ 2000) (he : N % 2 = 0) :
    (∃ r, IsQ N (b N) r) ∧ ∀ r, IsQ N (b N) r → (Ex N (fun m => ¬ r ∣ m) ↔ N ≠ 10) := by
  have hc := of_all chk3_all N h2
  simp only [chk3, show (N % 2 == 1) = false by simp; omega, show decide (N < 4) = false by simp; omega,
    Bool.false_or, Bool.and_eq_true] at hc
  obtain ⟨hq, hx⟩ := qOK_spec N _ hc.1
  refine ⟨⟨_, hq⟩, fun r hr => ?_⟩
  rw [hx r hr, ex_of_bool (by omega) (fun n => by simp [Nat.dvd_iff_mod_eq_zero]) hc.2]
  simp [L3]

/-! ### R4: even N, 4 ≤ N ≤ 2400, Coprime (N - p) m for m = 30, 210, 2310 -/

def chk4 (m : ℕ) (L : List ℕ) (N : ℕ) : Bool :=
  N % 2 == 1 || N < 4 || (exB N (fun n => Nat.gcd n m == 1) == !(L.contains N))

theorem chk4_30 : (List.range 2401).all (chk4 30 [10, 16, 22]) = true := by decide +kernel
theorem chk4_210 : (List.range 2401).all (chk4 210 [10, 16, 22, 26]) = true := by decide +kernel
theorem chk4_2310 : (List.range 2401).all (chk4 2310 [10, 16, 22, 26, 28, 34]) = true := by decide +kernel

lemma R4_of {m : ℕ} {L : List ℕ} (h : (List.range 2401).all (chk4 m L) = true) (N : ℕ) (h4 : 4 ≤ N)
    (h2 : N ≤ 2400) (he : N % 2 = 0) : Ex N (fun n => Nat.Coprime n m) ↔ N ∉ L := by
  have hc := of_all h N h2
  simp only [chk4, show (N % 2 == 1) = false by simp; omega, show decide (N < 4) = false by simp; omega,
    Bool.false_or] at hc
  exact ex_of_bool (by omega) (fun n => by simp [Nat.Coprime]) hc

theorem E1_10_R4 (N : ℕ) (h4 : 4 ≤ N) (h2 : N ≤ 2400) (he : N % 2 = 0) :
    (Ex N (fun n => Nat.Coprime n 30) ↔ N ∉ [10, 16, 22]) ∧
    (Ex N (fun n => Nat.Coprime n 210) ↔ N ∉ [10, 16, 22, 26]) ∧
    (Ex N (fun n => Nat.Coprime n 2310) ↔ N ∉ [10, 16, 22, 26, 28, 34]) :=
  ⟨R4_of chk4_30 N h4 h2 he, R4_of chk4_210 N h4 h2 he, R4_of chk4_2310 N h4 h2 he⟩

/-! ### R5: Theorem G, small moduli -/

def n0 (q : ℕ) : ℕ := if q = 3 then 5 else if q = 4 then 6 else if q = 5 then 29 else if q = 6 then 5
  else if q = 7 then 41 else 21

/-- ∃ p prime, p % q = a, n < p ≤ 2n (scan p = 2n, 2n-1, ..., n+1) -/
def apB (q a n : ℕ) : Bool := (List.range n).any (fun i => ptest (2 * n - i) && (2 * n - i) % q == a)

theorem apB_iff (q a n : ℕ) (hn : n ≤ 3000) :
    apB q a n = true ↔ ∃ p, p.Prime ∧ p % q = a ∧ n < p ∧ p ≤ 2 * n := by
  unfold apB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, hb⟩
    have hi' := List.mem_range.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact ⟨2 * n - i, (ptest_iff _ (by omega)).mp hb.1, hb.2, by omega, by omega⟩
  · rintro ⟨p, hp, h1, h2, h3⟩
    refine ⟨2 * n - p, List.mem_range.mpr (by omega), ?_⟩
    rw [show 2 * n - (2 * n - p) = p by omega]
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨(ptest_iff p (by omega)).mpr hp, h1⟩

def chk5 (q : ℕ) : Bool :=
  (List.range q).all (fun a => Nat.gcd a q != 1 ||
    (List.range 1001).all (fun n => decide (n ≤ n0 q) || apB q a n)) &&
  (List.range q).any (fun a => Nat.gcd a q == 1 && !apB q a (n0 q))

theorem chk5_all : [3, 4, 5, 6, 7, 8].all chk5 = true := by decide +kernel

theorem E1_10_R5 (q : ℕ) (hq : q ∈ ({3, 4, 5, 6, 7, 8} : Finset ℕ)) :
    (∀ a < q, Nat.Coprime a q → ∀ n, n0 q < n → n ≤ 1000 →
      ∃ p, p.Prime ∧ p % q = a ∧ n < p ∧ p ≤ 2 * n) ∧
    (∃ a < q, Nat.Coprime a q ∧ ¬ ∃ p, p.Prime ∧ p % q = a ∧ n0 q < p ∧ p ≤ 2 * n0 q) := by
  have hc : chk5 q = true := by
    have := List.all_eq_true.mp chk5_all q
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    apply this; simp only [List.mem_cons, List.not_mem_nil]; omega
  have hn0 : n0 q ≤ 41 := by unfold n0; split_ifs <;> omega
  simp only [chk5, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨hA, a, ha, hcop, hno⟩ := hc
  refine ⟨fun a ha hcop n hn1 hn2 => ?_, ⟨a, ha, hcop, ?_⟩⟩
  · rcases hA a ha with h | h
    · exact absurd hcop h
    · rcases h n (by omega) with h' | h'
      · omega
      · exact (apB_iff q a n (by omega)).mp h'
  · rw [← apB_iff q a (n0 q) (by omega), hno]; simp

end LB4E110



end V22_LB4_E1_10
