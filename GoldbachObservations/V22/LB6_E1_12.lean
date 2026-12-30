import Mathlib

namespace V22_LB6_E1_12

/-! LB-6 (Lean bench): request E1-12 (2026-12-29T11:49Z), finite check, source lanes/E1/E1-12/PROOFS.md s.4.
For even N in [4, 2000]: no prime p with N/2 < p < N and gcd(N - p, m) = 1 iff N in the listed set, for m = 510510, 9699690, 30030.
N/2 < p is written N < 2 * p (same for even N). Template: LB-4 E1_10.lean R4 (ptest bridge, Bool checker, decide +kernel).
Not for circulation: J.S. decides. -/

namespace LB6E112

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

def Ex (N : ℕ) (Q : ℕ → Prop) : Prop := ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Q (N - p)

def exB (N : ℕ) (c : ℕ → Bool) : Bool :=
  (List.range N).any (fun i => ptest (N - 1 - i) && decide (N < 2 * (N - 1 - i)) && c (N - (N - 1 - i)))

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


def chk (m : ℕ) (L : List ℕ) (N : ℕ) : Bool :=
  N % 2 == 1 || N < 4 || (exB N (fun n => Nat.gcd n m == 1) == !(L.contains N))

theorem chk_510510 : (List.range 2001).all (chk 510510 [10, 16, 22, 26, 28, 34, 36, 40, 46, 58]) = true := by
  decide +kernel
theorem chk_9699690 :
    (List.range 2001).all (chk 9699690 [10, 16, 22, 26, 28, 34, 36, 40, 46, 50, 56, 58, 86]) = true := by
  decide +kernel
theorem chk_30030 : (List.range 2001).all (chk 30030 [10, 16, 22, 26, 28, 34]) = true := by decide +kernel

lemma R_of {m : ℕ} {L : List ℕ} (h : (List.range 2001).all (chk m L) = true) (N : ℕ) (h4 : 4 ≤ N)
    (h2 : N ≤ 2000) (he : N % 2 = 0) : ¬ Ex N (fun n => Nat.gcd n m = 1) ↔ N ∈ L := by
  have hc := of_all h N h2
  simp only [chk, show (N % 2 == 1) = false by simp; omega, show decide (N < 4) = false by simp; omega,
    Bool.false_or] at hc
  rw [ex_of_bool (by omega) (fun n => by simp) hc]
  simp

/-- E1-12: for even N in [4, 2000], no prime p in (N/2, N) with gcd(N - p, m) = 1 iff N in the list -/
theorem E1_12 (N : ℕ) (h4 : 4 ≤ N) (h2 : N ≤ 2000) (he : N % 2 = 0) :
    (¬ Ex N (fun n => Nat.gcd n 510510 = 1) ↔ N ∈ [10, 16, 22, 26, 28, 34, 36, 40, 46, 58]) ∧
    (¬ Ex N (fun n => Nat.gcd n 9699690 = 1) ↔ N ∈ [10, 16, 22, 26, 28, 34, 36, 40, 46, 50, 56, 58, 86]) ∧
    (¬ Ex N (fun n => Nat.gcd n 30030 = 1) ↔ N ∈ [10, 16, 22, 26, 28, 34]) :=
  ⟨R_of chk_510510 N h4 h2 he, R_of chk_9699690 N h4 h2 he, R_of chk_30030 N h4 h2 he⟩

end LB6E112



end V22_LB6_E1_12
