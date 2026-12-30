import Mathlib

namespace V22_LB3_E1_8

/-! LB-3 (Lean bench): request E1-8 (X34 R_LIN), finite part, lanes/E1/E1-8/PROOF.md s.5.
b(N) = 2 (N ≤ 7), 3 (N ≤ 20), 5 (N ≤ 148), 7 (N ≤ 1096), 11 otherwise (the request's log-free thresholds);
q(N) = least prime r ≥ b(N) with ¬ r ∣ N (characterised by the predicate IsQ; existence and uniqueness proved).
Claim: for every even N, 4 ≤ N ≤ 2000: (∃ p prime, N < 2p, p < N, q(N) ∣ N - p) ↔ N ∉ {4, 6, 26, 40}.
Not for circulation: J.S. decides. -/

namespace LB3E18

/-- trial division by 2..79; correct for n < 6400 (copied from LB-1 prelude) -/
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

/-- r is q(N): the least prime r ≥ b(N) not dividing N -/
def IsQ (N r : ℕ) : Prop :=
  r.Prime ∧ b N ≤ r ∧ ¬ r ∣ N ∧ ∀ r', r'.Prime → b N ≤ r' → ¬ r' ∣ N → r ≤ r'

def RLIN (N r : ℕ) : Prop := ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ r ∣ N - p

/-- computable q: first r in [0, 100) with r ≥ b, ptest r, N % r ≠ 0 (100 if none) -/
def qB (N : ℕ) : ℕ := ((List.range 100).find? (fun r => decide (b N ≤ r) && ptest r && N % r != 0)).getD 100

def rlinB (N r : ℕ) : Bool := (List.range N).any (fun p => ptest p && decide (N < 2 * p) && (N - p) % r == 0)

def chk (N : ℕ) : Bool :=
  let q := qB N
  decide (q < 100) && decide (b N ≤ q) && ptest q && N % q != 0 &&
    (List.range q).all (fun r => !(decide (b N ≤ r) && ptest r) || N % r == 0) &&
    (rlinB N q == !([4, 6, 26, 40].contains N))

theorem chk_all : (List.range 2001).all (fun N => N % 2 == 1 || N < 4 || chk N) = true := by decide +kernel

theorem E1_8_main (N : ℕ) (h4 : 4 ≤ N) (h2 : N ≤ 2000) (he : N % 2 = 0) :
    (∃ r, IsQ N r) ∧ ∀ r, IsQ N r → (RLIN N r ↔ N ∉ ({4, 6, 26, 40} : Finset ℕ)) := by
  have hc : chk N = true := by
    have := List.all_eq_true.mp chk_all N (List.mem_range.mpr (by omega))
    simpa [show N % 2 ≠ 1 by omega, show ¬ N < 4 by omega] using this
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨hq100, hbq⟩, hpq⟩, hnd⟩, hmin⟩, hrl⟩ := hc
  have hqP : (qB N).Prime := (ptest_iff _ (by omega)).mp hpq
  have hQ : IsQ N (qB N) := by
    refine ⟨hqP, hbq, fun hd => hnd (Nat.mod_eq_zero_of_dvd hd), fun r' hr' hb' hnd' => ?_⟩
    by_contra hlt
    push Not at hlt
    rcases hmin r' hlt with h | h
    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
      rcases h with h | h
      · exact h hb'
      · rw [(ptest_iff r' (by omega)).mpr hr'] at h; exact absurd h (by simp)
    · exact hnd' (Nat.dvd_of_mod_eq_zero h)
  have huniq : ∀ r, IsQ N r → r = qB N := fun r hr =>
    le_antisymm (hr.2.2.2 _ hQ.1 hQ.2.1 hQ.2.2.1) (hQ.2.2.2 _ hr.1 hr.2.1 hr.2.2.1)
  refine ⟨⟨_, hQ⟩, fun r hr => ?_⟩
  rw [huniq r hr]
  have hR : RLIN N (qB N) ↔ rlinB N (qB N) = true := by
    unfold RLIN rlinB
    rw [List.any_eq_true]
    constructor
    · rintro ⟨p, hp, h1, h2, h3⟩
      refine ⟨p, List.mem_range.mpr h2, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨(ptest_iff p (by omega)).mpr hp, h1⟩, Nat.mod_eq_zero_of_dvd h3⟩
    · rintro ⟨p, hpm, hb⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      have hpN := List.mem_range.mp hpm
      exact ⟨p, (ptest_iff p (by omega)).mp hb.1.1, hb.1.2, hpN, Nat.dvd_of_mod_eq_zero hb.2⟩
  rw [hR, hrl]
  have hmem : ([4, 6, 26, 40] : List ℕ).contains N = true ↔ N ∈ ({4, 6, 26, 40} : Finset ℕ) := by
    rw [List.contains_iff_mem]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
  rw [← hmem]
  cases ([4, 6, 26, 40] : List ℕ).contains N <;> simp

end LB3E18



end V22_LB3_E1_8
