import LB13S43.Core

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides. E1-17 R_43#, the finite base 4 <= N <= 1483 (exceptions exactly E_43#). -/

namespace LB13
open LB12

/-- trial division. -/
def isPrB (p : ℕ) : Bool := decide (2 ≤ p) && (List.range p).all (fun m => decide (m < 2) || p % m != 0)

theorem isPrB_iff (p : ℕ) : isPrB p = true ↔ p.Prime := by
  rw [Nat.prime_def_lt]
  simp only [isPrB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hd => ?_⟩
    rcases h m hm with h1 | h1
    · have : m ≠ 0 := by rintro rfl; rw [Nat.zero_dvd] at hd; omega
      omega
    · exact absurd (Nat.mod_eq_zero_of_dvd hd) h1
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm => ?_⟩
    by_cases hm2 : m < 2
    · left; exact hm2
    · right; intro h0; have := h m hm (Nat.dvd_of_mod_eq_zero h0); omega

/-- E_43# (lanes/E1/E1-17/PROOFS.md). -/
def E43 : List ℕ := [10, 16, 22, 26, 28, 34, 36, 40, 46, 50, 52, 56, 58, 64, 66, 70, 76, 78, 82, 86, 88, 92, 94, 96, 116, 122]

def PB : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483]

theorem PB_prime : ∀ p ∈ PB, p.Prime := by
  have h : PB.all isPrB = true := by decide +kernel
  intro p hp
  exact (isPrB_iff p).1 (List.all_eq_true.1 h p hp)

def okB (N : ℕ) : Bool := PB.any (fun p => decide (N < 2 * p) && decide (p < N) && Nat.gcd (N - p) 13082761331670030 == 1)

theorem base_pos (N : ℕ) (hN : Even N) (h4 : 4 ≤ N) (hT : N ≤ 1483) (hE : N ∉ E43) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  have key : (List.range 1484).all (fun N => N % 2 == 1 || decide (N < 4) || E43.contains N || okB N) = true := by
    decide +kernel
  have k := List.all_eq_true.1 key N (List.mem_range.2 (by omega))
  have h2 : N % 2 = 0 := Nat.even_iff.1 hN
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at k
  rcases k with ((k | k) | k) | k
  · omega
  · omega
  · exact absurd k hE
  · simp only [okB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at k
    obtain ⟨p, hp, ⟨h1, h2⟩, h3⟩ := k
    exact ⟨p, PB_prime p hp, h1, h2, Nat.coprime_iff_gcd_eq_one.2 h3⟩

theorem base_neg (N : ℕ) (hE : N ∈ E43) :
    ¬ ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 13082761331670030 := by
  rintro ⟨p, hp, h1, h2, h3⟩
  have key : E43.all (fun N => (List.range N).all (fun p => !(isPrB p && decide (N < 2 * p) &&
      Nat.gcd (N - p) 13082761331670030 == 1))) = true := by decide +kernel
  have k := List.all_eq_true.1 (List.all_eq_true.1 key N hE) p (List.mem_range.2 h2)
  have h3' : Nat.gcd (N - p) 13082761331670030 = 1 := Nat.coprime_iff_gcd_eq_one.1 h3
  rw [(isPrB_iff p).2 hp, h3'] at k
  simp [h1] at k

end LB13

#print axioms LB13.base_pos
#print axioms LB13.base_neg
