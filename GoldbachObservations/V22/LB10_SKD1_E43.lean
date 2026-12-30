import Mathlib

namespace V22_LB10_SKD1_E43


/-! LB-10, v22 run15h_1229. Not for circulation: J.S. decides.
SK-D1 (skunk/SK-D/NOTES.md s.5 base cases A_2, B_2) and E4-3 (lanes/E4/E4-3/LAB.md C2: IPR base cases, R2 as corrected).
isP / ptest / MASK / tbl / isP_iff copied verbatim from lean/LB-9/E2_12.lean (LB-9; isP = Nat.Prime for every n). -/

namespace LB10SKD1

/-- G x k = xor over pairs a <= a', a + a' = k of (x a && x a'); x : Fin n -> Bool (index a read as false past n). -/
def rd {n : ℕ} (x : Fin n → Bool) (i : ℕ) : Bool := if h : i < n then x ⟨i, h⟩ else false
def G {n : ℕ} (x : Fin n → Bool) : Fin n → Bool := fun k =>
  (List.range (k.val + 1)).foldr (fun a acc => if 2 * a ≤ k.val then xor acc (rd x a && rd x (k.val - a)) else acc) false

/-- sanity: G x k = x k xor phi_k with phi_k over 1 <= a <= a' (pair a = 0 gives x 0 && x k = x k). -/
theorem G_eq7 : ∀ x : Fin 7 → Bool, x 0 = true → ∀ k : Fin 7,
    G x k = xor (x k) ((List.range k.val).foldr (fun a acc => if 1 ≤ a ∧ 2 * a ≤ k.val then xor acc (rd x a && rd x (k.val - a)) else acc) false) := by
  decide +kernel

/-- (R1): 64 cases. -/
theorem R1 : ∀ x : Fin 7 → Bool, x 0 = true →
    (∀ k : Fin 7, k.val ≤ 5 → (G^[4] x) k = x k) ∧ (G^[4] x) 6 = xor (x 6) (x 1) := by decide +kernel

/-- (R2): truncation k <= 5 (x : Fin 6 -> Bool): G^4 = id, and G^2 != id when x 1 = true (32 cases). -/
theorem R2 : ∀ x : Fin 6 → Bool, x 0 = true → G^[4] x = x ∧ (x 1 = true → G^[2] x ≠ x) := by decide +kernel

/-- product in F_2[t]/t^n. -/
def mulT {n : ℕ} (u v : Fin n → Bool) : Fin n → Bool := fun k =>
  (List.range (k.val + 1)).foldr (fun a acc => xor acc (rd u a && rd v (k.val - a))) false

/-- (R3): Pi = x * Gx * G^2x * G^3x in F_2[t]/t^5 equals 1 + (x 1) t^4 (16 cases). -/
theorem R3 : ∀ x : Fin 5 → Bool, x 0 = true →
    mulT (mulT (mulT x (G x)) (G^[2] x)) (G^[3] x) = (fun k : Fin 5 => decide (k.val = 0) || (decide (k.val = 4) && x 1)) := by
  decide +kernel

end LB10SKD1

namespace LB10E43

/-- (R1): mod 30. -/
theorem R1 : (∀ X < 30, X % 2 = 0 → ∃ q ∈ [5, 7, 11, 13], (X + 30 - q) % 3 ≠ 0 ∧ (X + 30 - q) % 5 ≠ 0) ∧
    (∀ q ∈ [5, 7, 11], ¬ ((2 + 30 - q) % 3 ≠ 0 ∧ (2 + 30 - q) % 5 ≠ 0)) := by decide

/-- (R2) as corrected (17:50:07Z): even residues X mod 210 with no q in {5,7,11,13,17}, gcd(X - q, 210) = 1, are exactly
62 and 98; q = 19 works for both. -/
theorem R2 : (∀ X < 210, X % 2 = 0 →
      ((¬ ∃ q ∈ [5, 7, 11, 13, 17], Nat.gcd ((X + 210 - q) % 210) 210 = 1) ↔ (X = 62 ∨ X = 98))) ∧
    Nat.gcd ((62 + 210 - 19) % 210) 210 = 1 ∧ Nat.gcd ((98 + 210 - 19) % 210) 210 = 1 := by decide +kernel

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

def MASK : ℕ := 72669216430162297230768926392310221586398490235497971965774116814388220046641764729374982648550920330519969261116002043022133012567442903482976604452408544428460838989268253974195523687218406190296121554151882704138129870617605645679151146643665043923990853027681921865048197973322707030126857654123868101789407185633445808954025104298719692025188624137534475063066661557963498353067291572594641840309247532491715805929539584063506099772373153967304916813070429844109034781993169294879931214453212292577865564709062033388198356869580590987288883030277490602385829976211315794292602434690238573651306668

def tbl (n : ℕ) : Bool := (MASK >>> n) % 2 == 1

set_option maxHeartbeats 0 in
theorem tbl_ok : (List.range 2003).all (fun n => tbl n == ptest n) = true := by decide +kernel

def isP (n : ℕ) : Bool := if n < 2003 then tbl n else decide n.Prime

theorem isP_iff (n : ℕ) : isP n = true ↔ n.Prime := by
  unfold isP
  split_ifs with h
  · have := List.all_eq_true.1 tbl_ok n (List.mem_range.2 h)
    rw [beq_iff_eq] at this
    rw [this, ptest_iff n (by omega)]
  · exact decide_eq_true_iff


def cnt (X p : ℕ) : ℕ := ((Finset.Ioc p (X - p)).filter (fun s => s.Prime ∧ Nat.gcd (X - s) 30 = 1)).card
def cntB (X p : ℕ) : ℕ := ((Finset.Ioc p (X - p)).filter (fun s => isP s = true ∧ Nat.gcd (X - s) 30 = 1)).card

theorem cnt_eq (X p : ℕ) : cnt X p = cntB X p := by
  unfold cnt cntB
  congr 1
  apply Finset.filter_congr
  intro s _
  rw [isP_iff]

def gap (p q : ℕ) : Bool := (List.range q).all (fun m => !(decide (p < m) && isP m))

def chkR3 : Bool := (List.range 401).all (fun X => decide (X < 10) || X % 2 == 1 ||
  (List.range 49).all (fun p => (List.range 49).all (fun q =>
    !(isP p && isP q && decide (3 ≤ p) && decide (p < q) && decide (2 * q ≤ X) && gap p q) ||
    cntB X p == cntB X q + (if Nat.gcd (X - q) 30 = 1 then 1 else 0) + (if 7 ≤ p ∧ isP (X - p) = true then 1 else 0))))

set_option maxHeartbeats 0 in
theorem chkR3_ok : chkR3 = true := by decide +kernel

/-- (R3) step identity: for even X in [10, 400] and consecutive odd primes p < p' with 2p' <= X and p' < 49:
#{primes s in (p, X-p] : gcd(X-s,30)=1} = #{primes s in (p', X-p'] : gcd(X-s,30)=1} + [gcd(X-p',30)=1] + [p >= 7, X-p prime]. -/
theorem R3 (X p p' : ℕ) (hX1 : 10 ≤ X) (hX2 : X ≤ 400) (hXe : X % 2 = 0) (hp : p.Prime) (hp' : p'.Prime) (h3 : 3 ≤ p)
    (hpp : p < p') (hcons : ∀ m, p < m → m < p' → ¬ m.Prime) (h2 : 2 * p' ≤ X) (h49 : p' < 49) :
    cnt X p = cnt X p' + (if Nat.gcd (X - p') 30 = 1 then 1 else 0) + (if 7 ≤ p ∧ (X - p).Prime then 1 else 0) := by
  have h := chkR3_ok
  simp only [chkR3, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hh := h X (by omega)
  rcases hh with (hh | hh) | hh
  · omega
  · omega
  have := hh p (by omega) p' h49
  rw [cnt_eq, cnt_eq]
  have hiff : (7 ≤ p ∧ (X - p).Prime) ↔ (7 ≤ p ∧ isP (X - p) = true) := by rw [isP_iff]
  simp only [hiff]
  rcases this with h' | h'
  · exfalso
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h'
    have hg : gap p p' = true := by
      simp only [gap, List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      intro m hm
      by_cases hpm : p < m
      · right; rw [Bool.eq_false_iff]; intro hc; exact hcons m hpm hm ((isP_iff m).1 hc)
      · left; exact hpm
    rcases h' with (((((h' | h') | h') | h') | h') | h')
    · rw [(isP_iff p).2 hp] at h'; exact Bool.noConfusion h'
    · rw [(isP_iff p').2 hp'] at h'; exact Bool.noConfusion h'
    · exact h' h3
    · exact h' hpp
    · exact h' h2
    · rw [hg] at h'; exact Bool.noConfusion h'
  · exact h'

end LB10E43



end V22_LB10_SKD1_E43
