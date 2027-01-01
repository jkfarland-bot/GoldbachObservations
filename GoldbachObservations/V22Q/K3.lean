import Mathlib

/-!
# E2-15: Theorem K3 (v22 run, lanes/E2/E2-15/OBS.md O9, s.2)

A cell of column `a` at row `b` is *unit-coloured [c.c]* when `a + b` is odd, `a - b ≥ 9`,
`a - b` and `a + b` are both composite and both prime to 3.
* `k3`: for every `a ≥ 116` some row `b ≤ 102` carries such a cell (covering mod 30030).
* `k3_exceptions`: for `2 ≤ a < 2000` column `a` has no such cell iff `a` is one of 54 values,
  the last being 83.
-/

namespace V22Q_K3

def Cell (a b : ℕ) : Prop :=
  1 ≤ b ∧ (a + b) % 2 = 1 ∧ 9 ≤ a - b ∧ b ≤ a ∧ ¬ (a - b).Prime ∧ ¬ (a + b).Prime ∧
    (a - b) % 3 ≠ 0 ∧ (a + b) % 3 ≠ 0

instance (a b : ℕ) : Decidable (Cell a b) := by unfold Cell; infer_instance

def HasCell (a : ℕ) : Prop := ∃ b < a, Cell a b

instance (a : ℕ) : Decidable (HasCell a) := by unfold HasCell; infer_instance

def Q (r b : ℕ) : Prop :=
  (r + b) % 2 = 1 ∧ (r + 30030 - b) % 3 ≠ 0 ∧ (r + b) % 3 ≠ 0 ∧
  ((r + 30030 - b) % 5 = 0 ∨ (r + 30030 - b) % 7 = 0 ∨ (r + 30030 - b) % 11 = 0 ∨
    (r + 30030 - b) % 13 = 0) ∧
  ((r + b) % 5 = 0 ∨ (r + b) % 7 = 0 ∨ (r + b) % 11 = 0 ∨ (r + b) % 13 = 0)

instance (r b : ℕ) : Decidable (Q r b) := by unfold Q; infer_instance

def chk (r : ℕ) : Bool := (List.range 102).any (fun b => decide (Q r (b + 1)))

lemma chk_sound {r : ℕ} (h : chk r = true) : ∃ b, 1 ≤ b ∧ b ≤ 102 ∧ Q r b := by
  unfold chk at h
  obtain ⟨b, hb, hq⟩ := List.any_eq_true.mp h
  exact ⟨b + 1, by omega, by simp at hb; omega, of_decide_eq_true hq⟩

/-- `chkFrom s n` checks residues `s, s+1, ..., s+n-1` -/
def chkFrom (s : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => chk s && chkFrom (s + 1) n

lemma chkFrom_sound : ∀ n s, chkFrom s n = true → ∀ r, s ≤ r → r < s + n → chk r = true := by
  intro n
  induction n with
  | zero => intro s _ r h1 h2; omega
  | succ n ih =>
    intro s h r h1 h2
    simp only [chkFrom, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | lt
    · subst e; exact h.1
    · exact ih (s + 1) h.2 r (by omega) (by omega)

set_option maxRecDepth 100000 in
lemma c0 : chkFrom 0 5005 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c1 : chkFrom 5005 5005 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c2 : chkFrom 10010 5005 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c3 : chkFrom 15015 5005 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c4 : chkFrom 20020 5005 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c5 : chkFrom 25025 5005 = true := by decide +kernel

lemma cover (r : ℕ) (hr : r < 30030) : chk r = true := by
  by_cases h0 : r < 5005
  · exact chkFrom_sound _ _ c0 r (by omega) (by omega)
  by_cases h1 : r < 10010
  · exact chkFrom_sound _ _ c1 r (by omega) (by omega)
  by_cases h2 : r < 15015
  · exact chkFrom_sound _ _ c2 r (by omega) (by omega)
  by_cases h3 : r < 20020
  · exact chkFrom_sound _ _ c3 r (by omega) (by omega)
  by_cases h4 : r < 25025
  · exact chkFrom_sound _ _ c4 r (by omega) (by omega)
  · exact chkFrom_sound _ _ c5 r (by omega) (by omega)

lemma not_prime_of_mod {m l : ℕ} (hl : 2 ≤ l) (h : m % l = 0) (hlt : l < m) : ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd l (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega

/-- Theorem K3 -/
theorem k3 (a : ℕ) (ha : 116 ≤ a) : ∃ b, b ≤ 102 ∧ Cell a b := by
  obtain ⟨b, hb1, hb2, q1, q2, q3, q4, q5⟩ := chk_sound (cover (a % 30030) (Nat.mod_lt _ (by norm_num)))
  refine ⟨b, hb2, hb1, by omega, by omega, by omega, ?_, ?_, by omega, by omega⟩
  · rcases q4 with h | h | h | h
    · exact not_prime_of_mod (l := 5) (by norm_num) (by omega) (by omega)
    · exact not_prime_of_mod (l := 7) (by norm_num) (by omega) (by omega)
    · exact not_prime_of_mod (l := 11) (by norm_num) (by omega) (by omega)
    · exact not_prime_of_mod (l := 13) (by norm_num) (by omega) (by omega)
  · rcases q5 with h | h | h | h
    · exact not_prime_of_mod (l := 5) (by norm_num) (by omega) (by omega)
    · exact not_prime_of_mod (l := 7) (by norm_num) (by omega) (by omega)
    · exact not_prime_of_mod (l := 11) (by norm_num) (by omega) (by omega)
    · exact not_prime_of_mod (l := 13) (by norm_num) (by omega) (by omega)

def E107 : Finset ℕ := {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
  22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 39, 41, 43, 44, 46, 47, 48, 49, 53,
  54, 59, 61, 62, 64, 68, 69, 74, 76, 83}

lemma E107_card : E107.card = 54 := by decide

set_option maxRecDepth 100000 in
lemma small_cols : ∀ a ∈ Finset.Ico 2 116, (¬ HasCell a ↔ a ∈ E107) := by
  decide +kernel

/-- the complete list of columns with no unit-coloured [c.c] cell -/
theorem k3_exceptions (a : ℕ) (ha : 2 ≤ a) : ¬ HasCell a ↔ a ∈ E107 := by
  by_cases h : a < 116
  · exact small_cols a (by simp; omega)
  · have hn : a ∉ E107 := by simp [E107]; omega
    simp only [hn, iff_false, not_not]
    obtain ⟨b, hb, hc⟩ := k3 a (by omega)
    exact ⟨b, by omega, hc⟩

/-- colour-parity law (O10) -/
theorem colour_parity (a b : ℕ) (hc : Cell a b) : (a % 3 = 0 ↔ b % 3 ≠ 0) := by
  obtain ⟨_, _, h9, hb, _, _, h1, h2⟩ := hc
  have ha3 : a % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hb3 : b % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases x : a % 3 <;> interval_cases y : b % 3 <;> omega

end V22Q_K3

#print axioms V22Q_K3.k3
#print axioms V22Q_K3.k3_exceptions
#print axioms V22Q_K3.colour_parity
