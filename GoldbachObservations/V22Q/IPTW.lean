import Mathlib

/-!
# E4-5: Theorem IP-TW (v22 run, lanes/E4/E4-5/LAB.md H5)

`c X p` = number of primes in `(p, X - p]`.
* `mod5_cover` (R1): for even `X ≥ 62` one of `X-3, X-5, X-11, X-17, X-29` is a multiple of 5 above 5.
* `twinZ` (R2, Lemma TWIN-Z): for a twin pair `p, p+2` with `p + 2 ≤ X/2`,
  `c X p = c X (p+2) + 1 + [X - p prime]`.
* `iptw_small` (R3) and `iptw`: the parities of `c X ·` on twin primes `≤ X/2` are both attained
  for every even `X ≥ 6` except `X ∈ {6, 8, 10, 16, 22}`.
-/

namespace V22Q_IPTW

def c (X p : ℕ) : ℕ := ((Finset.Ioc p (X - p)).filter Nat.Prime).card

/-- `p` is a member of a twin prime pair -/
def Twin (p : ℕ) : Prop := p.Prime ∧ ((p - 2).Prime ∨ (p + 2).Prime)

instance : DecidablePred Twin := fun _ => by unfold Twin; infer_instance

/-- both parities of `c X ·` occur on the twin primes `≤ X/2` -/
def BothTw (X : ℕ) : Prop :=
  (∃ p ∈ Finset.range (X / 2 + 1), Twin p ∧ c X p % 2 = 0) ∧
  (∃ p ∈ Finset.range (X / 2 + 1), Twin p ∧ c X p % 2 = 1)

instance (X : ℕ) : Decidable (BothTw X) := by unfold BothTw; infer_instance

theorem mod5_cover (X : ℕ) (hX : 62 ≤ X) :
    ∃ p ∈ ({3, 5, 11, 17, 29} : Finset ℕ), 5 ∣ X - p ∧ 5 < X - p := by
  have : X % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases h : X % 5
  · exact ⟨5, by simp, by omega, by omega⟩
  · exact ⟨11, by simp, by omega, by omega⟩
  · exact ⟨17, by simp, by omega, by omega⟩
  · exact ⟨3, by simp, by omega, by omega⟩
  · exact ⟨29, by simp, by omega, by omega⟩

lemma pc_succ (n : ℕ) :
    Nat.primeCounting (n + 1) = Nat.primeCounting n + if (n + 1).Prime then 1 else 0 := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]

lemma card_Ioc_prime {a b : ℕ} (h : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card + Nat.primeCounting a = Nat.primeCounting b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs : Finset.Ioc a (n + 1) = insert (n + 1) (Finset.Ioc a n) := by
      ext x; simp; omega
    rw [hs, Finset.filter_insert, pc_succ]
    by_cases hp : (n + 1).Prime
    · simp only [hp, ite_true]
      rw [Finset.card_insert_of_notMem (by simp)]
      omega
    · simp only [hp, ite_false]
      omega

lemma even_not_prime {m : ℕ} (hm : 2 < m) (he : m % 2 = 0) : ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega

theorem twinZ {X p : ℕ} (hX : X % 2 = 0) (hp : p.Prime) (hp2 : (p + 2).Prime)
    (hle : p + 2 ≤ X / 2) :
    c X p = c X (p + 2) + 1 + if (X - p).Prime then 1 else 0 := by
  have hpne : p ≠ 2 := by rintro rfl; exact absurd hp2 (by norm_num)
  have hpo : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with h | h
    · exact absurd h hpne
    · exact h
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h1 := card_Ioc_prime (a := p) (b := X - p) (by omega)
  have h2 := card_Ioc_prime (a := p + 2) (b := X - (p + 2)) (by omega)
  have e1 : Nat.primeCounting (p + 2) = Nat.primeCounting p + 1 := by
    rw [pc_succ, pc_succ, ite_eq_right (even_not_prime (by omega) (by omega)), ite_eq_left hp2]
  have e2 : Nat.primeCounting (X - p) = Nat.primeCounting (X - (p + 2)) +
      (if (X - p).Prime then 1 else 0) := by
    have hx : X - p = X - (p + 2) + 1 + 1 := by omega
    rw [hx, pc_succ, pc_succ, ite_eq_right (even_not_prime (by omega) (by omega))]
    simp
  unfold c
  omega

theorem iptw_small : ∀ X ∈ Finset.Icc 6 61, X % 2 = 0 →
    (BothTw X ↔ X ∉ ({6, 8, 10, 16, 22} : Finset ℕ)) := by
  decide +kernel

lemma twin_list : ∀ p ∈ ({3, 5, 11, 17, 29} : Finset ℕ), p.Prime ∧ (p + 2).Prime := by
  decide

lemma twin_of (p : ℕ) (h : p.Prime ∧ (p + 2).Prime) : Twin p ∧ Twin (p + 2) :=
  ⟨⟨h.1, Or.inr h.2⟩, ⟨h.2, Or.inl (by simpa using h.1)⟩⟩

theorem iptw_large (X : ℕ) (hX : 62 ≤ X) (he : X % 2 = 0) : BothTw X := by
  obtain ⟨p, hpS, h5, hgt⟩ := mod5_cover X hX
  obtain ⟨hp, hp2⟩ := twin_list p hpS
  have hp29 : p ≤ 29 := by simp at hpS; omega
  have hcomp : ¬ (X - p).Prime := by
    intro hq
    rcases hq.eq_one_or_self_of_dvd 5 h5 with h | h <;> omega
  have hz := twinZ he hp hp2 (by omega)
  rw [ite_eq_right hcomp] at hz
  obtain ⟨t1, t2⟩ := twin_of p ⟨hp, hp2⟩
  have m1 : p ∈ Finset.range (X / 2 + 1) := by simp; omega
  have m2 : p + 2 ∈ Finset.range (X / 2 + 1) := by simp; omega
  rcases Nat.mod_two_eq_zero_or_one (c X p) with h | h
  · exact ⟨⟨p, m1, t1, h⟩, ⟨p + 2, m2, t2, by omega⟩⟩
  · exact ⟨⟨p + 2, m2, t2, by omega⟩, ⟨p, m1, t1, h⟩⟩

/-- Theorem IP-TW -/
theorem iptw (X : ℕ) (h6 : 6 ≤ X) (he : X % 2 = 0) :
    BothTw X ↔ X ∉ ({6, 8, 10, 16, 22} : Finset ℕ) := by
  by_cases h : X ≤ 61
  · exact iptw_small X (by simp; omega) he
  · have : X ∉ ({6, 8, 10, 16, 22} : Finset ℕ) := by simp; omega
    simp only [this, not_false_eq_true, iff_true]
    exact iptw_large X (by omega) he

end V22Q_IPTW

#print axioms V22Q_IPTW.iptw
#print axioms V22Q_IPTW.twinZ
