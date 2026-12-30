import Mathlib

namespace V22_LB8_E1_13_Step1


/-! E1-13 R_23# chain, step 1 (lanes/E1/E1-13/chain23.out): the 60 largest primes below 2e7 form a universal set for
R = {3,5,...,23}; hence every even N in [2e7, 39997832] has a prime p in (N/2, N) with gcd(N - p, 223092870) = 1.
Universality is certified by a pruned DFS checker (chk) proved sound here and evaluated by the kernel (decide).
The prune is chain.c's: if the sum over the remaining moduli r of the largest residue class of the alive set mod r is
below the alive count, some alive p avoids every remaining condition. LB-8, v22 run15h_1229. -/

namespace LB8E113

def cnt (al : List ℕ) (r a : ℕ) : ℕ := (al.filter (fun p => p % r == a)).length

def maxcls (al : List ℕ) (r : ℕ) : ℕ := (List.range r).foldr (fun a m => max (cnt al r a) m) 0

def bnd (al : List ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => maxcls al r + bnd al rs

def chk : List ℕ → List ℕ → Bool
  | al, [] => !al.isEmpty
  | al, r :: rs => decide (bnd al (r :: rs) < al.length) ||
      (List.range r).all (fun a => chk (al.filter (fun p => p % r != a)) rs)

theorem le_foldr_max (f : ℕ → ℕ) : ∀ (l : List ℕ) (a : ℕ), a ∈ l → f a ≤ l.foldr (fun a m => max (f a) m) 0
  | [], a, h => by simp at h
  | b :: l, a, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max f l a h) (le_max_right _ _)

theorem cnt_le (al : List ℕ) (r a : ℕ) (ha : a < r) : cnt al r a ≤ maxcls al r :=
  le_foldr_max (fun a => cnt al r a) (List.range r) a (List.mem_range.2 ha)

theorem length_filter_or (f g : ℕ → Bool) : ∀ al : List ℕ,
    (al.filter (fun p => f p || g p)).length ≤ (al.filter f).length + (al.filter g).length
  | [] => by simp
  | p :: al => by
    have ih := length_filter_or f g al
    simp only [List.filter_cons]
    cases hf : f p <;> cases hg : g p <;> simp <;> omega

/-- the hit elements (some remaining condition p = n_r mod r holds) number at most bnd. -/
theorem hit_le (al : List ℕ) (n : ℕ → ℕ) : ∀ rs : List ℕ, (∀ r ∈ rs, 0 < r) →
    (al.filter (fun p => rs.any (fun r => p % r == n r % r))).length ≤ bnd al rs
  | [], _ => by simp [bnd]
  | r :: rs, h => by
    have ih := hit_le al n rs (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
    have h1 := length_filter_or (fun p => p % r == n r % r) (fun p => rs.any (fun r => p % r == n r % r)) al
    have h2 : cnt al r (n r % r) ≤ maxcls al r := cnt_le al r _ (Nat.mod_lt _ (h r (List.mem_cons_self ..)))
    simp only [List.any_cons, bnd]
    unfold cnt at h2
    omega

theorem exists_not_of_filter_lt (al : List ℕ) (P : ℕ → Bool) (h : (al.filter P).length < al.length) :
    ∃ p ∈ al, P p = false := by
  by_contra hc
  push Not at hc
  have : al.filter P = al := List.filter_eq_self.2 (fun p hp => by
    cases h' : P p
    · exact absurd h' (hc p hp)
    · rfl)
  rw [this] at h
  exact lt_irrefl _ h

theorem chk_sound : ∀ (rs al : List ℕ), chk al rs = true → (∀ r ∈ rs, 0 < r) →
    ∀ n : ℕ → ℕ, ∃ p ∈ al, ∀ r ∈ rs, p % r ≠ n r % r
  | [], al, h, _, n => by
    simp only [chk, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil al h
    exact ⟨p, hp, by simp⟩
  | r :: rs, al, h, hpos, n => by
    simp only [chk, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    rcases h with hb | hall
    · have hl := lt_of_le_of_lt (hit_le al n (r :: rs) hpos) hb
      obtain ⟨p, hp, hpf⟩ := exists_not_of_filter_lt al _ hl
      refine ⟨p, hp, fun r' hr' heq => ?_⟩
      have : (r :: rs).any (fun r => p % r == n r % r) = true :=
        List.any_eq_true.2 ⟨r', hr', by simp [heq]⟩
      rw [hpf] at this; exact Bool.false_ne_true this
    · have hr : 0 < r := hpos r (List.mem_cons_self ..)
      have := hall (n r % r) (Nat.mod_lt _ hr)
      obtain ⟨p, hp, hp'⟩ := chk_sound rs _ this (fun r' hr' => hpos r' (List.mem_cons_of_mem _ hr')) n
      rw [List.mem_filter] at hp
      refine ⟨p, hp.1, fun r' hr' => ?_⟩
      rcases List.mem_cons.1 hr' with rfl | hr'
      · simpa using hp.2
      · exact hp' r' hr'

/-- Lemma C, list form (adapted from LB-7's LB7E113.lemmaC). -/
theorem lemmaC_list (R S : List ℕ) (hR : ∀ r ∈ R, r.Prime) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hU : ∀ n : ℕ → ℕ, ∃ p ∈ S, ∀ r ∈ R, p % r ≠ n r % r) (lo hi : ℕ) (hlohi : ∀ p ∈ S, lo ≤ p ∧ p ≤ hi)
    (N : ℕ) (hN : Even N) (hlo : hi < N) (hhi : N < 2 * lo) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) (2 * R.prod) := by
  obtain ⟨p, hpS, hp⟩ := hU (fun _ => N)
  obtain ⟨h1, h2⟩ := hlohi p hpS
  have hpN : p < N := by omega
  refine ⟨p, (hS p hpS).1, by omega, hpN, ?_⟩
  apply Nat.Coprime.mul_right
  · have hodd : Odd (N - p) := Nat.Even.sub_odd hpN.le hN ((hS p hpS).1.odd_of_ne_two (hS p hpS).2)
    exact Nat.coprime_two_right.2 hodd
  · apply Nat.coprime_list_prod_right_iff.2
    intro r hr
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd (hR r hr)).2
    intro hdv
    exact hp r hr ((Nat.modEq_iff_dvd' hpN.le).2 hdv)

def R23 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23]

def S1 : List ℕ := [19999999, 19999981, 19999963, 19999927, 19999909, 19999897, 19999891, 19999873, 19999843, 19999831, 19999817, 19999789, 19999739, 19999729, 19999697, 19999663, 19999631, 19999583, 19999549, 19999547, 19999543, 19999537, 19999519, 19999501, 19999481, 19999471, 19999439, 19999423, 19999411, 19999387, 19999379, 19999373, 19999339, 19999333, 19999321, 19999307, 19999303, 19999297, 19999283, 19999261, 19999253, 19999249, 19999237, 19999223, 19999219, 19999207, 19999193, 19999159, 19999127, 19999117, 19999069, 19999027, 19999019, 19999013, 19998991, 19998989, 19998977, 19998949, 19998943, 19998917]

set_option maxHeartbeats 0 in
theorem S1_universal_chk : chk S1 R23 = true := by decide +kernel

theorem S1_universal : ∀ n : ℕ → ℕ, ∃ p ∈ S1, ∀ r ∈ R23, p % r ≠ n r % r :=
  chk_sound R23 S1 S1_universal_chk (by decide)

theorem S1_prime : ∀ p ∈ S1, p.Prime := by
  simp only [S1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem S1_range : ∀ p ∈ S1, 19998917 ≤ p ∧ p ≤ 19999999 := by decide +kernel

/-- E1-13 chain step 1 for 23#: every even N with 2e7 <= N <= 39997832 has a prime p, N/2 < p < N, gcd(N - p, 23#) = 1. -/
theorem step1 (N : ℕ) (hN : Even N) (h1 : 19999999 < N) (h2 : N < 39997834) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 223092870 := by
  have hR : ∀ r ∈ R23, r.Prime := by simp only [R23, List.forall_mem_cons]; norm_num
  have hS : ∀ p ∈ S1, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S1_prime p hp, by have := S1_range p hp; omega⟩
  have := lemmaC_list R23 S1 hR hS S1_universal 19998917 19999999 S1_range N hN h1 h2
  have hprod : 2 * R23.prod = 223092870 := by decide
  rwa [hprod] at this

end LB8E113



end V22_LB8_E1_13_Step1
