import Mathlib

namespace V22_LB9_E1_13_Chain


/-! E1-13 R_23# chain, steps 1-11 (lanes/E1/E1-13/chain23.out), LB-9, v22 run15h_1229. Not for circulation: J.S. decides.
Checker chk, chk_sound, lemmaC_list copied verbatim from lean/LB-8/E1_13_Step1.lean (LB-8). Universality by kernel evaluation
(decide +kernel); primality of every member by Mathlib's `primality` tactic (Lucas certificates, checked by kernel rfl on
Mathlib.Tactic.Primality.lucasCheck; factors below 2^10 by norm_num). -/

namespace LB9E113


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

theorem S1_prime : ∀ p ∈ S1, p.Prime := by
  simp only [S1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S1_range : ∀ p ∈ S1, 19998917 ≤ p ∧ p ≤ 19999999 := by decide +kernel

/-- E1-13 chain step 1 for 23#: every even N with 20000000 <= N <= 39997832 has a prime p, N/2 < p < N, gcd(N - p, 23#) = 1. -/
theorem step1 (N : ℕ) (hN : Even N) (h1 : 19999999 < N) (h2 : N < 39997834) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 223092870 := by
  have hR : ∀ r ∈ R23, r.Prime := by simp only [R23, List.forall_mem_cons]; norm_num
  have hS : ∀ p ∈ S1, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S1_prime p hp, by have := S1_range p hp; omega⟩
  have := lemmaC_list R23 S1 hR hS (chk_sound R23 S1 S1_universal_chk (by decide)) 19998917 19999999 S1_range N hN h1 h2
  have hprod : 2 * R23.prod = 223092870 := by decide
  rwa [hprod] at this

def S2 : List ℕ := [39997823, 39997813, 39997807, 39997801, 39997739, 39997733, 39997687, 39997631, 39997597, 39997589, 39997577, 39997567, 39997553, 39997541, 39997511, 39997499, 39997493, 39997487, 39997469, 39997387, 39997381, 39997361, 39997327, 39997319, 39997301, 39997297, 39997291, 39997289, 39997249, 39997247, 39997241, 39997229, 39997219, 39997213, 39997201, 39997193, 39997183, 39997169, 39997159, 39997157, 39997123, 39997121, 39997091, 39997079, 39997043, 39997021, 39997019, 39996997]

set_option maxHeartbeats 0 in
theorem S2_universal_chk : chk S2 R23 = true := by decide +kernel

theorem S2_prime : ∀ p ∈ S2, p.Prime := by
  simp only [S2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S2_range : ∀ p ∈ S2, 39996997 ≤ p ∧ p ≤ 39997823 := by decide +kernel

/-- E1-13 chain step 2 for 23#: every even N with 39997834 <= N <= 79993992 has a prime p, N/2 < p < N, gcd(N - p, 23#) = 1. -/
theorem step2 (N : ℕ) (hN : Even N) (h1 : 39997823 < N) (h2 : N < 79993994) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 223092870 := by
  have hR : ∀ r ∈ R23, r.Prime := by simp only [R23, List.forall_mem_cons]; norm_num
  have hS : ∀ p ∈ S2, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S2_prime p hp, by have := S2_range p hp; omega⟩
  have := lemmaC_list R23 S2 hR hS (chk_sound R23 S2 S2_universal_chk (by decide)) 39996997 39997823 S2_range N hN h1 h2
  have hprod : 2 * R23.prod = 223092870 := by decide
  rwa [hprod] at this

def S3 : List ℕ := [79993973, 79993967, 79993961, 79993937, 79993909, 79993897, 79993877, 79993873, 79993853, 79993843, 79993841, 79993813, 79993807, 79993799, 79993777, 79993703, 79993699, 79993691, 79993679, 79993673, 79993663, 79993651, 79993637, 79993633, 79993621, 79993607, 79993603, 79993601, 79993597, 79993579, 79993567, 79993531, 79993523, 79993429, 79993427, 79993411, 79993409, 79993399, 79993369, 79993367, 79993351, 79993343, 79993301, 79993273, 79993261, 79993259, 79993217, 79993189, 79993187]

set_option maxHeartbeats 0 in
theorem S3_universal_chk : chk S3 R23 = true := by decide +kernel

theorem S3_prime : ∀ p ∈ S3, p.Prime := by
  simp only [S3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S3_range : ∀ p ∈ S3, 79993187 ≤ p ∧ p ≤ 79993973 := by decide +kernel

/-- E1-13 chain step 3 for 23#: every even N with 79993994 <= N <= 159986372 has a prime p, N/2 < p < N, gcd(N - p, 23#) = 1. -/
theorem step3 (N : ℕ) (hN : Even N) (h1 : 79993973 < N) (h2 : N < 159986374) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 223092870 := by
  have hR : ∀ r ∈ R23, r.Prime := by simp only [R23, List.forall_mem_cons]; norm_num
  have hS : ∀ p ∈ S3, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S3_prime p hp, by have := S3_range p hp; omega⟩
  have := lemmaC_list R23 S3 hR hS (chk_sound R23 S3 S3_universal_chk (by decide)) 79993187 79993973 S3_range N hN h1 h2
  have hprod : 2 * R23.prod = 223092870 := by decide
  rwa [hprod] at this

def S4 : List ℕ := [159986339, 159986291, 159986287, 159986279, 159986237, 159986231, 159986227, 159986219, 159986179, 159986159, 159986149, 159986147, 159986131, 159986117, 159986107, 159986093, 159986053, 159986051, 159986033, 159986027, 159986003, 159985961, 159985939, 159985937, 159985913, 159985873, 159985849, 159985829, 159985799, 159985783, 159985781, 159985753, 159985751, 159985733, 159985711, 159985703, 159985687, 159985673, 159985627, 159985607, 159985597, 159985591, 159985577, 159985561, 159985549, 159985541, 159985531]

set_option maxHeartbeats 0 in
theorem S4_universal_chk : chk S4 R23 = true := by decide +kernel

theorem S4_prime : ∀ p ∈ S4, p.Prime := by
  simp only [S4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S4_range : ∀ p ∈ S4, 159985531 ≤ p ∧ p ≤ 159986339 := by decide +kernel

/-- E1-13 chain step 4 for 23#: every even N with 159986374 <= N <= 319971060 has a prime p, N/2 < p < N, gcd(N - p, 23#) = 1. -/
theorem step4 (N : ℕ) (hN : Even N) (h1 : 159986339 < N) (h2 : N < 319971062) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 223092870 := by
  have hR : ∀ r ∈ R23, r.Prime := by simp only [R23, List.forall_mem_cons]; norm_num
  have hS : ∀ p ∈ S4, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S4_prime p hp, by have := S4_range p hp; omega⟩
  have := lemmaC_list R23 S4 hR hS (chk_sound R23 S4 S4_universal_chk (by decide)) 159985531 159986339 S4_range N hN h1 h2
  have hprod : 2 * R23.prod = 223092870 := by decide
  rwa [hprod] at this

def S5 : List ℕ := [319971061, 319971023, 319971013, 319970999, 319970977, 319970969, 319970947, 319970941, 319970921, 319970879, 319970851, 319970843, 319970813, 319970771, 319970741, 319970737, 319970723, 319970711, 319970579, 319970557, 319970537, 319970527, 319970491, 319970473, 319970471, 319970401, 319970351, 319970333, 319970327, 319970297, 319970291, 319970281, 319970257, 319970249, 319970237, 319970177, 319970149, 319970111, 319970033, 319970029, 319970011, 319969999, 319969981, 319969967, 319969933, 319969931, 319969927, 319969913, 319969907, 319969889, 319969841, 319969787, 319969763, 319969757, 319969723, 319969691, 319969687, 319969681, 319969679, 319969667, 319969651, 319969649, 319969607, 319969553, 319969547, 319969501, 319969469, 319969459, 319969457, 319969423, 319969417, 319969411, 319969409, 319969387]

set_option maxHeartbeats 0 in
theorem S5_universal_chk : chk S5 R23 = true := by decide +kernel

theorem S5_prime : ∀ p ∈ S5, p.Prime := by
  simp only [S5, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S5_range : ∀ p ∈ S5, 319969387 ≤ p ∧ p ≤ 319971061 := by decide +kernel

/-- E1-13 chain step 5 for 23#: every even N with 319971062 <= N <= 639938772 has a prime p, N/2 < p < N, gcd(N - p, 23#) = 1. -/
theorem step5 (N : ℕ) (hN : Even N) (h1 : 319971061 < N) (h2 : N < 639938774) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 223092870 := by
  have hR : ∀ r ∈ R23, r.Prime := by simp only [R23, List.forall_mem_cons]; norm_num
  have hS : ∀ p ∈ S5, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S5_prime p hp, by have := S5_range p hp; omega⟩
  have := lemmaC_list R23 S5 hR hS (chk_sound R23 S5 S5_universal_chk (by decide)) 319969387 319971061 S5_range N hN h1 h2
  have hprod : 2 * R23.prod = 223092870 := by decide
  rwa [hprod] at this

def S6 : List ℕ := [639938743, 639938711, 639938707, 639938693, 639938687, 639938653, 639938647, 639938573, 639938567, 639938539, 639938527, 639938501, 639938491, 639938413, 639938381, 639938339, 639938309, 639938303, 639938263, 639938261, 639938227, 639938219, 639938207, 639938171, 639938161, 639938119, 639938113, 639938081, 639938029, 639938027, 639938023, 639938009, 639937979, 639937973, 639937957, 639937951, 639937943, 639937939, 639937937, 639937927, 639937913, 639937897, 639937889, 639937877, 639937873, 639937861, 639937843, 639937813, 639937787, 639937769, 639937733, 639937723, 639937721, 639937691, 639937687]

set_option maxHeartbeats 0 in
theorem S6_universal_chk : chk S6 R23 = true := by decide +kernel

theorem S6_prime : ∀ p ∈ S6, p.Prime := by
  simp only [S6, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S6_range : ∀ p ∈ S6, 639937687 ≤ p ∧ p ≤ 639938743 := by decide +kernel

/-- E1-13 chain step 6 for 23#: every even N with 639938774 <= N <= 1279875372 has a prime p, N/2 < p < N, gcd(N - p, 23#) = 1. -/
theorem step6 (N : ℕ) (hN : Even N) (h1 : 639938743 < N) (h2 : N < 1279875374) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 223092870 := by
  have hR : ∀ r ∈ R23, r.Prime := by simp only [R23, List.forall_mem_cons]; norm_num
  have hS : ∀ p ∈ S6, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S6_prime p hp, by have := S6_range p hp; omega⟩
  have := lemmaC_list R23 S6 hR hS (chk_sound R23 S6 S6_universal_chk (by decide)) 639937687 639938743 S6_range N hN h1 h2
  have hprod : 2 * R23.prod = 223092870 := by decide
  rwa [hprod] at this

def S7 : List ℕ := [1279875361, 1279875341, 1279875329, 1279875307, 1279875301, 1279875293, 1279875281, 1279875271, 1279875253, 1279875211, 1279875197, 1279875173, 1279875161, 1279875151, 1279875143, 1279875127, 1279875119, 1279875097, 1279875053, 1279875019, 1279875007, 1279874993, 1279874969, 1279874927, 1279874923, 1279874917, 1279874879, 1279874867, 1279874863, 1279874861, 1279874851, 1279874837, 1279874809, 1279874753, 1279874741, 1279874723, 1279874693, 1279874683, 1279874671, 1279874653, 1279874647]

set_option maxHeartbeats 0 in
theorem S7_universal_chk : chk S7 R23 = true := by decide +kernel

theorem S7_prime : ∀ p ∈ S7, p.Prime := by
  simp only [S7, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S7_range : ∀ p ∈ S7, 1279874647 ≤ p ∧ p ≤ 1279875361 := by decide +kernel

/-- E1-13 chain step 7 for 23#: every even N with 1279875374 <= N <= 2559749292 has a prime p, N/2 < p < N, gcd(N - p, 23#) = 1. -/
theorem step7 (N : ℕ) (hN : Even N) (h1 : 1279875361 < N) (h2 : N < 2559749294) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 223092870 := by
  have hR : ∀ r ∈ R23, r.Prime := by simp only [R23, List.forall_mem_cons]; norm_num
  have hS : ∀ p ∈ S7, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S7_prime p hp, by have := S7_range p hp; omega⟩
  have := lemmaC_list R23 S7 hR hS (chk_sound R23 S7 S7_universal_chk (by decide)) 1279874647 1279875361 S7_range N hN h1 h2
  have hprod : 2 * R23.prod = 223092870 := by decide
  rwa [hprod] at this

def S8 : List ℕ := [2559749287, 2559749261, 2559749251, 2559749239, 2559749233, 2559749221, 2559749219, 2559749209, 2559749201, 2559749197, 2559749191, 2559749167, 2559749147, 2559749089, 2559749063, 2559749057, 2559749053, 2559749047, 2559749011, 2559748999, 2559748993, 2559748991, 2559748981, 2559748969, 2559748943, 2559748907, 2559748889, 2559748883, 2559748861, 2559748831, 2559748823, 2559748817, 2559748787, 2559748739, 2559748721, 2559748717, 2559748691, 2559748661, 2559748619, 2559748573, 2559748553, 2559748511, 2559748507, 2559748493, 2559748487, 2559748427]

set_option maxHeartbeats 0 in
theorem S8_universal_chk : chk S8 R23 = true := by decide +kernel

theorem S8_prime : ∀ p ∈ S8, p.Prime := by
  simp only [S8, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S8_range : ∀ p ∈ S8, 2559748427 ≤ p ∧ p ≤ 2559749287 := by decide +kernel

/-- E1-13 chain step 8 for 23#: every even N with 2559749294 <= N <= 5119496852 has a prime p, N/2 < p < N, gcd(N - p, 23#) = 1. -/
theorem step8 (N : ℕ) (hN : Even N) (h1 : 2559749287 < N) (h2 : N < 5119496854) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 223092870 := by
  have hR : ∀ r ∈ R23, r.Prime := by simp only [R23, List.forall_mem_cons]; norm_num
  have hS : ∀ p ∈ S8, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S8_prime p hp, by have := S8_range p hp; omega⟩
  have := lemmaC_list R23 S8 hR hS (chk_sound R23 S8 S8_universal_chk (by decide)) 2559748427 2559749287 S8_range N hN h1 h2
  have hprod : 2 * R23.prod = 223092870 := by decide
  rwa [hprod] at this

def S9 : List ℕ := [5119496821, 5119496813, 5119496801, 5119496783, 5119496741, 5119496731, 5119496713, 5119496659, 5119496647, 5119496633, 5119496597, 5119496593, 5119496579, 5119496539, 5119496531, 5119496509, 5119496471, 5119496461, 5119496449, 5119496441, 5119496407, 5119496323, 5119496281, 5119496219, 5119496203, 5119496177, 5119496159, 5119496153, 5119496143, 5119496087, 5119496047, 5119496033, 5119496029, 5119496027, 5119495981, 5119495951, 5119495949, 5119495937, 5119495891, 5119495879, 5119495877, 5119495867, 5119495807, 5119495789, 5119495751, 5119495739, 5119495729, 5119495681, 5119495673, 5119495663]

set_option maxHeartbeats 0 in
theorem S9_universal_chk : chk S9 R23 = true := by decide +kernel

theorem S9_prime : ∀ p ∈ S9, p.Prime := by
  simp only [S9, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S9_range : ∀ p ∈ S9, 5119495663 ≤ p ∧ p ≤ 5119496821 := by decide +kernel

/-- E1-13 chain step 9 for 23#: every even N with 5119496854 <= N <= 10238991324 has a prime p, N/2 < p < N, gcd(N - p, 23#) = 1. -/
theorem step9 (N : ℕ) (hN : Even N) (h1 : 5119496821 < N) (h2 : N < 10238991326) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 223092870 := by
  have hR : ∀ r ∈ R23, r.Prime := by simp only [R23, List.forall_mem_cons]; norm_num
  have hS : ∀ p ∈ S9, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S9_prime p hp, by have := S9_range p hp; omega⟩
  have := lemmaC_list R23 S9 hR hS (chk_sound R23 S9 S9_universal_chk (by decide)) 5119495663 5119496821 S9_range N hN h1 h2
  have hprod : 2 * R23.prod = 223092870 := by decide
  rwa [hprod] at this

def S10 : List ℕ := [10238991317, 10238991307, 10238991289, 10238991283, 10238991277, 10238991229, 10238991197, 10238991193, 10238991163, 10238991107, 10238991097, 10238991017, 10238990989, 10238990981, 10238990969, 10238990963, 10238990953, 10238990917, 10238990887, 10238990863, 10238990857, 10238990851, 10238990831, 10238990779, 10238990771, 10238990759, 10238990747, 10238990743, 10238990689, 10238990687, 10238990669, 10238990633, 10238990611, 10238990603, 10238990539, 10238990513, 10238990497, 10238990471, 10238990453, 10238990441, 10238990371, 10238990329, 10238990323, 10238990291, 10238990263, 10238990257, 10238990189, 10238990171, 10238990149, 10238990087]

set_option maxHeartbeats 0 in
theorem S10_universal_chk : chk S10 R23 = true := by decide +kernel

theorem S10_prime : ∀ p ∈ S10, p.Prime := by
  simp only [S10, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S10_range : ∀ p ∈ S10, 10238990087 ≤ p ∧ p ≤ 10238991317 := by decide +kernel

/-- E1-13 chain step 10 for 23#: every even N with 10238991326 <= N <= 20477980172 has a prime p, N/2 < p < N, gcd(N - p, 23#) = 1. -/
theorem step10 (N : ℕ) (hN : Even N) (h1 : 10238991317 < N) (h2 : N < 20477980174) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 223092870 := by
  have hR : ∀ r ∈ R23, r.Prime := by simp only [R23, List.forall_mem_cons]; norm_num
  have hS : ∀ p ∈ S10, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S10_prime p hp, by have := S10_range p hp; omega⟩
  have := lemmaC_list R23 S10 hR hS (chk_sound R23 S10 S10_universal_chk (by decide)) 10238990087 10238991317 S10_range N hN h1 h2
  have hprod : 2 * R23.prod = 223092870 := by decide
  rwa [hprod] at this

def S11 : List ℕ := [20477980169, 20477980157, 20477980153, 20477980141, 20477980121, 20477980097, 20477980087, 20477980079, 20477980067, 20477980063, 20477980049, 20477980043, 20477979997, 20477979971, 20477979967, 20477979959, 20477979941, 20477979889, 20477979859, 20477979857, 20477979791, 20477979787, 20477979749, 20477979737, 20477979727, 20477979713, 20477979703, 20477979673, 20477979671, 20477979649, 20477979647, 20477979631, 20477979589, 20477979547, 20477979539, 20477979521, 20477979499, 20477979481, 20477979461, 20477979449, 20477979419, 20477979407, 20477979373, 20477979329, 20477979283, 20477979217, 20477979211]

set_option maxHeartbeats 0 in
theorem S11_universal_chk : chk S11 R23 = true := by decide +kernel

theorem S11_prime : ∀ p ∈ S11, p.Prime := by
  simp only [S11, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> primality

theorem S11_range : ∀ p ∈ S11, 20477979211 ≤ p ∧ p ≤ 20477980169 := by decide +kernel

/-- E1-13 chain step 11 for 23#: every even N with 20477980174 <= N <= 40955958420 has a prime p, N/2 < p < N, gcd(N - p, 23#) = 1. -/
theorem step11 (N : ℕ) (hN : Even N) (h1 : 20477980169 < N) (h2 : N < 40955958422) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 223092870 := by
  have hR : ∀ r ∈ R23, r.Prime := by simp only [R23, List.forall_mem_cons]; norm_num
  have hS : ∀ p ∈ S11, p.Prime ∧ p ≠ 2 := fun p hp => ⟨S11_prime p hp, by have := S11_range p hp; omega⟩
  have := lemmaC_list R23 S11 hR hS (chk_sound R23 S11 S11_universal_chk (by decide)) 20477979211 20477980169 S11_range N hN h1 h2
  have hprod : 2 * R23.prod = 223092870 := by decide
  rwa [hprod] at this

/-- E1-13 R_23# chain, all 11 steps: every even N with 2e7 <= N <= 40955958420 has a prime p with N/2 < p < N and
gcd(N - p, 223092870) = 1. -/
theorem chain23 (N : ℕ) (hN : Even N) (h1 : 20000000 ≤ N) (h2 : N ≤ 40955958420) :
    ∃ p, p.Prime ∧ N < 2 * p ∧ p < N ∧ Nat.Coprime (N - p) 223092870 := by
  by_cases h1 : N < 39997834
  · exact step1 N hN (by omega) h1
  by_cases h2 : N < 79993994
  · exact step2 N hN (by omega) h2
  by_cases h3 : N < 159986374
  · exact step3 N hN (by omega) h3
  by_cases h4 : N < 319971062
  · exact step4 N hN (by omega) h4
  by_cases h5 : N < 639938774
  · exact step5 N hN (by omega) h5
  by_cases h6 : N < 1279875374
  · exact step6 N hN (by omega) h6
  by_cases h7 : N < 2559749294
  · exact step7 N hN (by omega) h7
  by_cases h8 : N < 5119496854
  · exact step8 N hN (by omega) h8
  by_cases h9 : N < 10238991326
  · exact step9 N hN (by omega) h9
  by_cases h10 : N < 20477980174
  · exact step10 N hN (by omega) h10
  exact step11 N hN (by omega) (by omega)

end LB9E113



end V22_LB9_E1_13_Chain
