import Mathlib

/-! LB-12, v22 run15h_1229. Not for circulation: J.S. decides. Core: LB-11 checker (copied) + fast leaf (pk, chkF) + SWAR leaf (chkG). -/

namespace LB12

def cnt (al : List ℕ) (r a : ℕ) : ℕ := (al.filter (fun p => p % r == a)).length

def maxcls (al : List ℕ) (r : ℕ) : ℕ := (List.range r).foldr (fun a m => max (cnt al r a) m) 0

def bnd (al : List ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => maxcls al r + bnd al rs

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


/-! LB-11: certificate checker with a per-node coordinate choice (dynamic branching order chosen in Python),
empty classes skipped (dominated: class a empty in al means child a is al itself, which contains every other child). -/

/-- universality of al for the coordinates rs: no choice of one class n r per coordinate covers al. -/
def Univ (al rs : List ℕ) : Prop := ∀ n : ℕ → ℕ, ∃ p ∈ al, ∀ r ∈ rs, p % r ≠ n r % r

inductive Cert where
  | leaf : Cert
  | node : ℕ → List Cert → Cert

def chkC : ℕ → Cert → List ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | _ + 1, .leaf, al, rs => decide (bnd al rs < al.length)
  | f + 1, .node r cs, al, rs => rs.contains r && !al.isEmpty && decide (0 < r) &&
      (List.range r).all (fun a => cnt al r a == 0 || chkC f (cs.getD a .leaf) (al.filter (fun p => p % r != a)) (rs.erase r))

theorem univ_mono {al bl rs : List ℕ} (h : Univ al rs) (hs : ∀ p ∈ al, p ∈ bl) : Univ bl rs := fun n => by
  obtain ⟨p, hp, h'⟩ := h n; exact ⟨p, hs p hp, h'⟩

theorem leaf_univ (al rs : List ℕ) (hpos : ∀ r ∈ rs, 0 < r) (hb : bnd al rs < al.length) : Univ al rs := fun n => by
  have hl := lt_of_le_of_lt (hit_le al n rs hpos) hb
  obtain ⟨p, hp, hpf⟩ := exists_not_of_filter_lt al _ hl
  refine ⟨p, hp, fun r' hr' heq => ?_⟩
  have : rs.any (fun r => p % r == n r % r) = true := List.any_eq_true.2 ⟨r', hr', by simp [heq]⟩
  rw [hpf] at this; exact Bool.false_ne_true this

theorem cnt_zero {al : List ℕ} {r a p : ℕ} (h : cnt al r a = 0) (hp : p ∈ al) : p % r ≠ a := by
  intro he
  unfold cnt at h
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
  exact h p hp (by simp [he])

/-- the glue step: branching on a coordinate r ∈ rs. -/
theorem branch_univ (al rs : List ℕ) (r : ℕ) (hr : r ∈ rs) (hr0 : 0 < r) (hne : al ≠ [])
    (h : ∀ a, a < r → cnt al r a = 0 ∨ Univ (al.filter (fun p => p % r != a)) (rs.erase r)) : Univ al rs := by
  intro n
  have key : ∀ a, a < r → Univ (al.filter (fun p => p % r != a)) (rs.erase r) →
      cnt al r (n r % r) = 0 ∨ a = n r % r → ∃ p ∈ al, ∀ r' ∈ rs, p % r' ≠ n r' % r' := by
    intro a ha hU hcase
    obtain ⟨p, hp, hp'⟩ := hU n
    rw [List.mem_filter] at hp
    refine ⟨p, hp.1, fun r' hr' => ?_⟩
    by_cases hrr : r' = r
    · subst hrr
      rcases hcase with h0 | rfl
      · exact cnt_zero h0 hp.1
      · simpa using hp.2
    · exact hp' r' ((List.mem_erase_of_ne hrr).2 hr')
  rcases h (n r % r) (Nat.mod_lt _ hr0) with h0 | hU
  · obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil al hne
    have ha : p0 % r < r := Nat.mod_lt _ hr0
    rcases h (p0 % r) ha with h1 | hU'
    · exact absurd rfl (cnt_zero h1 hp0)
    · exact key _ ha hU' (Or.inl h0)
  · exact key _ (Nat.mod_lt _ hr0) hU (Or.inr rfl)

theorem chkC_sound : ∀ (f : ℕ) (c : Cert) (al rs : List ℕ), chkC f c al rs = true → (∀ r ∈ rs, 0 < r) → Univ al rs
  | 0, _, _, _, h, _ => by simp [chkC] at h
  | _ + 1, .leaf, al, rs, h, hpos => by
    simp only [chkC, decide_eq_true_eq] at h
    exact leaf_univ al rs hpos h
  | f + 1, .node r cs, al, rs, h, hpos => by
    simp only [chkC, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hr, hne⟩, hr0⟩, hall⟩ := h
    refine branch_univ al rs r hr hr0 hne (fun a ha => ?_)
    rcases hall a ha with h0 | hc
    · exact Or.inl h0
    · exact Or.inr (chkC_sound f _ _ _ hc (fun r' hr' => hpos r' (List.mem_of_mem_erase hr')))

/-- sets along a path of (coordinate, deleted class) choices, newest first. -/
def filt (S : List ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => S
  | (r, a) :: ps => (filt S ps).filter (fun p => p % r != a)

def rsOf (R : List ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => R
  | (r, _) :: ps => (rsOf R ps).erase r

theorem rsOf_sub (R : List ℕ) : ∀ ps : List (ℕ × ℕ), ∀ r ∈ rsOf R ps, r ∈ R
  | [], r, h => h
  | (_, _) :: ps, r, h => rsOf_sub R ps r (List.mem_of_mem_erase h)

/-- universality of a set for R, i.e. LB-8's chk conclusion. -/
theorem univ_iff (al rs : List ℕ) : Univ al rs ↔ ∀ n : ℕ → ℕ, ∃ p ∈ al, ∀ r ∈ rs, p % r ≠ n r % r := Iff.rfl

/-! LB-12: fast leaf. One pass per coordinate packs all r class counts into one Nat (16-bit fields),
then the r fields are read off. Bridge `bndF_eq`: bndF = bnd whenever the set has < 2^16 elements. -/

/-- packed counter: field a (bits 16a .. 16a+15) holds the number of p with p % r = a. -/
def pk (r : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => pk r ps + (1 <<< (16 * (p % r)))

def fld (c a : ℕ) : ℕ := (c >>> (16 * a)) % 65536

def maxclsF (al : List ℕ) (r : ℕ) : ℕ := let c := pk r al; (List.range r).foldr (fun a m => max (fld c a) m) 0

def bndF (al : List ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => maxclsF al r + bndF al rs

theorem digit (B : ℕ) (hB : 0 < B) : ∀ (j r : ℕ) (c : ℕ → ℕ), (∀ a < r, c a < B) → j < r →
    (∑ a ∈ Finset.range r, c a * B ^ a) / B ^ j % B = c j := by
  intro j
  induction j with
  | zero =>
    intro r c hc hj
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have : ∑ a ∈ Finset.range r, c (a + 1) * B ^ (a + 1) = B * ∑ a ∈ Finset.range r, c (a + 1) * B ^ a := by
      rw [Finset.mul_sum]; congr 1; ext a; ring
    rw [this, pow_zero, Nat.div_one, mul_one, Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (hc 0 (by omega))
  | succ j ih =>
    intro r c hc hj
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have : ∑ a ∈ Finset.range r, c (a + 1) * B ^ (a + 1) = B * ∑ a ∈ Finset.range r, c (a + 1) * B ^ a := by
      rw [Finset.mul_sum]; congr 1; ext a; ring
    rw [this, pow_zero, mul_one, pow_succ', ← Nat.div_div_eq_div_mul]
    have h0 : (c 0 + B * ∑ a ∈ Finset.range r, c (a + 1) * B ^ a) / B = ∑ a ∈ Finset.range r, c (a + 1) * B ^ a := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hc 0 (by omega)), Nat.zero_add]
    rw [Nat.add_comm, h0]
    exact ih r (fun a => c (a + 1)) (fun a ha => hc (a + 1) (by omega)) (by omega)

theorem cnt_cons (p : ℕ) (ps : List ℕ) (r a : ℕ) : cnt (p :: ps) r a = cnt ps r a + if p % r = a then 1 else 0 := by
  unfold cnt; simp only [List.filter_cons, beq_iff_eq]; split_ifs <;> simp

theorem pk_eq (r : ℕ) (hr : 0 < r) : ∀ al : List ℕ, pk r al = ∑ a ∈ Finset.range r, cnt al r a * 65536 ^ a
  | [] => by simp [pk, cnt]
  | p :: ps => by
    rw [pk, pk_eq r hr ps, Nat.shiftLeft_eq, Nat.one_mul]
    simp only [cnt_cons, Nat.add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq (Finset.range r) (p % r) (fun a => 65536 ^ a), if_pos (Finset.mem_range.2 (Nat.mod_lt _ hr)),
      pow_mul]
    norm_num

theorem cnt_le_len (al : List ℕ) (r a : ℕ) : cnt al r a ≤ al.length := List.length_filter_le _ _

theorem fld_eq (al : List ℕ) (r a : ℕ) (hr : 0 < r) (ha : a < r) (hl : al.length < 65536) : fld (pk r al) a = cnt al r a := by
  unfold fld
  rw [Nat.shiftRight_eq_div_pow, pow_mul, pk_eq r hr]
  exact digit 65536 (by norm_num) a r (cnt al r) (fun b _ => lt_of_le_of_lt (cnt_le_len al r b) hl) ha

theorem foldr_max_congr (f g : ℕ → ℕ) : ∀ l : List ℕ, (∀ a ∈ l, f a = g a) →
    l.foldr (fun a m => max (f a) m) 0 = l.foldr (fun a m => max (g a) m) 0
  | [], _ => rfl
  | b :: l, h => by
    simp only [List.foldr_cons]
    rw [h b (List.mem_cons_self ..), foldr_max_congr f g l (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem maxclsF_eq (al : List ℕ) (r : ℕ) (hr : 0 < r) (hl : al.length < 65536) : maxclsF al r = maxcls al r := by
  unfold maxclsF maxcls
  exact foldr_max_congr _ _ _ (fun a ha => fld_eq al r a hr (List.mem_range.1 ha) hl)

theorem bndF_eq (al : List ℕ) (hl : al.length < 65536) : ∀ rs : List ℕ, (∀ r ∈ rs, 0 < r) → bndF al rs = bnd al rs
  | [], _ => rfl
  | r :: rs, h => by
    simp only [bndF, bnd]
    rw [maxclsF_eq al r (h r (List.mem_cons_self ..)) hl, bndF_eq al hl rs (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))]

/-- checker with the fast leaf; branch nodes test class emptiness on the packed counter too. -/
def chkF : ℕ → Cert → List ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | _ + 1, .leaf, al, rs => decide (al.length < 65536) && decide (bndF al rs < al.length)
  | f + 1, .node r cs, al, rs => rs.contains r && !al.isEmpty && decide (0 < r) && decide (al.length < 65536) &&
      (let c := pk r al; (List.range r).all (fun a => fld c a == 0 || chkF f (cs.getD a .leaf) (al.filter (fun p => p % r != a)) (rs.erase r)))

theorem chkF_sound : ∀ (f : ℕ) (c : Cert) (al rs : List ℕ), chkF f c al rs = true → (∀ r ∈ rs, 0 < r) → Univ al rs
  | 0, _, _, _, h, _ => by simp [chkF] at h
  | _ + 1, .leaf, al, rs, h, hpos => by
    simp only [chkF, Bool.and_eq_true, decide_eq_true_eq] at h
    exact leaf_univ al rs hpos (by rw [← bndF_eq al h.1 rs hpos]; exact h.2)
  | f + 1, .node r cs, al, rs, h, hpos => by
    simp only [chkF, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hr, hne⟩, hr0⟩, hl⟩, hall⟩ := h
    refine branch_univ al rs r hr hr0 hne (fun a ha => ?_)
    rcases hall a ha with h0 | hc
    · exact Or.inl (by rw [← fld_eq al r a hr0 ha hl]; exact h0)
    · exact Or.inr (chkF_sound f _ _ _ hc (fun r' hr' => hpos r' (List.mem_of_mem_erase hr')))

/-! LB-12: SWAR leaf. The certificate gives a bound m for each remaining coordinate; all r fields of the packed counter
are compared with m by one addition and one bitwise and (no per-class extraction). `leafOK_bnd` proves bnd ≤ Σ m. -/

def ones (r : ℕ) : ℕ := (65536 ^ r - 1) / 65535

theorem ones_eq (r : ℕ) : ones r = ∑ a ∈ Finset.range r, 65536 ^ a := by
  rw [ones, Nat.geomSum_eq (by norm_num)]

def swar (al : List ℕ) (r m : ℕ) : Bool :=
  decide (m < 32768) && ((pk r al + (32767 - m) * ones r) &&& (32768 * ones r) == 0)

def leafOK (al : List ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | r :: rs, m :: ms => swar al r m && leafOK al rs ms
  | _ :: _, [] => false

theorem bit15 (y a e : ℕ) (h : y / 65536 ^ a % 65536 = e) : y.testBit (16 * a + 15) = decide (e / 32768 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h2 : (2 : ℕ) ^ (16 * a + 15) = 65536 ^ a * 32768 := by rw [pow_add, pow_mul]; norm_num
  rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self, ← h]

theorem swar_le (al : List ℕ) (r m : ℕ) (hr : 0 < r) (hl : al.length < 32768) (h : swar al r m = true) :
    ∀ a < r, cnt al r a ≤ m := by
  intro a ha
  simp only [swar, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hm, h⟩ := h
  have hx : pk r al + (32767 - m) * ones r = ∑ b ∈ Finset.range r, (cnt al r b + (32767 - m)) * 65536 ^ b := by
    rw [pk_eq r hr, ones_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; ext b; ring
  have hH : 32768 * ones r = ∑ b ∈ Finset.range r, 32768 * 65536 ^ b := by rw [ones_eq, Finset.mul_sum]
  have dx := digit 65536 (by norm_num) a r (fun b => cnt al r b + (32767 - m))
    (fun b _ => by have := cnt_le_len al r b; omega) ha
  have dH := digit 65536 (by norm_num) a r (fun _ => 32768) (fun _ _ => by norm_num) ha
  rw [← hx] at dx; rw [← hH] at dH
  have t := congrArg (fun z => z.testBit (16 * a + 15)) h
  simp only [Nat.testBit_land, Nat.zero_testBit] at t
  rw [bit15 _ _ _ dx, bit15 _ _ _ dH] at t
  simp only [decide_true, Bool.and_true, decide_eq_false_iff_not] at t
  have := cnt_le_len al r a
  omega

theorem foldr_max_le (f : ℕ → ℕ) (m : ℕ) : ∀ l : List ℕ, (∀ a ∈ l, f a ≤ m) → l.foldr (fun a x => max (f a) x) 0 ≤ m
  | [], _ => Nat.zero_le _
  | b :: l, h => by
    simp only [List.foldr_cons]
    exact max_le (h b (List.mem_cons_self ..)) (foldr_max_le f m l (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem leafOK_bnd (al : List ℕ) (hl : al.length < 32768) : ∀ (rs ms : List ℕ), leafOK al rs ms = true → (∀ r ∈ rs, 0 < r) →
    bnd al rs ≤ ms.sum
  | [], _, _, _ => by simp [bnd]
  | _ :: _, [], h, _ => by simp [leafOK] at h
  | r :: rs, m :: ms, h, hpos => by
    simp only [leafOK, Bool.and_eq_true] at h
    have h1 : maxcls al r ≤ m := foldr_max_le _ _ _ (fun a ha =>
      swar_le al r m (hpos r (List.mem_cons_self ..)) hl h.1 a (List.mem_range.1 ha))
    have h2 := leafOK_bnd al hl rs ms h.2 (fun r' hr' => hpos r' (List.mem_cons_of_mem _ hr'))
    simp only [bnd, List.sum_cons]; omega

inductive Cert2 where
  | leaf : List ℕ → Cert2
  | node : ℕ → List Cert2 → Cert2

def chkG : ℕ → Cert2 → List ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | _ + 1, .leaf ms, al, rs => decide (al.length < 32768) && leafOK al rs ms && decide (ms.sum < al.length)
  | f + 1, .node r cs, al, rs => rs.contains r && !al.isEmpty && decide (0 < r) && decide (al.length < 32768) &&
      (let c := pk r al; (List.range r).all (fun a => fld c a == 0 || chkG f (cs.getD a (.leaf [])) (al.filter (fun p => p % r != a)) (rs.erase r)))

theorem chkG_sound : ∀ (f : ℕ) (c : Cert2) (al rs : List ℕ), chkG f c al rs = true → (∀ r ∈ rs, 0 < r) → Univ al rs
  | 0, _, _, _, h, _ => by simp [chkG] at h
  | _ + 1, .leaf ms, al, rs, h, hpos => by
    simp only [chkG, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hok⟩, hs⟩ := h
    exact leaf_univ al rs hpos (lt_of_le_of_lt (leafOK_bnd al hl rs ms hok hpos) hs)
  | f + 1, .node r cs, al, rs, h, hpos => by
    simp only [chkG, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hr, hne⟩, hr0⟩, hl⟩, hall⟩ := h
    refine branch_univ al rs r hr hr0 hne (fun a ha => ?_)
    rcases hall a ha with h0 | hc
    · exact Or.inl (by rw [← fld_eq al r a hr0 ha (by omega)]; exact h0)
    · exact Or.inr (chkG_sound f _ _ _ hc (fun r' hr' => hpos r' (List.mem_of_mem_erase hr')))

def R43 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
theorem R43pos : ∀ r ∈ R43, 0 < r := by decide

theorem R43prime : ∀ r ∈ R43, r.Prime := by simp only [R43, List.forall_mem_cons]; norm_num
theorem R43prod : 2 * R43.prod = 13082761331670030 := by decide

/-- Lemma C, list form (copied from LB-11's Glue / LB-9's E1_13_Chain.lean). -/
theorem lemmaC_list (R S : List ℕ) (hR : ∀ r ∈ R, r.Prime) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hU : Univ S R) (lo hi : ℕ) (hlohi : ∀ p ∈ S, lo ≤ p ∧ p ≤ hi)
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

end LB12
