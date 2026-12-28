import Mathlib

/-!
# v20 run (27 Dec 2026), lane T2: Theorem H (hereditary transfer)

Let `F` be a property of finite sets of integers that is hereditary (closed under subsets) and
translation-invariant. Then the following are equivalent:

* (a) for every `m` there are `m`-strings of consecutive primes in `F` at arbitrarily large index,
  all of diameter at most some `B(m)`;
* (a') for every `m` there is one `m`-string of consecutive primes, all `> m`, in `F`;
* (b) for every `k` there is an admissible `k`-set in `F`.

(a) ⇒ (a') and (a') ⇒ (b) are elementary. For the second: `m` primes `> m` miss the class `0` mod
every prime `q ≤ m`, and `m` points cannot cover the `q > m` classes mod a prime `q > m`.
(b) ⇒ (a) is one application of the theorem of Banks, Freiberg and Turnage-Butterbaugh
(arXiv 1311.7003, Theorem 1, a consequence of Maynard's method). That theorem is not in Mathlib,
so it is the named hypothesis `BFTB` here, in the form "an admissible set with at least `k₀(m)`
elements has a translate that contains `m` consecutive primes, at arbitrarily large index".

Special cases proved here without any hypothesis:
* `admissible_pow`: `{Q·2^j : 1 ≤ j ≤ k}` with `Q = k#` is admissible, Sidon (`sidon_pow`) and
  free of 3-term progressions (`apfree_pow`). With `BFTB` this gives, for every `m`, infinitely
  many `m`-strings of consecutive primes that are Sidon and free of 3-term progressions (`H2`).
* `H1_residue`: if three points have all pairwise differences `≡ c (mod D)`, then `c ≡ 0`. So no
  three consecutive primes, or any three integers, have all their differences in one nonzero class.
-/

namespace GoldbachObservations.HeredH

open Finset

/-- The `m`-string of consecutive primes starting at the `i`-th prime (`p 0 = 2`). -/
noncomputable def Str (i m : ℕ) : Finset ℤ :=
  (range m).image (fun j => (Nat.nth Nat.Prime (i + j) : ℤ))

/-- Admissible: misses some residue class modulo every prime. -/
def Admissible (H : Finset ℤ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ r : ℤ, ∀ h ∈ H, ¬ h ≡ r [ZMOD q]

def Hereditary (F : Finset ℤ → Prop) : Prop := ∀ H H', H' ⊆ H → F H → F H'
def TransInv (F : Finset ℤ → Prop) : Prop := ∀ H (t : ℤ), F H → F (H.image (· + t))

/-- Banks–Freiberg–Turnage-Butterbaugh, Theorem 1 (arXiv 1311.7003), as a named hypothesis. -/
def BFTB : Prop :=
  ∀ m : ℕ, ∃ k₀ : ℕ, ∀ H : Finset ℤ, Admissible H → k₀ ≤ H.card →
    ∀ N : ℕ, ∃ i, N ≤ i ∧ ∃ n : ℤ, Str i m ⊆ H.image (· + n)

lemma nth_mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma card_Str (i m : ℕ) : (Str i m).card = m := by
  unfold Str
  rw [card_image_of_injective _ (fun a b h => by
    have := nth_mono.injective (Nat.cast_injective h); omega), card_range]

/-- Fewer than `q` points miss a class mod `q`. -/
lemma miss_class (H : Finset ℤ) (q : ℕ) (hq : 0 < q) (hH : H.card < q) :
    ∃ r : ℤ, ∀ h ∈ H, ¬ h ≡ r [ZMOD q] := by
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hsub : H.image (fun h : ℤ => h % (q : ℤ)) ⊆ Ico (0 : ℤ) (q : ℤ) := by
    intro x hx
    obtain ⟨h, -, rfl⟩ := mem_image.1 hx
    exact mem_Ico.2 ⟨Int.emod_nonneg _ hq', Int.emod_lt_of_pos _ (by exact_mod_cast hq)⟩
  have hcard : (H.image (fun h : ℤ => h % (q : ℤ))).card < (Ico (0 : ℤ) (q : ℤ)).card := by
    rw [Int.card_Ico]; simp only [sub_zero, Int.toNat_natCast]
    exact lt_of_le_of_lt card_image_le hH
  obtain ⟨r, hr, hr'⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hsub
    (fun h => by rw [h] at hcard; exact lt_irrefl _ hcard))
  refine ⟨r, fun h hh hc => hr' (mem_image.2 ⟨h, hh, ?_⟩)⟩
  rw [Int.ModEq] at hc
  rw [hc]; exact Int.emod_eq_of_lt (mem_Ico.1 hr).1 (mem_Ico.1 hr).2

/-- `m` consecutive primes, all `> m`, form an admissible set. -/
lemma admissible_Str (i m : ℕ) (hi : m < Nat.nth Nat.Prime i) : Admissible (Str i m) := by
  intro q hq
  by_cases hqm : q ≤ m
  · refine ⟨0, fun h hh hc => ?_⟩
    obtain ⟨j, -, rfl⟩ := mem_image.1 hh
    have hp := Nat.prime_nth_prime (i + j)
    have hle : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime (i + j) := nth_mono.monotone (by omega)
    have hdvd : (q : ℤ) ∣ (Nat.nth Nat.Prime (i + j) : ℤ) := Int.ModEq.dvd hc.symm |>.trans
      (by simp)
    have hdvd' : q ∣ Nat.nth Nat.Prime (i + j) := by exact_mod_cast hdvd
    have := (Nat.prime_dvd_prime_iff_eq hq hp).1 hdvd'
    omega
  · exact miss_class _ q hq.pos (by rw [card_Str]; omega)

/-- **Theorem H.** For hereditary, translation-invariant `F`, assuming `BFTB`:
(a) ⇒ (a') ⇒ (b) ⇒ (a). -/
theorem theoremH (hB : BFTB) (F : Finset ℤ → Prop) (hF : Hereditary F) (hT : TransInv F) :
    let A := ∀ m : ℕ, ∃ B : ℤ, ∀ N : ℕ, ∃ i, N ≤ i ∧ F (Str i m) ∧
      ∀ x ∈ Str i m, ∀ y ∈ Str i m, x - y ≤ B
    let A' := ∀ m : ℕ, ∃ i, m < Nat.nth Nat.Prime i ∧ F (Str i m)
    let Bk := ∀ k : ℕ, ∃ H : Finset ℤ, H.card = k ∧ Admissible H ∧ F H
    (A → A') ∧ (A' → Bk) ∧ (Bk → A) := by
  refine ⟨fun hA m => ?_, fun hA' k => ?_, fun hBk m => ?_⟩
  · obtain ⟨B, hB'⟩ := hA m
    obtain ⟨i, hi, hFi, -⟩ := hB' m
    exact ⟨i, by have := Nat.add_two_le_nth_prime i; omega, hFi⟩
  · obtain ⟨i, hi, hFi⟩ := hA' k
    exact ⟨Str i k, card_Str i k, admissible_Str i k hi, hFi⟩
  · obtain ⟨k₀, hk₀⟩ := hB m
    obtain ⟨H, hHc, hHa, hHF⟩ := hBk k₀
    refine ⟨2 * ∑ x ∈ H, |x|, fun N => ?_⟩
    obtain ⟨i, hi, n, hsub⟩ := hk₀ H hHa hHc.ge N
    refine ⟨i, hi, hF _ _ hsub (hT H n hHF), fun x hx y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (hsub hx)
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (hsub hy)
    have h1 := single_le_sum (f := fun x => |x|) (fun x _ => abs_nonneg x) ha
    have h2 := single_le_sum (f := fun x => |x|) (fun x _ => abs_nonneg x) hb
    linarith [le_abs_self a, neg_abs_le b]

/-! ### H1: one nonzero residue class holds at most two points -/

theorem H1_residue {D c x y z : ℤ} (h1 : y - x ≡ c [ZMOD D]) (h2 : z - y ≡ c [ZMOD D])
    (h3 : z - x ≡ c [ZMOD D]) : c ≡ 0 [ZMOD D] := by
  have : z - x ≡ c + c [ZMOD D] := by
    rw [show z - x = (z - y) + (y - x) by ring]; exact h2.add h1
  have h := h3.symm.trans this
  have := (Int.ModEq.add_left_cancel' c (h.symm.trans (by rw [add_zero])))
  exact this

/-! ### H2: Sidon and 3-AP-free admissible sets of every size -/

lemma pow_two_sum : ∀ a b c d : ℕ, a ≤ b → c ≤ d → 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d →
    a = c ∧ b = d := by
  intro a
  induction a with
  | zero =>
    intro b c d hab hcd h
    cases c with
    | zero =>
      simp only [pow_zero] at h
      exact ⟨rfl, Nat.pow_right_injective (le_refl 2) (show 2 ^ b = 2 ^ d by omega)⟩
    | succ c =>
      exfalso
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      cases b with
      | zero =>
        simp only [pow_zero, pow_succ] at h
        have := Nat.one_le_two_pow (n := c); have := Nat.one_le_two_pow (n := d); omega
      | succ b => simp only [pow_zero, pow_succ] at h; omega
  | succ a ih =>
    intro b c d hab hcd h
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    cases c with
    | zero =>
      exfalso
      cases d with
      | zero =>
        simp only [pow_zero, pow_succ] at h
        have := Nat.one_le_two_pow (n := a); have := Nat.one_le_two_pow (n := b); omega
      | succ d => simp only [pow_zero, pow_succ] at h; omega
    | succ c =>
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      simp only [pow_succ] at h
      have := ih b c d (by omega) (by omega) (by omega)
      omega

/-- `{Q·2^j : 1 ≤ j ≤ k}` with `Q = k#`. -/
noncomputable def P (k : ℕ) : Finset ℤ :=
  (Icc 1 k).image (fun j => ((primorial k * 2 ^ j : ℕ) : ℤ))

lemma card_P (k : ℕ) : (P k).card = k := by
  unfold P
  rw [card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
  intro a _ b _ h
  have h' : primorial k * 2 ^ a = primorial k * 2 ^ b := by
    exact_mod_cast (show ((primorial k * 2 ^ a : ℕ) : ℤ) = ((primorial k * 2 ^ b : ℕ) : ℤ) from h)
  exact Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_left (primorial_pos k) h')

theorem admissible_pow (k : ℕ) : Admissible (P k) := by
  intro q hq
  by_cases hqk : q ≤ k
  · refine ⟨1, fun h hh hc => ?_⟩
    obtain ⟨j, -, rfl⟩ := mem_image.1 hh
    have hd : q ∣ primorial k := Finset.dvd_prod_of_mem _
      (mem_filter.2 ⟨mem_range.2 (by omega), hq⟩)
    have hd' : (q : ℤ) ∣ ((primorial k * 2 ^ j : ℕ) : ℤ) := by
      exact_mod_cast Dvd.dvd.mul_right hd _
    have h1 : (q : ℤ) ∣ 1 := by
      have := (Int.ModEq.dvd hc.symm)
      have := dvd_sub hd' this
      simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) h1
    have := hq.two_le; omega
  · exact miss_class _ q hq.pos (by rw [card_P]; omega)

/-- Sidon: equal pair sums come from the same pair. -/
def Sidon (H : Finset ℤ) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, ∀ d ∈ H, a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d

/-- No 3-term arithmetic progression `a < b < c`, `a + c = 2b`. -/
def APFree (H : Finset ℤ) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, a < b → b < c → a + c ≠ 2 * b

lemma P_mem {k : ℕ} {x : ℤ} (hx : x ∈ P k) : ∃ j, x = ((primorial k * 2 ^ j : ℕ) : ℤ) := by
  obtain ⟨j, -, rfl⟩ := mem_image.1 hx; exact ⟨j, rfl⟩

lemma pow_le_iff {k a b : ℕ} :
    ((primorial k * 2 ^ a : ℕ) : ℤ) ≤ ((primorial k * 2 ^ b : ℕ) : ℤ) ↔ a ≤ b := by
  rw [Nat.cast_le, Nat.mul_le_mul_left_iff (primorial_pos k)]
  exact Nat.pow_le_pow_iff_right (by norm_num)

theorem sidon_pow (k : ℕ) : Sidon (P k) := by
  intro a ha b hb c hc d hd hab hcd h
  obtain ⟨i, rfl⟩ := P_mem ha; obtain ⟨j, rfl⟩ := P_mem hb
  obtain ⟨l, rfl⟩ := P_mem hc; obtain ⟨m, rfl⟩ := P_mem hd
  rw [pow_le_iff] at hab hcd
  have h' : primorial k * (2 ^ i + 2 ^ j) = primorial k * (2 ^ l + 2 ^ m) := by
    rw [mul_add, mul_add]; exact_mod_cast h
  obtain ⟨rfl, rfl⟩ := pow_two_sum i j l m hab hcd
    (Nat.eq_of_mul_eq_mul_left (primorial_pos k) h')
  exact ⟨rfl, rfl⟩

theorem apfree_pow (k : ℕ) : APFree (P k) := by
  intro a ha b hb c hc hab hbc h
  obtain ⟨i, rfl⟩ := P_mem ha; obtain ⟨j, rfl⟩ := P_mem hb; obtain ⟨l, rfl⟩ := P_mem hc
  have hij : i < j := by
    by_contra hh; push Not at hh; exact absurd (pow_le_iff.2 hh) (not_le.2 hab)
  have hjl : j + 1 ≤ l := by
    by_contra hh; push Not at hh; exact absurd (pow_le_iff.2 (by omega : l ≤ j)) (not_le.2 hbc)
  have h1 : 2 ^ (j + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hjl
  have h2 : primorial k * 2 ^ i + primorial k * 2 ^ l = 2 * (primorial k * 2 ^ j) := by
    exact_mod_cast h
  have h3 := Nat.mul_le_mul_left (primorial k) h1
  have h4 := Nat.mul_pos (primorial_pos k) (pow_pos (by norm_num : (0 : ℕ) < 2) i)
  have h5 : primorial k * 2 ^ (j + 1) = 2 * (primorial k * 2 ^ j) := by ring
  linarith

/-- **H2.** Under `BFTB`: for every `m`, `m`-strings of consecutive primes that are Sidon and free
of 3-term progressions occur at arbitrarily large index, with diameter bounded in terms of `m`. -/
theorem H2 (hB : BFTB) (m : ℕ) : ∃ B : ℤ, ∀ N : ℕ, ∃ i, N ≤ i ∧ Sidon (Str i m) ∧
    APFree (Str i m) ∧ ∀ x ∈ Str i m, ∀ y ∈ Str i m, x - y ≤ B := by
  let F : Finset ℤ → Prop := fun H => Sidon H ∧ APFree H
  have hF : Hereditary F := fun H H' hs hH =>
    ⟨fun a ha b hb c hc d hd => hH.1 a (hs ha) b (hs hb) c (hs hc) d (hs hd),
     fun a ha b hb c hc => hH.2 a (hs ha) b (hs hb) c (hs hc)⟩
  have hT : TransInv F := by
    intro H t hH
    refine ⟨fun a ha b hb c hc d hd hab hcd h => ?_, fun a ha b hb c hc hab hbc h => ?_⟩
    · obtain ⟨a', ha', rfl⟩ := mem_image.1 ha; obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
      obtain ⟨c', hc', rfl⟩ := mem_image.1 hc; obtain ⟨d', hd', rfl⟩ := mem_image.1 hd
      have := hH.1 a' ha' b' hb' c' hc' d' hd' (by linarith) (by linarith) (by linarith)
      exact ⟨by rw [this.1], by rw [this.2]⟩
    · obtain ⟨a', ha', rfl⟩ := mem_image.1 ha; obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
      obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
      exact hH.2 a' ha' b' hb' c' hc' (by linarith) (by linarith) (by linarith)
  have hBk : ∀ k : ℕ, ∃ H : Finset ℤ, H.card = k ∧ Admissible H ∧ F H :=
    fun k => ⟨P k, card_P k, admissible_pow k, sidon_pow k, apfree_pow k⟩
  obtain ⟨B, hB'⟩ := (theoremH hB F hF hT).2.2 hBk m
  exact ⟨B, fun N => by
    obtain ⟨i, hi, hFi, hd⟩ := hB' N
    exact ⟨i, hi, hFi.1, hFi.2, hd⟩⟩

end GoldbachObservations.HeredH
