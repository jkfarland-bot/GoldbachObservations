import GoldbachObservations.TriangleBasic

/-!
# Combination triangle (GoldbachCombo.ods): easy-tier theorems from the v19.1 run (26 Dec 2026)

`T p d i = p i + p (i + d)` is the entry in row `d` (index difference), column `i`.
When `p` enumerates the odd primes this is the sheet's triangle (sheet row `d + 2`).

Sections:
1. Slot path `s_d(N) = #{i : T(d,i) < N}` (seats T6, B7): step law, row law, hit law,
   and "a flat step is never followed by a hit". These hold for any strictly increasing `p`.
2. Leaper rule (seat T13, R1): equal entries `T(d,i) = T(d',i')` with `i < i'` force
   `i' + d' < i + d`, so the vector `(a, b) = (d - d', i' - i)` has `a ≥ b + 1`.
3. Stages (seat B5): the reflection lemma for holes, and the theorem that a hole-free stage
   `p_k > 13` forces `p_k - 8, p_k - 6, p_k - 2, p_k` all prime.
-/

namespace GoldbachObservations.Triangle

open V19b

variable {p : ℕ → ℕ}

/-! ## 1. Slot path -/

theorem T_mono_i (hp : StrictMono p) (d : ℕ) {i j : ℕ} (h : i ≤ j) : T p d i ≤ T p d j := by
  unfold T
  have h1 := hp.monotone h
  have h2 := hp.monotone (Nat.add_le_add_right h d)
  omega

theorem T_mono_d (hp : StrictMono p) {d e : ℕ} (i : ℕ) (h : d ≤ e) : T p d i ≤ T p e i := by
  unfold T
  have := hp.monotone (Nat.add_le_add_left h i)
  omega

theorem exists_ge (hp : StrictMono p) (d N : ℕ) : ∃ i, N ≤ T p d i :=
  ⟨N, by unfold T; have := hp.id_le N; simp at this; omega⟩

/-- The slot `s_d(N)`: the least column `i` with `N ≤ T(d, i)`; equivalently the number of
entries of row `d` below `N`. -/
def slot (hp : StrictMono p) (d N : ℕ) : ℕ := Nat.find (exists_ge hp d N)

/-- Row `d` below `N` is exactly the columns `i < s_d(N)`. -/
theorem lt_slot_iff (hp : StrictMono p) {d N i : ℕ} : i < slot hp d N ↔ T p d i < N := by
  constructor
  · intro h
    exact lt_of_not_ge (Nat.find_min (exists_ge hp d N) h)
  · intro h
    by_contra hc
    have h1 : N ≤ T p d (slot hp d N) := Nat.find_spec (exists_ge hp d N)
    have h2 := T_mono_i hp d (le_of_not_gt hc)
    omega

theorem slot_eq (hp : StrictMono p) {d N j : ℕ} (h1 : ∀ i < j, T p d i < N) (h2 : N ≤ T p d j) :
    slot hp d N = j := by
  apply le_antisymm
  · by_contra hc
    have := (lt_slot_iff hp).mp (lt_of_not_ge hc)
    omega
  · by_contra hc
    exact absurd (h1 _ (lt_of_not_ge hc)) (not_lt.mpr (Nat.find_spec (exists_ge hp d N)))

/-- **Step law.** `s_{d+1}(N) ∈ {s_d(N), s_d(N) - 1}`. -/
theorem slot_step_law (hp : StrictMono p) (d N : ℕ) :
    slot hp (d + 1) N ≤ slot hp d N ∧ slot hp d N ≤ slot hp (d + 1) N + 1 := by
  constructor
  · by_contra hc
    have h1 := (lt_slot_iff hp).mp (lt_of_not_ge hc)
    have h2 : N ≤ T p d (slot hp d N) := Nat.find_spec (exists_ge hp d N)
    have h3 := T_mono_d hp (slot hp d N) (Nat.le_add_right d 1)
    omega
  · by_contra hc
    have h1 := (lt_slot_iff hp (d := d)).mp (show slot hp (d + 1) N + 1 < slot hp d N by omega)
    have h2 := interlace_right hp d (slot hp (d + 1) N)
    have h3 : T p (d + 1) (slot hp (d + 1) N) < N := by omega
    exact absurd ((lt_slot_iff hp).mpr h3) (lt_irrefl _)

/-- **Row law.** If `N = T(d, j)` then `s_d(N) = j` and `s_{d+1}(N) = j`. -/
theorem row_law (hp : StrictMono p) {d j N : ℕ} (hN : T p d j = N) :
    slot hp d N = j ∧ slot hp (d + 1) N = j := by
  constructor
  · apply slot_eq hp
    · intro i hi
      have := (interlace_left hp d i).trans_le (le_refl _)
      have h2 : T p d i < T p d j := by
        unfold T
        have := hp hi
        have := hp (Nat.add_lt_add_right hi d)
        omega
      omega
    · omega
  · apply slot_eq hp
    · intro i hi
      have h1 := interlace_right hp d i
      have h2 := T_mono_i hp d (show i + 1 ≤ j by omega)
      omega
    · have := T_mono_d hp j (Nat.le_add_right d 1)
      omega

/-- **Row law, upper side.** If `N = T(d + 1, j)` then `s_d(N) = j + 1`: every hit in row `d + 1`
comes right after a down step. -/
theorem row_law_above (hp : StrictMono p) {d j N : ℕ} (hN : T p (d + 1) j = N) :
    slot hp d N = j + 1 := by
  apply slot_eq hp
  · intro i hi
    have h1 := T_mono_i hp d (show i ≤ j by omega)
    have h2 := interlace_left hp d j
    omega
  · have := interlace_right hp d j
    omega

/-- **A flat step is never followed by a hit.** -/
theorem flat_no_hit (hp : StrictMono p) {d N : ℕ} (hflat : slot hp d N = slot hp (d + 1) N)
    (j : ℕ) : T p (d + 1) j ≠ N := by
  intro hN
  have h1 := row_law_above hp hN
  have h2 := (row_law hp hN).1
  omega

/-- **Hit law.** After a down step `s_d(N) = k + 1`, `s_{d+1}(N) = k`, the number `N` is in row
`d + 1` iff `N - p_k` is a term of the sequence (for the primes: iff `N - p_k` is prime). -/
theorem hit_law (hp : StrictMono p) {d k N : ℕ} (hd : slot hp d N = k + 1)
    (hd1 : slot hp (d + 1) N = k) : (∃ m, p k + p m = N) ↔ T p (d + 1) k = N := by
  have h1 : T p d k < N := (lt_slot_iff hp).mp (by omega)
  have h2 : N ≤ T p (d + 1) k := by
    by_contra hc
    exact absurd ((lt_slot_iff hp).mpr (lt_of_not_ge hc)) (by omega)
  constructor
  · rintro ⟨m, hm⟩
    unfold T at h1 h2 ⊢
    have hlt : p (k + d) < p m := by omega
    have hle : p m ≤ p (k + (d + 1)) := by omega
    have e1 := hp.lt_iff_lt.mp hlt
    have e2 := hp.le_iff_le.mp hle
    have : m = k + (d + 1) := by omega
    subst this
    exact hm
  · intro h
    exact ⟨k + (d + 1), h⟩

/-! ## 2. Leaper rule -/

/-- **Leaper rule.** If `T(d, i) = T(d', i')` with `i < i'`, then the larger index drops:
`i' + d' < i + d`. Hence the vector `(a, b) = (d - d', i' - i)` satisfies `b ≥ 1`, `a ≥ b + 1`. -/
theorem leaper (hp : StrictMono p) {d i d' i' : ℕ} (h : T p d i = T p d' i') (hii : i < i') :
    i' + d' < i + d := by
  by_contra hc
  unfold T at h
  have h1 := hp hii
  have h2 := hp.monotone (show i + d ≤ i' + d' by omega)
  omega

theorem leaper_vector (hp : StrictMono p) {d i d' i' : ℕ} (h : T p d i = T p d' i') (hii : i < i') :
    d' < d ∧ (i' - i) + 1 ≤ d - d' := by
  have := leaper hp h hii
  omega

/-! ## 3. Stages: reflection and the hole-free theorem -/

/-- `A_k = {P - x : x an odd prime ≤ P}` for the top prime `P = p_k`. -/
def Refl (P : ℕ) : Set ℕ := {u | ∃ x, x.Prime ∧ x ≠ 2 ∧ x ≤ P ∧ u = P - x}

/-- `N` is a sum of two odd primes `≤ P` (not a hole at the stage with top prime `P`). -/
def Covered (P N : ℕ) : Prop := ∃ x y, x.Prime ∧ y.Prime ∧ x ≠ 2 ∧ y ≠ 2 ∧ x ≤ P ∧ y ≤ P ∧ x + y = N

/-- **Reflection lemma.** For `N ≤ 2P`: `N` is covered at stage `P` iff `2P - N ∈ A + A`. -/
theorem reflection (P N : ℕ) (hN : N ≤ 2 * P) :
    Covered P N ↔ ∃ u ∈ Refl P, ∃ v ∈ Refl P, u + v = 2 * P - N := by
  constructor
  · rintro ⟨x, y, hx, hy, hx2, hy2, hxP, hyP, hxy⟩
    exact ⟨P - x, ⟨x, hx, hx2, hxP, rfl⟩, P - y, ⟨y, hy, hy2, hyP, rfl⟩, by omega⟩
  · rintro ⟨u, ⟨x, hx, hx2, hxP, rfl⟩, v, ⟨y, hy, hy2, hyP, rfl⟩, huv⟩
    exact ⟨x, y, hx, hy, hx2, hy2, hxP, hyP, by omega⟩

theorem odd_prime_mod_two {n : ℕ} (hn : n.Prime) (h : n ≠ 2) : n % 2 = 1 :=
  Nat.odd_iff.mp (hn.odd_of_ne_two h)

theorem prime_mod_three_ne {n : ℕ} (hn : n.Prime) (h : 3 < n) : n % 3 ≠ 0 := by
  intro h0
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hn).mp (Nat.dvd_of_mod_eq_zero h0)
  omega

/-- **Hole-free stage forces a prime quadruplet top.** If every even `N` in `[6, 2P]` is a sum of
two odd primes `≤ P`, and `P > 13` is prime, then `P - 8`, `P - 6`, `P - 2` are prime.
(Hole-free stages up to `2·10^7`: `P = 3, 5, 7, 13, 19, 109`.) -/
theorem holefree_quadruplet {P : ℕ} (hP : P.Prime) (h13 : 13 < P)
    (hfree : ∀ N, 6 ≤ N → N ≤ 2 * P → N % 2 = 0 → Covered P N) :
    (P - 2).Prime ∧ (P - 6).Prime ∧ (P - 8).Prime := by
  have hP2 := odd_prime_mod_two hP (by omega)
  have hP3 := prime_mod_three_ne hP (by omega)
  -- M = 2
  have h2 : (P - 2).Prime := by
    obtain ⟨x, y, hx, hy, hx2, hy2, hxP, hyP, hxy⟩ := hfree (2 * P - 2) (by omega) (by omega) (by omega)
    have := odd_prime_mod_two hx hx2
    have := odd_prime_mod_two hy hy2
    have : x = P ∨ x = P - 2 := by omega
    rcases this with e | e
    · have e' : y = P - 2 := by omega
      rwa [e'] at hy
    · rwa [e] at hx
  have h23 := prime_mod_three_ne h2 (by omega)
  -- P - 4 is not prime (P - 4, P - 2, P cover all classes mod 3)
  have h4 : ¬ (P - 4).Prime := by
    intro h
    have := prime_mod_three_ne h (by omega)
    have : P % 3 = 1 ∨ P % 3 = 2 := by omega
    omega
  -- M = 6
  have h6 : (P - 6).Prime := by
    obtain ⟨x, y, hx, hy, hx2, hy2, hxP, hyP, hxy⟩ := hfree (2 * P - 6) (by omega) (by omega) (by omega)
    have := odd_prime_mod_two hx hx2
    have := odd_prime_mod_two hy hy2
    have : x = P ∨ x = P - 2 ∨ x = P - 4 ∨ x = P - 6 := by omega
    rcases this with e | e | e | e
    · have e' : y = P - 6 := by omega
      rwa [e'] at hy
    · have e' : y = P - 4 := by omega
      exact absurd (e' ▸ hy) h4
    · exact absurd (e ▸ hx) h4
    · rwa [e] at hx
  have h63 := prime_mod_three_ne h6 (by omega)
  -- P - 10 is not prime (P - 10, P - 6, P - 2 cover all classes mod 3, and P - 10 > 3)
  have h10 : ¬ (P - 10).Prime := by
    intro h
    have := prime_mod_three_ne h (by omega)
    have : P % 3 = 1 ∨ P % 3 = 2 := by omega
    omega
  -- M = 10
  have h8 : (P - 8).Prime := by
    obtain ⟨x, y, hx, hy, hx2, hy2, hxP, hyP, hxy⟩ := hfree (2 * P - 10) (by omega) (by omega) (by omega)
    have := odd_prime_mod_two hx hx2
    have := odd_prime_mod_two hy hy2
    have : x = P ∨ x = P - 2 ∨ x = P - 4 ∨ x = P - 6 ∨ x = P - 8 ∨ x = P - 10 := by omega
    rcases this with e | e | e | e | e | e
    · have e' : y = P - 10 := by omega
      exact absurd (e' ▸ hy) h10
    · have e' : y = P - 8 := by omega
      rwa [e'] at hy
    · exact absurd (e ▸ hx) h4
    · have e' : y = P - 4 := by omega
      exact absurd (e' ▸ hy) h4
    · rwa [e] at hx
    · exact absurd (e ▸ hx) h10
  exact ⟨h2, h6, h8⟩

end GoldbachObservations.Triangle
