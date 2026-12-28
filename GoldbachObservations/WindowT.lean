import Mathlib

/-!
# Theorem W / Theorem T(i),(ii): window transfer (lane T2-1, v20 run)

A *window rule* of width `K` says `ψ (g_i, …, g_{i+K-1})` for all `i ≥ i0`, where `g_i = s (i+1) - s i`
are the gaps of an increasing sequence. Here `ψ` is any predicate on words (the note takes `ψ`
quantifier-free Presburger; the transfer needs nothing about `ψ`).

* `Ev K`: words of positive even entries. `Adm K`: words in `Ev K` whose partial sums
  `0, w₀, w₀+w₁, …` miss a residue class modulo every prime `q ≤ K + 1`.
* `theoremW_A` (order-only rules): a window rule holds for every strictly increasing sequence of odd
  numbers iff `ψ` holds on all of `Ev K`.
* `theoremW_B` (local rules): if `ψ` holds on `Adm K`, the rule holds from index `i` on for every
  strictly increasing sequence whose terms from `i` on are primes `> K + 1`; in particular for
  every infinite set of primes (`theoremN`, e.g. the primes `≡ 1 mod 4`, whose sumset misses every
  `N ≡ 0 mod 4`), and for the primes themselves (`theoremW_primes`).
-/

namespace GoldbachObservations.WindowT

open Finset

/-- The gap window of width `K` at index `i`. -/
def window (s : ℕ → ℕ) (K i : ℕ) : Fin K → ℕ := fun j => s (i + j + 1) - s (i + j)

/-- Partial sum of the first `m` letters of a word (letters past `K` count as 0). -/
def psum {K : ℕ} (w : Fin K → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => psum w m + if h : m < K then w ⟨m, h⟩ else 0

def Ev (K : ℕ) : Set (Fin K → ℕ) := {w | ∀ j, 0 < w j ∧ Even (w j)}

def Adm (K : ℕ) : Set (Fin K → ℕ) :=
  {w | w ∈ Ev K ∧ ∀ q, q.Prime → q ≤ K + 1 → ∃ c, ∀ m ≤ K, psum w m % q ≠ c}

lemma psum_window (s : ℕ → ℕ) (hs : StrictMono s) (K i : ℕ) :
    ∀ m ≤ K, psum (window s K i) m + s i = s (i + m) := by
  intro m
  induction m with
  | zero => intro _; simp [psum]
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    have hlt := hs (show i + m < i + m + 1 by omega)
    simp only [psum, show m < K by omega, dite_true, window]
    rw [show i + m + 1 = i + (m + 1) by ring] at hlt ⊢
    omega

/-- Windows of strictly increasing odd sequences lie in `Ev K`. -/
lemma window_ev (s : ℕ → ℕ) (hs : StrictMono s) (hodd : ∀ n, Odd (s n)) (K i : ℕ) :
    window s K i ∈ Ev K := by
  intro j
  have hlt := hs (show i + j < i + j + 1 by omega)
  refine ⟨Nat.sub_pos_of_lt hlt, ?_⟩
  obtain ⟨a, ha⟩ := hodd (i + j + 1)
  obtain ⟨b, hb⟩ := hodd (i + j)
  exact ⟨a - b, by simp only [window]; omega⟩

/-- The realising sequence: gaps `2` except the word `w` placed at index `i0`, starting at `3`. -/
def realize {K : ℕ} (w : Fin K → ℕ) (i0 : ℕ) : ℕ → ℕ
  | 0 => 3
  | n + 1 => realize w i0 n + if h : i0 ≤ n ∧ n - i0 < K then w ⟨n - i0, h.2⟩ else 2

lemma realize_spec {K : ℕ} (w : Fin K → ℕ) (hw : w ∈ Ev K) (i0 : ℕ) :
    StrictMono (realize w i0) ∧ (∀ n, Odd (realize w i0 n)) ∧ window (realize w i0) K i0 = w := by
  have hgap : ∀ n, 0 < (if h : i0 ≤ n ∧ n - i0 < K then w ⟨n - i0, h.2⟩ else 2) ∧
      Even (if h : i0 ≤ n ∧ n - i0 < K then w ⟨n - i0, h.2⟩ else 2) := by
    intro n
    split_ifs with h
    · exact hw _
    · exact ⟨by norm_num, even_two⟩
  refine ⟨strictMono_nat_of_lt_succ fun n => ?_, fun n => ?_, ?_⟩
  · show realize w i0 n < realize w i0 n + _
    have := (hgap n).1
    omega
  · induction n with
    | zero => exact ⟨1, rfl⟩
    | succ n ih => exact ih.add_even (hgap n).2
  · funext j
    simp only [window, realize]
    rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩)]
    simp only [Nat.add_sub_cancel_left, show i0 + (j : ℕ) - i0 = j by omega, Fin.eta]

/-- **Theorem W (A)**: order-only window rules are exactly the `Ev`-valid ones. -/
theorem theoremW_A (K : ℕ) (ψ : (Fin K → ℕ) → Prop) (i0 : ℕ) :
    (∀ s : ℕ → ℕ, StrictMono s → (∀ n, Odd (s n)) → ∀ i ≥ i0, ψ (window s K i)) ↔
      ∀ w ∈ Ev K, ψ w := by
  constructor
  · intro h w hw
    obtain ⟨h1, h2, h3⟩ := realize_spec w hw i0
    rw [← h3]
    exact h _ h1 h2 i0 le_rfl
  · intro h s hs hodd i _
    exact h _ (window_ev s hs hodd K i)

/-- Windows of increasing sequences of primes `> K + 1` are admissible. -/
lemma window_adm (K : ℕ) (hK : 1 ≤ K) (s : ℕ → ℕ) (hs : StrictMono s) (i : ℕ)
    (hp : ∀ n ≥ i, (s n).Prime) (hbig : K + 1 < s i) : window s K i ∈ Adm K := by
  have hbig' : ∀ n ≥ i, K + 1 < s n := fun n hn => lt_of_lt_of_le hbig (hs.monotone hn)
  have hodd : ∀ n ≥ i, Odd (s n) := fun n hn =>
    (hp n hn).odd_of_ne_two (by have := hbig' n hn; omega)
  refine ⟨fun j => ?_, fun q hq hqK => ?_⟩
  · have hlt := hs (show i + j < i + j + 1 by omega)
    refine ⟨Nat.sub_pos_of_lt hlt, ?_⟩
    obtain ⟨a, ha⟩ := hodd (i + j + 1) (by omega)
    obtain ⟨b, hb⟩ := hodd (i + j) (by omega)
    exact ⟨a - b, by simp only [window]; omega⟩
  · -- the class `-s i mod q` is missed: `psum + s i = s (i + m)` is a prime `> q`
    refine ⟨(q - s i % q) % q, fun m hm heq => ?_⟩
    have hsum := psum_window s hs K i m hm
    have hq2 := hq.two_le
    have hdvd : q ∣ s (i + m) := by
      rw [← hsum, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, heq]
      have := Nat.mod_lt (s i) (by omega : 0 < q)
      rcases Nat.eq_zero_or_pos (s i % q) with h0 | h0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : q - s i % q < q),
          show q - s i % q + s i % q = q by omega, Nat.mod_self]
    have hpr := hp (i + m) (by omega)
    rcases (Nat.prime_dvd_prime_iff_eq hq hpr).1 hdvd with h
    have := hbig' (i + m) (by omega)
    omega

/-- **Theorem W (B)** / T(ii): `Adm`-valid window rules hold, from the first term `> K + 1`, on every
increasing sequence of primes. -/
theorem theoremW_B (K : ℕ) (hK : 1 ≤ K) (ψ : (Fin K → ℕ) → Prop) (hψ : ∀ w ∈ Adm K, ψ w)
    (s : ℕ → ℕ) (hs : StrictMono s) (hp : ∀ n, (s n).Prime) (i0 : ℕ) (hbig : K + 1 < s i0) :
    ∀ i ≥ i0, ψ (window s K i) := fun i hi =>
  hψ _ (window_adm K hK s hs i (fun n _ => hp n) (lt_of_lt_of_le hbig (hs.monotone hi)))

/-- **Theorem N**: an `Adm`-valid window rule holds on every infinite set of primes (enumerated
increasingly), from its first element `> K + 1` on. So such rules cannot separate the primes from,
e.g., the primes `≡ 1 mod 4`, whose pairwise sums are never `≡ 0 mod 4`. -/
theorem theoremN (K : ℕ) (hK : 1 ≤ K) (ψ : (Fin K → ℕ) → Prop) (hψ : ∀ w ∈ Adm K, ψ w)
    (P : ℕ → Prop) (hPp : ∀ n, P n → n.Prime) (hinf : (Set.ofPred P).Infinite) :
    ∃ i0, ∀ i ≥ i0, ψ (window (Nat.nth P) K i) := by
  have hs := Nat.nth_strictMono hinf
  obtain ⟨i0, hi0⟩ : ∃ i0, K + 1 < Nat.nth P i0 := ⟨K + 2, by
    have := hs.id_le (K + 2); simp only [id] at this; omega⟩
  exact ⟨i0, theoremW_B K hK ψ hψ _ hs (fun n => hPp _ (Nat.nth_mem_of_infinite hinf n)) i0 hi0⟩

/-- The primes themselves. -/
theorem theoremW_primes (K : ℕ) (hK : 1 ≤ K) (ψ : (Fin K → ℕ) → Prop) (hψ : ∀ w ∈ Adm K, ψ w) :
    ∃ i0, ∀ i ≥ i0, ψ (window (Nat.nth Nat.Prime) K i) :=
  theoremN K hK ψ hψ Nat.Prime (fun _ h => h) Nat.infinite_setOfPred_prime

/-- The witness set of Theorem N: primes `≡ 1 mod 4` have no two summing to `0 mod 4`. -/
lemma p1_sumset (p q : ℕ) (hp : p % 4 = 1) (hq : q % 4 = 1) : (p + q) % 4 = 2 := by omega

end GoldbachObservations.WindowT
