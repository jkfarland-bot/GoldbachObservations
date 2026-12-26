import GoldbachObservations.Triangle

/-!
# Slot path: the flat-run law (seat B7)

For a level `k ≥ 1`, the rows `d` with slot `s_d(N) = k` form one run, and its length is
`1 + #{terms p_j in [N - p_k, N - p_(k-1))}`. So the path reads, level by level, as many flat
steps as there are terms in each reflected window, then one down step. Holds for any strictly
increasing `p`.
-/

namespace GoldbachObservations.FlatRun

open V19b GoldbachObservations.Triangle

variable {p : ℕ → ℕ}

theorem exists_ge_term (hp : StrictMono p) (x : ℕ) : ∃ j, x ≤ p j :=
  ⟨x, by have := hp.id_le x; simpa using this⟩

/-- `below x` is the number of terms `< x` (the least `j` with `x ≤ p j`). -/
def below (hp : StrictMono p) (x : ℕ) : ℕ := Nat.find (exists_ge_term hp x)

theorem lt_below_iff (hp : StrictMono p) {x j : ℕ} : j < below hp x ↔ p j < x := by
  constructor
  · intro h
    exact lt_of_not_ge (Nat.find_min (exists_ge_term hp x) h)
  · intro h
    by_contra hc
    have h1 : x ≤ p (below hp x) := Nat.find_spec (exists_ge_term hp x)
    have h2 := hp.monotone (le_of_not_gt hc)
    omega

/-- **Run characterization.** For `k ≥ 1`: `s_d(N) = k` iff
`below(N - p_k) ≤ k + d ≤ below(N - p_(k-1))`. -/
theorem slot_eq_iff (hp : StrictMono p) {N k d : ℕ} (hk : 1 ≤ k) :
    slot hp d N = k ↔ below hp (N - p k) ≤ k + d ∧ k + d ≤ below hp (N - p (k - 1)) := by
  have hT : ∀ i, T p d i = p i + p (i + d) := fun i => rfl
  constructor
  · intro h
    have h1 : T p d (k - 1) < N := (lt_slot_iff hp).mp (by omega)
    have h2 : ¬ T p d k < N := fun hc => by have := (lt_slot_iff hp).mpr hc; omega
    rw [hT] at h1 h2
    constructor
    · by_contra hc
      have := (lt_below_iff hp).mp (show k + d < below hp (N - p k) by omega)
      omega
    · have := (lt_below_iff hp (x := N - p (k - 1)) (j := k - 1 + d)).mpr (by omega)
      omega
  · rintro ⟨h1, h2⟩
    apply slot_eq hp
    · intro i hi
      have hlt : k - 1 + d < below hp (N - p (k - 1)) := by omega
      have := (lt_below_iff hp).mp hlt
      have hm1 := hp.monotone (show i ≤ k - 1 by omega)
      have hm2 := hp.monotone (show i + d ≤ k - 1 + d by omega)
      rw [hT]
      omega
    · have : ¬ (k + d < below hp (N - p k)) := by omega
      rw [lt_below_iff hp] at this
      rw [hT]
      omega

/-- **Flat-run law.** For `k ≥ 1` with `k ≤ below(N - p_k)` (the run is not cut at `d = 0`),
the number of rows `d` with `s_d(N) = k` is `1 + #{j : N - p_k ≤ p_j < N - p_(k-1)}`. -/
theorem flat_run (hp : StrictMono p) {N k D : ℕ} (hk : 1 ≤ k) (hb : k ≤ below hp (N - p k))
    (hD : below hp (N - p (k - 1)) < k + D) :
    ((Finset.range D).filter (fun d => slot hp d N = k)).card =
      ((Finset.range (below hp (N - p (k - 1)))).filter (fun j => N - p k ≤ p j)).card + 1 := by
  have hmono : below hp (N - p k) ≤ below hp (N - p (k - 1)) := by
    by_contra hc
    have := (lt_below_iff hp).mp (show below hp (N - p (k - 1)) < below hp (N - p k) by omega)
    have h1 : N - p (k - 1) ≤ p (below hp (N - p (k - 1))) :=
      Nat.find_spec (exists_ge_term hp _)
    have := hp (show k - 1 < k by omega)
    omega
  have e1 : (Finset.range D).filter (fun d => slot hp d N = k) =
      Finset.Icc (below hp (N - p k) - k) (below hp (N - p (k - 1)) - k) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, slot_eq_iff hp hk]
    omega
  have e2 : (Finset.range (below hp (N - p (k - 1)))).filter (fun j => N - p k ≤ p j) =
      Finset.Ico (below hp (N - p k)) (below hp (N - p (k - 1))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have := @lt_below_iff p hp (N - p k) j
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by by_contra hc; have := this.mp (by omega); omega, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, by by_contra hc; have := this.mpr (by omega); omega⟩
  rw [e1, e2, Nat.card_Icc, Nat.card_Ico]
  omega

end GoldbachObservations.FlatRun
