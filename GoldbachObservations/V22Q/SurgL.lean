import Mathlib

/-!
# R-P-11-1: Lemma SURG-L (v22 run, parity/P-11/SURG_KAPPA.md s.2, s.3)

A *minimal cover* of the even column `N` deletes one member of every partition `{p, N - p}` of `N`
into two odd primes (and `N/2` when it is prime). `Surg N`: some minimal cover keeps a partition
of every even `M` with `6 ≤ M ≤ 4N`, `M ≠ N`.
`surgL`: for even `N` with `6 ≤ N ≤ 200`, `Surg N` holds iff `N` is not one of
`6, 8, 10, 14, 16, 18, 22, 24, 26, 30, 36`. Witness covers are listed in `wit`; they are checked
with a prime table `isP` that is itself checked against `Nat.Prime` below 801.
-/

namespace V22Q_SurgL

def OddP (n : ℕ) : Prop := n.Prime ∧ n ≠ 2

instance : DecidablePred OddP := fun _ => by unfold OddP; infer_instance

def Pool (N : ℕ) : Finset ℕ := (Finset.range N).filter (fun a => OddP a ∧ OddP (N - a))

/-- `D` deletes exactly one member of each partition, and `N/2` when it is prime -/
def Valid (N : ℕ) (D : Finset ℕ) : Prop :=
  D ⊆ Pool N ∧ ∀ a ∈ Pool N, (2 * a = N ∧ a ∈ D) ∨ (2 * a ≠ N ∧ (a ∈ D ↔ N - a ∉ D))

def Covers (N : ℕ) (D : Finset ℕ) : Prop :=
  ∀ M ∈ Finset.range (4 * N + 1), M % 2 = 0 → 6 ≤ M → M ≠ N →
    ∃ a ∈ Finset.range (M / 2 + 1), OddP a ∧ OddP (M - a) ∧ a ∉ D ∧ M - a ∉ D

instance (N : ℕ) (D : Finset ℕ) : Decidable (Valid N D) := by unfold Valid; infer_instance
instance (N : ℕ) (D : Finset ℕ) : Decidable (Covers N D) := by unfold Covers; infer_instance

def Surg (N : ℕ) : Prop := ∃ D ∈ (Pool N).powerset, Valid N D ∧ Covers N D

instance (N : ℕ) : Decidable (Surg N) := by unfold Surg; infer_instance

def Neg : Finset ℕ := {6, 8, 10, 14, 16, 18, 22, 24, 26, 30, 36}

set_option maxRecDepth 100000 in
theorem surg_neg : ∀ N ∈ Neg, ¬ Surg N := by
  decide +kernel

/-! ### Fast checker for the witnesses -/

def PM : ℕ := 834315823514072083620503197417089739543217629918760021379753024190196576038582067192507014092575817596158307519086744277202970726036230230549869959859739495532359185154443548722288865196049768820708840802931056754797980215023318276206373032

def isP (n : ℕ) : Bool := (PM >>> n) % 2 == 1

set_option maxRecDepth 100000 in
lemma ptab_ok : ∀ n < 801, (isP n = true ↔ OddP n) := by
  unfold OddP; decide +kernel

def checkB (N : ℕ) (D : List ℕ) : Bool :=
  D.all (fun a => decide (a < N) && isP a && isP (N - a)) &&
  (List.range N).all (fun a => !(isP a && isP (N - a)) ||
    (if 2 * a = N then D.contains a else (D.contains a != D.contains (N - a)))) &&
  (List.range (4 * N + 1)).all (fun M => (M % 2 != 0) || decide (M < 6) || (M == N) ||
    (List.range (M / 2 + 1)).any (fun a => isP a && isP (M - a) && !D.contains a &&
      !D.contains (M - a)))

lemma bridge {n : ℕ} (h : n ≤ 800) : isP n = true ↔ OddP n := ptab_ok n (by omega)

theorem checkB_sound {N : ℕ} (hN : N ≤ 200) (D : List ℕ) (h : checkB N D = true) :
    Valid N D.toFinset ∧ Covers N D.toFinset := by
  simp only [checkB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨fun a ha => ?_, fun a ha => ?_⟩, fun M hM h2M h6 hMN => ?_⟩
  · have := h1 a (List.mem_toFinset.mp ha)
    simp only [decide_eq_true_eq] at this
    obtain ⟨⟨hlt, pa⟩, pb⟩ := this
    simp only [Pool, Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt, (bridge (by omega)).mp pa, (bridge (by omega)).mp pb⟩
  · simp only [Pool, Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨hlt, pa, pb⟩ := ha
    have := h2 a (List.mem_range.mpr hlt)
    rw [(bridge (by omega)).mpr pa, (bridge (by omega)).mpr pb] at this
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at this
    by_cases he : 2 * a = N
    · simp only [he, ite_true, List.contains_iff_mem] at this
      exact Or.inl ⟨he, List.mem_toFinset.mpr (by simpa using this)⟩
    · simp only [he, ite_false] at this
      refine Or.inr ⟨he, ?_⟩
      simp only [List.mem_toFinset]
      by_cases x : a ∈ D <;> by_cases y : N - a ∈ D <;> simp_all
  · have := h3 M (List.mem_range.mpr (Finset.mem_range.mp hM))
    have hMb : M ≤ 800 := by have := Finset.mem_range.mp hM; omega
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq,
      List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
    rcases this with ((h | h) | h) | ⟨a, ha, ⟨⟨⟨pa, pb⟩, na⟩, nb⟩⟩
    · omega
    · omega
    · omega
    · have haM := List.mem_range.mp ha
      refine ⟨a, Finset.mem_range.mpr haM, (bridge (by omega)).mp pa,
        (bridge (by omega)).mp pb, ?_, ?_⟩
      · simpa using na
      · simpa using nb

def wit : ℕ → List ℕ
  | 12 => [7]
  | 20 => [13, 17]
  | 28 => [17, 23]
  | 32 => [19, 29]
  | 34 => [11, 17, 29, 31]
  | 38 => [19, 31]
  | 40 => [23, 29, 37]
  | 42 => [13, 23, 31, 37]
  | 44 => [31, 37, 41]
  | 46 => [23, 29, 41, 43]
  | 48 => [17, 19, 37, 41, 43]
  | 50 => [31, 37, 43, 47]
  | 52 => [29, 41, 47]
  | 54 => [17, 31, 41, 43, 47]
  | 56 => [37, 43, 53]
  | 58 => [17, 29, 47, 53]
  | 60 => [13, 23, 31, 41, 43, 53]
  | 62 => [31, 43, 59]
  | 64 => [41, 47, 53, 59, 61]
  | 66 => [29, 43, 47, 53, 59, 61]
  | 68 => [37, 61]
  | 70 => [41, 47, 53, 59, 67]
  | 72 => [41, 43, 53, 59, 61, 67]
  | 74 => [13, 37, 43, 67, 71]
  | 76 => [47, 53, 59, 71, 73]
  | 78 => [41, 47, 59, 61, 67, 71, 73]
  | 80 => [43, 61, 67, 73]
  | 82 => [41, 53, 59, 71, 79]
  | 84 => [23, 43, 47, 53, 67, 71, 73, 79]
  | 86 => [43, 67, 73, 79, 83]
  | 88 => [47, 59, 71, 83]
  | 90 => [23, 43, 53, 59, 61, 71, 73, 79, 83]
  | 92 => [61, 73, 79, 89]
  | 94 => [47, 53, 71, 83, 89]
  | 96 => [53, 59, 67, 73, 79, 83, 89]
  | 98 => [61, 67, 79]
  | 100 => [53, 59, 71, 83, 89, 97]
  | 102 => [41, 43, 71, 73, 79, 83, 89, 97]
  | 104 => [61, 67, 73, 97, 101]
  | 106 => [53, 59, 83, 89, 101, 103]
  | 108 => [47, 67, 71, 79, 89, 97, 101, 103]
  | 110 => [67, 73, 79, 97, 103, 107]
  | 112 => [59, 71, 83, 89, 101, 107, 109]
  | 114 => [47, 53, 71, 73, 83, 97, 101, 103, 107, 109]
  | 116 => [73, 79, 97, 103, 109, 113]
  | 118 => [59, 71, 89, 101, 107, 113]
  | 120 => [23, 59, 67, 73, 79, 83, 89, 101, 103, 107, 109, 113]
  | 122 => [61, 79, 103, 109]
  | 124 => [71, 83, 101, 107, 113]
  | 126 => [53, 59, 79, 83, 89, 97, 103, 107, 109, 113]
  | 128 => [67, 97, 109]
  | 130 => [59, 83, 89, 101, 107, 113, 127]
  | 132 => [71, 73, 79, 89, 101, 103, 109, 113, 127]
  | 134 => [67, 73, 97, 103, 127, 131]
  | 136 => [83, 89, 107, 113, 131]
  | 138 => [71, 79, 97, 101, 107, 109, 127, 131]
  | 140 => [73, 79, 97, 103, 109, 127, 137]
  | 142 => [71, 83, 89, 101, 113, 131, 137, 139]
  | 144 => [73, 83, 97, 101, 103, 107, 113, 127, 131, 137, 139]
  | 146 => [73, 79, 103, 109, 127, 139]
  | 148 => [89, 101, 107, 131, 137]
  | 150 => [53, 61, 71, 83, 103, 107, 109, 113, 127, 131, 137, 139]
  | 152 => [79, 109, 139, 149]
  | 154 => [83, 101, 107, 113, 131, 137, 149, 151]
  | 156 => [83, 89, 97, 103, 109, 113, 127, 137, 139, 149, 151]
  | 158 => [79, 97, 127, 139, 151]
  | 160 => [71, 101, 107, 113, 131, 137, 149, 157]
  | 162 => [83, 89, 101, 103, 109, 131, 139, 149, 151, 157]
  | 164 => [97, 103, 127, 151, 157]
  | 166 => [83, 107, 113, 137, 149, 163]
  | 168 => [67, 71, 89, 107, 109, 127, 131, 137, 139, 149, 151, 157, 163]
  | 170 => [73, 103, 109, 127, 139, 151, 157, 163, 167]
  | 172 => [89, 101, 113, 131, 149, 167]
  | 174 => [101, 103, 107, 113, 127, 131, 137, 151, 157, 163, 167]
  | 176 => [97, 103, 109, 139, 157, 163, 173]
  | 178 => [89, 107, 131, 137, 149, 167, 173]
  | 180 => [97, 101, 107, 109, 113, 127, 137, 139, 149, 151, 157, 163, 167, 173]
  | 182 => [103, 109, 139, 151, 163, 179]
  | 184 => [101, 113, 131, 137, 167, 173, 179, 181]
  | 186 => [97, 103, 107, 113, 127, 139, 149, 157, 163, 167, 173, 179, 181]
  | 188 => [109, 127, 151, 157, 181]
  | 190 => [101, 107, 131, 137, 149, 167, 173, 179]
  | 192 => [89, 109, 113, 131, 139, 149, 151, 163, 173, 179, 181]
  | 194 => [97, 127, 151, 157, 163, 181, 191]
  | 196 => [107, 113, 137, 149, 167, 173, 179, 191, 193]
  | 198 => [89, 101, 127, 131, 137, 139, 151, 157, 167, 179, 181, 191, 193]
  | 200 => [103, 127, 139, 157, 163, 181, 193, 197]
  | _ => []

set_option maxRecDepth 100000 in
lemma pos0 : ∀ N ∈ Finset.Icc 6 40, N % 2 = 0 → N ∉ Neg → checkB N (wit N) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma pos1 : ∀ N ∈ Finset.Icc 41 70, N % 2 = 0 → N ∉ Neg → checkB N (wit N) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma pos2 : ∀ N ∈ Finset.Icc 71 100, N % 2 = 0 → N ∉ Neg → checkB N (wit N) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma pos3 : ∀ N ∈ Finset.Icc 101 120, N % 2 = 0 → N ∉ Neg → checkB N (wit N) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma pos4 : ∀ N ∈ Finset.Icc 121 140, N % 2 = 0 → N ∉ Neg → checkB N (wit N) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma pos5 : ∀ N ∈ Finset.Icc 141 160, N % 2 = 0 → N ∉ Neg → checkB N (wit N) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma pos6 : ∀ N ∈ Finset.Icc 161 175, N % 2 = 0 → N ∉ Neg → checkB N (wit N) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma pos7 : ∀ N ∈ Finset.Icc 176 190, N % 2 = 0 → N ∉ Neg → checkB N (wit N) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma pos8 : ∀ N ∈ Finset.Icc 191 200, N % 2 = 0 → N ∉ Neg → checkB N (wit N) = true := by
  decide +kernel

theorem surgL (N : ℕ) (h6 : 6 ≤ N) (h200 : N ≤ 200) (he : N % 2 = 0) : Surg N ↔ N ∉ Neg := by
  constructor
  · intro hs hn; exact surg_neg N hn hs
  · intro hn
    have hc : checkB N (wit N) = true := by
      by_cases a0 : N ≤ 40
      · exact pos0 N (by simp; omega) he hn
      by_cases a1 : N ≤ 70
      · exact pos1 N (by simp; omega) he hn
      by_cases a2 : N ≤ 100
      · exact pos2 N (by simp; omega) he hn
      by_cases a3 : N ≤ 120
      · exact pos3 N (by simp; omega) he hn
      by_cases a4 : N ≤ 140
      · exact pos4 N (by simp; omega) he hn
      by_cases a5 : N ≤ 160
      · exact pos5 N (by simp; omega) he hn
      by_cases a6 : N ≤ 175
      · exact pos6 N (by simp; omega) he hn
      by_cases a7 : N ≤ 190
      · exact pos7 N (by simp; omega) he hn
      · exact pos8 N (by simp; omega) he hn
    have key := checkB_sound h200 _ hc
    exact ⟨(wit N).toFinset, Finset.mem_powerset.mpr key.1.1, key⟩

end V22Q_SurgL

#print axioms V22Q_SurgL.surgL
