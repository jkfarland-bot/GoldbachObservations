import LB12S43.Core

/-! LB-13, v22 run15h_1229. Not for circulation: J.S. decides.
Residue cache. Each element p carries q = pkA R [p], the packed counters of all coordinates of R at once
(block of coordinate R[j] at 16-bit field offset R[0] + ... + R[j-1]). One pass of additions over the cached list
gives every coordinate's packed counter: bridge `ext_eq` + `sumQ_eq`: ext (sumQ l) R r = pk r (l.map fst).
Checker chkH (same Cert2 as LB-12's chkG), soundness `chkH_sound`, statement form `chkH_univ`. -/

namespace LB13
open LB12

/-- packed counters of all coordinates of R, concatenated. -/
def pkA : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | r :: R, al => pk r al + 65536 ^ r * pkA R al

/-- field offset of coordinate s in R. -/
def offs : List ℕ → ℕ → ℕ
  | [], _ => 0
  | r :: R, s => if s = r then 0 else r + offs R s

/-- block of coordinate r. -/
def ext (X : ℕ) (R : List ℕ) (r : ℕ) : ℕ := X / 65536 ^ offs R r % 65536 ^ r

theorem sum_digits_lt (B : ℕ) (hB : 0 < B) : ∀ (r : ℕ) (c : ℕ → ℕ), (∀ a < r, c a < B) →
    ∑ a ∈ Finset.range r, c a * B ^ a < B ^ r
  | 0, _, _ => by simp
  | r + 1, c, hc => by
    rw [Finset.sum_range_succ, pow_succ]
    have ih := sum_digits_lt B hB r c (fun a ha => hc a (by omega))
    have h1 : c r ≤ B - 1 := by have := hc r (by omega); omega
    have h2 : c r * B ^ r ≤ (B - 1) * B ^ r := Nat.mul_le_mul_right _ h1
    have h3 : (B - 1) * B ^ r + B ^ r = B ^ r * B := by
      rw [Nat.mul_comm (B ^ r) B]; obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩; simp [Nat.add_mul]
    omega

theorem pk_lt (r : ℕ) (hr : 0 < r) (al : List ℕ) (hl : al.length < 65536) : pk r al < 65536 ^ r := by
  rw [pk_eq r hr]
  exact sum_digits_lt 65536 (by norm_num) r _ (fun a _ => lt_of_le_of_lt (cnt_le_len al r a) hl)

theorem ext_eq (al : List ℕ) (hl : al.length < 65536) : ∀ (R : List ℕ), (∀ r ∈ R, 0 < r) → ∀ r ∈ R,
    ext (pkA R al) R r = pk r al
  | [], _, r, h => by simp at h
  | r' :: R, hR, r, hr => by
    have hr' : 0 < r' := hR r' (List.mem_cons_self ..)
    have hlt := pk_lt r' hr' al hl
    unfold ext; simp only [pkA, offs]
    split_ifs with he
    · subst he
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hlt
    · have hm : r ∈ R := by rcases List.mem_cons.1 hr with h | h; exact absurd h he; exact h
      have hd : (pk r' al + 65536 ^ r' * pkA R al) / 65536 ^ r' = pkA R al := by
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [pow_add, ← Nat.div_div_eq_div_mul, hd]
      exact ext_eq al hl R (fun x hx => hR x (List.mem_cons_of_mem _ hx)) r hm

theorem pk_cons (r p : ℕ) (ps : List ℕ) : pk r (p :: ps) = pk r ps + pk r [p] := by simp [pk]

theorem pkA_cons : ∀ (R : List ℕ) (p : ℕ) (ps : List ℕ), pkA R (p :: ps) = pkA R ps + pkA R [p]
  | [], _, _ => rfl
  | r :: R, p, ps => by
    simp only [pkA]; rw [pk_cons r p ps, pkA_cons R p ps]; ring

/-- cache invariant. -/
def Good (R : List ℕ) (l : List (ℕ × ℕ)) : Prop := ∀ x ∈ l, x.2 = pkA R [x.1]

def goodB (R : List ℕ) (l : List (ℕ × ℕ)) : Bool := l.all (fun x => x.2 == pkA R [x.1])

theorem goodB_sound (R : List ℕ) (l : List (ℕ × ℕ)) (h : goodB R l = true) : Good R l := by
  intro x hx
  simp only [goodB, List.all_eq_true, beq_iff_eq] at h
  exact h x hx

def sumQ : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: l => sumQ l + x.2

theorem sumQ_eq (R : List ℕ) : ∀ l : List (ℕ × ℕ), Good R l → sumQ l = pkA R (l.map Prod.fst)
  | [], _ => by simp [sumQ, pkA_nil]
  | x :: l, hg => by
    simp only [sumQ, List.map_cons]
    rw [pkA_cons, sumQ_eq R l (fun y hy => hg y (List.mem_cons_of_mem _ hy)), hg x (List.mem_cons_self ..)]
where pkA_nil : ∀ R : List ℕ, pkA R [] = 0
  | [] => rfl
  | r :: R => by simp [pkA, pk, pkA_nil R]

theorem ext_sumQ (R : List ℕ) (hR : ∀ r ∈ R, 0 < r) (l : List (ℕ × ℕ)) (hg : Good R l) (hl : l.length < 65536)
    (r : ℕ) (hr : r ∈ R) : ext (sumQ l) R r = pk r (l.map Prod.fst) := by
  rw [sumQ_eq R l hg]; exact ext_eq _ (by simpa using hl) R hR r hr

def swarC (c r m : ℕ) : Bool := decide (m < 32768) && ((c + (32767 - m) * ones r) &&& (32768 * ones r) == 0)

def leafH (X : ℕ) (R : List ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | r :: rs, m :: ms => swarC (ext X R r) r m && leafH X R rs ms
  | _ :: _, [] => false

theorem leafH_eq (R : List ℕ) (hR : ∀ r ∈ R, 0 < r) (l : List (ℕ × ℕ)) (hg : Good R l) (hl : l.length < 65536) :
    ∀ rs ms : List ℕ, (∀ r ∈ rs, r ∈ R) → leafH (sumQ l) R rs ms = leafOK (l.map Prod.fst) rs ms
  | [], ms, _ => by cases ms <;> rfl
  | _ :: _, [], _ => rfl
  | r :: rs, m :: ms, hs => by
    simp only [leafH, leafOK]
    rw [ext_sumQ R hR l hg hl r (hs r (List.mem_cons_self ..)),
      leafH_eq R hR l hg hl rs ms (fun x hx => hs x (List.mem_cons_of_mem _ hx))]
    rfl

def chkH (R : List ℕ) : ℕ → Cert2 → List (ℕ × ℕ) → List ℕ → Bool
  | 0, _, _, _ => false
  | _ + 1, .leaf ms, l, rs => decide (l.length < 32768) && leafH (sumQ l) R rs ms && decide (ms.sum < l.length)
  | f + 1, .node r cs, l, rs => rs.contains r && !l.isEmpty && decide (0 < r) && decide (l.length < 32768) &&
      (let c := ext (sumQ l) R r; (List.range r).all (fun a => fld c a == 0 ||
        chkH R f (cs.getD a (.leaf [])) (l.filter (fun x => x.1 % r != a)) (rs.erase r)))

theorem map_filter_fst (r a : ℕ) : ∀ l : List (ℕ × ℕ),
    (l.filter (fun x => x.1 % r != a)).map Prod.fst = (l.map Prod.fst).filter (fun p => p % r != a)
  | [] => rfl
  | x :: l => by
    simp only [List.filter_cons, List.map_cons]
    split_ifs <;> simp [map_filter_fst r a l]

theorem chkH_sound (R : List ℕ) (hR : ∀ r ∈ R, 0 < r) : ∀ (f : ℕ) (c : Cert2) (l : List (ℕ × ℕ)) (rs : List ℕ),
    Good R l → chkH R f c l rs = true → (∀ r ∈ rs, r ∈ R) → Univ (l.map Prod.fst) rs
  | 0, _, _, _, _, h, _ => by simp [chkH] at h
  | _ + 1, .leaf ms, l, rs, hg, h, hs => by
    simp only [chkH, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hok⟩, hsum⟩ := h
    have hpos : ∀ r ∈ rs, 0 < r := fun r hr => hR r (hs r hr)
    rw [leafH_eq R hR l hg (by omega) rs ms hs] at hok
    exact leaf_univ _ rs hpos (lt_of_le_of_lt (leafOK_bnd _ (by simpa using hl) rs ms hok hpos) (by simpa using hsum))
  | f + 1, .node r cs, l, rs, hg, h, hs => by
    simp only [chkH, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hr, hne⟩, hr0⟩, hl⟩, hall⟩ := h
    refine branch_univ _ rs r hr hr0 (by simpa using hne) (fun a ha => ?_)
    rcases hall a ha with h0 | hc
    · left
      rw [← fld_eq _ r a hr0 ha (by simp; omega), ← ext_sumQ R hR l hg (by omega) r (hs r hr)]
      exact h0
    · right
      have := chkH_sound R hR f _ _ _ (fun x hx => hg x (List.mem_of_mem_filter hx)) hc
        (fun r' hr' => hs r' (List.mem_of_mem_erase hr'))
      rwa [map_filter_fst] at this

/-- cached sets along a path (as LB-12's filt). -/
def filtC (SC : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => SC
  | (r, a) :: ps => (filtC SC ps).filter (fun x => x.1 % r != a)

theorem filtC_map (SC : List (ℕ × ℕ)) : ∀ ps : List (ℕ × ℕ), (filtC SC ps).map Prod.fst = filt (SC.map Prod.fst) ps
  | [] => rfl
  | (r, a) :: ps => by simp only [filtC, filt]; rw [map_filter_fst, filtC_map SC ps]

theorem filtC_good (R : List ℕ) (SC : List (ℕ × ℕ)) (hg : Good R SC) : ∀ ps, Good R (filtC SC ps)
  | [] => hg
  | (r, a) :: ps => fun x hx => filtC_good R SC hg ps x (List.mem_of_mem_filter hx)

/-- statement form used by the generated certificate modules. -/
theorem chkH_univ (SC : List (ℕ × ℕ)) (S : List ℕ) (hS : SC.map Prod.fst = S) (hg : Good R43 SC)
    (ps : List (ℕ × ℕ)) (c : Cert2) (h : chkH R43 14 c (filtC SC ps) (rsOf R43 ps) = true) :
    Univ (filt S ps) (rsOf R43 ps) := by
  have := chkH_sound R43 R43pos 14 c _ _ (filtC_good R43 SC hg ps) h (rsOf_sub R43 ps)
  rwa [filtC_map, hS] at this

end LB13
