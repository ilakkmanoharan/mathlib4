/-
Research review candidate by Ilakkuvaselvi Manoharan (OpenAI-assisted).
This is staged in the author's fork, not submitted to upstream Mathlib.
The complete depth-20 certificate is built separately in the public research repository:
https://github.com/ilakkmanoharan/LemmaPilot-evidence/pull/1
This module establishes the strict witness, search soundness, checker equivalence
and the conditional final theorem. It does not assert the full root certificate.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace CollatzFourBlocks

def allowed (c : ℤ) : Prop := c = 65 ∨ c = 73 ∨ c = 85 ∨ c = 103

def offset : List ℤ → ℤ
  | [] => 0
  | c :: cs => c * 81 ^ cs.length + 32 * offset cs

theorem offset_bounds (cs : List ℤ) (h : ∀ c ∈ cs, allowed c) :
    65 * (81 ^ cs.length - 32 ^ cs.length) ≤ 49 * offset cs ∧
    49 * offset cs ≤ 103 * (81 ^ cs.length - 32 ^ cs.length) := by
  induction cs with
  | nil => norm_num [offset]
  | cons c cs ih =>
    have hc := h c (by simp)
    have ⟨lo, hi⟩ := ih (fun d hd => h d (by simp [hd]))
    have hpos : (0 : ℤ) ≤ 81 ^ cs.length := by positivity
    have hc₁ : 65 ≤ c := by rcases hc with rfl | rfl | rfl | rfl <;> norm_num
    have hc₂ : c ≤ 103 := by rcases hc with rfl | rfl | rfl | rfl <;> norm_num
    simp only [List.length_cons, offset, pow_succ]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hc₁) hpos,
      mul_nonneg (sub_nonneg.mpr hc₂) hpos]

theorem terminal_order {m : ℕ} {r s x y a b : ℤ}
    (hrs : r < s)
    (hx : 32^m * x = 81^m * r + a)
    (hy : 32^m * y = 81^m * s + b)
    (ha : 49*a ≤ 103*(81^m - 32^m))
    (hb : 65*(81^m - 32^m) ≤ 49*b) : x < y := by
  by_contra! h
  have hp : (0 : ℤ) < 32^m := by positivity
  have hq : (0 : ℤ) < 81^m := by positivity
  have hgap : 0 ≤ s-r-1 := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hp.le, mul_nonneg hgap hq.le]

theorem terminal_canonical {m : ℕ} {r y a : ℤ}
    (hr : 0 ≤ r) (hr' : r ≤ 32^m-5)
    (hy : 32^m * y = 81^m * r + a)
    (ha₁ : 0 ≤ a) (ha₂ : 49*a ≤ 103*(81^m-32^m)) :
    y % 81^m = y := by
  have hp : (0 : ℤ) < 32^m := by positivity
  have hq : (0 : ℤ) < 81^m := by positivity
  apply Int.emod_eq_of_lt
  · by_contra! h
    nlinarith [mul_pos hp (neg_pos.mpr h), mul_nonneg hq.le hr]
  · by_contra! h
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h),
      mul_nonneg hq.le (sub_nonneg.mpr hr')]

end CollatzFourBlocks

namespace CollatzFourBlocks

def pairs : List (ℕ × ℕ) := [(15,65),(7,73),(27,85),(9,103)]

def step (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

theorem step_five_on_class (a c t : ℕ) (h : (a,c) ∈ pairs) :
    32 * (step^[5]) (a + 32*t) = 81*(a+32*t)+c := by
  simp [pairs] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h0 : step (15 + 32*t) = 23 + 48*t := by unfold step; split <;> omega
    have h1 : step (23 + 48*t) = 35 + 72*t := by unfold step; split <;> omega
    have h2 : step (35 + 72*t) = 53 + 108*t := by unfold step; split <;> omega
    have h3 : step (53 + 108*t) = 80 + 162*t := by unfold step; split <;> omega
    have h4 : step (80 + 162*t) = 40 + 81*t := by unfold step; split <;> omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h0, h1, h2, h3, h4]
    omega
  · have h0 : step (7 + 32*t) = 11 + 48*t := by unfold step; split <;> omega
    have h1 : step (11 + 48*t) = 17 + 72*t := by unfold step; split <;> omega
    have h2 : step (17 + 72*t) = 26 + 108*t := by unfold step; split <;> omega
    have h3 : step (26 + 108*t) = 13 + 54*t := by unfold step; split <;> omega
    have h4 : step (13 + 54*t) = 20 + 81*t := by unfold step; split <;> omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h0, h1, h2, h3, h4]
    omega
  · have h0 : step (27 + 32*t) = 41 + 48*t := by unfold step; split <;> omega
    have h1 : step (41 + 48*t) = 62 + 72*t := by unfold step; split <;> omega
    have h2 : step (62 + 72*t) = 31 + 36*t := by unfold step; split <;> omega
    have h3 : step (31 + 36*t) = 47 + 54*t := by unfold step; split <;> omega
    have h4 : step (47 + 54*t) = 71 + 81*t := by unfold step; split <;> omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h0, h1, h2, h3, h4]
    omega
  · have h0 : step (9 + 32*t) = 14 + 48*t := by unfold step; split <;> omega
    have h1 : step (14 + 48*t) = 7 + 24*t := by unfold step; split <;> omega
    have h2 : step (7 + 24*t) = 11 + 36*t := by unfold step; split <;> omega
    have h3 : step (11 + 36*t) = 17 + 54*t := by unfold step; split <;> omega
    have h4 : step (17 + 54*t) = 26 + 81*t := by unfold step; split <;> omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h0, h1, h2, h3, h4]
    omega

end CollatzFourBlocks

namespace CollatzFourBlocks

def follows : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, n => (pairs.any fun p => p.1 == n % 32) && follows k ((step^[5]) n)

theorem cutoff_witness : follows 15 53348784896091 = true := by decide

def liftDigit (p y a : ℕ) : ℕ := (p * (a + 32 - y % 32)) % 32

def excludesBelow (bound : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, r, _ => bound ≤ r
  | k+1, q, p, r, y =>
      if bound ≤ r then true else
        pairs.all fun (a,c) =>
          let t := liftDigit p y a
          excludesBelow bound k (32*q) (81*p) (r+q*t) ((81*(y+p*t)+c)/32)

end CollatzFourBlocks

namespace CollatzFourBlocks

theorem powerResidue (j : ℕ) : 81^j % 32 = 1 ∨ 81^j % 32 = 17 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

theorem digit_correct (j y t a : ℕ) (ha : a = (y + 81^j*t) % 32) :
    liftDigit (81^j) y a = t % 32 := by
  rw [liftDigit, Nat.mul_mod]
  rw [Nat.add_mod, Nat.mul_mod] at ha
  rcases powerResidue j with h | h <;> rw [h] at ha ⊢ <;> omega

theorem excludesBelow_sound (bound k j r y t : ℕ)
    (h : excludesBelow bound k (32^j) (81^j) r y = true)
    (hf : follows k (y + 81^j*t) = true) : bound ≤ r+32^j*t := by
  induction k generalizing j r y t with
  | zero => simp [excludesBelow] at h; omega
  | succ k ih =>
    by_cases hb : bound ≤ r
    · omega
    · simp only [excludesBelow, if_neg hb, List.all_eq_true] at h
      simp only [follows, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨a,c⟩, hp, ha⟩ := hf.1
      have hd := digit_correct j y t a ha
      have hh := h (a,c) hp
      simp only at hh
      rw [hd] at hh
      have hx : y + 81^j*t = a + 32*((y + 81^j*t)/32) := by omega
      have he := step_five_on_class a c ((y+81^j*t)/32) hp
      rw [← hx] at he
      have hsplit : t % 32 + 32*(t/32) = t := by omega
      let v := y+81^j*(t%32)
      have heq : 32 * (step^[5]) (y+81^j*t) =
          81*v+c + 32*(81^(j+1)*(t/32)) := by
        rw [he, pow_succ]
        nth_rw 1 [← hsplit]
        simp only [Nat.mul_add, v]
        ring
      have hstep : (step^[5]) (y+81^j*t) = (81*v+c)/32 + 81^(j+1)*(t/32) := by
        omega
      have htail := hf.2
      rw [hstep] at htail
      have hh' : excludesBelow bound k (32^(j+1)) (81^(j+1))
            (r+32^j*(t%32)) ((81*v+c)/32) = true := by
        rw [pow_succ, pow_succ, Nat.mul_comm (32^j), Nat.mul_comm (81^j)]
        exact hh
      have result := ih (j+1) _ _ (t/32) hh' htail
      convert result using 1
      rw [pow_succ, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, hsplit]

theorem cutoff_of_certificate (bound n : ℕ)
    (cert : excludesBelow bound 15 1 1 0 0 = true)
    (h : follows 15 n = true) : bound ≤ n := by
  simpa using excludesBelow_sound bound 15 0 0 0 n cert (by simpa)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cutoff_small (n : ℕ) (h : follows 15 n = true) : 31331355 ≤ n :=
  cutoff_of_certificate _ _ (by decide +kernel) h

end CollatzFourBlocks

namespace CollatzFourBlocks

abbrev exactBound : ℕ := 53348784896091

def branchCertificate (k q p r y a c : ℕ) : Prop :=
  let t := liftDigit p y a
  excludesBelow exactBound k (32*q) (81*p) (r+q*t) ((81*(y+p*t)+c)/32) = true

theorem combineCertificates (k q p r y : ℕ)
    (h₁ : branchCertificate k q p r y 15 65)
    (h₂ : branchCertificate k q p r y 7 73)
    (h₃ : branchCertificate k q p r y 27 85)
    (h₄ : branchCertificate k q p r y 9 103) :
    excludesBelow exactBound (k+1) q p r y = true := by
  unfold branchCertificate at h₁ h₂ h₃ h₄
  simp [excludesBelow, pairs, h₁, h₂, h₃, h₄]

end CollatzFourBlocks



namespace CollatzFourBlocks

/-- A bounded search may stop when the modulus exceeds the cutoff: only the
canonical representative can be below the cutoff. -/
def excludesBelowFast (bound : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, r, _ => bound ≤ r
  | k+1, q, p, r, y =>
    if bound ≤ r then true
    else if bound ≤ q then !(follows (k+1) y)
    else pairs.all fun (a,c) =>
      let t := liftDigit p y a
      let r' := r+q*t
      if bound ≤ r' then true
      else excludesBelowFast bound k (32*q) (81*p) r' ((81*(y+p*t)+c)/32)

theorem excludesBelowFast_sound (bound k j r y t : ℕ)
    (h : excludesBelowFast bound k (32^j) (81^j) r y = true)
    (hf : follows k (y + 81^j*t) = true) : bound ≤ r+32^j*t := by
  induction k generalizing j r y t with
  | zero => simp [excludesBelowFast] at h; omega
  | succ k ih =>
    by_cases hb : bound ≤ r
    · omega
    by_cases hq : bound ≤ 32^j
    · by_cases ht : t = 0
      · subst t
        simp only [Nat.mul_zero, Nat.add_zero] at hf
        simp [excludesBelowFast, if_neg hb, if_pos hq, hf] at h
      · have ht1 : 1 ≤ t := by omega
        calc
          bound ≤ 32^j := hq
          _ = 32^j * 1 := by simp
          _ ≤ 32^j*t := Nat.mul_le_mul_left _ ht1
          _ ≤ r+32^j*t := Nat.le_add_left _ _
    · simp only [excludesBelowFast, if_neg hb, if_neg hq, List.all_eq_true] at h
      simp only [follows, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨a,c⟩, hp, ha⟩ := hf.1
      have hd := digit_correct j y t a ha
      have hh := h (a,c) hp
      simp only at hh
      rw [hd] at hh
      by_cases hc : bound ≤ r+32^j*(t%32)
      · have hm := Nat.mul_le_mul_left (32^j) (Nat.mod_le t 32)
        omega
      · rw [if_neg hc] at hh
        have hx : y + 81^j*t = a + 32*((y + 81^j*t)/32) := by omega
        have he := step_five_on_class a c ((y+81^j*t)/32) hp
        rw [← hx] at he
        have hsplit : t % 32 + 32*(t/32) = t := by omega
        let v := y+81^j*(t%32)
        have heq : 32 * (step^[5]) (y+81^j*t) =
            81*v+c + 32*(81^(j+1)*(t/32)) := by
          rw [he, pow_succ]
          nth_rw 1 [← hsplit]
          simp only [Nat.mul_add, v]
          ring
        have hstep : (step^[5]) (y+81^j*t) = (81*v+c)/32 + 81^(j+1)*(t/32) := by omega
        have htail := hf.2
        rw [hstep] at htail
        have hh' : excludesBelowFast bound k (32^(j+1)) (81^(j+1))
              (r+32^j*(t%32)) ((81*v+c)/32) = true := by
          rw [pow_succ, pow_succ, Nat.mul_comm (32^j), Nat.mul_comm (81^j)]
          exact hh
        have result := ih (j+1) _ _ (t/32) hh' htail
        convert result using 1
        rw [pow_succ, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, hsplit]


end CollatzFourBlocks

namespace CollatzFourBlocks

/-- Direct Boolean branching avoids repeatedly constructing Decidable proofs
during kernel evaluation; the four children are written explicitly. -/
def followKernel : Nat → Nat → Bool
  | 0, _ => true
  | k+1, n =>
    match n % 32 with
    | 15 => followKernel k ((81*n+65)/32)
    | 7 => followKernel k ((81*n+73)/32)
    | 27 => followKernel k ((81*n+85)/32)
    | 9 => followKernel k ((81*n+103)/32)
    | _ => false

def kernelSearch (bound : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, r, _ => Nat.ble bound r
  | k+1, q, p, r, y =>
    match Nat.ble bound r with
    | true => true
    | false =>
      match Nat.ble bound q with
      | true => !(followKernel (k+1) y)
      | false =>
        let p32 := p % 32
        let y32 := y % 32
        let q' := 32*q
        let p' := 81*p
        let child := fun a c =>
          let t := (p32 * (a + 32 - y32)) % 32
          let r' := r+q*t
          match Nat.ble bound r' with
          | true => true
          | false => kernelSearch bound k q' p' r' ((81*(y+p*t)+c)/32)
        child 15 65 && child 7 73 && child 27 85 && child 9 103

end CollatzFourBlocks

namespace CollatzFourBlocks

theorem block_eval_of_residue (n a c : Nat) (ha : n % 32 = a) (hp : (a,c) ∈ pairs) :
    (step^[5]) n = (81*n+c)/32 := by
  have hx : n = a + 32*(n/32) := by omega
  have he := step_five_on_class a c (n/32) hp
  rw [← hx] at he
  omega

theorem followKernel_eq (k n : Nat) : followKernel k n = follows k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [followKernel, follows]
    split
    · rename_i h
      have he := block_eval_of_residue n 15 65 h (by decide)
      simp [pairs,h,he,ih]
    · rename_i h
      have he := block_eval_of_residue n 7 73 h (by decide)
      simp [pairs,h,he,ih]
    · rename_i h
      have he := block_eval_of_residue n 27 85 h (by decide)
      simp [pairs,h,he,ih]
    · rename_i h
      have he := block_eval_of_residue n 9 103 h (by decide)
      simp [pairs,h,he,ih]
    · rename_i h₁ h₂ h₃ h₄
      simp [pairs, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃, Ne.symm h₄]

theorem ble_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Nat.ble_eq]

theorem liftDigit_small (p y a : Nat) :
    ((p % 32) * (a+32-y%32)) % 32 = liftDigit p y a := by
  unfold liftDigit
  rw [Nat.mul_mod (p%32), Nat.mul_mod p, Nat.mod_mod]

theorem branchBool (b x : Bool) :
    (match b with | true => true | false => x) = (b || x) := by cases b <;> rfl

theorem branchDecide (P : Prop) [Decidable P] (x : Bool) :
    (match decide P with | true => true | false => x) = (if P then true else x) := by
  by_cases h : P <;> simp [h]

theorem kernelSearch_eq (bound k q p r y : Nat) :
    kernelSearch bound k q p r y = excludesBelowFast bound k q p r y := by
  induction k generalizing q p r y with
  | zero => simp [kernelSearch, excludesBelowFast, ble_decide]
  | succ k ih =>
    simp only [kernelSearch, excludesBelowFast, ble_decide]
    by_cases hb : bound ≤ r
    · simp [hb]
    · by_cases hq : bound ≤ q
      · simp [hb, hq, followKernel_eq]
      · simp only [hb, hq, decide_false, if_false, pairs, List.all_cons, List.all_nil, Bool.and_true, liftDigit_small, ih, Bool.and_assoc]
        by_cases h1 : bound ≤ r + q * liftDigit p y 15 <;>
          by_cases h2 : bound ≤ r + q * liftDigit p y 7 <;>
          by_cases h3 : bound ≤ r + q * liftDigit p y 27 <;>
          by_cases h4 : bound ≤ r + q * liftDigit p y 9 <;>
          simp [h1, h2, h3, h4]

end CollatzFourBlocks


namespace CollatzFourBlocks

abbrev strictBound20 : Nat := 3192207524617274395

def strictBranchCertificate (bound k q p r y a c : Nat) : Prop :=
  let t := liftDigit p y a
  excludesBelowFast bound k (32*q) (81*p) (r+q*t) ((81*(y+p*t)+c)/32) = true

/-- Assemble four exhaustive residue subtrees. The modulus is still smaller
than the cutoff at all internal nodes of the generated depth-five split. -/
theorem combineStrictCertificates (bound k q p r y : Nat) (hq : q < bound)
    (h1 : strictBranchCertificate bound k q p r y 15 65)
    (h2 : strictBranchCertificate bound k q p r y 7 73)
    (h3 : strictBranchCertificate bound k q p r y 27 85)
    (h4 : strictBranchCertificate bound k q p r y 9 103) :
    excludesBelowFast bound (k+1) q p r y = true := by
  unfold strictBranchCertificate at h1 h2 h3 h4
  simp [excludesBelowFast, pairs, not_le.mpr hq, h1, h2, h3, h4]

theorem strictWitness20 : follows 20 strictBound20 = true := by decide +kernel

theorem strictMinimumOfCertificate20
    (cert : excludesBelowFast strictBound20 20 1 1 0 0 = true) :
    IsLeast {n : ℕ | follows 20 n = true} strictBound20 :=
  ⟨strictWitness20, fun n h => by
    simpa using excludesBelowFast_sound strictBound20 20 0 0 0 n cert (by simpa)⟩


end CollatzFourBlocks
