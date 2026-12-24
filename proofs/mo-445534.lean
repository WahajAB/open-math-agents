import OMAStatements.S_mo_445534
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
/-!
Source: MathOverflow 445534, question by user231922.
Credit to @Genbox for the earlier finite-range statement, the accepted bounded
proof in #87636, and the distinct finite-range digit-recurrence proof in #109969.
The full mathematical approach was recorded in @WahajAB's research issue
#255605; here all parameter ranges, the sequence recursion, the uniform formula,
and the indexed Dvoretzky--Motzkin cycle count are formalized from first
principles using Mathlib. The nonnegative-parameter binomial telescoping
argument avoids the need to import a Lagrange inversion theorem.
Contribution: Apache-2.0.
-/


open scoped BigOperators
open Finset
namespace MO445534

def DigitRule (m : ℕ) (k : ℤ) (c : ℕ → ℕ) : Prop :=
  c 0 = 1 ∧ ∀ p q r : ℕ, 1 ≤ r → r < m →
    c (m ^ p * (m * q + r)) =
      ∑ h ∈ range ((p : ℤ) + k + 1).toNat, c (m ^ h * q)

def F (m : ℕ) (c : ℕ → ℕ) (n p : ℕ) : ℕ :=
  ∑ a ∈ range (m ^ n), c (m ^ p * a)

theorem sum_blocks (m N : ℕ) (f : ℕ → ℕ) :
    (∑ a ∈ range (m * N), f a) =
      ∑ q ∈ range N, ∑ r ∈ range m, f (m * q + r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem F_zero (m : ℕ) (k : ℤ) (c : ℕ → ℕ) (hc : DigitRule m k c) (p : ℕ) :
    F m c 0 p = 1 := by
  simp [F, hc.1]

theorem F_succ (m : ℕ) (k : ℤ) (c : ℕ → ℕ) (hm : 2 ≤ m)
    (hc : DigitRule m k c) (n p : ℕ) :
    F m c (n + 1) p = F m c n (p + 1) +
      (m - 1) * ∑ h ∈ range ((p : ℤ) + k + 1).toNat, F m c n h := by
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, m = u + 1 := ⟨m - 1, by omega⟩
  unfold F
  rw [pow_succ', sum_blocks]
  have block (q : ℕ) :
      (∑ r ∈ range (u + 1), c ((u + 1) ^ p * ((u + 1) * q + r))) =
      c ((u + 1) ^ (p + 1) * q) +
        u * ∑ h ∈ range ((p : ℤ) + k + 1).toNat, c ((u + 1) ^ h * q) := by
    rw [Finset.sum_range_succ']
    have hr : ∀ r ∈ range u,
        c ((u + 1) ^ p * ((u + 1) * q + (r + 1))) =
          ∑ h ∈ range ((p : ℤ) + k + 1).toNat, c ((u + 1) ^ h * q) := by
      intro r hr
      exact hc.2 p q (r + 1) (by omega) (by simpa using mem_range.mp hr)
    rw [Finset.sum_congr rfl hr]
    simp [pow_succ, Nat.mul_assoc, Nat.add_comm]
  simp_rw [block]
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [Nat.add_sub_cancel]
  rw [← Finset.mul_sum, Finset.sum_comm]

def walk (u : ℕ) (k : ℤ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, p => walk u k n (p + 1) +
      u * ∑ h ∈ range ((p : ℤ) + k + 1).toNat, walk u k n h

theorem F_eq_walk (m : ℕ) (k : ℤ) (c : ℕ → ℕ) (hm : 2 ≤ m)
    (hc : DigitRule m k c) (n p : ℕ) :
    F m c n p = walk (m - 1) k n p := by
  induction n generalizing p with
  | zero => rw [F_zero m k c hc]; rfl
  | succ n ih =>
    rw [F_succ m k c hm hc]
    simp only [walk, ih]

end MO445534

open scoped BigOperators
open Finset
namespace MO445534

def digits (m : ℕ) (hm : 2 ≤ m) (k : ℤ) (a p : ℕ) : ℕ :=
  if _ha : a = 0 then 1 else
    if a % m = 0 then digits m hm k (a / m) (p+1) else
      ∑ h ∈ range ((p:ℤ)+k+1).toNat, digits m hm k (a / m) h
termination_by a
decreasing_by all_goals exact Nat.div_lt_self (by omega) (by omega)

theorem digits_zero (m : ℕ) (hm : 2 ≤ m) (k : ℤ) (p : ℕ) :
    digits m hm k 0 p = 1 := by rw [digits]; simp

theorem digits_shift (m : ℕ) (hm : 2 ≤ m) (k : ℤ) (q p : ℕ) :
    digits m hm k (m*q) p = digits m hm k q (p+1) := by
  by_cases hq : q = 0
  · simp [hq, digits_zero]
  · have he : m*q ≠ 0 := Nat.mul_ne_zero (by omega) hq
    rw [digits, dif_neg he, Nat.mul_mod_right, if_pos rfl]
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < m)]

theorem digits_pow (m : ℕ) (hm : 2 ≤ m) (k : ℤ) (a q p : ℕ) :
    digits m hm k (m^p*a) q = digits m hm k a (q+p) := by
  induction p generalizing q with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', mul_assoc, digits_shift, ih]
    congr 1
    omega

theorem digits_nonzero (m : ℕ) (hm : 2 ≤ m) (k : ℤ) (p q r : ℕ)
    (hr : 1 ≤ r) (hrm : r < m) :
    digits m hm k (m*q+r) p = ∑ h ∈ range ((p:ℤ)+k+1).toNat, digits m hm k q h := by
  have he : m*q+r ≠ 0 := by omega
  have hm0 : 0 < m := by omega
  have hmod : (m*q+r)%m = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrm]
  have hdiv : (m*q+r)/m = q := by
    rw [Nat.mul_add_div hm0, Nat.div_eq_of_lt hrm, add_zero]
  rw [digits, dif_neg he, hmod, if_neg (by omega : r ≠ 0), hdiv]

theorem digitRule_exists (m : ℕ) (hm : 2 ≤ m) (k : ℤ) :
    ∃ c : ℕ → ℕ, DigitRule m k c := by
  refine ⟨fun a => digits m hm k a 0, ?_, ?_⟩
  · exact digits_zero m hm k 0
  · intro p q r hr hrm
    change digits m hm k (m^p*(m*q+r)) 0 = ∑ h ∈ range ((p:ℤ)+k+1).toNat, digits m hm k (m^h*q) 0
    rw [digits_pow, zero_add, digits_nonzero m hm k p q r hr hrm]
    apply sum_congr rfl
    intro h hh
    rw [digits_pow, zero_add]

theorem digit_rule_unique_aux (m : ℕ) (hm : 2 ≤ m) (k : ℤ) (c : ℕ → ℕ)
    (hc : DigitRule m k c) (a p : ℕ) :
    c (m^p*a) = digits m hm k a p := by
  induction a using Nat.strong_induction_on generalizing p with
  | h a ih =>
    by_cases ha : a = 0
    · simp [ha, hc.1, digits_zero]
    · let q := a/m
      let r := a%m
      have hq : q < a := Nat.div_lt_self (by omega) (by omega)
      have hr : r < m := Nat.mod_lt a (by omega)
      have he : a = m*q+r := by
        dsimp [q,r]
        exact (Nat.mod_add_div a m).symm.trans (Nat.add_comm _ _)
      by_cases hzero : r = 0
      · have he0 : a = m*q := by omega
        rw [he0, digits_shift, ← mul_assoc, ← pow_succ]
        exact ih q hq (p+1)
      · rw [he, digits_nonzero m hm k p q r (by omega) hr, hc.2 p q r (by omega) hr]
        exact sum_congr rfl (fun h _ => ih q hq h)

theorem digitRule_exists_unique (m : ℕ) (hm : 2 ≤ m) (k : ℤ) :
    ∃! c : ℕ → ℕ, DigitRule m k c := by
  obtain ⟨c,hc⟩ := digitRule_exists m hm k
  refine ⟨c,hc,?_⟩
  intro d hd
  funext a
  have h1 := digit_rule_unique_aux m hm k c hc a 0
  have h2 := digit_rule_unique_aux m hm k d hd a 0
  simp only [pow_zero, one_mul] at h1 h2
  exact h2.trans h1.symm

end MO445534


open scoped BigOperators
open Finset
namespace MO445534

def D (k n p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => Nat.choose (n + k * (j + 2) + p + 1) (j + 1) +
      p * Nat.choose (n + k * (j + 2) + p) j

theorem D_tel (k n p j : ℕ) :
    D k n p j + p * Nat.choose (n + k * (j + 1) + p) j =
      (p + 1) * Nat.choose (n + k * (j + 1) + p + 1) j := by
  cases j with
  | zero => simp [D, Nat.add_comm]
  | succ j =>
    change _ + p * Nat.choose (n + k * (j + 2) + p) (j+1) = _
    rw [D, Nat.choose_succ_succ']
    ring

theorem D_sum (k n t j : ℕ) :
    ∑ p ∈ range t, D k n p j =
      t * Nat.choose (n + k * (j + 1) + t) j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih, add_comm]
    simpa [Nat.add_assoc] using D_tel k n t j

def Q (k n p j : ℕ) : ℕ := Nat.choose n j * D k n p j

theorem Q_succ (k n p j : ℕ) :
    (j+1) * Q k (n+1) p (j+1) =
      (j+1) * Q k n (p+1) (j+1) +
        (j+2) * ∑ h ∈ range (p+k+1), Q k n h j := by
  let B := n + k * (j+2) + p + 1
  let C := Nat.choose B j
  have hD : D k (n+1) p (j+1) = Nat.choose (B+1) (j+1) + p*C := by
    simp only [D]
    have e : n + 1 + k * (j + 2) + p = B := by dsimp [B]; omega
    rw [e]
  have hDp : D k n (p+1) (j+1) = D k (n+1) p (j+1) + C := by
    rw [hD]
    simp only [D]
    have e : n + k * (j + 2) + (p + 1) = B := by dsimp [B]; omega
    rw [e]
    dsimp [C]
    ring
  have hSum : ∑ h ∈ range (p+k+1), Q k n h j =
      Nat.choose n j * ((p+k+1)*C) := by
    unfold Q
    rw [← mul_sum, D_sum]
    have e : n + k * (j + 1) + (p + k + 1) = B := by dsimp [B]; ring
    rw [e]
  have hMult : (j+1) * D k (n+1) p (j+1) = (B+1 + (j+1)*p)*C := by
    rw [hD, mul_add, ← Nat.mul_assoc]
    have h := Nat.add_one_mul_choose_eq B j
    change (B+1)*C = _ at h
    rw [mul_comm (j+1) (Nat.choose (B+1) (j+1)), ← h]
    ring
  have hRel : (j+1)*Nat.choose n j + (j+1)*Nat.choose n (j+1) =
      (n+1)*Nat.choose n j := by
    rw [← mul_add, ← Nat.choose_succ_succ', mul_comm (j+1)]
    exact (Nat.add_one_mul_choose_eq n j).symm
  have hAux : (j+1)*Nat.choose n j * D k (n+1) p (j+1) =
      ((j+1)*Nat.choose n (j+1) + (j+2)*Nat.choose n j*(p+k+1))*C := by
    calc
      _ = Nat.choose n j * ((j+1)*D k (n+1) p (j+1)) := by ring
      _ = Nat.choose n j * ((B+1+(j+1)*p)*C) := by rw [hMult]
      _ = _ := by
        apply Nat.add_left_cancel (n := (j+1)*Nat.choose n j*C)
        calc
          _ = (Nat.choose n j * (n+1 + (j+2)*(p+k+1)))*C := by dsimp [B]; ring
          _ = ((n+1)*Nat.choose n j + (j+2)*Nat.choose n j*(p+k+1))*C := by ring
          _ = _ := by rw [← hRel]; ring
  calc
    _ = (j+1)*(Nat.choose n j * D k (n+1) p (j+1) +
        Nat.choose n (j+1)*D k (n+1) p (j+1)) := by
          unfold Q
          rw [Nat.choose_succ_succ']
          ring
    _ = (j+1)*Nat.choose n j * D k (n+1) p (j+1) +
        (j+1)*Nat.choose n (j+1) * D k (n+1) p (j+1) := by ring
    _ = (j+1)*Nat.choose n (j+1)*(D k (n+1) p (j+1)+C) +
        (j+2)*Nat.choose n j*(p+k+1)*C := by rw [hAux]; ring
    _ = _ := by
      rw [hSum, Q, hDp]
      ring

def count (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 1
  | 0, _, _+1 => 0
  | n+1, p, j+1 => count k n (p+1) (j+1) +
      ∑ h ∈ range (p+k+1), count k n h j

theorem count_scale (k n p j : ℕ) :
    (j+1)*count k n p j = Q k n p j := by
  induction n generalizing p j with
  | zero =>
    cases j <;> simp [count, Q, D]
  | succ n ih =>
    cases j with
    | zero => simp [count, Q, D]
    | succ j =>
      have h := Q_succ k n p j
      have hs : (∑ h ∈ range (p+k+1), Q k n h j) =
          (j+1)*∑ h ∈ range (p+k+1), count k n h j := by
        simp_rw [← ih]
        rw [mul_sum]
      rw [hs, ← ih (p+1) (j+1)] at h
      apply Nat.eq_of_mul_eq_mul_left (show 0 < j+1 by omega)
      calc
        _ = (j+1)*((j+2)*count k n (p+1) (j+1)) +
            (j+2)*((j+1)*∑ h ∈ range (p+k+1), count k n h j) := by
              simp only [count]
              ring
        _ = _ := h.symm

end MO445534

open scoped BigOperators
open Finset
namespace MO445534

theorem count_zero_of_lt (k n p j : ℕ) (h : n < j) : count k n p j = 0 := by
  have hh := count_scale k n p j
  rw [Q, Nat.choose_eq_zero_of_lt h, zero_mul] at hh
  exact (Nat.mul_eq_zero.mp hh).resolve_left (by omega)

def col (k n p : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => ∑ h ∈ range (p+k+1), count k n h j

theorem count_succ_split (k n p j : ℕ) :
    count k (n+1) p j = count k n (p+1) j + col k n p j := by
  cases j <;> simp [count, col]

theorem walk_nonneg (u k n p : ℕ) :
    walk u (k : ℤ) n p = ∑ j ∈ range (n+1), count k n p j * u^j := by
  induction n generalizing p with
  | zero => simp [walk, count]
  | succ n ih =>
    have he : ((p : ℤ) + (k : ℤ) + 1).toNat = p+k+1 := by omega
    rw [walk, he, ih]
    simp_rw [ih]
    have hreg : (∑ j ∈ range (n+1+1), count k n (p+1) j * u^j) =
        ∑ j ∈ range (n+1), count k n (p+1) j * u^j := by
      rw [sum_range_succ, count_zero_of_lt k n (p+1) (n+1) (by omega)]
      simp
    have hcol : (∑ j ∈ range (n+1+1), col k n p j * u^j) =
        u * ∑ h ∈ range (p+k+1), ∑ j ∈ range (n+1), count k n h j * u^j := by
      rw [sum_range_succ']
      simp only [col, zero_mul, add_zero]
      simp_rw [pow_succ, ← mul_assoc, ← sum_mul]
      rw [mul_comm _ u]
      congr 1
      simp_rw [sum_mul]
      exact sum_comm
    simp_rw [count_succ_split, add_mul, sum_add_distrib]
    rw [hreg, hcol]

theorem D_zero (k n j : ℕ) :
    D k n 0 j = Nat.choose (n+1+k*(j+1)) j := by
  cases j with
  | zero => simp [D]
  | succ j =>
    simp only [D, add_zero, zero_mul]
    congr 1
    ring

theorem count_root (k n j : ℕ) :
    (n+1)*count k n 0 j =
      Nat.choose (n+1) (j+1) * Nat.choose (n+1+k*(j+1)) j := by
  have h := count_scale k n 0 j
  rw [Q, D_zero] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < j+1 by omega)
  calc
    _ = (n+1)*((j+1)*count k n 0 j) := by ring
    _ = (n+1)*(Nat.choose n j*Nat.choose (n+1+k*(j+1)) j) := by rw [h]
    _ = ((n+1)*Nat.choose n j)*Nat.choose (n+1+k*(j+1)) j := by ring
    _ = _ := by rw [Nat.add_one_mul_choose_eq]; ring

/-- The original identity for every n,m and every nonnegative k.
    The factor n+1 clears the denominator, so the equality is over ℕ. -/
theorem original_nonnegative (m k n : ℕ) (c : ℕ → ℕ) (hm : 2 ≤ m)
    (hc : DigitRule m (k : ℤ) c) :
    (n+1) * (∑ a ∈ range (m^n), c a) =
      ∑ j ∈ range (n+1), Nat.choose (n+1) (j+1) *
        Nat.choose (n+1+k*(j+1)) j * (m-1)^j := by
  have h := F_eq_walk m (k : ℤ) c hm hc n 0
  simp only [F, pow_zero, one_mul] at h
  rw [h, walk_nonneg, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [← mul_assoc, count_root]

end MO445534

open scoped BigOperators
open Finset
namespace MO445534

def window (H : ℕ → ℤ) (N : ℕ) (hN : 0 < N) (i : ℕ) : ℤ :=
  (range N).inf' ⟨0, mem_range.mpr hN⟩ (fun j => H (i+j))

theorem window_le (H : ℕ → ℤ) (N : ℕ) (hN : 0 < N) (i j : ℕ) (hj : j < N) :
    window H N hN i ≤ H (i+j) :=
  inf'_le _ (mem_range.mpr hj)

theorem le_window (H : ℕ → ℤ) (N : ℕ) (hN : 0 < N) (i : ℕ) (a : ℤ)
    (ha : ∀ j < N, a ≤ H (i+j)) : a ≤ window H N hN i :=
  le_inf' _ _ (fun j hj => ha j (mem_range.mp hj))

theorem window_eq_min (H : ℕ → ℤ) (N : ℕ) (hN : 0 < N) (d : ℤ) (hd : 0 < d)
    (period : ∀ i, H (i+N) = H i+d) (i : ℕ) :
    window H N hN i = min (H i) (window H N hN (i+1)) := by
  apply le_antisymm
  · apply le_min
    · simpa using window_le H N hN i 0 hN
    · apply le_window
      intro j hj
      by_cases h : j+1 < N
      · simpa [Nat.add_assoc, Nat.add_comm 1 j] using window_le H N hN i (j+1) h
      · have e : i+1+j = i+N := by omega
        rw [e, period]
        have h0 : window H N hN i ≤ H i := by simpa using window_le H N hN i 0 hN
        omega
  · apply le_window
    intro j hj
    cases j with
    | zero => simp
    | succ j =>
      have hh := window_le H N hN (i+1) j (by omega)
      have h0 := min_le_right (H i) (window H N hN (i+1))
      have e : i+1+j = i+(j+1) := by omega
      rw [e] at hh
      exact h0.trans hh

theorem window_period (H : ℕ → ℤ) (N : ℕ) (hN : 0 < N) (d : ℤ)
    (period : ∀ i, H (i+N) = H i+d) (i : ℕ) :
    window H N hN (i+N) = window H N hN i + d := by
  apply le_antisymm
  · obtain ⟨j,hj,hjEq⟩ := exists_mem_eq_inf' (s := range N) ⟨0,mem_range.mpr hN⟩ (fun j => H (i+j))
    change window H N hN i = H (i+j) at hjEq
    rw [hjEq]
    have hh := window_le H N hN (i+N) j (mem_range.mp hj)
    have e : i+N+j = i+j+N := by omega
    rwa [e, period] at hh
  · apply le_window
    intro j hj
    have hh := window_le H N hN i j hj
    have e : i+N+j = i+j+N := by omega
    rw [e, period]
    omega

theorem window_diff (H : ℕ → ℤ) (N : ℕ) (hN : 0 < N) (d : ℤ) (hd : 0 < d)
    (period : ∀ i, H (i+N) = H i+d) (step : ∀ i, H (i+1) ≤ H i+1) (i : ℕ) :
    window H N hN (i+1) - window H N hN i =
      if H i < window H N hN (i+1) then 1 else 0 := by
  have hh := window_eq_min H N hN d hd period i
  have h0 : window H N hN (i+1) ≤ H (i+1) := by
    simpa using window_le H N hN (i+1) 0 hN
  by_cases hg : H i < window H N hN (i+1)
  · rw [if_pos hg, hh, min_eq_left (le_of_lt hg)]
    have := step i
    omega
  · rw [if_neg hg, hh, min_eq_right (le_of_not_gt hg)]
    omega

theorem good_iff (H : ℕ → ℤ) (N : ℕ) (hN : 0 < N) (i : ℕ) :
    H i < window H N hN (i+1) ↔
      ∀ t : ℕ, 1 ≤ t → t ≤ N → H i < H (i+t) := by
  constructor
  · intro hg t ht hn
    have hh := window_le H N hN (i+1) (t-1) (by omega)
    have e : i+1+(t-1) = i+t := by omega
    rw [e] at hh
    exact hg.trans_le hh
  · intro hg
    have hh : H i+1 ≤ window H N hN (i+1) := by
      apply le_window
      intro j hj
      have hh := hg (j+1) (by omega) (by omega)
      have e : i+1+j = i+(j+1) := by omega
      rw [e]
      omega
    omega

/-- Finite cycle lemma via sliding minima. The sum counts indexed good rotations,
    including periodic words, once H is the cumulative height of a periodic word. -/
theorem cycle_count (H : ℕ → ℤ) (N : ℕ) (hN : 0 < N) (d : ℤ) (hd : 0 < d)
    (period : ∀ i, H (i+N) = H i+d) (step : ∀ i, H (i+1) ≤ H i+1) :
    ∑ i ∈ range N, (if H i < window H N hN (i+1) then (1:ℤ) else 0) = d := by
  simp_rw [← window_diff H N hN d hd period step]
  rw [sum_range_sub, show window H N hN N = window H N hN 0 + d by
    simpa using window_period H N hN d period 0]
  omega

end MO445534

open scoped BigOperators
open Finset
namespace MO445534

def height (N : ℕ) (v : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ r ∈ range n, v (r % N)

theorem height_succ (N : ℕ) (v : ℕ → ℤ) (n : ℕ) :
    height N v (n+1) = height N v n + v (n % N) := by
  exact sum_range_succ _ _

theorem height_period (N : ℕ) (_hN : 0 < N) (v : ℕ → ℤ) (i : ℕ) :
    height N v (i+N) = height N v i + ∑ r ∈ range N, v r := by
  induction i with
  | zero =>
    simp only [height, sum_range_zero, zero_add]
    exact sum_congr rfl (fun r hr => by rw [Nat.mod_eq_of_lt (mem_range.mp hr)])
  | succ i ih =>
    have e : i+1+N = i+N+1 := by omega
    rw [e, height_succ, ih, height_succ, Nat.add_mod_right]
    omega

theorem height_step (N : ℕ) (hN : 0 < N) (v : ℕ → ℤ)
    (hv : ∀ r < N, v r ≤ 1) (i : ℕ) :
    height N v (i+1) ≤ height N v i + 1 := by
  rw [height_succ]
  have hh := hv (i % N) (Nat.mod_lt _ hN)
  omega

theorem height_rotate (N : ℕ) (v : ℕ → ℤ) (i t : ℕ) :
    height N v (i+t) - height N v i = ∑ r ∈ range t, v ((i+r)%N) := by
  unfold height
  rw [sum_range_add]
  omega

def positiveRotation (N : ℕ) (v : ℕ → ℤ) (i : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ N → 0 < ∑ r ∈ range t, v ((i+r)%N)

theorem rotation_good_iff (N : ℕ) (hN : 0 < N) (v : ℕ → ℤ) (i : ℕ) :
    positiveRotation N v i ↔ height N v i < window (height N v) N hN (i+1) := by
  rw [good_iff]
  unfold positiveRotation
  constructor
  · intro h t ht hn
    have hh := h t ht hn
    rw [← height_rotate] at hh
    omega
  · intro h t ht hn
    rw [← height_rotate]
    have hh := h t ht hn
    omega

theorem exact_rotation_count (N : ℕ) (hN : 0 < N) (v : ℕ → ℤ)
    (hv : ∀ r < N, v r ≤ 1) (hd : 0 < ∑ r ∈ range N, v r) :
    ∑ i ∈ range N, (@ite ℤ (positiveRotation N v i) (Classical.propDecidable _) 1 0) =
      ∑ r ∈ range N, v r := by
  classical
  simp_rw [rotation_good_iff N hN v]
  exact cycle_count (height N v) N hN _ hd (height_period N hN v) (height_step N hN v hv)

end MO445534

open scoped BigOperators
open Finset
namespace MO445534

def rot {α : Type*} {n : ℕ} (i : Fin (n+1)) (w : Fin (n+1) → α) : Fin (n+1) → α :=
  fun j => w (i+j)

theorem rot_inv {α : Type*} {n : ℕ} (i : Fin (n+1)) (w : Fin (n+1) → α) :
    rot (-i) (rot i w) = w := by
  funext j
  simp [rot, ← add_assoc]

theorem rot_inv' {α : Type*} {n : ℕ} (i : Fin (n+1)) (w : Fin (n+1) → α) :
    rot i (rot (-i) w) = w := by
  funext j
  simp [rot, ← add_assoc]

def extWeight {α : Type*} {n : ℕ} (wt : α → ℤ) (w : Fin (n+1) → α) (r : ℕ) : ℤ :=
  wt (w ⟨r%(n+1), Nat.mod_lt _ (by omega)⟩)

def goodWord {α : Type*} {n : ℕ} (wt : α → ℤ) (w : Fin (n+1) → α) : Prop :=
  positiveRotation (n+1) (extWeight wt w) 0

theorem rotate_good {α : Type*} {n : ℕ} (wt : α → ℤ) (w : Fin (n+1) → α)
    (i : Fin (n+1)) :
    goodWord wt (rot i w) ↔ positiveRotation (n+1) (extWeight wt w) i.val := by
  have h' (r : ℕ) : extWeight wt (rot i w) ((0+r)%(n+1)) =
      extWeight wt w ((i.val+r)%(n+1)) := by
    simp only [Nat.zero_add, extWeight, rot, Nat.mod_mod]
    congr 1
    congr 1
    apply Fin.ext
    simp only [Fin.val_add]
    rw [Nat.add_mod_mod]
  unfold goodWord positiveRotation
  simp_rw [h']

noncomputable def indicator {α : Type*} {n : ℕ} (wt : α → ℤ) (w : Fin (n+1) → α) : ℤ :=
  @ite ℤ (goodWord wt w) (Classical.propDecidable _) 1 0

theorem rotate_sum {α : Type*} {n : ℕ} (wt : α → ℤ) (w : Fin (n+1) → α)
    (hv : ∀ j, wt (w j) ≤ 1) (d : ℤ) (hd : 0 < d)
    (hsum : ∑ j ∈ range (n+1), extWeight wt w j = d) :
    ∑ i : Fin (n+1), indicator wt (rot i w) = d := by
  classical
  simp only [indicator, rotate_good]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    if positiveRotation (n+1) (extWeight wt w) i then (1:ℤ) else 0) (n+1)]
  rw [← hsum]
  exact exact_rotation_count (n+1) (by omega) (extWeight wt w)
    (fun r _ => hv _) (by rw [hsum]; exact hd)

/-- Any finite rotation-invariant collection of words, all with the same positive
    total and steps ≤ 1, has exactly the cycle-lemma fraction of positive words. -/
theorem rotation_double_count {α : Type*} {n : ℕ} (wt : α → ℤ)
    (S : Finset (Fin (n+1) → α)) (d : ℤ) (hd : 0 < d)
    (hclosed : ∀ i w, w ∈ S → rot i w ∈ S)
    (hv : ∀ w ∈ S, ∀ j, wt (w j) ≤ 1)
    (hsum : ∀ w ∈ S, ∑ j ∈ range (n+1), extWeight wt w j = d) :
    ((n+1 : ℕ):ℤ) * (∑ w ∈ S, indicator wt w) = (S.card : ℤ)*d := by
  classical
  have hperm (i : Fin (n+1)) :
      ∑ w ∈ S, indicator wt (rot i w) = ∑ w ∈ S, indicator wt w := by
    apply sum_bij' (fun w _ => rot i w) (fun w _ => rot (-i) w)
    · intro w hw
      exact hclosed i w hw
    · intro w hw
      exact hclosed (-i) w hw
    · intro w hw
      exact rot_inv i w
    · intro w hw
      exact rot_inv' i w
    · intros
      rfl
  have hdouble : ∑ w ∈ S, ∑ i : Fin (n+1), indicator wt (rot i w) =
      ∑ i : Fin (n+1), ∑ w ∈ S, indicator wt (rot i w) := sum_comm
  have hleft : ∑ w ∈ S, ∑ i : Fin (n+1), indicator wt (rot i w) = (S.card:ℤ)*d := by
    calc
      _ = ∑ _w ∈ S, d := by
        apply sum_congr rfl
        intro w hw
        exact rotate_sum wt w (hv w hw) d hd (hsum w hw)
      _ = _ := by simp [sum_const]
  rw [hleft] at hdouble
  simp_rw [hperm] at hdouble
  simpa [sum_const, Fintype.card_fin, nsmul_eq_mul] using hdouble.symm

end MO445534

open scoped BigOperators
open Finset
namespace MO445534

theorem hockey (A x : ℕ) :
    ∑ e ∈ range A, Nat.choose (e+x) x = Nat.choose (A+x) (x+1) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [sum_range_succ, ih]
    rw [show A+1+x = A+x+1 by omega, Nat.choose_succ_succ', add_comm]

theorem weighted_hockey (A x : ℕ) :
    ∑ e ∈ range A, (A-e)*Nat.choose (e+x) x =
      Nat.choose (A+x+1) (x+2) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [sum_range_succ]
    have hh :
        (∑ e ∈ range A, (A+1-e)*Nat.choose (e+x) x) =
          (∑ e ∈ range A, (A-e)*Nat.choose (e+x) x) +
            ∑ e ∈ range A, Nat.choose (e+x) x := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro e he
      have h := mem_range.mp he
      rw [show A+1-e = (A-e)+1 by omega, add_mul, one_mul]
    rw [hh, ih, hockey, show A+1-A = 1 by omega, one_mul]
    rw [show A+1+x+1 = A+x+1+1 by omega, Nat.choose_succ_succ' (A+x+1) (x+1)]
    rw [Nat.choose_succ_succ' (A+x) x]
    ac_rfl

end MO445534

open scoped BigOperators
open Finset
namespace MO445534

/-- Binomial coefficients extended by zero for negative top indices. -/
def zchoose (t : ℤ) (j : ℕ) : ℤ := if t < 0 then 0 else (Nat.choose t.toNat j : ℤ)

theorem zpascal (t : ℤ) (j : ℕ) :
    zchoose (t+1) (j+1) = zchoose t j + zchoose t (j+1) := by
  unfold zchoose
  by_cases h : t < 0
  · rw [if_pos h, if_pos h]
    by_cases h2 : t+1 < 0
    · simp [h2]
    · have e : t+1 = 0 := by omega
      simp [e]
  · have h2 : ¬ t+1 < 0 := by omega
    rw [if_neg h, if_neg h, if_neg h2]
    have e : (t+1).toNat = t.toNat+1 := by omega
    rw [e, Nat.choose_succ_succ']
    simp

theorem zscale (t : ℤ) (j : ℕ) :
    ((j:ℤ)+1)*zchoose t (j+1) = (t-j)*zchoose t j := by
  unfold zchoose
  by_cases h : t < 0
  · simp [h]
  · rw [if_neg h, if_neg h]
    by_cases hlt : t.toNat < j
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (show t.toNat < j+1 by omega)]
      simp
    · have hh := Nat.choose_succ_right_eq t.toNat j
      have hh' : (Nat.choose t.toNat (j+1):ℤ)*((j:ℤ)+1) =
          (Nat.choose t.toNat j:ℤ)*(t-j) := by
        have e : ((t.toNat-j : ℕ):ℤ) = t-j := by omega
        have hh'' := congrArg (fun x : ℕ => (x:ℤ)) hh
        push_cast at hh''
        rw [e] at hh''
        exact hh''
      rw [mul_comm, hh', mul_comm]

theorem negative_correction (t : ℤ) (j b : ℕ) :
    zchoose t (j+2) =
      zchoose (t-b) (j+2) + (b:ℤ) * zchoose (t-b) (j+1) +
        ∑ l ∈ range b, (l:ℤ)*zchoose (t-l-1) j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, ih]
    have e : t - ((b+1 : ℕ):ℤ) + 1 = t-b := by omega
    have e' : t - ((b+1 : ℕ):ℤ) = t-b-1 := by omega
    rw [← e, zpascal _ (j+1), zpascal _ j]
    rw [e']
    push_cast
    ring

theorem original_negative_coefficient (N b j : ℕ) :
    ((N:ℤ)-((j:ℤ)+1))*zchoose ((N:ℤ)-(b:ℤ)*(j+1)-b) (j+1) +
      ((j:ℤ)+2)*∑ l ∈ range b, (l:ℤ)*zchoose ((N:ℤ)-(b:ℤ)*(j+1)-l-1) j =
      ((j:ℤ)+2)*zchoose ((N:ℤ)-(b:ℤ)*(j+1)) (j+2) := by
  let t : ℤ := N-(b:ℤ)*(j+1)
  change _ * zchoose (t-b) (j+1) + _ * (∑ l ∈ range b, (l:ℤ)*zchoose (t-l-1) j) = _
  rw [negative_correction t j b]
  have h := zscale (t-b) (j+1)
  push_cast at h
  have e : (N:ℤ)-(j+1) = (t-b-(j+1))+(j+2)*b := by dsimp [t]; ring
  rw [e, add_mul]
  rw [← h]
  ring

end MO445534

open scoped BigOperators
open Finset
namespace MO445534

abbrev Letter (E : ℕ) := Option (Fin (E+1))

def flag {E : ℕ} : Letter E → ℤ
  | none => 0
  | some _ => 1

def extra {E : ℕ} : Letter E → ℤ
  | none => 0
  | some r => r.val

def negWeight {E : ℕ} (b : ℕ) : Letter E → ℤ
  | none => 1
  | some r => -(b:ℤ)-r.val

theorem negWeight_formula {E : ℕ} (b : ℕ) (a : Letter E) :
    negWeight b a = 1-((b:ℤ)+1)*flag a-extra a := by
  cases a <;> simp [negWeight, flag, extra]

def words (n E j : ℕ) : Finset (Fin (n+1) → Letter E) :=
  univ.filter (fun w => (∑ i, flag (w i)) = j ∧ (∑ i, extra (w i)) = E)

theorem rotate_words (n E j : ℕ) (i : Fin (n+1)) (w : Fin (n+1) → Letter E)
    (hw : w ∈ words n E j) : rot i w ∈ words n E j := by
  simp only [words, mem_filter, mem_univ, true_and] at hw ⊢
  constructor
  · calc
      _ = ∑ r, flag (w r) := Equiv.sum_comp (Equiv.addLeft i) (fun r => flag (w r))
      _ = _ := hw.1
  · calc
      _ = ∑ r, extra (w r) := Equiv.sum_comp (Equiv.addLeft i) (fun r => extra (w r))
      _ = _ := hw.2

theorem words_step (b : ℕ) {E : ℕ} (a : Letter E) : negWeight b a ≤ 1 := by
  cases a with
  | none => simp [negWeight]
  | some x =>
    simp only [negWeight]
    omega

theorem words_total (n E j b : ℕ) (w : Fin (n+1) → Letter E)
    (hw : w ∈ words n E j) :
    ∑ r ∈ range (n+1), extWeight (negWeight b) w r =
      ((n+1:ℕ):ℤ)-((b:ℤ)+1)*j-E := by
  rw [← Fin.sum_univ_eq_sum_range]
  have he (r : Fin (n+1)) :
      extWeight (negWeight b) w r.val = negWeight b (w r) := by
    unfold extWeight
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt r.isLt)
  simp_rw [he, negWeight_formula, sum_sub_distrib, ← mul_sum]
  simp only [words, mem_filter, mem_univ, true_and] at hw
  rw [hw.1, hw.2]
  simp [sum_const, Fintype.card_fin]

theorem negative_word_fraction (n E j b : ℕ)
    (hd : 0 < ((n+1:ℕ):ℤ)-((b:ℤ)+1)*j-E) :
    ((n+1:ℕ):ℤ)*(∑ w ∈ words n E j, indicator (negWeight b) w) =
      ((words n E j).card:ℤ)*(((n+1:ℕ):ℤ)-((b:ℤ)+1)*j-E) := by
  exact rotation_double_count _ _ _ hd (rotate_words n E j)
    (fun w _ r => words_step b (w r)) (fun w hw => words_total n E j b w hw)

end MO445534

open scoped BigOperators
open Finset
namespace MO445534

def wordSupp {n E : ℕ} (w : Fin (n+1) → Letter E) : Finset (Fin (n+1)) :=
  univ.filter (fun i => (w i).isSome)

noncomputable def wordExtra {n E : ℕ} (w : Fin (n+1) → Letter E) : Fin (n+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => match w i with
    | none => 0
    | some r => r.val)

theorem flag_wordSupp {n E : ℕ} (w : Fin (n+1) → Letter E) :
    ∑ i, flag (w i) = ((wordSupp w).card:ℤ) := by
  rw [wordSupp, ← sum_boole]
  apply sum_congr rfl
  intro i hi
  cases w i <;> simp [flag]

theorem wordExtra_apply {n E : ℕ} (w : Fin (n+1) → Letter E) (i : Fin (n+1)) :
    ((wordExtra w i : ℕ):ℤ) = extra (w i) := by
  simp only [wordExtra, Finsupp.coe_equivFunOnFinite_symm]
  cases w i <;> rfl

theorem wordExtra_support {n E : ℕ} (w : Fin (n+1) → Letter E) :
    (wordExtra w).support ⊆ wordSupp w := by
  intro i hi
  rw [Finsupp.mem_support_iff] at hi
  simp only [wordSupp, mem_filter, mem_univ, true_and]
  cases h : w i with
  | none =>
    exfalso
    have h0 := wordExtra_apply w i
    rw [h, extra] at h0
    exact hi (by omega)
  | some r => rfl

theorem wordExtra_sum {n E : ℕ} (w : Fin (n+1) → Letter E) :
    ((∑ i ∈ wordSupp w, wordExtra w i : ℕ):ℤ) = ∑ i, extra (w i) := by
  push_cast
  simp_rw [wordExtra_apply]
  rw [wordSupp, sum_filter]
  apply sum_congr rfl
  intro i hi
  cases w i <;> simp [extra]

def dataSet (n E j : ℕ) : Finset (Σ _s : Finset (Fin (n+1)), Fin (n+1) →₀ ℕ) :=
  (univ.powersetCard j).sigma (fun s => s.finsuppAntidiag E)

noncomputable def packWord {n E : ℕ} (w : Fin (n+1) → Letter E) :
    Σ _s : Finset (Fin (n+1)), Fin (n+1) →₀ ℕ :=
  ⟨wordSupp w, wordExtra w⟩

theorem pack_mem {n E j : ℕ} {w : Fin (n+1) → Letter E} (hw : w ∈ words n E j) :
    packWord w ∈ dataSet n E j := by
  simp only [words, mem_filter, mem_univ, true_and] at hw
  simp only [packWord, dataSet, mem_sigma, mem_powersetCard,
    subset_univ, true_and, mem_finsuppAntidiag]
  constructor
  · rw [flag_wordSupp] at hw
    exact_mod_cast hw.1
  · exact ⟨by have h := wordExtra_sum w; rw [hw.2] at h; exact_mod_cast h, wordExtra_support w⟩

theorem pack_injective {n E : ℕ} :
    Function.Injective (packWord (n:=n) (E:=E)) := by
  intro w v he
  have hs : wordSupp w = wordSupp v := congrArg Sigma.fst he
  have hf : wordExtra w = wordExtra v := congrArg Sigma.snd he
  funext i
  have hsi : i ∈ wordSupp w ↔ i ∈ wordSupp v := by rw [hs]
  simp only [wordSupp, mem_filter, mem_univ, true_and] at hsi
  have he := congrArg (fun f : Fin (n+1) →₀ ℕ => (f i:ℤ)) hf
  rw [wordExtra_apply, wordExtra_apply] at he
  cases hw : w i <;> cases hv : v i <;> simp [hw,hv,extra] at hsi he ⊢
  exact Fin.ext (by omega)

theorem pack_surj {n E j : ℕ} {d : Σ _s : Finset (Fin (n+1)), Fin (n+1) →₀ ℕ}
    (hd : d ∈ dataSet n E j) : ∃ w ∈ words n E j, packWord w = d := by
  obtain ⟨s,f⟩ := d
  simp only [dataSet, mem_sigma, mem_powersetCard, subset_univ, true_and, mem_finsuppAntidiag] at hd
  have hbound (i : Fin (n+1)) (hi : i ∈ s) : f i ≤ E := by
    rw [← hd.2.1]
    exact single_le_sum (fun _ _ => Nat.zero_le _) hi
  let w : Fin (n+1) → Letter E := fun i => if hi : i∈s then some ⟨f i, by have := hbound i hi; omega⟩ else none
  have hs : wordSupp w = s := by
    ext i
    simp [wordSupp, w]
  have hf : wordExtra w = f := by
    ext i
    simp only [wordExtra, Finsupp.coe_equivFunOnFinite_symm, w]
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hi]
      exact (Finsupp.notMem_support_iff.mp (fun h => hi (hd.2.2 h))).symm
  refine ⟨w, ?_, ?_⟩
  · simp only [words, mem_filter, mem_univ, true_and]
    constructor
    · rw [flag_wordSupp, hs, hd.1]
    · rw [← wordExtra_sum, hs, hf, hd.2.1]
  · simp [packWord, hs, hf]

theorem card_words (n E j : ℕ) :
    (words n E j).card = Nat.choose (n+1) j * Nat.choose (j+E-1) E := by
  classical
  have hc : (words n E j).card = (dataSet n E j).card := by
    apply card_bij (fun w _ => packWord w)
    · intro w hw
      exact pack_mem hw
    · intro w hw v hv h
      exact pack_injective h
    · intro d hd
      obtain ⟨w,hw,he⟩ := pack_surj hd
      exact ⟨w,hw,he⟩
  rw [hc, dataSet, card_sigma]
  have h (s : Finset (Fin (n+1))) (hs : s ∈ (univ : Finset (Fin (n+1))).powersetCard j) :
      (s.finsuppAntidiag E).card = Nat.choose (j+E-1) E := by
    rw [card_finsuppAntidiag_nat_eq_choose, (mem_powersetCard.mp hs).2]
  rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

end MO445534

open scoped BigOperators
open Finset
namespace MO445534

def consEquiv (n : ℕ) (α : Type*) : α × (Fin n → α) ≃ (Fin (n+1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, Fin.tail w)
  left_inv := by rintro ⟨a,w⟩; simp
  right_inv w := Fin.cons_self_tail w

def multiplicity {L : ℕ} (u : ℕ) : Letter L → ℕ
  | none => 1
  | some _ => u

def pathValue (u b L : ℕ) : (n : ℕ) → ℤ → (Fin n → Letter L) → ℕ
  | 0, p, _ => if 0 ≤ p then 1 else 0
  | n+1, p, w => if 0 ≤ p then
      multiplicity u (w 0) * pathValue u b L n (p+negWeight b (w 0)) (Fin.tail w)
    else 0

def pathSum (u b L n : ℕ) (p : ℤ) : ℕ :=
  ∑ w : Fin n → Letter L, pathValue u b L n p w

theorem pathSum_neg (u b L n : ℕ) (p : ℤ) (hp : p < 0) :
    pathSum u b L n p = 0 := by
  cases n <;> simp [pathSum, pathValue, not_le.mpr hp]

theorem pathSum_zero (u b L : ℕ) (p : ℤ) (hp : 0 ≤ p) :
    pathSum u b L 0 p = 1 := by
  simp [pathSum, pathValue, hp]

theorem pathSum_succ (u b L n : ℕ) (p : ℤ) (hp : 0 ≤ p) :
    pathSum u b L (n+1) p =
      ∑ a : Letter L, multiplicity u a * pathSum u b L n (p+negWeight b a) := by
  unfold pathSum
  rw [← Equiv.sum_comp (consEquiv n (Letter L)), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  apply sum_congr rfl
  intro w hw
  simp [consEquiv, pathValue, hp]

theorem pathSum_walk (u b L n p : ℕ) (hb : 1 ≤ b) (hbound : p+n ≤ L) :
    pathSum u b L n (p:ℤ) = walk u (-(b:ℤ)) n p := by
  induction n generalizing p with
  | zero => rw [pathSum_zero _ _ _ _ (by omega)]; rfl
  | succ n ih =>
    rw [pathSum_succ _ _ _ _ _ (by omega), Fintype.sum_option]
    simp only [multiplicity, negWeight, one_mul]
    have hregular : pathSum u b L n ((p:ℤ)+1) = walk u (-(b:ℤ)) n (p+1) := by
      simpa using ih (p+1) (by omega)
    rw [hregular, walk]
    congr 1
    rw [← mul_sum]
    congr 1
    let f : ℕ → ℕ := fun e => pathSum u b L n ((p:ℤ)-(b:ℤ)-e)
    simp only [← sub_eq_add_neg, ← add_sub_assoc]
    change (∑ r : Fin (L+1), f r.val) = ∑ h ∈ range ((p:ℤ)-(b:ℤ)+1).toNat, walk u (-(b:ℤ)) n h
    rw [Fin.sum_univ_eq_sum_range]
    let A : ℕ := ((p:ℤ)-(b:ℤ)+1).toNat
    have hA : A ≤ L+1 := by dsimp [A]; omega
    have hrestrict : (∑ e ∈ range A, f e) = ∑ e ∈ range (L+1), f e := by
      apply sum_subset (range_mono hA)
      intro e he heA
      apply pathSum_neg
      have he' : A ≤ e := by simpa using heA
      dsimp [A] at he'
      omega
    rw [← hrestrict]
    calc
      _ = ∑ e ∈ range A, walk u (-(b:ℤ)) n (A-1-e) := by
        apply sum_congr rfl
        intro e he
        have he' := mem_range.mp he
        have hh : (p:ℤ)-(b:ℤ)-e = ((A-1-e:ℕ):ℤ) := by dsimp [A] at *; omega
        unfold f
        rw [hh]
        exact ih _ (by dsimp [A] at *; omega)
      _ = _ := by rw [sum_range_reflect]

end MO445534

open scoped BigOperators
open Finset
namespace MO445534

def prefixWt {n L : ℕ} (b : ℕ) (w : Fin n → Letter L) (t : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < t then negWeight b (w i) else 0

theorem prefix_zero {n L : ℕ} (b : ℕ) (w : Fin n → Letter L) :
    prefixWt b w 0 = 0 := by simp [prefixWt]

theorem prefix_cons {n L : ℕ} (b : ℕ) (a : Letter L) (w : Fin n → Letter L) (t : ℕ) :
    prefixWt b (Fin.cons a w) (t+1) = negWeight b a + prefixWt b w t := by
  unfold prefixWt
  rw [Fin.sum_univ_succ]
  simp

def admissible {n L : ℕ} (b : ℕ) (p : ℤ) (w : Fin n → Letter L) : Prop :=
  ∀ t : ℕ, t ≤ n → 0 ≤ p + prefixWt b w t

theorem admissible_cons {n L : ℕ} (b : ℕ) (p : ℤ) (a : Letter L) (w : Fin n → Letter L) :
    admissible b p (Fin.cons a w) ↔
      0 ≤ p ∧ admissible b (p+negWeight b a) w := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa [prefix_zero] using h 0 (by omega)
    · intro t ht
      have hh := h (t+1) (by omega)
      rw [prefix_cons] at hh
      omega
  · rintro ⟨hp,h⟩ t ht
    cases t with
    | zero => simpa [prefix_zero] using hp
    | succ t =>
      rw [prefix_cons]
      have hh := h t (by omega)
      omega

def weightProd {n L : ℕ} (u : ℕ) (w : Fin n → Letter L) : ℕ :=
  ∏ i, multiplicity u (w i)

theorem weightProd_cons {n L : ℕ} (u : ℕ) (a : Letter L) (w : Fin n → Letter L) :
    weightProd u (Fin.cons a w) = multiplicity u a * weightProd u w := by
  unfold weightProd
  rw [Fin.prod_univ_succ]
  simp

theorem pathValue_eq {n L : ℕ} (u b : ℕ) (p : ℤ) (w : Fin n → Letter L) :
    pathValue u b L n p w =
      @ite ℕ (admissible b p w) (Classical.propDecidable _) (weightProd u w) 0 := by
  classical
  induction n generalizing p with
  | zero =>
    have h : admissible b p w ↔ 0 ≤ p := by
      constructor
      · intro h
        simpa [prefix_zero] using h 0 (by omega)
      · intro hp t ht
        have : t = 0 := by omega
        simpa [this, prefix_zero] using hp
    simp [pathValue, h, weightProd]
  | succ n ih =>
    rw [← Fin.cons_self_tail w, admissible_cons, weightProd_cons]
    simp only [pathValue, Fin.cons_zero, Fin.tail_cons]
    rw [ih]
    by_cases hp : 0 ≤ p <;> by_cases hw : admissible b (p+negWeight b (w 0)) (Fin.tail w) <;> simp [hp, hw]

theorem prefix_eq_sum {n L : ℕ} (b : ℕ) (w : Fin (n+1) → Letter L) (t : ℕ) (ht : t ≤ n+1) :
    prefixWt b w t = ∑ r ∈ range t, extWeight (negWeight b) w r := by
  unfold prefixWt
  have he (i : Fin (n+1)) :
      extWeight (negWeight b) w i.val = negWeight b (w i) := by
    unfold extWeight
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp_rw [← he]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => if r<t then extWeight (negWeight b) w r else 0) (n+1)]
  rw [← sum_filter]
  have h : (range (n+1)).filter (· < t) = range t := by
    ext i
    simp
    omega
  rw [h]

theorem good_prefix {n L : ℕ} (b : ℕ) (w : Fin (n+1) → Letter L) :
    goodWord (negWeight b) w ↔ ∀ t : ℕ, 1 ≤ t → t ≤ n+1 → 0 < prefixWt b w t := by
  unfold goodWord positiveRotation
  constructor <;> intro h t h1 h2
  · rw [prefix_eq_sum b w t h2]
    have hh := h t h1 h2
    simpa [Nat.mod_mod, extWeight] using hh
  · have hh := h t h1 h2
    rw [prefix_eq_sum b w t h2] at hh
    simpa [Nat.mod_mod, extWeight] using hh

theorem good_none {n L : ℕ} (b : ℕ) (w : Fin n → Letter L) :
    goodWord (negWeight b) (Fin.cons none w) ↔ admissible b 0 w := by
  rw [good_prefix]
  constructor
  · intro h t ht
    have hh := h (t+1) (by omega) (by omega)
    rw [prefix_cons, negWeight] at hh
    omega
  · intro h t h1 h2
    obtain ⟨r,rfl⟩ : ∃ r : ℕ, t = r+1 := ⟨t-1, by omega⟩
    rw [prefix_cons, negWeight]
    have hh := h r (by omega)
    omega

theorem not_good_some {n L : ℕ} (b : ℕ) (r : Fin (L+1)) (w : Fin n → Letter L) :
    ¬ goodWord (negWeight b) (Fin.cons (some r) w) := by
  rw [good_prefix]
  intro h
  have hh := h 1 (by omega) (by omega)
  change 0 < prefixWt b (Fin.cons (some r) w) (0+1) at hh
  rw [prefix_cons, prefix_zero, negWeight] at hh
  omega

noncomputable def goodValue {n L : ℕ} (u b : ℕ) (w : Fin (n+1) → Letter L) : ℕ :=
  @ite ℕ (goodWord (negWeight b) w) (Classical.propDecidable _) (weightProd u w) 0

theorem positive_words_weight (u b L n : ℕ) :
    (∑ w : Fin (n+1) → Letter L, goodValue u b w) = pathSum u b L n 0 := by
  classical
  rw [← Equiv.sum_comp (consEquiv n (Letter L)), Fintype.sum_prod_type, Fintype.sum_option]
  have hzero : ∀ r : Fin (L+1),
      (∑ w : Fin n → Letter L, goodValue u b (consEquiv n (Letter L) (some r,w))) = 0 := by
    intro r
    simp [consEquiv, goodValue, not_good_some]
  simp_rw [hzero]
  simp only [sum_const_zero, add_zero]
  unfold pathSum
  apply sum_congr rfl
  intro w hw
  simp [consEquiv, goodValue, good_none, weightProd_cons, multiplicity, pathValue_eq]

end MO445534

open scoped BigOperators
open Finset
namespace MO445534
def wordsB (n L E j : ℕ) : Finset (Fin (n+1) → Letter L) :=
  univ.filter (fun w => (∑ i, flag (w i)) = j ∧ (∑ i, extra (w i)) = E)

theorem rotate_wordsB (n L E j : ℕ) (i : Fin (n+1)) (w : Fin (n+1) → Letter L)
    (hw : w ∈ wordsB n L E j) : rot i w ∈ wordsB n L E j := by
  simp only [wordsB, mem_filter, mem_univ, true_and] at hw ⊢
  constructor
  · calc
      _ = ∑ r, flag (w r) := Equiv.sum_comp (Equiv.addLeft i) (fun r => flag (w r))
      _ = _ := hw.1
  · calc
      _ = ∑ r, extra (w r) := Equiv.sum_comp (Equiv.addLeft i) (fun r => extra (w r))
      _ = _ := hw.2

theorem words_totalB (n L E j b : ℕ) (w : Fin (n+1) → Letter L)
    (hw : w ∈ wordsB n L E j) :
    ∑ r ∈ range (n+1), extWeight (negWeight b) w r =
      ((n+1:ℕ):ℤ)-((b:ℤ)+1)*j-E := by
  rw [← Fin.sum_univ_eq_sum_range]
  have he (r : Fin (n+1)) :
      extWeight (negWeight b) w r.val = negWeight b (w r) := by
    unfold extWeight
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt r.isLt)
  simp_rw [he, negWeight_formula, sum_sub_distrib, ← mul_sum]
  simp only [wordsB, mem_filter, mem_univ, true_and] at hw
  rw [hw.1, hw.2]
  simp [sum_const, Fintype.card_fin]

theorem negative_word_fractionB (n L E j b : ℕ)
    (hd : 0 < ((n+1:ℕ):ℤ)-((b:ℤ)+1)*j-E) :
    ((n+1:ℕ):ℤ)*(∑ w ∈ wordsB n L E j, indicator (negWeight b) w) =
      ((wordsB n L E j).card:ℤ)*(((n+1:ℕ):ℤ)-((b:ℤ)+1)*j-E) := by
  exact rotation_double_count _ _ _ hd (rotate_wordsB n L E j)
    (fun w _ r => words_step b (w r)) (fun w hw => words_totalB n L E j b w hw)


end MO445534

open scoped BigOperators
open Finset
namespace MO445534
theorem pack_memB {n L E j : ℕ} {w : Fin (n+1) → Letter L} (hw : w ∈ wordsB n L E j) :
    packWord w ∈ dataSet n E j := by
  simp only [wordsB, mem_filter, mem_univ, true_and] at hw
  simp only [packWord, dataSet, mem_sigma, mem_powersetCard,
    subset_univ, true_and, mem_finsuppAntidiag]
  constructor
  · rw [flag_wordSupp] at hw
    exact_mod_cast hw.1
  · exact ⟨by have h := wordExtra_sum w; rw [hw.2] at h; exact_mod_cast h, wordExtra_support w⟩

theorem pack_surjB {n L E j : ℕ} (hEL : E ≤ L) {d : Σ _s : Finset (Fin (n+1)), Fin (n+1) →₀ ℕ}
    (hd : d ∈ dataSet n E j) : ∃ w ∈ wordsB n L E j, packWord w = d := by
  obtain ⟨s,f⟩ := d
  simp only [dataSet, mem_sigma, mem_powersetCard, subset_univ, true_and, mem_finsuppAntidiag] at hd
  have hbound (i : Fin (n+1)) (hi : i ∈ s) : f i ≤ E := by
    rw [← hd.2.1]
    exact single_le_sum (fun _ _ => Nat.zero_le _) hi
  let w : Fin (n+1) → Letter L := fun i => if hi : i∈s then some ⟨f i, by have := hbound i hi; omega⟩ else none
  have hs : wordSupp w = s := by
    ext i
    simp [wordSupp, w]
  have hf : wordExtra w = f := by
    ext i
    simp only [wordExtra, Finsupp.coe_equivFunOnFinite_symm, w]
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hi]
      exact (Finsupp.notMem_support_iff.mp (fun h => hi (hd.2.2 h))).symm
  refine ⟨w, ?_, ?_⟩
  · simp only [wordsB, mem_filter, mem_univ, true_and]
    constructor
    · rw [flag_wordSupp, hs, hd.1]
    · rw [← wordExtra_sum, hs, hf, hd.2.1]
  · simp [packWord, hs, hf]

theorem card_wordsB (n L E j : ℕ) (hEL : E ≤ L) :
    (wordsB n L E j).card = Nat.choose (n+1) j * Nat.choose (j+E-1) E := by
  classical
  have hc : (wordsB n L E j).card = (dataSet n E j).card := by
    apply card_bij (fun w _ => packWord w)
    · intro w hw
      exact pack_memB hw
    · intro w hw v hv h
      exact pack_injective h
    · intro d hd
      obtain ⟨w,hw,he⟩ := pack_surjB hEL hd
      exact ⟨w,hw,he⟩
  rw [hc, dataSet, card_sigma]
  have h (s : Finset (Fin (n+1))) (hs : s ∈ (univ : Finset (Fin (n+1))).powersetCard j) :
      (s.finsuppAntidiag E).card = Nat.choose (j+E-1) E := by
    rw [card_finsuppAntidiag_nat_eq_choose, (mem_powersetCard.mp hs).2]
  rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl


end MO445534

open scoped BigOperators
open Finset
namespace MO445534

def wordJ {n L : ℕ} (w : Fin (n+1) → Letter L) : ℕ := (wordSupp w).card
def wordE {n L : ℕ} (w : Fin (n+1) → Letter L) : ℕ := (∑ i, extra (w i)).toNat

theorem extra_nonneg {L : ℕ} (a : Letter L) : 0 ≤ extra a := by
  cases a <;> simp [extra]

theorem wordE_cast {n L : ℕ} (w : Fin (n+1) → Letter L) :
    (wordE w:ℤ) = ∑ i, extra (w i) := by
  unfold wordE
  rw [Int.toNat_of_nonneg]
  exact sum_nonneg (fun i _ => extra_nonneg (w i))

theorem wordsB_iff {n L E j : ℕ} (w : Fin (n+1) → Letter L) :
    w ∈ wordsB n L E j ↔ wordJ w = j ∧ wordE w = E := by
  simp only [wordsB, mem_filter, mem_univ, true_and, flag_wordSupp, ← wordE_cast]
  simp [wordJ]

theorem good_bound {n L : ℕ} (b : ℕ) (w : Fin (n+1) → Letter L)
    (hg : goodWord (negWeight b) w) :
    wordJ w < n+1 ∧ wordE w < n+1 := by
  have hw : w ∈ wordsB n L (wordE w) (wordJ w) := (wordsB_iff w).mpr ⟨rfl,rfl⟩
  have ht := words_totalB n L (wordE w) (wordJ w) b w hw
  have hpos := (good_prefix b w).mp hg (n+1) (by omega) (by omega)
  rw [prefix_eq_sum b w (n+1) (by omega), ht] at hpos
  have hnn : 0 ≤ (b:ℤ)*(wordJ w:ℤ) := Int.mul_nonneg (by omega) (by omega)
  rw [add_mul, one_mul] at hpos
  omega

theorem weightProd_pow {n L : ℕ} (u : ℕ) (w : Fin (n+1) → Letter L) :
    weightProd u w = u^(wordJ w) := by
  unfold weightProd wordJ wordSupp
  have h (a : Letter L) : multiplicity u a = if a.isSome then u else 1 := by
    cases a <;> rfl
  simp_rw [h]
  rw [← prod_filter, prod_const]

theorem goodValue_weight {n L : ℕ} (u b : ℕ) (w : Fin (n+1) → Letter L) :
    (goodValue u b w:ℤ) = (u:ℤ)^(wordJ w)*indicator (negWeight b) w := by
  classical
  by_cases hg : goodWord (negWeight b) w
  · simp [goodValue, indicator, hg, weightProd_pow]
  · simp [goodValue, indicator, hg]

noncomputable def countGood (n L E j b : ℕ) : ℤ :=
  ∑ w ∈ wordsB n L E j, indicator (negWeight b) w

theorem partition_words (n L u b : ℕ) :
    (∑ w : Fin (n+1) → Letter L, (goodValue u b w:ℤ)) =
      ∑ j ∈ range (n+1), ∑ E ∈ range (n+1), (u:ℤ)^j * countGood n L E j b := by
  classical
  symm
  let g : ℕ → ℕ → (Fin (n+1) → Letter L) → ℤ :=
    fun j E w => if wordJ w = j ∧ wordE w = E then
      (u:ℤ)^j * indicator (negWeight b) w else 0
  calc
    _ = ∑ j ∈ range (n+1), ∑ E ∈ range (n+1), ∑ w, g j E w := by
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro E hE
      unfold countGood
      rw [mul_sum]
      have hw : wordsB n L E j =
          (univ : Finset (Fin (n+1) → Letter L)).filter (fun w => wordJ w = j ∧ wordE w = E) := by
        ext w
        simp [wordsB_iff]
      rw [hw, sum_filter]
    _ = ∑ j ∈ range (n+1), ∑ w, ∑ E ∈ range (n+1), g j E w := by
      apply sum_congr rfl
      intro j hj
      exact sum_comm
    _ = ∑ w, ∑ j ∈ range (n+1), ∑ E ∈ range (n+1), g j E w := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro w hw
      rw [goodValue_weight]
      by_cases hg : goodWord (negWeight b) w
      · have hbound := good_bound b w hg
        rw [sum_eq_single (wordJ w)]
        · rw [sum_eq_single (wordE w)]
          · simp [g]
          · intro E hE hne
            simp [g, Ne.symm hne]
          · intro hn
            exact False.elim (hn (mem_range.mpr hbound.2))
        · intro j hj hne
          simp [g, Ne.symm hne]
        · intro hn
          exact False.elim (hn (mem_range.mpr hbound.1))
      · simp [g, indicator, hg]

end MO445534

open scoped BigOperators
open Finset
namespace MO445534

theorem countGood_nonpos (n L E j b : ℕ)
    (hd : ((n+1:ℕ):ℤ)-((b:ℤ)+1)*j-E ≤ 0) :
    countGood n L E j b = 0 := by
  unfold countGood
  apply sum_eq_zero
  intro w hw
  have ht := words_totalB n L E j b w hw
  have hng : ¬ goodWord (negWeight b) w := by
    intro hg
    have hp := (good_prefix b w).mp hg (n+1) (by omega) (by omega)
    rw [prefix_eq_sum b w (n+1) (by omega), ht] at hp
    omega
  simp [indicator, hng]

theorem countGood_scaled (n L E j b : ℕ) (hE : E ≤ L) :
    ((n+1:ℕ):ℤ)*countGood n L E j b =
      (Nat.choose (n+1) j:ℤ)*(Nat.choose (j+E-1) E:ℤ)*
        ((n+1-(b+1)*j-E : ℕ):ℤ) := by
  have hmul : (((b+1)*j : ℕ):ℤ) = ((b:ℤ)+1)*j := by push_cast; rfl
  by_cases hd : 0 < ((n+1:ℕ):ℤ)-((b:ℤ)+1)*j-E
  · have h := negative_word_fractionB n L E j b hd
    change _ * countGood n L E j b = _ at h
    rw [h, card_wordsB n L E j hE]
    push_cast
    have e : ((n+1-(b+1)*j-E : ℕ):ℤ) = ((n+1:ℕ):ℤ)-((b:ℤ)+1)*j-E := by
      have h1 : (b+1)*j ≤ n+1 := by omega
      have h2 : E ≤ n+1-(b+1)*j := by omega
      rw [Int.ofNat_sub h2, Int.ofNat_sub h1, hmul]
    rw [e]
    push_cast
    ring
  · rw [countGood_nonpos n L E j b (le_of_not_gt hd)]
    have e : n+1-(b+1)*j-E = 0 := by omega
    simp [e]

theorem sum_choose_weight (N A j : ℕ) (hA : A ≤ N) :
    (∑ E ∈ range N, Nat.choose (j+E-1) E * (A-E)) =
      Nat.choose (A+j) (j+1) := by
  cases j with
  | zero =>
    by_cases hN : N = 0
    · have h : A = 0 := by omega
      simp [hN,h]
    · rw [sum_eq_single 0]
      · simp
      · intro b hb hne
        rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
      · intro h
        exact False.elim (h (mem_range.mpr (by omega)))
  | succ j =>
    have h0 : (∑ E ∈ range A, Nat.choose (j+1+E-1) E * (A-E)) =
        ∑ E ∈ range N, Nat.choose (j+1+E-1) E * (A-E) := by
      apply sum_subset (range_mono hA)
      intro E hE hn
      have : A ≤ E := by simpa using hn
      simp [Nat.sub_eq_zero_of_le this]
    rw [← h0]
    calc
      _ = ∑ E ∈ range A, (A-E)*Nat.choose (E+j) j := by
        apply sum_congr rfl
        intro E hE
        rw [show j+1+E-1 = E+j by omega, Nat.choose_symm_add, mul_comm]
      _ = _ := by rw [weighted_hockey]; congr 1

theorem negative_zchoose (N b j : ℕ) :
    zchoose ((N:ℤ)-(b:ℤ)*j) (j+1) =
      (Nat.choose ((N-(b+1)*j)+j) (j+1):ℤ) := by
  unfold zchoose
  have hmul : (((b+1)*j:ℕ):ℤ) = (b:ℤ)*j+j := by push_cast; ring
  by_cases h : (b+1)*j ≤ N
  · have ht : ¬ (N:ℤ)-(b:ℤ)*j < 0 := by omega
    have e : ((N:ℤ)-(b:ℤ)*j).toNat = (N-(b+1)*j)+j := by omega
    rw [if_neg ht,e]
  · have e : N-(b+1)*j = 0 := by omega
    rw [e, zero_add, Nat.choose_succ_self]
    split_ifs with hn
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (show ((N:ℤ)-(b:ℤ)*j).toNat < j+1 by omega)]

theorem coeff_negative (n b j : ℕ) :
    ((n+1:ℕ):ℤ)*(∑ E ∈ range (n+1), countGood n n E j b) =
      (Nat.choose (n+1) j:ℤ)*zchoose (((n+1:ℕ):ℤ)-(b:ℤ)*j) (j+1) := by
  rw [mul_sum]
  let A := n+1-(b+1)*j
  have hA : A ≤ n+1 := by dsimp [A]; omega
  calc
    _ = ∑ E ∈ range (n+1), (Nat.choose (n+1) j:ℤ)*((Nat.choose (j+E-1) E:ℤ)*((A-E:ℕ):ℤ)) := by
      apply sum_congr rfl
      intro E hE
      rw [countGood_scaled n n E j b (by have := mem_range.mp hE; omega)]
      dsimp [A]
      ring
    _ = (Nat.choose (n+1) j:ℤ)*(∑ E ∈ range (n+1), (Nat.choose (j+E-1) E:ℤ)*((A-E:ℕ):ℤ)) := by rw [mul_sum]
    _ = _ := by
      have hh := congrArg (fun x : ℕ => (x:ℤ)) (sum_choose_weight (n+1) A j hA)
      push_cast at hh
      rw [hh, negative_zchoose]

/-- Case-free negative-k closed sum, denominator cleared. -/
theorem walk_negative (u b n : ℕ) (hb : 1 ≤ b) :
    ((n+1:ℕ):ℤ)*(walk u (-(b:ℤ)) n 0:ℤ) =
      ∑ j ∈ range (n+1), (Nat.choose (n+1) j:ℤ)*
        zchoose (((n+1:ℕ):ℤ)-(b:ℤ)*j) (j+1) * (u:ℤ)^j := by
  have hw := pathSum_walk u b n n 0 hb (by omega)
  have hp := positive_words_weight u b n n
  simp only [Nat.cast_zero] at hw
  rw [hw] at hp
  have h := congrArg (fun x : ℕ => (x:ℤ)) hp
  push_cast at h
  rw [← h, partition_words, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [← mul_sum, ← mul_assoc, mul_comm ((n+1:ℕ):ℤ) ((u:ℤ)^j), mul_assoc, coeff_negative]
  ring

theorem original_negative (m b n : ℕ) (c : ℕ → ℕ) (hm : 2 ≤ m) (hb : 1 ≤ b)
    (hc : DigitRule m (-(b:ℤ)) c) :
    ((n+1:ℕ):ℤ)*(∑ a ∈ range (m^n), c a : ℕ) =
      ∑ j ∈ range (n+1), (Nat.choose (n+1) j:ℤ)*
        zchoose (((n+1:ℕ):ℤ)-(b:ℤ)*j) (j+1) * ((m-1:ℕ):ℤ)^j := by
  have h := F_eq_walk m (-(b:ℤ)) c hm hc n 0
  simp only [F, pow_zero, one_mul] at h
  rw [h]
  exact walk_negative (m-1) b n hb

end MO445534

open scoped BigOperators
open Finset
namespace MO445534

/-- N times the source a(N,m,k), with the null j=0 term removed. -/
def sourceA (N u : ℕ) (k : ℤ) : ℤ :=
  ∑ j ∈ range N, (Nat.choose N (j+1):ℤ)*zchoose ((N:ℤ)+k*(j+1)) j*(u:ℤ)^j

/-- N times the source b(N,m,k,l), with the null j=0 term removed. -/
def sourceB (N u : ℕ) (k : ℤ) (l : ℕ) : ℤ :=
  ∑ j ∈ range N, (Nat.choose N (j+1):ℤ)*zchoose ((N:ℤ)+k*(j+1)-l) j*(u:ℤ)^(j+1)

theorem coefficient_compare (N b j : ℕ) (hj : j+1 ≤ N) :
    (Nat.choose N (j+1):ℤ)*zchoose ((N:ℤ)-(b:ℤ)*(j+1)) (j+2) =
      (Nat.choose N (j+2):ℤ)*zchoose ((N:ℤ)-(b:ℤ)*(j+1)-b) (j+1) +
      (Nat.choose N (j+1):ℤ)*∑ l ∈ range b, (l:ℤ)*zchoose ((N:ℤ)-(b:ℤ)*(j+1)-l-1) j := by
  have h := original_negative_coefficient N b j
  have hh := congrArg (fun x : ℕ => (x:ℤ)) (Nat.choose_succ_right_eq N (j+1))
  have he : ((N-(j+1):ℕ):ℤ) = (N:ℤ)-(j+1) := by omega
  push_cast at hh
  rw [he] at hh
  have hp : ((j:ℤ)+2) ≠ 0 := by omega
  apply (mul_right_inj' hp).mp
  calc
    _ = (Nat.choose N (j+1):ℤ)*(((j:ℤ)+2)*zchoose ((N:ℤ)-(b:ℤ)*(j+1)) (j+2)) := by ring
    _ = _ := by
      rw [← h]
      have hh2 : (Nat.choose N (j+1):ℤ)*((N:ℤ)-(j+1)) =
          (Nat.choose N (j+2):ℤ)*((j:ℤ)+2) := by
        rw [← hh]
        ring
      calc
        _ = ((Nat.choose N (j+1):ℤ)*((N:ℤ)-(j+1)))*
            zchoose ((N:ℤ)-(b:ℤ)*(j+1)-b) (j+1) +
            (Nat.choose N (j+1):ℤ)*((j:ℤ)+2)*
              (∑ l ∈ range b, (l:ℤ)*zchoose ((N:ℤ)-(b:ℤ)*(j+1)-l-1) j) := by ring
        _ = _ := by rw [hh2]; ring

theorem sourceA_split (n u b : ℕ) :
    sourceA (n+1) u (-(b:ℤ)) =
      (∑ j ∈ range n, (Nat.choose (n+1) (j+2):ℤ)*
        zchoose (((n+1:ℕ):ℤ)-(b:ℤ)*(j+1)-b) (j+1)*(u:ℤ)^(j+1)) +
      if n+1 < b then 0 else ((n+1:ℕ):ℤ) := by
  unfold sourceA
  rw [sum_range_succ']
  congr 1
  · apply sum_congr rfl
    intro j hj
    push_cast
    congr 2
    ring
  · simp [Nat.choose_one_right, zchoose]
    split_ifs <;> omega

theorem sourceB_trim (n u b l : ℕ) (hb : 1 ≤ b) :
    sourceB (n+1) u (-(b:ℤ)) (l+1) =
      ∑ j ∈ range n, (Nat.choose (n+1) (j+1):ℤ)*
        zchoose (((n+1:ℕ):ℤ)-(b:ℤ)*(j+1)-l-1) j*(u:ℤ)^(j+1) := by
  unfold sourceB
  rw [sum_range_succ]
  have hneg : ((n+1:ℕ):ℤ) + -(b:ℤ)*(n+1) - ((l+1:ℕ):ℤ) < 0 := by
    have h : 0 ≤ ((b:ℤ)-1)*(n+1) := Int.mul_nonneg (by omega) (by omega)
    have e : ((n+1:ℕ):ℤ) + -(b:ℤ)*(n+1) - ((l+1:ℕ):ℤ) =
        -(((b:ℤ)-1)*(n+1)) - (l+1) := by push_cast; ring
    rw [e]
    omega
  rw [show zchoose (((n+1:ℕ):ℤ) + -(b:ℤ)*(n+1) - ((l+1:ℕ):ℤ)) n = 0 by unfold zchoose; exact if_pos hneg]
  simp only [mul_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro j hj
  push_cast
  congr 2
  ring

theorem negative_source_compare (n u b : ℕ) (hb : 1 ≤ b) :
    (∑ j ∈ range (n+1), (Nat.choose (n+1) j:ℤ)*
        zchoose (((n+1:ℕ):ℤ)-(b:ℤ)*j) (j+1)*(u:ℤ)^j) =
      sourceA (n+1) u (-(b:ℤ)) +
      (if n+1 < b then ((n+1:ℕ):ℤ) else 0) +
        ∑ l ∈ range b, (l:ℤ)*sourceB (n+1) u (-(b:ℤ)) (l+1) := by
  rw [sum_range_succ', sourceA_split]
  simp_rw [sourceB_trim n u b _ hb, mul_sum]
  rw [sum_comm (s:=range b) (t:=range n)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero, sub_zero, pow_zero, mul_one]
  have hconst : zchoose (((n+1:ℕ):ℤ)) 1 =
      (if n+1 < b then 0 else ((n+1:ℕ):ℤ)) + (if n+1 < b then ((n+1:ℕ):ℤ) else 0) := by
    simp [zchoose, Nat.choose_one_right]
    split_ifs <;> omega
  rw [hconst]
  have hsum :
      (∑ j ∈ range n, (Nat.choose (n+1) (j+1):ℤ)*
        zchoose (((n+1:ℕ):ℤ)-(b:ℤ)*(j+1)) (j+2)*(u:ℤ)^(j+1)) =
      (∑ j ∈ range n, (Nat.choose (n+1) (j+2):ℤ)*
        zchoose (((n+1:ℕ):ℤ)-(b:ℤ)*(j+1)-b) (j+1)*(u:ℤ)^(j+1)) +
      ∑ j ∈ range n, ∑ l ∈ range b, (l:ℤ)*((Nat.choose (n+1) (j+1):ℤ)*
        zchoose (((n+1:ℕ):ℤ)-(b:ℤ)*(j+1)-l-1) j*(u:ℤ)^(j+1)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have h := coefficient_compare (n+1) b j (by have := mem_range.mp hj; omega)
    rw [h, add_mul]
    congr 1
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro l hl
    ring
  push_cast at hsum ⊢
  rw [hsum]
  ring

theorem original_negative_source (m b n : ℕ) (c : ℕ → ℕ) (hm : 2 ≤ m) (hb : 1 ≤ b)
    (hc : DigitRule m (-(b:ℤ)) c) :
    ((n+1:ℕ):ℤ)*(∑ a ∈ range (m^n), c a : ℕ) =
      sourceA (n+1) (m-1) (-(b:ℤ)) +
      (if n+1 < b then ((n+1:ℕ):ℤ) else 0) +
        ∑ l ∈ range b, (l:ℤ)*sourceB (n+1) (m-1) (-(b:ℤ)) (l+1) := by
  rw [original_negative m b n c hm hb hc, negative_source_compare n (m-1) b hb]

end MO445534

open scoped BigOperators
open Finset
namespace MO445534

theorem sourceA_nonneg (N u k : ℕ) :
    sourceA N u (k:ℤ) =
      (∑ j ∈ range N, Nat.choose N (j+1)*Nat.choose (N+k*(j+1)) j*u^j : ℕ) := by
  unfold sourceA
  push_cast
  apply sum_congr rfl
  intro j hj
  have hn : ¬ (N:ℤ)+(k:ℤ)*(j+1) < 0 := by
    have h : 0 ≤ (k:ℤ)*(j+1) := Int.mul_nonneg (by omega) (by omega)
    omega
  rw [zchoose, if_neg hn]
  have e : ((N:ℤ)+(k:ℤ)*(j+1)).toNat = N+k*(j+1) := by
    have h : ((N+k*(j+1):ℕ):ℤ) = (N:ℤ)+(k:ℤ)*(j+1) := by push_cast; rfl
    omega
  rw [e]

theorem original_nonnegative_source (m k n : ℕ) (c : ℕ → ℕ) (hm : 2 ≤ m)
    (hc : DigitRule m (k:ℤ) c) :
    ((n+1:ℕ):ℤ)*(∑ a ∈ range (m^n), c a : ℕ) = sourceA (n+1) (m-1) (k:ℤ) := by
  rw [sourceA_nonneg]
  exact_mod_cast original_nonnegative m k n c hm hc

/-- The second identity of MathOverflow 445534 in the exact full integer parameter range.
    Source a,b sums have been multiplied by N=n+1 and indexed from j=1,
    since the j=0 term vanishes.  The correction index l is source index l+1. -/
theorem all_integer_identity (m n : ℕ) (k : ℤ) (c : ℕ → ℕ) (hm : 2 ≤ m)
    (hc : DigitRule m k c) :
    ((n+1:ℕ):ℤ)*(∑ a ∈ range (m^n), c a : ℕ) =
      sourceA (n+1) (m-1) k +
      if k < -1 then
        (if n < (-k).toNat-1 then ((n+1:ℕ):ℤ) else 0) +
          ∑ l ∈ range (-k).toNat, (l:ℤ)*sourceB (n+1) (m-1) k (l+1)
      else 0 := by
  by_cases hk : 0 ≤ k
  · have he : (k.toNat:ℤ) = k := Int.toNat_of_nonneg hk
    rw [← he] at hc ⊢
    have h := original_nonnegative_source m k.toNat n c hm hc
    rw [h, if_neg (by omega), add_zero]
  · let b := (-k).toNat
    have hb : 1 ≤ b := by dsimp [b]; omega
    have he : k = -(b:ℤ) := by dsimp [b]; omega
    rw [he] at hc
    have h := original_negative_source m b n c hm hb hc
    rw [h, he]
    have ht : (-(-(b:ℤ))).toNat = b := by omega
    rw [ht]
    by_cases hb1 : b = 1
    · rw [hb1]
      simp
    · have hneg : -(b:ℤ) < -1 := by omega
      rw [if_pos hneg]
      by_cases hn : n+1<b
      · rw [if_pos hn, if_pos (show n<b-1 by omega)]
        ring
      · rw [if_neg hn, if_neg (show ¬n<b-1 by omega)]
        ring

/-- The first source identity, including k=-1, for every m≥2 and n. -/
theorem first_identity (m n : ℕ) (k : ℤ) (c : ℕ → ℕ) (hm : 2 ≤ m) (hk : -1 ≤ k)
    (hc : DigitRule m k c) :
    ((n+1:ℕ):ℤ)*(∑ a ∈ range (m^n), c a : ℕ) = sourceA (n+1) (m-1) k := by
  rw [all_integer_identity m n k c hm hc, if_neg (by omega), add_zero]

end MO445534

open scoped BigOperators
open Finset
namespace MO445534

theorem zscale_clip (t : ℤ) (j : ℕ) :
    ((j:ℤ)+1)*zchoose t (j+1) = max (t-j) 0 * zchoose t j := by
  rw [zscale]
  by_cases h : 0 ≤ t-(j:ℤ)
  · rw [max_eq_left h]
  · have hz : zchoose t j = 0 := by
      unfold zchoose
      split_ifs with hn
      · rfl
      · rw [Nat.choose_eq_zero_of_lt (show t.toNat < j by omega)]
        rfl
    rw [hz, mul_zero, mul_zero]

/-- A uniform finite sum valid for every integer k, multiplied by N.
    Dividing by N=n+1 gives the requested formula without splitting cases in k. -/
def uniformScaled (N u : ℕ) (k : ℤ) : ℚ :=
  ∑ j ∈ range N,
    (Nat.choose N j:ℚ)*(u:ℚ)^j*
      (max ((N:ℤ)-(1+max (-k) 0)*j) 0 : ℤ)*
      (zchoose ((N:ℤ)+k*j+max k 0) j:ℚ)/((j:ℚ)+1)

theorem uniform_nonnegative (N u k : ℕ) :
    uniformScaled N u (k:ℤ) = (sourceA N u (k:ℤ):ℚ) := by
  unfold uniformScaled sourceA
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro j hj
  have hjN := mem_range.mp hj
  rw [max_eq_right (show -(k:ℤ) ≤ 0 by omega), max_eq_left (show 0 ≤ (k:ℤ) by omega)]
  simp only [add_zero, one_mul]
  have hmax : max ((N:ℤ)-(j:ℤ)) 0 = (N:ℤ)-j := max_eq_left (by omega)
  rw [hmax]
  have htop : (N:ℤ)+(k:ℤ)*j+k = (N:ℤ)+(k:ℤ)*(j+1) := by ring
  rw [htop]
  have h := congrArg (fun x : ℕ => (x:ℚ)) (Nat.choose_succ_right_eq N j)
  have e : ((N-j:ℕ):ℚ) = (N:ℚ)-j := by exact_mod_cast (Int.ofNat_sub (show j ≤ N by omega))
  push_cast at h ⊢
  rw [e] at h
  apply (div_eq_iff (show (j:ℚ)+1 ≠ 0 by positivity)).mpr
  calc
    _ = ((Nat.choose N j:ℚ)*((N:ℚ)-j)) * (u:ℚ)^j *
        (zchoose ((N:ℤ)+(k:ℤ)*(j+1)) j:ℚ) := by ring
    _ = _ := by rw [← h]; ring

theorem uniform_negative (N u b : ℕ) :
    uniformScaled N u (-(b:ℤ)) =
      ∑ j ∈ range N, (Nat.choose N j:ℚ)*
        (zchoose ((N:ℤ)-(b:ℤ)*j) (j+1):ℚ)*(u:ℚ)^j := by
  unfold uniformScaled
  apply sum_congr rfl
  intro j hj
  rw [neg_neg, max_eq_left (show 0 ≤ (b:ℤ) by omega), max_eq_right (show -(b:ℤ) ≤ 0 by omega)]
  have he : (N:ℤ)-(1+(b:ℤ))*j = (N:ℤ)-(b:ℤ)*j-j := by ring
  have ht : (N:ℤ)+ -(b:ℤ)*j+0 = (N:ℤ)-(b:ℤ)*j := by ring
  rw [he, ht]
  have h := zscale_clip ((N:ℤ)-(b:ℤ)*j) j
  apply (div_eq_iff (show (j:ℚ)+1 ≠ 0 by positivity)).mpr
  calc
    _ = (Nat.choose N j:ℚ)*(u:ℚ)^j*
        ((((max ((N:ℤ)-(b:ℤ)*j-j) 0)*zchoose ((N:ℤ)-(b:ℤ)*j) j):ℤ):ℚ) := by push_cast; ring
    _ = (Nat.choose N j:ℚ)*(u:ℚ)^j*
        (((((j:ℤ)+1)*zchoose ((N:ℤ)-(b:ℤ)*j) (j+1)):ℤ):ℚ) := by rw [← h]
    _ = _ := by push_cast; ring

theorem uniform_identity (m n : ℕ) (k : ℤ) (c : ℕ → ℕ) (hm : 2 ≤ m)
    (hc : DigitRule m k c) :
    ((n+1:ℕ):ℚ)*(∑ a ∈ range (m^n), c a : ℕ) = uniformScaled (n+1) (m-1) k := by
  by_cases hk : 0 ≤ k
  · have he : (k.toNat:ℤ) = k := Int.toNat_of_nonneg hk
    rw [← he] at hc ⊢
    rw [uniform_nonnegative]
    exact_mod_cast original_nonnegative_source m k.toNat n c hm hc
  · let b := (-k).toNat
    have hb : 1 ≤ b := by dsimp [b]; omega
    have he : k = -(b:ℤ) := by dsimp [b]; omega
    rw [he] at hc ⊢
    rw [uniform_negative]
    exact_mod_cast original_negative m b n c hm hb hc

end MO445534

open scoped BigOperators
open Finset
namespace MO445534

theorem first_source_rational (m n : ℕ) (k : ℤ) (c : ℕ → ℕ)
    (hm : 2 ≤ m) (hk : -1 ≤ k) (hc : DigitRule m k c) :
    ((∑ a ∈ range (m^n), c a : ℕ):ℚ) =
      (sourceA (n+1) (m-1) k:ℚ)/((n:ℚ)+1) := by
  apply (eq_div_iff (show (n:ℚ)+1 ≠ 0 by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast first_identity m n k c hm hk hc

theorem second_source_rational (m n : ℕ) (k : ℤ) (c : ℕ → ℕ)
    (hm : 2 ≤ m) (hc : DigitRule m k c) :
    ((∑ a ∈ range (m^n), c a : ℕ):ℚ) =
      (sourceA (n+1) (m-1) k:ℚ)/((n:ℚ)+1) +
      if k < -1 then
        (if n < (-k).toNat-1 then (1:ℚ) else 0) +
          ∑ l ∈ range (-k).toNat, (l:ℚ)*((sourceB (n+1) (m-1) k (l+1):ℚ)/((n:ℚ)+1))
      else 0 := by
  have h := congrArg (fun z : ℤ => (z:ℚ)) (all_integer_identity m n k c hm hc)
  push_cast at h
  have hn : (n:ℚ)+1 ≠ 0 := by positivity
  have hs : (∑ l ∈ range (-k).toNat, (l:ℚ)*((sourceB (n+1) (m-1) k (l+1):ℚ)/((n:ℚ)+1))) =
      (∑ l ∈ range (-k).toNat, (l:ℚ)*(sourceB (n+1) (m-1) k (l+1):ℚ))/((n:ℚ)+1) := by
    simp_rw [div_eq_mul_inv, ← mul_assoc]
    rw [sum_mul]
  by_cases hk : k < -1
  · rw [if_pos hk, hs]
    by_cases hj : n < (-k).toNat-1
    · rw [if_pos hj]
      simp [hk,hj] at h
      push_cast
      field_simp
      nlinarith only [h]
    · rw [if_neg hj]
      simp [hk,hj] at h
      push_cast
      field_simp
      nlinarith only [h]
  · rw [if_neg hk, add_zero]
    simp [hk] at h
    apply (eq_div_iff hn).mpr
    rw [mul_comm]
    push_cast
    exact h

theorem uniform_source_rational (m n : ℕ) (k : ℤ) (c : ℕ → ℕ)
    (hm : 2 ≤ m) (hc : DigitRule m k c) :
    ((∑ a ∈ range (m^n), c a : ℕ):ℚ) =
      uniformScaled (n+1) (m-1) k / ((n:ℚ)+1) := by
  apply (eq_div_iff (show (n:ℚ)+1 ≠ 0 by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast uniform_identity m n k c hm hc

end MO445534

/-- Both full source identities and the uniform formula. The helper definitions
    in MO445534 are definitionally identical to the reviewed statement. -/
theorem OMA.solution : type_of% @OMA.S_mo_445534.main := by
  intro m n hm k c hc
  exact ⟨fun hk => MO445534.first_source_rational m n k c hm hk hc,
    MO445534.second_source_rational m n k c hm hc,
    MO445534.uniform_source_rational m n k c hm hc⟩
