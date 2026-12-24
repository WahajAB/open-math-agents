import OMAReductions.R_mo_506281_R2

/-!
# One large prime factor bounds all proper-divisor abundancies

Credit: @WahajAB.
The scaled-divisor argument is related to YizhiJiao's quotient bound in
the earlier mo-506281 excess certificate (blob
c01296a3fa4c911e800b1cfa8c653dc0b38c7202). Here inserting the missing
prime when it is not in the scaled image removes the parity restriction
and the bounds on the other prime factors.
-/

open Finset

theorem OMA.solution : OMA.R_mo_506281_R2.H2 := by
  intro n r pr dr h d hd ha
  obtain ⟨⟨j, ej⟩, lt⟩ := Nat.mem_properDivisors.mp hd
  have hn : n ≠ 0 := by omega
  have hj : 1 < j := by
    rw [ej] at lt
    by_contra! hle
    exact lt.not_ge (by simpa using Nat.mul_le_mul_left d hle)
  have pos := Nat.zero_lt_of_lt hj
  let T := d.divisors.image (j * ·)
  have sub : T ⊆ n.divisors := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
    apply Nat.mem_divisors.mpr
    exact ⟨by rw [ej, mul_comm d j]; exact Nat.mul_dvd_mul_left j (Nat.mem_divisors.mp hv).1, hn⟩
  have scaled : (∑ i ∈ T, i) = j*(∑ i ∈ d.divisors, i) := by
    rw [mul_sum]
    exact sum_image (mul_right_injective₀ pos.ne').injOn
  have lower : 2*n + j ≤ ∑ i ∈ T, i := by
    rw [scaled, ej]
    have e := Nat.mul_le_mul_left j (Nat.succ_le_of_lt (Nat.abundant_iff_sum_divisors.mp ha))
    calc
      _ = j*(2*d+1) := by ring
      _ ≤ _ := e
  by_cases dj : j ∣ r
  · have jr := (Nat.dvd_prime pr).mp dj
    have up := sum_le_sum_of_subset (f := fun i => i) sub
    omega
  · have nr : r ∉ T := by
      intro hr
      obtain ⟨v, _, rfl⟩ := mem_image.mp hr
      exact dj (dvd_mul_right _ _)
    have ins : insert r T ⊆ n.divisors := insert_subset (Nat.mem_divisors.mpr ⟨dr,hn⟩) sub
    have up := sum_le_sum_of_subset (f := fun i => i) ins
    rw [sum_insert nr] at up
    omega
