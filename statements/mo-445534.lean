import Mathlib

/-!
# The full integer-sequence identities in MathOverflow 445534

Source: https://mathoverflow.net/questions/445534
Review report: https://github.com/lefttosolve2/open-math-agents/issues/122050
The existing bounded statement and its valid finite proof cover just 30 instances.
This corrected statement retains the source's actual quantifiers, including negative k,
and includes an explicit uniform closed form. N is n+1 and u is m-1. The source a,b
sums are represented without their positive denominator N; the vanishing j=0
term is dropped by shifting the index. A binomial coefficient with negative
top index is defined to be zero, exactly as the source's Iverson-bracket convention.
The correction index l corresponds to the source index l+1; the l=0 term vanishes.
-/

open scoped BigOperators
open Finset
namespace OMA.S_mo_445534

def DigitRule (m : ℕ) (k : ℤ) (c : ℕ → ℕ) : Prop :=
  c 0 = 1 ∧ ∀ p q r : ℕ, 1 ≤ r → r < m →
    c (m ^ p * (m * q + r)) =
      ∑ h ∈ range ((p : ℤ) + k + 1).toNat, c (m ^ h * q)

def zchoose (t : ℤ) (j : ℕ) : ℤ := if t < 0 then 0 else (Nat.choose t.toNat j : ℤ)

def sourceA (N u : ℕ) (k : ℤ) : ℤ :=
  ∑ j ∈ range N, (Nat.choose N (j+1):ℤ)*zchoose ((N:ℤ)+k*(j+1)) j*(u:ℤ)^j

def sourceB (N u : ℕ) (k : ℤ) (l : ℕ) : ℤ :=
  ∑ j ∈ range N, (Nat.choose N (j+1):ℤ)*zchoose ((N:ℤ)+k*(j+1)-l) j*(u:ℤ)^(j+1)

def uniformScaled (N u : ℕ) (k : ℤ) : ℚ :=
  ∑ j ∈ range N,
    (Nat.choose N j:ℚ)*(u:ℚ)^j*
      (max ((N:ℤ)-(1+max (-k) 0)*j) 0 : ℤ)*
      (zchoose ((N:ℤ)+k*j+max k 0) j:ℚ)/((j:ℚ)+1)

theorem main :
    ∀ m n : ℕ, 2 ≤ m → ∀ k : ℤ, ∀ c : ℕ → ℕ, DigitRule m k c →
      ((-1 ≤ k → ((∑ a ∈ range (m^n), c a : ℕ):ℚ) =
          (sourceA (n+1) (m-1) k:ℚ)/((n:ℚ)+1)) ∧
      (((∑ a ∈ range (m^n), c a : ℕ):ℚ) =
          (sourceA (n+1) (m-1) k:ℚ)/((n:ℚ)+1) +
          if k < -1 then
            (if n < (-k).toNat-1 then (1:ℚ) else 0) +
              ∑ l ∈ range (-k).toNat, (l:ℚ)*((sourceB (n+1) (m-1) k (l+1):ℚ)/((n:ℚ)+1))
          else 0) ∧
      (((∑ a ∈ range (m^n), c a : ℕ):ℚ) =
          uniformScaled (n+1) (m-1) k / ((n:ℚ)+1))) := by
  sorry

end OMA.S_mo_445534
