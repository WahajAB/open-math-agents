import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H2_R9
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Conv

/-! # Finite colouring obstruction for `Green14.W_3_15.R2.H2.R2.H2.R9.H2.R9.H3`

The saturation, probe and compact decision-tree checker below are adapted from
the merged sibling proof for `Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H4`
(open-math-agents blob 3d4147ccf35c390d1d0d1b56dff9e84995ba0cd6). The explicit
decision tree and its code tables were recomputed for this branch.
-/

namespace OMA.W315R2H2R2H2R9H2R9H3

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change Bit (a ^^^ b) i ↔ _
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

def force3Fast (d r : Nat) : Nat :=
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land r1 r2) (Nat.shiftLeft (Nat.land r r2) d))
    (Nat.shiftLeft (Nat.land r r1) (Nat.mul 2 d))

lemma force3Fast_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 108)
    (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) := by
  intro x hx hh
  change Bit (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r (2 * d)))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r (2 * d))) d))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (512 * j + x) at hh
  have no3 (a : Nat) (hb : a + 2 * d < N) (h0 : c a = true) (h1 : c (a + d) = true) (h2 : c (a + 2 * d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := rawR_at hN hj hx (by omega) hm h1
      obtain ⟨hx2, br2⟩ := rawR_at hN hj hx (by omega) hm h2
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x hx2 hc c1 c2)
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx2, br2⟩ := rawR_at hN hj (by omega) (by omega) hm b2
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        have hc' : c (x - d + d) = true := by rwa [show x - d + d = x by omega]
        exact False.elim (no3 (x - d) hx2 c0 hc' c2)
  · obtain ⟨hdx2, h2⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := rawR_at hN hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      have hc' : c (x - 2 * d + 2 * d) = true := by rwa [show x - 2 * d + 2 * d = x by omega]
      exact False.elim (no3 (x - 2 * d) (by omega) c0 c1 hc')

def Need (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∃ t < n, c (a + t * d) = true

def Run (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∀ t < n, c (a + t * d) = false

lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

lemma run_join {N : Nat} (hN : N ≤ 218) {c j g d p q m1 m2}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hm2 : Masked N g m2)
    (h1 : Run N c j d p m1) (h2 : Run N c j d q m2) :
    Run N c j d (p + q) (Nat.land m1 (Nat.shiftRight m2 (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := rawR_at hN hj ha hpd hm2 b2
  obtain ⟨hb1, hf1⟩ := h1 a ha b1
  obtain ⟨hb2, hf2⟩ := h2 (a + p * d) ha2 bm2
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  intro t ht
  by_cases htp : t < p
  · exact hf1 t htp
  · have hq' := hf2 (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq] at hq'

lemma st15_need {N : Nat} (hN : N ≤ 218) {c j g d} (hj : j < 2 ^ g) (hn : ¬ Goal N c)
    (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (14 * d) (tiles g (low N))) := by
  intro a ha h
  obtain ⟨hbound, _⟩ := shR1_at hN hj ha (by omega) (masked_M N g hN) h
  refine ⟨hbound, ?_⟩
  by_contra! hall
  apply hn
  refine ⟨false, a, d, hd, hbound, ?_⟩
  intro t _
  have hne := hall t.val t.isLt
  cases hc : c (a + t.val * d) with
  | false => rfl
  | true => exact False.elim (hne hc)

lemma need_or {N c j d n m1 m2} (h1 : Need N c j d n m1) (h2 : Need N c j d n m2) :
    Need N c j d n (Nat.lor m1 m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

lemma need_left1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := rawR_at hN hj ha hpd hmr b2
  obtain ⟨_, hfr⟩ := hr (a + p * d) ha2 br
  have hle : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega, ?_⟩
  by_cases htp : t < p
  · exact ⟨t, htp, hct⟩
  · have hf := hfr (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rw [heq, hct] at hf
    exact Bool.noConfusion hf

lemma need_right1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro a ha h
  obtain ⟨hpa, hsr⟩ := shL1_at hN hj ha hpd (masked_and_left hmst) h
  obtain ⟨bst, br⟩ := bit_and.mp hsr
  obtain ⟨hb, t, ht, hct⟩ := hs (a - p * d) (by omega) bst
  obtain ⟨_, hfr⟩ := hr (a - p * d) (by omega) br
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum] at hb; omega, ?_⟩
  by_cases htp : t < p
  · have hf := hfr t htp
    rw [hct] at hf
    exact Bool.noConfusion hf
  · refine ⟨t - p, by omega, ?_⟩
    have heq : a + (t - p) * d = a - p * d + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq]

lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (Nat.shiftRight b d)) (Nat.shiftRight b (2 * d)))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (Nat.shiftRight b (2 * d)))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (Nat.shiftRight b d)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := rawR_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := rawR_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · have hc' : c (x - 2 * d + 2 * d) = true := by simpa using hct
      rwa [show x - 2 * d + 2 * d = x by omega] at hc'

def force15 (M d b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d14 := Nat.mul 14 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d14 M
  let st8 := Nat.land st15 (Nat.shiftRight b7 d8)
  let st7 := shL1 M d8 (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 d4))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land st3 b) (Nat.shiftRight b d2))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (Nat.shiftRight b d)))
  Nat.lor f2 f3

lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b (2 * d))
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b7 := Nat.land b4 (Nat.shiftRight b3 (4 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st15 := shR1 M (14 * d) M
  let st8 := Nat.land st15 (Nat.shiftRight b7 (8 * d))
  let st7 := shL1 M (8 * d) (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 (4 * d)))
  let st3 := shL1 M (4 * d) (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hmb7 : Masked N g b7 := masked_and_left hmb4
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have hm15 : Masked N g st15 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 :=
    need_left1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hmb7 h15 hr7
  have hm8 : Masked N g st8 := masked_and_left hm15
  have h7 : Need N c j d 7 st7 :=
    need_right1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hm15 h15 hr8
  have hm7 : Masked N g st7 := masked_shL1 hN
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4))
    (need_left1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left hm8) (masked_shL1 hN)) (masked_and_left hm7)
  have h3 : Need N c j d 3 st3 :=
    need_right1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hm7 h7 hr4
  have hm3 : Masked N g st3 := masked_shL1 hN
  have h2 : Need N c j d 2 st2 := need_or
    (need_left1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) hm3 hmb h3 fb)

def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

lemma gatherAcc_ok {N c b j n acc f} (hacc : Fact N c b j acc)
    (h : ∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) :
    Fact N c b j (gatherAcc f n acc) := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    exact ih (fact_or hacc (h (n + 1) (by omega) (by omega))) (fun d hd hb => h d hd (by omega))

abbrev State := Nat × Nat
def Valid (N : Nat) (c : Nat → Bool) (j : Nat) (s : State) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2

def ValidM (N : Nat) (c : Nat → Bool) (g j : Nat) (s : State) : Prop :=
  Valid N c j s ∧ Masked N g s.1 ∧ Masked N g s.2

def step (M : Nat) (s : State) : State :=
  let b1 := gatherAcc (fun d => force3Fast d s.1) 108 s.2
  let b := Nat.land b1 M
  let r1 := gatherAcc (fun d => force15 M d b) 15 s.1
  (Nat.land r1 M, b)

lemma step_sound {N : Nat} (hN : N ≤ 218) {c j g s}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hs : ValidM N c g j s) :
    ValidM N c g j (step (tiles g (low N)) s) := by
  unfold step
  dsimp only
  have fb1 : Fact N c false j (gatherAcc (fun d => force3Fast d s.1) 108 s.2) :=
    gatherAcc_ok hs.1.2 (fun d hd hb => force3Fast_sound hN hj hn hd hb hs.2.1 hs.1.1)
  have fb : Fact N c false j (Nat.land _ (tiles g (low N))) := fact_and_left fb1
  have fr : Fact N c true j
      (Nat.land (gatherAcc (fun d => force15 (tiles g (low N)) d _) 15 s.1) (tiles g (low N))) :=
    fact_and_left (gatherAcc_ok hs.1.1 (fun d hd hb => force15_sound hN hj hn hd hb (masked_and_M hN) fb))
  exact ⟨⟨fr, fb⟩, masked_and_M hN, masked_and_M hN⟩

def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    let s' := step M s
    match Nat.beq s'.1 s.1 with
    | true => s'
    | false => advance M n s'

lemma advance_sound {N : Nat} (hN : N ≤ 218) {c j g}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (n : Nat) (s : State)
    (hs : ValidM N c g j s) : ValidM N c g j (advance (tiles g (low N)) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    unfold advance
    dsimp only
    have hs' := step_sound hN hj hn hs
    cases Nat.beq (step (tiles g (low N)) s).1 s.1
    · exact ih _ hs'
    · exact hs'

def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

lemma diffuse_shift_eq (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, one_mul]


private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))


private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h


private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz


private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 216)) s
    Masked 216 g pm ∧
    ((∃ p < 216, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 216) (g := g) (by decide) s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 216, AtBit j (pickMask g (tiles g (low 216)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx218 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx218 hp hbx hbp
  · right
    intro x hx hbx
    have hx218 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact hex ⟨x, hx218, hbx⟩

private lemma one_lt_512 : (1 : Nat) < 2 ^ 512 := Nat.one_lt_two_pow (by decide)

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 512 size))
  Nat.beq (Nat.land (diffuse 9 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 512 n))) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 512 * j < 512 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_512 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := (diffuse_bit 9 _ _).mp (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))


lemma join_left512 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 512 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 512 * j + x < 512 * n; omega : 512 * j + x < Nat.mul 512 n)).mp hb)

lemma join_right512 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 512 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 512 * n ≤ 512 * (n + j) + x; omega : Nat.mul 512 n ≤ 512 * (n + j) + x)).mp hb
  change Bit d (512 * (n + j) + x - 512 * n) at he
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 512 sz) a (Nat.land b (low (Nat.mul 512 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 512 * j + x < 512 * sz; omega)).mp h)
  · have he := (join_hi (by change 512 * sz ≤ 512 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 512 sz))) (512 * j + x - 512 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 512 * j + x - 512 * sz < 512 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 512 * j + x - 512 * sz = 512 * (j - sz) + x by omega] at hb1
    exact hb (j - sz) x (lt_of_lt_of_le hj1 hsz) hlo hhi hb1

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

def ceilLog2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, sz =>
    match Nat.ble sz 1 with
    | true => 0
    | false => Nat.add 1 (ceilLog2 k (Nat.shiftRight (Nat.add sz 1) 1))

def compact : Nat → Nat → State → Block
  | _, 0, _ => ⟨0, 0, 0, 0⟩
  | 0, _ + 1, s =>
    let rj := Nat.land s.1 (low 216)
    let bj := Nat.land s.2 (low 216)
    match Nat.beq (Nat.land rj bj) 0 with
    | false => ⟨0, 0, 0, 0⟩
    | true => ⟨1, rj, bj, 0⟩
  | g + 1, sz + 1, s =>
    let n := sz + 1
    let half := Nat.shiftLeft 1 g
    match Nat.ble n half with
    | true => compact g n s
    | false =>
      let cut := Nat.shiftLeft 512 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, 0⟩

lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 216 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 216 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 216 ≤ 218 := by decide
  intro g
  induction g with
  | zero =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      have hj0 : j = 0 := by omega
      subst hj0
      unfold compact
      dsimp only
      let rj := Nat.land s.1 (low 216)
      let bj := Nat.land s.2 (low 216)
      have hvr : Fact 216 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 216 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 216)) (Nat.land s.2 (low 216))) 0
      · exfalso
        have hne : Nat.land rj bj ≠ 0 := fun hz => by
          change Nat.beq (Nat.land rj bj) 0 = false at hcl
          rw [hz] at hcl
          exact Bool.noConfusion hcl
        have hex : ∃ x, Bit (Nat.land rj bj) x := by
          by_contra! hall
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [Nat.zero_testBit]
          cases hk : (Nat.land rj bj).testBit k
          · rfl
          · exact False.elim (hall k hk)
        obtain ⟨x, hxb⟩ := hex
        obtain ⟨hrx, hbx⟩ := bit_and.mp hxb
        have hx218 : x < 216 := bit_low.mp (bit_and.mp hrx).2
        have hrx0 : AtBit 0 rj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        have hbx0 : AtBit 0 bj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        exact Bool.noConfusion ((hvr x hx218 hrx0).symm.trans (hvb x hx218 hbx0))
      · dsimp only
        exact ⟨0, Nat.zero_lt_succ 0, hvr, hvb⟩
  | succ g ih =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      unfold compact
      dsimp only
      cases hle : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g)
      · dsimp only
        have hgt : 2 ^ g < sz' + 1 := by
          by_contra! hh
          have hb : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g) = true :=
            Nat.ble_eq_true_of_le (by rwa [diffuse_shift_eq])
          rw [hb] at hle
          exact Bool.noConfusion hle
        by_cases hjh : j < 2 ^ g
        · obtain ⟨j', hj', hv'⟩ := ih (Nat.shiftLeft 1 g) j
            (Nat.land s.1 (low (Nat.shiftLeft 512 g)), Nat.land s.2 (low (Nat.shiftLeft 512 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left512 hN hj' hv'.1, join_left512 hN hj' hv'.2⟩
        · let j2 := j - 2 ^ g
          have hj2 : j2 < Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) := by
            rw [diffuse_shift_eq]
            change j - 2 ^ g < sz' + 1 - 2 ^ g
            omega
          have hsub_le : Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) ≤ 2 ^ g := by
            rw [diffuse_shift_eq]
            change sz' + 1 - 2 ^ g ≤ 2 ^ g
            rw [Nat.pow_succ] at hsz
            omega
          have hv2 : Valid 216 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right512 hv'.1, join_right512 hv'.2⟩
      · dsimp only
        have hn : sz' + 1 ≤ 2 ^ g := by
          have := Nat.le_of_ble_eq_true hle
          rwa [diffuse_shift_eq] at this
        exact ih (sz' + 1) j s hjsz hn hs

def probeClose (r2 : Nat) : Nat → Nat → Nat → Nat → State → Bool
  | 0, g, sz, rStep, s =>
    let M := tiles g (low 216)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 216)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 12 f.size
      let Mf := tiles gf (low 216)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 216 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 216 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 216 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 216 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 216)) rStep s
    have hs1 : ValidM 216 c g j s1 := advance_sound hN hjg hn rStep s hs
    obtain ⟨jf, hjf, hvf⟩ := compact_cover g sz j s1 hjsz hsz hs1.1
    let f := compact g sz s1
    change jf < f.size at hjf
    unfold probeClose at h
    dsimp only at h
    cases hz : Nat.beq f.size 0
    · rw [hz] at h
      let gf := ceilLog2 12 f.size
      cases hle_b : Nat.ble f.size (Nat.shiftLeft 1 gf)
      · rw [hle_b] at h; exact Bool.noConfusion h
      · rw [hle_b] at h
        have hfsz : f.size ≤ 2 ^ gf := by
          have := Nat.le_of_ble_eq_true hle_b
          rwa [diffuse_shift_eq] at this
        let Mf := tiles gf (low 216)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 216 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickMask_spec (g := gf) (j := jf) (lt_of_lt_of_le hjf hfsz) sf
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        have hmL : Masked 216 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 216 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 216 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 216 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 216 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 216 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
          exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
    · have hf0 : f.size = 0 := Nat.eq_of_beq_eq_true hz
      change jf < f.size at hjf
      omega

def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

def decChPt (palCh c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 3))) 255, 4)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 4 (Nat.land (Nat.shiftRight c 2) 15)))) 255, 6)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 20 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
      | false =>
        match Nat.beq (Nat.land (Nat.shiftRight c 2) 1) 0 with
        | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 52 (Nat.land (Nat.shiftRight c 3) 63)))) 255, 9)
        | false => (Nat.land (Nat.shiftRight c 3) 255, 11)

def decNcPt (palNc c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 15))) 255, 6)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 16 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 48 (Nat.land (Nat.shiftRight c 2) 63)))) 255, 8)
      | false => (Nat.land (Nat.shiftRight c 2) 255, 10)

def collect4 (palCh palNc : Nat) : Nat → Nat → State → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true =>
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      let bit := Nat.shiftLeft 1 ps.1
      let r := collect4 palCh palNc h (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 bit)
      ⟨Nat.add 1 r.size, joinBits 512 (Nat.lor s.1 bit) r.red, joinBits 512 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 512 (Nat.lor s.1 bit) s.1, joinBits 512 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (512 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 216 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 216 c j (z.red, z.blue) := by
  have hN : 216 ≤ 218 := by decide
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    unfold collect4
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · cases hb1 : Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0
      · dsimp only
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        cases hb2 : Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0
        · -- RIGHT_LEAF
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right512 hs.1, join_right512 (set_color hs.2 hp)⟩
        · -- BOTH_INT
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right512 hv.1, join_right512 hv.2⟩
      · -- CHERRY
        dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left512 (n := 1) hN h0 (set_color hs.1 hp),
            join_left512 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right512 (n := 1) hs.1,
            join_right512 (n := 1) (set_color hs.2 hp)⟩
    · -- LEFT_LEAF
      dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left512 (n := 1) hN h0 (set_color hs.1 hp),
          join_left512 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right512 (n := 1) hv.1,
          join_right512 (n := 1) hv.2⟩

def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 216 c → Valid 216 c 0 s → False

def reject0 (d r1 r2 : Nat) (s : State) : Bool :=
  let M := tiles 0 (low 216)
  probeClose r2 d 0 1 r1 (Nat.land s.1 M, Nat.land s.2 M)

lemma of_leaf0 {d r1 r2 : Nat} {s : State} (h : reject0 d r1 r2 s = true) : Impossible s := by
  intro c hn hs
  have hN : 216 ≤ 218 := by decide
  have hvm : ValidM 216 c 0 0 (Nat.land s.1 (tiles 0 (low 216)), Nat.land s.2 (tiles 0 (low 216))) :=
    ⟨⟨fact_and_left hs.1, fact_and_left hs.2⟩, masked_and_M hN, masked_and_M hN⟩
  exact probeClose_false hn r2 d 0 1 r1 0 _ (by decide) (by decide) hvm h

def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 216)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
    (h : reject4 palCh palNc d g r1 r2 height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 216 ≤ 218 := by decide
  obtain ⟨j, hj, hv⟩ := collect4_cover (palCh := palCh) (palNc := palNc) height code s hs
  unfold reject4 at h
  dsimp only at h
  cases hsz : Nat.ble (collect4 palCh palNc height code s).size (Nat.shiftLeft 1 g)
  · rw [hsz] at h; exact Bool.noConfusion h
  · rw [hsz] at h
    have hle : (collect4 palCh palNc height code s).size ≤ 2 ^ g := by
      have := Nat.le_of_ble_eq_true hsz
      rwa [diffuse_shift_eq] at this
    have hvm : ValidM 216 c g j
        (Nat.land (collect4 palCh palNc height code s).red (tiles g (low 216)),
         Nat.land (collect4 palCh palNc height code s).blue (tiles g (low 216))) :=
      ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M hN, masked_and_M hN⟩
    exact probeClose_false hn r2 d g _ r1 j _ hj hle hvm h

lemma splitAt (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩



def initR : Nat := 0x2000100200000000000000000000000
def initB : Nat := 0x80220240000000000000000000000000

def palCh0 : Nat := 0x233031a727acb3a9a52a332d392ba6ad32343848a036ab9d4d2f2ea4a35c3e9ca8a29f9e357aa1993a974345373d3f84989340929a3c8e819442658b8d44807b748985906d8f784991473b56888c59867d5e516c63504a9b834c7c72536f62967677604b6a5b555f4e5a875458467e644f82676e
def palNc0 : Nat := 0x23a63eb639a94da72d384827b3ad43ac2e7a2aa3a8369d349c9e3a3f45992b2f378497a19fa432a2ab92a03d93403c359a989480448e658985784281564c598b9074916d8d7b88495e8c7c5086766c51634760624e4a547d6a723b6f555b534b835a8f584f776496467e87825f9b676e

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 5 3 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 5 3 height code st = true) : Impossible st :=
  of_check4 h

private lemma not_goal216 {c : Nat → Bool}
    (noRed : ∀ a d : Nat, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true)
    (noBlue : ∀ a d : Nat, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) :
    ¬ Goal 216 c := by
  rintro ⟨b, a, d, hd, hlt, hall⟩
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd hlt (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd hlt (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))

private lemma closed_to_case (hclosed : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H2_R9.H3 := by
  intro c h102 h113 h104 h117 h105 h93 h127 h121 noRed noBlue
  apply hclosed c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 93 ∨ i.val = 104 ∨ i.val = 121 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl
    · exact h93
    · exact h104
    · exact h121
  · intro x hx hbx
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 105 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 127 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h105
    · exact h113
    · exact h117
    · exact h127


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p0 : Impossible (0x12018100200000000000000000000000, 0x80220240000000000000000000000000) :=
  (s 90 (k 5 8 14 0x186b173bed5abbad0e06c1526726cd5d73026cb89b74c574fafef37ca6d34d74a0ec32998c06b9304e8d69ca60ef3742d394953a18131c870ea0ecb60e17c53853664b786c17c5a9c0d0b81a6a2ce962854ee9ee60f636ebdd15385e283d9304ee4a9c53a1824122cee8a9c198549538bd1a8e1616cb54a16f926dca42b6c98a1c1e538973dd4f3d4ea458b9a2ecb6b933e0e06b4d96aa5ef31c8d83e8d863cce6b9e95c7b98db1a3403439ef3d1e294c0392cd8e519c1c59ea51bd3214d9edf49b2f768f3250e50d81ad38cd2fd3bed5260654ebbab5cebc2e174e6af7c2c0f6b25a04ee9993 (by decide +kernel)) (k 5 8 14 0x5b5cc398dbadc6c649bf94c96eb3adb377dad9fb9c0a37184dc175e8b359abae74d9c175a162ced656ebb5ba9e7acda685f4212e353aa85e3582db7eb90e94685c261365ca586cd6a384dd05e35b4dc6ee953aad718d41685b136c992e9546816a1675cf3b2e9f1f393b16ea916396396ca162dd89cde4b698a2162deeb6ce053bcd1cb9735992e9b4d1cd96e71a99bb442ceb81ad779bbce896ddee93ad0b7c957ecc1eeba1ba87783d268bc9b65e6975cd6f4e1626d97338f31ce975e61e9aa6d4c66a61470b0785518f3d1ba42f06681cc1d46234c6f563951d16e90bc6b89b134eb31cd6c3 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p1 : Impossible (0x2018100220000000000000000000000, 0x90220240000000000000000000000000) :=
  (s 95 (k 5 7 12 0x2d406b1f69cbee97983b2996577462e0b5cdd1b265d16036e6f0fd205fd2f5dd38db37a2d666e465a56e30cb4dadad368980d527c301b35734a73d665d1785fa77297b8eeb86d7187917c4bd332e1694d2acc69177ac46f333af06236d205dc775d724a65d0b4816cf3d66c5be613f5a375cc15518675853 (by decide +kernel)) (s 90 (k 5 7 12 0x18b48f677485767e2626f1eacd730389bd5dd301bd7a240988d0dbc4c46a57da21d961b78bf5f74c36a5006f564b6cbd1a6d5cfbd39c36e16634dbe8c6ec1f4b4a644f2b35ba2e9e9a6e095a79592d22f69d2f0b35bcc0da8df0b89b95826e9d8d7245f0f3acc9ce772edc89fa4b373dc06b9e9385a573949b74ec1d2e6d878b672f86647c482d72db3634e6e932237c494ddef632264754b32e93999ed0b (by decide +kernel)) (s 125 (k 5 8 12 0x312e7f5e6bb599eb2e1b5bb91725a2f4dd6ecc57e88bd8d327a394c17e6756824cdeeb65837af251b3ac89af32af1bbdb3637d385c93d1b84e58df71244ec70cd53f4b358645cd682daa724fa46667bf4c3725ebb374bf335c49136cf3759a44df9f2678f446649b74a37826e995afccd5c72cdb3779f7c4cba2cab21c8d1da437af6a8ded7ae3326e959a8ce8b0bdab4d322334db059f3b59af29367d5865769d77355b9d5f3c4cf60f6f71568cf11da679d15783c2c89a73 (by decide +kernel)) (k 5 8 13 0x24d8ddc8def8bd316690dcf13a612ede9b001bc597e8e86f13430ba78986efb539e260809daadf6a3dd76293b50e6959562a3dd76293e4c7315b5c0d80dfa684c2b0cbd760f59136ca0d21c588d21a097763f59a8ded3c5c4de3c6f62a17bd12ef89ea58ee358f71f4dabb723629b298f6dd844e6b24d80a01ac799f95f26591c9ad66810b3a2996ba6dda787daad2f215dd764c72395aa5dfa768fdcc6e16439a6e9dcb17a5bd391a537e8b4ca8c79d193b2db214b067fa5e9ea49325dd844d8649dbde9a961cd709f4db7664de7cc943969fa4e139bccbd9b035ce658a873ba5a6b942fb5350961dd381acd964de2b34edcf9babd1176cbde15e6b32f66eb0468a9561ce1375ae70b0196b4fd2b78ae579aee9f56eb0731af4eef84bd0cbb2e8b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p2 : Impossible (0x2000002018100200000000000000000000000, 0x90220240020000000000000000000000) :=
  (s 68 (k 5 8 12 0x45a21a7aee99ae5573f37dd315b9e92dcae6b959bd85d321ae428e9e2f2bee5c9cde8925e3e6fca774c2b41b07f6d25f26a45cb9de999674c1b6bcd80e4e5556d939a5cee6b31a2e93032cbd45a99e158bda8d734eb6bb3e29af47a911bc504556a15b8d06a118f5ca13125599745acd42364ab33e4619f1b2783ccb0cc1e1545dd87598c89ba8d39637127da9cb9b8dcc5eecc776a97b57fa61abdd398fb84b52c692e1dff7089deecab71ae37b99171daf4d3b89473e4e54ab9ce9d935b658f7a6dcd0b (by decide +kernel)) (s 61 (k 5 8 13 0x1090a9ae471ce8e15ebca99e6b848511e12639a74b480568c4762b65b9cbd35e2446e95efdcbd180d16f444b2384bd68b89f04e8ba5def2f04cd62b6534f4f8b0ac4699e197a6c046b1f46197af6588d33d41258774cc794d954028d4d6cae404c92c34bc9a57c262bb015c3db0d93cdf77be2ec35a935a3e2c2b451adcc278fbbd8568b8ded3a3027a463426d991ede8846c121384adeb366f4ae12428b4499f232ad1446d1f830b75b892aff69501382cc75fdafec284fe0a19deef36af7b7ed2ec1493ea961d338e6e358fc96174e1f1615913 (by decide +kernel)) (s 54 (k 5 8 13 0x12ab9fbaf37b8d61866732b74e6b84cd76190e26e3789ab7aa63982e1655ba66be956d83cdfc5b97a3d4b658fe1c85ce141516d994adfc74591e334268ae725bae6545b664655913b4aadbdc63b7572f4ade6451beb0b39b8fba5a9cbdd956e973ddff2f9555aece6b6e7335db92646dd7d66f36eb9a66b65da69174e66cc93a38e685d8d0a25e6368f4a72e522b44d5bb8a3c5556a1783c2cd3e412eb9d59eb26bb2d115b9d61ef9719b369ae704cdf85b1705da9b79bd80d663 (by decide +kernel)) (s 47 (k 5 8 13 0x21373f7a15e2ec6f1e37aa64156eb6135b719d9321a4e5e8f72e36e76099bdd2f4f8f4275941b73b21dadcedca13d1ae78a6f56f59c63b33aca615c265486836cbdbe8a71e17a13c4b2d1fc5f183bb424aaadb27349ae13099a774ee762b64ab74f2998c730963eb98e746b9155a310678ae9ab31ccde15c3375bb35c99f83a2c32dc7ae2e19ae1f590a416690acc62aadc556fd4cd6ece4644ed365f1b891cd7575c2e36b1fecadab9b82ef7663b3516eeb87c2ce6d2dbddc1655c6d76f37924e9a8e9b21b20f62de9b73b9eb713baadd3af355badcd2c3b271cd0b (by decide +kernel)) (k 5 8 11 0x226b523baade3c6b01ac78ef0444c170fc4a5ee790b933e8b2265592c12ad6efa963c73426a352f55a1dc9383c2c76df6a21282cab42d96ef7ce0fdf2acd96d944bad76be559aa408a9e2eeb1dd90d06d92df04ab871af69b4ddcab35cdb96d35cec374153e4dd75180d7a76ae7a2dcf0d168a46e786d4da6950f99edfac89a2a2e0d8a6b962d56c1fc5c0f7307fac958fba7a735857db7bbc1f6af5f482bcdb478d6e715d2332d6d65736acdcb3565eef45e1663 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p3 : Impossible (0x2018100200000100000000000000000, 0x2000090220240020000000000000000000000) :=
  (s 152 (k 5 8 13 0x6375d2bd2d3709c0dd3f5c258e6a658666fba237c52b24cde4961dd2d3703f4c1dd2c351d16abd9fee9df18e5a4dbae2b34cdee9759d056eb74a71e50c6b24ea371a84a73129cc6624ab519f4d370799b6678933ce98f956aa3b59ad79f66cbade8b0784b0ceb5678fdeb36d3eb59ab526a57eb61dd6859ab122e144df6e358ae0ccb24fa70fa95cdb0ceb3194dcbdd7e8cf0c99e8cd4bf2479cd723 (by decide +kernel)) (s 159 (k 5 8 12 0x10963debc24098b72b32d7253ae3513fba0d63e1265dd379ba4d6af329a53579d53f4a17463d6fce066a9df18e7ae4cfa18d65376fa18a7384d5795a8c21e2714278a334e667bc52b151b85a3370d35b2c78b6dd24bb8965ba2cab84dd7c6098b84af732d06a0d327743af19a17caf5f0f83c96552b62cbd158bbb17235cd64ad5d2b0313d332e2686dc3f98f5f067598de6dd0241335b172a3df9263749cabd2f35cc1293cac12ea61f367137eb5caf7d491149e573599723 (by decide +kernel)) (s 166 (k 5 8 12 0x6e76fa049a1bcea6ede8df89f9a0db8d47f489f47fefe9a3a5379f53156a703d485501ca0da190d56b9fa9e4bd5934a05649a1c0c6be5e5b08346ffe69cdd688a690c568f4e667bc7138346ee0326545956ebc374f841dbaeed3573e49be5b73ff5b64d08ea94e09e3319b75ef6d10d5d60962c4b42c326ad95cd8b0d699fea92b8c4af36e1f8371b11970b79b9259ba330b25b0932d736c47598d53ccd4e33248d64924b0e89b6dba16ec356f32e12c5a937566ec42a45dd5694595aa66b32dc723 (by decide +kernel)) (s 100 (k 5 7 12 0x635d62bf14d7778266f62dd54bf290fdcf5a71e5e69be0e497e3445b76f2aa4df2e39accb95a67ca893abadd6acc66cb2eb9365b7516e3932f0998d566ecc8b649a263356f01b75ea72f32d498e60ecc62f2c6c986b6eb4f9245e69d72b32dc6c3 (by decide +kernel)) (k 5 8 13 0xe4cded36d3f09b54be16e0ee9e137a40da6f37f4d9cabacb93af33c66ab6c566812ec2bb4bf74a3d6e384b1de9b963bf341b4702f8e978922ef5ef769b69f7a11ac329bca84c5f6d37d9bf3818666f5cdf30bdd3838666f7a6eb397a6c351d17695cd0f72478137e9dd28df18a30ac6b6cce579e26c3f0871b739a5d084a618958655b963315b6f7b459dd7c6eb6212d0b5c857c0aac5e598941bc588dce60b26b4dc68358b0c98df26e70cc0f2f31a637c9b9e68f4df244619964ac7990d60ef4619d663 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p4 : Impossible (0x2018100200000000000000000000000, 0x2000090220240020000100000000000000000) :=
  (s 152 (s 61 (k 5 7 14 0xab56f0beeb8e6eb24cde49aefa32a69864919b840a254d6334c987748194d63e0f09b3997659add775bad474594dc63add67417f6686359a65be01cd016f74c66b176984e0c2ccb5dac7f4e1f8319a15e097367598de6bae5f35758267997cd2dec5c0d4640d24d45c2d5a4af2f71a6c22f3599723 (by decide +kernel)) (s 54 (k 5 8 16 0x193524c67a3742e268d713428631516d7df7c877629bee965b84fa7a9cad1eecc570f1e783e99cd43cc1d7a91befba471242cd4c654e926c24ad6a962c96e0f336cccd468d70f33ce8c773612ecccf91cada98e2699f659264639bb583d919c9323d26ea579a4599a8b7fa43cc48c2c568b667e4c3389e6e6781c2d9649fa7b791925d9828bd4a9e6956e03ac2709b26f91a54dae0cc785f2926cbf44e54a9e56ab78b89b447576667c8c4772a6a638394d43c689263b2c93231cddaadf134cbb3c6a7698c3249d43d6f32d1992647a4c32ec9bee965f1522eb366bfa65485c3c2875b335e7094bca6a54deeb74e060b4799ef7b33482e69ad0b32d170ec35676b3ded60767c85bda6fd6c2eb (by decide +kernel)) (k 5 8 11 0x7492d0aee9a2d8b74fd739b533b1e15e6bba5acdf74fac59cacdf746cbf71a43e130de46c4e736a54ed54f74e79b4d69b84da6cf384f668765ae47235a10539ccd48e06b5c24d30334a8f528b48eaba30ac6b89ab7c4dbdc551c7e6d368b55a3bfeaf1b7abc731ad0bbda6981e90b75db890af835cc7598d874b689733015a225b87e0d0f05d2c89fa7a90b57bd13a3f2b69a33f058661b6cf910de8b0e2e69accb (by decide +kernel)))) (s 61 (s 159 (k 5 7 10 0x78d0222c9caf04997e3e0d4248dcbd1d660f83b67dbd106d427c355ab7fb7a242224cf2ae4644d06c01aacd131fe9cbd72f4ccb91d0d52b5d156b993452a62366812d971a2f0cc9c260f22774f36ad7ace1747c27b89b5ce147ae0b62d1375d946bd345f2a5795b6556a563535f2a2489bd332d73b7e1f87acfa7d9c16ab74e359d663 (by decide +kernel)) (k 5 8 12 0x3720a64c16ae6f06a57238cfdd235bb71e0560b77347cd6edc97b89866ec7bf72552af590f4b6bacf17b9c5387998c1682ddae1666ce447773b8529d8f3a1f2aade519dd670b0db4047773b4db8795f335dba57a01586dd2ca7729acdcec73244a7b54329f2dc6fb9a233857a484f46191c9d7a94afb55923e6dfe41300ae0619b2e8b6cd121067a95ece89e2c2be1d670fa3d2806c17cbc7b9c2b31d663be11074c61f45a5224cf2be0b0ce305639f2b6529e317338c2b91913 (by decide +kernel))) (k 5 8 12 0x81b0932fa6917caeec9bdc6d6dcaf35dd38182d05b03d382d21b9e0b68635b668e4b47b92dc21935664b5d3a7b9bf5e68c5e564b4c990cc6997d392997ba31703e18666be8bafc9e490d526c45fae072ba7b2facd366c4ace6bd49d5acd63cd17869eebb29d6c464cc6d963ccbc1f957be5e6586752b3489aa4c665cd723ecdd033745ee0b75e56f347699689226540c66dd226d2d0e665fd7358266f849d664d0b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p5 : Impossible (0x2050100220000000000000000000000, 0x80228240000000000000000000000000) :=
  (s 99 (k 5 8 12 0x4cdd3c06f5f9582784cdbbfc8c79b29576223acd2a30eade980d4e365dbd37c650db4d8f30daab552e37669c7a7659cd157ef794e7a5c4db389d2cc64b716d17ead06a0d23f50e6fc9a268be5ebcd06b336e7437a896cb7ae092bcd30545b0dd9913ecb8d62e2b64beafd23c15b27f5631bec8ad93fab1ddf65c6b1715b25f578fbecb8d62e0b25f5645b5499fd5b9a6d2be8b6b548f633dc7e4844dd68f321829a95f033492fcd334fd23ce8b0485703e8899bb39ae17cbc022e0a3cfb2e793139dd3 (by decide +kernel)) (k 5 8 11 0x19553698390db4fd97c389ad5c286962e46fcc16e75b721b64c14e990c542bc802f149addfaf73f2b15e38f32da47125e54b8539eb595e8f1c6eadfa359b85e73c7b4d8f35da4bdc2e1a27871373eb6b17ebf4624ecbc56ef7372af395d87a344fab3781b291f16df6eb943cafdd9763227a5ce5ebd94e4568b9ae726b37bf2c9c2669ed61b41345eb95cd6a9a6653d3f561913f4ede878ed7a5332bcc695e634af61a140dc6edfeb35d16eced38cd1d2f7e66a9b4b9d2b2aeb6f37b0958ced6b91d017a335661b705a2f65b5ced2212a291386fb5cedd2ea472f2b9dba705cae44f6f61e9663 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p6 : Impossible (0x2050100200008000000000000000000, 0x80228240020000000000000000000000) :=
  (s 145 (k 5 7 10 0x21aaddcfd13b5cf0a600262b65cded2a5f2f61a344b77d044f4b1da9472c4c1eb9b1593d163b5734df55e269179afac96c4d3aaa6c3c1a0dbdc63f9cbd1b9a4daffdad43ea9813e198c94dbc912db291a44de988d11a67226c3ac932c7ae5fa70e639adeb (by decide +kernel)) (s 152 (k 5 7 14 0x9da45c26ce4b361590772f3a1cfce473e94c66ae72b466343348bd1d0b5cea7ef22fa5c8d6b6ce94cda27b20f2618c5548b93390266935724cfd98b2c7cb07e909739ae4e679c8e8b55a27fa6cfd2c39dac6d2e1b182d309ab366b8264b44943158525fd93e543f0b31b85d1bc9644f072915aedc086731af5cd7ca35eb23126c3b6b32ab5778e216b9b (by decide +kernel)) (s 159 (k 5 7 11 0x7a499e9265d7d133785342ed2ade6f1269d95cfdaea926604c4bd4a27efca227a588d19b6741a95dca4745d4df492fec98cd66e7585c264bc1ce7d284f4f86d9c1ec164deb9b31c4dbafe9d3fa64bcafd3e9f26a415b34cd8f4c96a31dbc12270624e870a4202f199e95eea4cae1499b50a4c0274b489cd64b48ef4deb (by decide +kernel)) (s 166 (k 5 7 11 0x725d64e44df37b74625d64e99669f0d84d8c89aad7ae87be6ce44c56d14d6ece1309b1de395134b935af3f4ed055737b5e8cc7093391754c063917f533c89add98248bce6e9a737add64f97e9f131a146372e09d1913d2c83bbcfbca8a983dd3750e68a4c9795be43bd26698ad366f4c1518edd1305e012743 (by decide +kernel)) (s 173 (k 5 8 13 0x1c6bd62c31bbd8cc489a166348febf5ed3acd7b3de9aa66937b0deb767db42bcdff791292e5804bf4a1f941b58663d1eed22e85fd255e8d2660922ec39db90d61fb962bf79134615ced9dab4d87ae7ed326096836268ae2ed56fa6ff6e4764335e71370fc31b9129773b76b318e5cb6a6f7a30f488c37ac09bae5e0962ff405d1395b0f4fa9dbc1204c496582446d9f630dab98c644f4b2db5fdc2e441fd21df442d46f65c9b20264492f2bf4e249934c14d9bd39dbb7c1f8049ea7ef02ef4e48177a12eec7fa97a41304e112b88dc2cf8e376f92c89a1743 (by decide +kernel)) (k 5 8 15 0x1099ae2beb67a2e26cd644fd6bfe6056d9e1263226f5c4d9be36c4dc2704bc84e244d99ab10b71b47c06391734dabf3906c15a2b689f9c8b272535bd6ecc86a31dbf6d0af37fd75923c022749c0cdc4bf4e1f09a3f825344931cb155cd98f471349be3761c8370895f2883e2b619b6d43c9814c89b6753ccd96136de0f6414f522aece4644c15ce33f29b27966c3b0ae76da7699304b89a87bd1f6d141df3f5c4d3a61af384b015aa74bb44f37dacc7134ce4c23cdec3d63dd365a099adc6d1644deb02749cbc158805dd42fcad8689dbc09a91276588da26db6304d57fe1ada2cc6e36f6d1721c063e8c89e974364f77f83d2742a6c80b9124bcaf269b77a6535d9ebb7c1780499aced349703b75cc4846913fbfb6b32cb7a21743 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p7 : Impossible (0x2050100200000000000000000000000, 0x80228240020008000000000000000000) :=
  (s 145 (s 99 (k 5 7 11 0x94cd1acded449b9590edbaa459a192e6e7c1a54de9825876489548df2a47a3c776a91dfb1773b548d3939acc7695be138931d164cd534b86f6ef2b2acddf9b7704b1dd99564c01b45ab4e86b01abde0b31913 (by decide +kernel)) (k 5 8 14 0x94ab773d0f21b35f474973efbea433099a6e5916df344eabb0daa60c09fa56f6dbcce1d656f4a91e9e534962ea5f2f61a372f5225e96ab45699ece61b447f3b66f5e7e9adb271ddcedbae4cd2667b9db8cdb98aa4d724ada6b9f69a2c6b053a82cabacc25cf4acc6b95115e35bad21eb68f33dda95705bb3a5a57cd4268bb4a566a67fc617399e8db32956fcdea997276a518d25caee905e936c8af3782aa6a9c4e0cb98efdb2bb5f274d29cdfd305d53524339dbb5af30dae376f1ed98d73cd205139daf982c972f4ad89ce66f4292db98133dbcde0a8bd944d92d26fa60f52ee3cac46e1e0abfe236d489d5361e9663 (by decide +kernel))) (s 68 (s 152 (k 5 7 12 0xe5d291ac7d3ec780952fb4d0321b07b50cc0deb1ac96ba91036910a9d0d0b0db4b446e3ef0f3e1132ae87be4c682706b99668d1f7c2a2c89b0c93b0b6cf691a71a564b493e6198bcac12235732168b0761ac59595e6a2cc96d3f84a2c873598c12b99aee819fae3aae66bba23384fd723 (by decide +kernel)) (s 159 (k 5 7 10 0xf9f4e5f27d2df267f39acdccfee5a27c8f990bcc17c84799af9226bcf49a90aba18adb3dedb4fc0eb3d981a0d25a3ce050c6b8491cd237c17227c95e2932fa1c8deb7c8651749a260117a0bcca6d1f691a4adb24b69b24c6198b52795cedb3e305c4dd490d89fa7d36b936ed643926b91ae26fdeece6b19a4accc4691d498cdacd138d2bc4ad1cf093af07237cbce48ea4d8b7a663 (by decide +kernel)) (k 5 8 12 0xe748d6d0de639bae2374b0b90c67e0371245debde7031cfa60ef58d77b6b389fbca9817a1a164b48eeddeba0d61aa48e549cb0f462348ef5e862ba54054574b81913edb8ce495725ac30268598d1233d0265b6fbeb7e5fa358644d2c972f7db4798d22eb9b6198ed32a55ce42ba1cacde399bc06c1c89b0deb919ad1cd5eb69b471cf777ae07fb486e97521561981e25414836861981bd6359cd1e15246b377a685fa5687244d2fd397d0f972f9af1b55c89bd72354c1feb528580dd4dcfec809a3d0b6b6191355bdc4bc72f7c8dce0ae18bcafd2a97673923e8e6b49ae759ae74af12e73ac1bd331fd3 (by decide +kernel)))) (s 152 (s 61 (k 5 7 11 0x14929ac580d4659f964fc1fa4280be97a6870301a47dacbe6acf65d17e9cbc48f4359ac9e4b27b14b28f5da6c4af2bf522e47f57662b629b447b2f4c0c09cd7ea45e46bb39ce8cd48be96c331ca795734dcc7b7f29274cfa5913caeb2eddea6be512723 (by decide +kernel)) (k 5 8 14 0x21b477a8da9c5cd8e02274742c66b65dbcdeb9b31f2bb7e57a866b90a85b4ccbd19c2529b0ec7225d737230c927e8b8ab672b4285a632cd3cd7337badd331b37e395e13c473ebddd42bcbe79a3385a45fa944cbe6a464b44bc0da51668592d25bddc8e39bc9f288fdd51b8e6d79e215e5765d165360856a1e1cf5287e0f122547ead72a28291e960a0b2dd8a76e138ddbc166b11daf30593d899982817602b50b56745e279b8cda2f066bcdc66c16b9b3182c908baa60bcbd53230f3f70521ce6c86b126a925b3cc58e367b8b3ef89b3dca9f0d9ee2cb2c0992d4e6df248da043191342e860ab7d2da2f2f5491db205cc64c049139ae2699d86f5d53 (by decide +kernel))) (k 5 8 13 0x15b452702f37ea449fa74be480d89b450574c8982cac1eb9b9acc609bafe95ef95b66c987ced22da274214936c91dcb1e6092af9424e8609baf4b72b0522e4c95a231cd6c3d23932ebaa72be544c2270368f2af4b72ba18f37aeb3882529ed1137a44913d6982de89069339ac56cdef5bb3a5a45e0fc7afe907e48fd2c744e578ae7f17e7c95a73598f4643536c9f2bd38e71d0c4638591913d2cd4730341b77f28ff718711c869120635ce5e863a5ba9cafd2f4c4923a1b2e245f4b052bd87a43a1f66564747263d61b5735d729b0b4937478cd54c138d2b4569bedec7c3cac76c831afb489e24cd2bc4d8c4c16b9b9ac46cdf411244de998db9a93 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p8 : Impossible (0x42010108200000000000000000000000, 0x80268240000000000000000000000000) :=
  (s 122 (k 5 7 13 0x36fa76ffae5ce1612670dbf4c898900b8512428f33a6a37d21b669993d334fa605f64e9fa6bfa3cc14c98334e6eaeb34cc889852275cfd267ca60784dda8382c1d0bed6579a7c5d52a99a7c5e4982b960a6306604cc6851301364fa697783fa5fb8918d91e533583a73d3b586dca764c0b3585b266b39318f33a6a3 (by decide +kernel)) (s 128 (k 5 7 10 0xe496b9e156a0cf878b4bbc24f8b4eaf81a4eb31e2d5bcbba4d5610d767d5832470b77f82f8c85226334b69175a0cd22f1ce061b73b893767e976f94b37ab653a0669ced394c4833f498d96172983247e933f5604c0b (by decide +kernel)) (s 134 (k 5 8 14 0x2ac4db2669c5a6921d931e517790af790277951c4d5e2b30eb34ebacdeac29d931e18c86e302bf5f1370b3499d8b8264981331a15faf51d97483052f6ab2a998d161a9728b1c89376659850afd58139566e2b58bad2ab85159e4d0a056a3b261b6f2ecef204e5bcd355a0dcb321d981079b8d52e7d8548131c930b6913518e55225dcb34b9e04d124434856ecd125b68f226d90a0564c51d931cc1fd7b9c15536ccf9de5668148e59cd319a3cd6ba9b8519126391672a95a0d33e0ceb (by decide +kernel)) (s 137 (k 5 8 13 0x62d51ed80d5c290a15cbbfb75672355214c2b3e7d99ef47c8b2e977ccc69f26ccc368f34867f0a67bae2b3850ae15ad38c8b0568f34a16cbf504d91ab38ca551e4c16056b4dc66916f8b9715aa315b65f4856cd3bc9d3d9ab32ca9ca7ea9766a91ac2b3e6b5e248f892399ec1bd552e57c499c1998daac156699ec1bd55d6c8363344914cf6d01998d5628aada99640ba81e153e1e246f8cf0ea684d167858e0f1e198ceb (by decide +kernel)) (k 5 7 14 0x2b69854d9349f6e17b6e058adeaea80980d0daab6b9816ab4e98adead461355698ea8798b7452bf091482ad066abddf1863852668a5dea6c9799b6660aede4a8690df6d1f6dc19a2c1c598431d25fd8fc63b5ce276dfb94598d1499ab3c4e2487870622a2c0c586b8598d1499a93d5a9782b6419a55164c2ce2a8c782cc2b7196481657358a20aef2a9aacc789a2067c3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p9 : Impossible (0x2010508200000000000000000000000, 0xc0268240000000000000000000000000) :=
  (s 95 (k 5 7 11 0x1574a13071678915aa32ce97acef2040c1c8b3c5d67f5b4d66f5453e95660e2ce132cf60b3eb15b8b83b05aa4d9b9731363d9bd3c1824168b305a4bd52ef5c870b54be1f4bc2f8729738520f09aa71ae130784d51e941c5984d05b3dfb30382ef2a3d2d666370ac41f891adc5e60f0ad66f4d8b (by decide +kernel)) (k 5 8 13 0x637f26347974dbb90e36de7cf83e9644dd7b214c095b9ec36c64cd66b12cd2275583448c35d9a5ec535c65eba25cf126b7ba8377af1983c49b1765b4d2ee472c951130c95e93459c1cb2fdee985693426bf7ba69793351b8c72b344bfde8dc198ade4a9ee9a26d2ecea126393da9dc99a8fcb21a8dfc88e3342b21ae4ec066434e6a8c99d96b5c6d5211c86d908f84eae7f56695ab2c19e0c0b09b7469a84da684d4aea69730655ba95f0709bacf3d4eb7dd30ac6bc5daeb4b3c86993fc81fbc12e0b459e110dcffcfe6064a2cc2bc54502a2f0329bedd6f257ae95e17c95bcc88be5893067c3 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p10 : Impossible (0x2010108200000000000000000000000, 0xc0268640000000000000000000000000) :=
  (s 98 (s 123 (k 5 6 9 0x348941c72445043569251981d96e344d9e59b3c2bc7142779aa0ac89d160b7121e2842260c31b602be1d8dcdb65827bb91383cb215c6459ac0a7d983d132a9341a5ceaac663 (by decide +kernel)) (k 5 8 14 0x767b235b9c29d9a2da6d578251fcb4784da2c4c1663818b354b663264c16cf309bd40c8198f59aa5b6ce4ebc1e8635ad78de79476d2fc89d57458d70d53eaadf58e71282fd46b54c2d10b354b646b5aed2b7d533a72b6ebb11a6c2d0f2c33ab7da7d198896b36e7f946e74e065cc732be798d56c1e5caee55e6889f56534b6b1365b3ceebadf4b75f8755a8d94ce09f4bf751e307aad1c6b31b67f3471ae72db666adf431ae07f9a3a8c36e345ecdb3c17f983cc324d83a331acc6dccb9aa48e4449a3415d8d49bacc2e0f0a25b07b8a21acc7d5e27d3ac9cc177342b71833e5f4cd7570951d56f4e3247750ae15f8d729ae06c1ee9d046e691a325076639064ac1d450e0be51be946b87e5893 (by decide +kernel))) (s 118 (k 5 8 15 0x19ab5794ae522c2612d5da2c0a7d5cd6694a33d97d4b8b73da0c5a63ccd40f05b2389ab49bec8168160b6460cf1469d69d079bab724ea5da6ade05993a1ed7f9fca334bccec3d72e637cba198d3573c8218cdfa14ead7255cda56639529fa12eff391be19cafdf2be5b6d82df9d0d498e417292ffcb88198d6bfe45935f578370ed366fa6e534a6d37ca6430ae66a3734e0818b7349a51b8b3facc6db5ce09b3d6b99aebc9c198a6794db94302d46095bf97f2ab359edf3ca8ab3599096cdf65b3dbe7c0d99ad6c4d1512edc0943af9ff7cd48d89cb385bcb95d47200f449d144803ecb6ab21d7c8cca39300b6262cc14eb83013b7d1f979729a8c0bba624ef2e70a53b2d52fd4a7e49d7060f331c647bd966aa5ccfd4a7f2f4b (by decide +kernel)) (s 122 (s 129 (k 5 7 10 0x44d539286dfa6a9821d32182d3753829ed51c1fe5c4e46bf790430add5cfb2409049db0f82bf704d86ef98130666aa7266a991f42ee3b5ceab61da59e654f298276ffa605c0d4afbd552f82e954f833a743 (by decide +kernel)) (s 135 (k 5 8 16 0x9681096d337516ff42348f359afe782e6b5cbb55be137e70b50bd1c9825c8ca60592df77c9f5c4dc1b3cd6854f06f2589cd6dcee6bab0fcf9badafcf82454ec3ab4048b302674e56fe6d7e09c26fcfd30dca87cd6f1c98a52a7c3aad1726a375be1354ce9ba8dfca4c6e7098074cb982668d5c709caafc3986739aa6b592bf16fda3581e53e4b298c98dcf926a2cc56ad674c0b04aa5c7c0d79619fa587f54d6baaec99edc593b9e0bf26ca9719a74c140b31b0f6412dc1d0cd499c5365b034a986dcac66c1c26cf16bb4e0ff4bb327321499712b3a769721d20f558f3 (by decide +kernel)) (k 5 7 12 0x10a05e6a1476b97a1c2d2da1e53b9ab9b8f0931b7303d94c0332264a9799e950bb7795b0b4a6ae6dfbe160ce7207d550fd2fdd970bf4f1f06f3569c5c09ce46b050cc7093a29076c1ee706697c66870e474bb459e3ad02e1b67ca460b5bb95113c5eb714bf64e9d0d2201663a1a3dfb39dcc9d0c867b47864221ed05a0598e32444e719f1a630267b57977d3ae431ee64a1c0f6b (by decide +kernel)))) (s 90 (k 5 8 13 0x39a07ed7c52180d6da05d50571b54ef403ea8c78b728db90dd64736be12d60ceeba41faa65e41d6a3d322719a5c27a6b3449fa7af0506755a59934da449512426600f85aae870b4768b3538e686833126ab8b40f06093b2d56ad0e6cf127558ed55a8dd6bcac9bb2b669c2dc1f2c671770df16bf7145ade9f97392cbd3a1b3951fe52fd2fe954e56a532f8ce9f45cd316e966cb60345bf5cc1f4cd4cea5c16833aabe6599ca8d174baa70341a0cc5aa166835cfc2e3369527190af2b71ad3eca82573f29668b7e8b7a65961a3c7a624b2d52a72273973f0f85c3de98e41824cc9aa54fe972a213c0b558a192aba1953 (by decide +kernel)) (k 5 8 11 0x179a6e4de0eb360e24d6692fe098cfaf149bc57bc9537a639839314ff92be0e4c7a6b37c695e179314624c738a0cd15cecb40b266ccd89f2497f65c86bf353fa7ef7a48f06d77124644bfd6abe7bd3aada6d34b973348edddd80590dfc857e9bf5e4cd47f92bc2f91b13967e9060ad625ad8a05206a3c5af4cf9acd6275e07ed5e5db89395b75f8db75f61e8566a4ce19928105f7903c9990d7ee17e2933b2614c86fe60743499c53518b3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p11 : Impossible (0xa010100a00000000000000000000000, 0x80268248000000000000000000000000) :=
  (s 106 (k 5 7 11 0x32b141dc0258f226f3758f407468db4e821e17c332609022804e572ef737abc71c1aaae6ce99130db793e68cc984de02374e6a2c7074ee6fd6b9b01b0c975bb005b878ae8f8669e0b9b62aacb307e48f3e4fb7e4a9e06f4fcb (by decide +kernel)) (s 110 (k 5 7 10 0xf516eb42dac066c976329ae7f378219b0dcdbc8d72fd3e9326d9aad29d8f863342f4a19bc39b9678f05e16cb8961d8d737c966ec5e59c94ad4b0d69e2da7d985f0f071345bc1f1375815d8d83c5ba5723 (by decide +kernel)) (s 98 (k 5 6 10 0x58ddae6f47b6d527adee6335cb82d26a570ad26833d5486b6062ce33acc299ada2521720f29326b3b4bd385b696e66b72f06755c3b1aa5548ee40b7abc1f6b82ec685723 (by decide +kernel)) (k 5 8 13 0x91b007b9d704f566a5dc6ffc5cd7b9f33467b6ceb4dbd73113050502f174fb5f4c36f5664d53e355bede135736d4c4692ff8b86de670381ab9f02ebb72b3dad5f2f51e8f52b9f5ae44ef22de72cc62f79aee2cc67779022d3326e31cd17162577249a2c05ae7f33fce55176982f0b99b6b52b91303fd20cfdb965c763fcfe76b0db878133349a04e5e0d26936cbc7295c72b9ba278a05c59c4db2f19daf9bc666bd16a982f0b35a0df1355b9ec76983da4c3f07bfdb8c1ad305a53f73f168bc652b5dab5eabdacb2337d985d85cdb0f862bd9239b059f240be5f8aa31e38cf68b783fd5963b4f6f77b2d8b735b44947cd6844db2a5faa76816a7e48f3f2e4b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p12 : Impossible (0xa010100200800000000000000000000, 0x80268248800000000000000000000000) :=
  (s 143 (k 5 8 17 0xab7ab8773601d963374ca0462e07797121abdedc6e9ce2c0624f935ffb0c399594f9b16237e969e56eb3dc0fb9c0f95e2c03ade49f62788271b8776a63378b03eb304f5f336ef0674ad483892e807c332759a255bad1295ae611b136eb641b51a33f73b0e5cfc803c7fae7b00ced4fba9cc80307eb9975be66b0e3acfbfd4664e00098aec16fd12b0f40bd262bf302641bafdd240ba8251601722882984d000ae604ebafddac4d918002f16d17c68bb132bc5b4981434ab1600cc990cf6827ccf6e56a36a6c3b1aa27bdaba81cf69d6a381da9b2bbcad0e02d72a4ad7d4edfb6b9abf11b3553ae07c3bcf10ef83da857226693bcfbf528d875582fdf54f37eb2bb5abe0eb451866ef73c33c75ae0e24fcb (by decide +kernel)) (s 167 (k 5 8 12 0x5ab6d4ee44fe57ec3fa9dc894bb39a4364e031990c96532015499d32e36d80236dff65f1eab89a4bfe657fc0bccd520f301bf355b2982693749298268341d6ec07774bb94c17218cec168f015e9dab57e2d6ec07772921bf3766737720702e3c94bb78ca738c82de201a4d1fd81319dee40e05c79fce977bb7768fec0b89046f16fcce6f1767b365bb349b45c11678cc86e598d94f91d3f4f9557d95ae0902f55d256bc9609afcd4b2c06a3 (by decide +kernel)) (s 135 (k 5 7 12 0x1d6af03aad9276e2371bf56b4e76bb7b2e268b7a2abc16af8dfe8268b792ca5cd9d2d3e1b8b54ab7980362765866402b174a619925acebcb727f920e8500fca729b5f2ce98af2493f27bac9f75b20da2c9ed4c0643c5caf6b4c3e31fc8e98ad56e9cda558669bf778e7d5913 (by decide +kernel)) (s 79 (k 5 6 8 0x94917ec81f06b291319dd2eeb3c003a78e0dfd47b80c3f67b419478019d90c568f6da336cf4a757f0d96817f5238f301bf3 (by decide +kernel)) (k 5 8 13 0x27681276e2da82bcfb9d679981349a3cdc9a0d03ca7fd5234e6e731e657f110dd39dc550bae7ce854a7e75fa826e3ecf6bedc9d94f539e732195619b3e6bd8631ab9b653ac0991394bd739a736df76bc349bd7040b98d83bd339a0ce27af6fbdcf5361eb57e207177b97af77dbef498163b57335762fcc1ff323ec80f1760a5dd535590d018eefd6bd794f1624b7dbf37273b4cf50d2ac86e3341aab419f172449c13ece517857f2449f13f321bb31fee37ebc0be57a54eedb53b810137263348729ebef379c6f65813caf8a9dd06992cbab7269344b8225f1990edf7b93a5af64f5c16897e291a65debf5743536a7302dc9ca63375f94b537483762de98f086ecdcb (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p13 : Impossible (0xa010100200000800000000000000000, 0x80268248800800000000000000000000) :=
  (s 89 (k 5 8 13 0x4e692c461f74a3362ef4cb2e9caf462ac464dd2ebb97a6c5c959673598c5cd27ce925375975ad3749f774c17e62d3eae66bd7326e5d9e8bbe4acb02d56a93c9123f8b2e38389329a4bf25ef5eacd48eb97d8f799ad82e0b6abecb73452589fcd0efc4b2d69ea5878582d41ad4ff305c4b4d7fcad761dca32703fc82d81d96291f1766b6eb7635a9d51699658775f0f140ba4dcad8fe347bbd2cb4583acd61f1d88c9b28f3cb9182d603c83b289305badcb3c3badd38b449ba4677d90db6fbecf13fe6475dbadf85de05e2ef14841d76a5701260b785d775bbda0b6eb90942358be2bb32bf09872b65849d32ec3d9b65d36cd29f0da9ba5d6cf60ccd8be240b8f18eb4e9225dd264f8754c12ab6db9f332f893201761f1603 (by decide +kernel)) (s 143 (k 5 8 13 0x934db81ce6dd01f07b1a1de06b175bd568170e754ec6b170efc580c4998d94893f2e06e1f40baa0609f791bb4b5aae3378b01c0d46e36a6eb1d6ab81f870312755b2ba56fe07cd8f55fbd69e5769daae3360e07d676b89916a1ceabca43be1efdae421f160362659baf96d0487526d4ee05c0da9bade256d6269c8382569d5304f5f54c5f0cc9ba82b4eebad4e182d3af18002d6bad5701813bca8cc6993666aaab75ba1afde7264218102e32c28da982d125072a9e2c8a20a6a4f1408cb7c32707c7ab9f703d528ed645530a6b32cdd609b5533594c9816d4dd688b3441cea9dd6c3 (by decide +kernel)) (s 155 (s 110 (k 5 8 14 0x3344b826cf3273b54e3c61e3cdc782492d965982ef04f1c79b28f04990db3cc98254e3c61ced2bec2a8f3124978bbecb28f197072b0796fb65e2624c86967c86d9664c12a71e30e93add68782492eeb78e731e38f3c5ed930fb6fbe209379bc1d3ade66f0ecb326aa3c61ded53a5496d4fb2e36009379b679934db85c3546635d83ccaf6198d620f04925d5304d9e634f997bf8c305a33466e7189d9624f1762ad1dc53bf9a8f8b (by decide +kernel)) (k 5 7 11 0x3ad83fd3ad52e050ddd6f2dead8b7a6aa07824e9f530d53943cf1addd472590d9105d9769aac1783b1e74c86f56736b224e6629fdcc13bbe76a9e4b02ecb15b20dac741b75a0deacc6c1f77d960590debc86817c36583ddec483587233264371769fd7c5f1b04ce9e2eb6ab810a6ef205b4ed4afb0eb6ab810a6ef205b4c47773b39addce8ca9ddd8a20994ec86e224cbde5305c6e7421bd5864b98eefcb (by decide +kernel))) (k 5 8 12 0x65b259ab36e77bcdd6ba58bef72aca605c11e64376fc3d98de38065dbecbb9dbf3153af55cb8001dae2372be33626e992d6bf65ab81ecb51d0daa75e3c75538f2ab922cb5765caf13ac24681e4b51bade3f5f7951bd39cf5ec5f8e00d9aae240e3cd972b5cdaa97326b2b5302c76f1debd5675ad304ddf25b5cb3f4ea362d391bc462ef360f74a355eae6c1e67340bb17e25be12603659ce0ff4990d03ab35cdd9643d02abc87a04034efd5492dbd43a65b2ddd73b53807b71d8d4cb20712604d26b8ebcc6b289604c4995d0d5bf768678f23ab5265c6559b75b94b2d9f8bb04dd6e19ca7a9a9f1016f4cc9b93 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p14 : Impossible (0xa010100200000000000000000000000, 0x80268248800800800000000000000000) :=
  (s 91 (k 5 7 9 0x2ab112be38e66d5807366a3546bf366e07d8daf14d6d17d39b365d167dad57d6a680cd9aaf578265c50a6951cf5363dad09913052b8245fb894366cafdd40af73153a53d1a6d8eeab63227b5f33 (by decide +kernel)) (s 79 (s 89 (k 5 7 11 0x2737529dbe8b74e7703b28ed65dae8b75bac6774bb31bab7138914dd76f6b87d97589a29baed9d006e9a2d5b47ce6ebd5aa4c2f8693717e3788bfa8f30187ec5759478cec861974d16eab360bae661b849bacc73a95ccfea4c2f86234cb91007bcc36ce74777f068be33755a2a7419187c77582bac1680d39e26dfbd5cfbf065a2f259bbbddbce732484fd4dbb2a13d8b5ae602644c0b (by decide +kernel)) (k 5 8 13 0xa9f178f44ee955d265c065cc54d8cbb5d176bbde8869ccccced78959ae6c15482d01ef315a3e86a7732e037e77b56aef3a39a65c0605aa4a7ea405899d0b3c3407dccb6c8d61d332da07c66a32ad95fba8abd573b80d5456487981c861b78e5b54757e8f99b2fadd5ed4a357e18167361b80fdbaa802e61b7d4d9bcc782a75c010e8bb9b29caeea5397dd0bfeff6a9753abaf39ba412e744c504cb6b2d140cb6b1d476a41807a34276ae14e1b68be1aa775badd60ea24b02ed70b0415aa1301fa8b7555a675ebea4716e033abadfad9616eb43aafd906d55383cb50fe94f5f990d457ec0f0ccb2e902d26dde8b25d16d4cab09b136c94556336d6d48375fb45b5bada2d7ee1980f99913 (by decide +kernel))) (s 75 (s 89 (k 5 6 11 0x18d7aeeb27c708989106891d737f27c7089c1341a04ace977266379be4d25dcc29d04c86eceb6f1c14b387967336ccd955980cd682d5aeeb0515aa633e3e26cbb05ea980f69850b2cdf33acdd6b0e7a3 (by decide +kernel)) (s 137 (k 5 8 11 0x146d37cee85e9377b0ee67eb6585bbabae7323ed1f35a156cab7ae612ea53d56b8275961ea5304d87f2bc92d6cab5d736fcdb9bae273be3349d7f4a7e1b52944e39a6d66fb7aade3ae6c1205d947b6235fb94ed6b427c9bbc0524fbad187536ef000d166370fba0e6fcc76e2eea0132ad12e97ee33bab655be07ccf47a9eaeb790a4e93a490fca70b725d4930dc73e1b135b9a6d16f451cd099ad29fc70972905708e425d64d12b983b83b7dd65b4b690e46fccaba1b0416fc23bb2e93e66a3 (by decide +kernel)) (k 5 8 13 0x749775cd44e9150af74fcc97aa4e269d6330e7335396a1dd73633e182b1c26c0d4aeb9883775b2cd8eb5a660a73b505b4dd38c315dc4d90c7a6e3fd4e641bafd9cd638062f0b4540675d5399b7780a2f93047482d03e9342533b5bbc4be9b509a730e60b47ff5f81681dd9f502cdc16d7fcebc2f0655de587a57bb321adccef6adca4bb32adf9c4d518225c86b7354bf7c1afdcab123b33dadc7495f65d67b6b0e9257c96035190d56ad38e6b466c1d6bbad97586b56aeb6190d1532fd5de495f9f0cebd1f33 (by decide +kernel)))) (k 5 8 14 0x83bdcb982b9b5be26a5693546f144d5ad2b86f34eaa8ebc5eb7018731aee57b54275479bc5e101c3bdab9c16b1f23b57ee4346906eebf492cb1cebaa7c4035ac14669d31c0695956eac7dae97d4d944d51ab371a24cbaaf975356f5cdd5c4db3cc9e35fba872749d1d57c385ba36d5f9a83a6eb78bbf750e4d5486b9315923a6eafdcb6c1d47ecc8603e66087794ad6ab295be08777d4e931cf069a52809d744dd64b6e609d0140ee236ca496b045b8bfd4e0bf34ad09a2417e60a01b982a2d1701e8fd56ffcc1e0bc9ba9aa6d44ad4655dae9789aa7566e7bcea6abe1e25d69d20603e6644f1244a5f90d89bfce432d9e0321d8d0ef7b4d9ae635b89a2f97ad362900209b73bcded4a5e4ab81891d98cf5396bf82e594ae0ae6fabd1833 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p15 : Impossible (0x42010100a00000000000000000000000, 0x88268248000000000000000000000000) :=
  (s 135 (s 132 (k 5 5 7 0x1f25b496c9b291396a1794c0b652230d9afabaa (by decide +kernel)) (s 141 (k 5 6 9 0xb5c542db20311b2a57e5ee36c37c71c19578bbee78bd25d0dd168f06f605c970582af89e2c27afaa0004c3f60d03f501718df33c48f09b271b4afd1913 (by decide +kernel)) (k 5 8 13 0x12dbbfc179525a158e4a98bb95bbdf7344823cee9c4e26811ab8b70573f22e6f0f466a0796dca3134e03ba78cee3a53a6f6cf57b0b9b2262b40f09eaca977f82f590a1c953176a954b8e1bd6d2aeef7dccd5cf9a3ab48243fb1850ded130def364ef35404c9762b40fd454827c4cb6de5e6ff731c84d0b3983c309e9cd40f0174f199edee2a66b1af5b3928b0ab5cd913b671b7af3511bd5a93b59aaaed5098dec71f000c723f81b26236aad40684ce831b1c8febcf8d920261484cd4e9da5569d7e9d1c90160967b9e2f72ef66bc4e570fc319d9321dda9d2aa0a127785634135cf4583d5f36813aac1daf0e123523b6703 (by decide +kernel)))) (s 139 (k 5 8 15 0xa961a15e9c1ba6091d73557f52c4d13eac4d13a79e6b4cb254de6cd789b31bd4636ab55a03b260e1fc6fed3473a3d26d3586e8e49a13c3e8dfc73a7d2685ef22c3ab27a40b5e6db46fe59d271371b9100ba5dda71844aa69ba906f5587b1bd9674f74d2719aa92709bc85eb9b7c9d6bcd5319ba7db40899d2ee138df4fd7c53b675ccc6db7eaaaed5709a5d5403d48dfe12b5e1355e9384d5e0019bcb2758c6c19bcead9c932cc938ba152ef06c534276aab4894bb7dbcc8a605c0ed6d66b91b6a4ccc9bd3dcb577cc0c1ba60bed81dd0976d95e492f35b513ecd9759833aa69bb4f6ecbacc1b809a63c04c98defb6e4d2acaf24c977c4c1071766b07450174f4be0d927095e763bee66969b07ca6db6a6f73eaea9a6e1c06d364b837aa05bafc4018c6de9ccf6b (by decide +kernel)) (s 143 (s 141 (k 5 6 10 0x57f7d8fdece69e6033b24edb18a92881990ccfea9c1a5df120cd0b4501af72ca280ec992f41ee75366f3e113219564bd59a87808c90d53c199d6573644c0b (by decide +kernel)) (k 5 8 14 0x3368ff48d657e2358ced4bb82d01856db42fc573e45c0b8c8e4f6e1ec6f6db6df76342fd2763bc78eb9f44d14aae6e6b8491703cc9af32dbdc046b1c8e6c76bc5cd8cda2bc85e4a57850d6b9b9ae4685e07b1f8f3c410acc9db3ae6cb67207faef7afdf92079acb696dce664e568fcad798397c532ccf78dbf582c5e36fd75535da9d7fbc79bcdb672d42664ec768903d1363b8a36dc6e04a9c7398cc84ad93b1dc5199e36df1c67e902f1cef8df1b6e7421d8ec569978a6a4fd6f5e4432f6b544a032576e57d852763be5bd79978a615f27b834d35736890aef36168d6b9b9ac963214cc9af3ae667bcda3474634d35cfead6ab9ae1217d97b1f8f3c576e44aeeb432703 (by decide +kernel))) (s 151 (k 5 7 12 0xdab9f907b756cd7cb6585b4ebfd573dadf274fadbde8d4c5986d32e447c910782dc3b6ab50fe1e9918ceef22dc2bde45b857bc9df83b5e1e4efd2648da85d738272a8b200f35ad3aa81da7d287ed68a747a4d6bb45889058a0f26b5a6e30dbc583876992e8b (by decide +kernel)) (k 5 8 13 0x4acde2b46ab9c24c963a28f4e96d804c6cd39da64f0fa20675b64f9b6ff789e27e37b8bdf2f62bb8bb4f3709ac34e9d8c199b6e7b75ec77c599ef96e5707177ddf18cc50c95fbdc92ec1baf7fabf773b1db4d05a9c6d4515cc4e4935f132ac669973501f300bdaf16f51d28bf0d6506724c6b938fddbcab95b1fed71764d5319fbf6a49aa6686b9a61b6d64b8333267b6c7e7b6977edc587de4b22709e5b000eb4ca9e34f69ed52644e338cc669d701670ae9772360e75e12b5c0714f16cdf4491a0de49f170592e0de3267be67b58f3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p16 : Impossible (0x42010100200000000000000000000000, 0x88268248800000000000000000000000) :=
  (s 91 (s 135 (k 5 8 15 0x34b9fc41370715d6df355c2965f09b05f10383c260a1fe984e0ee9de48bc8e39f4dc1cdd87b810b2c9f75a113daef354f4f1456cd66bc40379a75c021714c269f2a987473012d19a55d804d54de351cdd3cdc1aa2af6b227a30db95e4b7c833584d03f73748d68903aa63874d5275c87765fa9d25dcf998da5d078383e2b7d84daa6501e131ddde6e85df1a3c2fe4c02cd7800fd9be498c3d0ae394282c1c1e1305c593d7ed870280c898244e2e0609165d60d02faaa809d73 (by decide +kernel)) (s 139 (k 5 7 12 0xe983ea6d82dee90b74ab791c248b9cd16e5c326e9266c3db6f69e3dd0a7c9903daca605927598f90a716e689dbff73c4dcbc5d183eac56f5f79a2fd3c3aad53b972cd691cb6cd66b48f63b33d84dc0e79ad9a71484fa599f242bd1c0cd7986a85ed603 (by decide +kernel)) (k 5 8 14 0x4e58ba57dadca2666ed644eb31c42cd6be76be26fcc8693751a1b78bf5ea645d46a166b499d7ed06a57dae2724c12f4c6e1b55be0dcb658a0264f164bb18354f961d90d11dac650ae69e37052ee004945fabb0e0733f75940cd684c86e0d23d9712f44d87633fad12e92be4b8d7c348fc34cff63b9da3bfeaee92aeb9c2639a8de3de405d3be6336768ee8e70d946fba78cd79e296546f531aee68363b80434e6d36b2cccb375ced1ddd5e3859bbcabbe6a36c0273378a87dd684f6b226f90493f35b2de407dcf07a3 (by decide +kernel)))) (s 83 (s 135 (k 5 8 13 0x17961ed6d724539ac008d31ac366b72684c26a975bc3809abf87799198dcee63aeb107c1375acb8f04bc336a00e72ea2372bd73ba74bb21b149bc12334490dd6b01bb3c670919ab425b57f0dc9c260623db53ae41a18b792771fe595a756737a655d7f7af55b55c73b26ab5792ab7e7365a5b6069b53694ec696b2acb6d558cb2e5d2973f351cf466340a4b227cb40843477f83409b4d3aed9bed9bc8f09764248644c7f95709e67130690c0982b348f35893818cd09b74da6f1739a4301d6489ad75922e59b2f0c31b95e29cd6f4e0b (by decide +kernel)) (s 139 (k 5 8 13 0x5a91739b4b44814e33c5f1369a8a14f56f16e5cedc610742844f466b41bbadb74ae0deaa07b9e2ee5a3aba2ed3a166ab3aa26b678b1376cdd277a1354a0db6f75a53067e9aaf87b36e8b6ad7d56378f7409657a69b6496cdc60ce462b5c89df528b4496f909c173384c883d87653db6eb7c66bbae6e495ff1fec2579a71d9c4d71b7bf7ef2425ff3349de509f6d5e7a32260582c26abe84767f5c489d3891092371982de2d87a846dbf5f119eec76cb7dfa6cf2cb744b36ab81b0f74ec3d325d0140f767f484d1241a198ced3c5ad603 (by decide +kernel)) (k 5 8 14 0x5e42bd8fe2937c26cb8932cc241b2485e63cd9691e6b370f2abe89e189345a09b7f8feed6d9dcfd12353b737ecb6f77d5a5361c64ef37998bcd62e12f4340e436ef70903e7332684dd9de587b23c3ec4d21ba906da80389aeb758836096a60b6298d60921b63f0390c974b853abacae62ee09bac41b04b532ccde248a635cd3b4c1f0ff1993c8d0190c140317e025e139bf327d596478a34a8c9ded62ecb78624c6b7678cdd64ea36556b018ad03a2629828539aed6bff1b5789c1ac0e3cd12d346fbe60991a037e6e984d57e59f091893fadd40f1be33c75cde2caa6dceebcf15399576116d2d7660cc872a7563d23e2d4e67ccb68f3eb34cd703a5a419a69d2f73e3edaaca9c25f6b9f39aa5fb8330a7d5913 (by decide +kernel)))) (s 135 (s 79 (k 5 7 11 0x26c1fb6a5742c99e9c1a389a87c968943d48ea57ba8df8ccb998d422601739e28a65b48be0d1c8d4e670799d32db83156fc616dd1913c51a8a689aeab2db9487933d3834609ca82c03cec6c1f8b75ac6e1389ab7dadd6e26e131cdd8d83df99f3acc1f23719a5319a45f8bae603 (by decide +kernel)) (k 5 8 15 0x2efb05f73b7d3323d271be0757a10f99caab70137d6693ccdc9acd3a751ed01fb384b4d5e6420644c4688db5c23709bf3f4aad25dc4d223f33a003e73b60f4a685a8dd213331a9dd8761e8690d56e00568126366bcaef4c87cce16c7751bc5f2d54f1f04d099ad12fb4d28de174da2dc38e4e93eccabacf0da66d473e6644e12b3769ba5a988f60f8dc86b9866a70b6ed644cd6eff8c83ddf489b5e5344fa6ebe7ce68e9c4dbac41f69a59a7bb4d5cdc3389a6a599a6ae6e79d536cb5301a16a3499d933541b07e021ce4d60bae63a66a0342c9914ec68b7e65aa160966e8782ade93509957737abd0ddaeb235a125719c73a1b6ff5e5efc36caad79ce26ed0d473d2644eb3595e7756b6b7592eecbfa46feaf07a354c031b94fa88b9a5731adde82f8c2265342e4b (by decide +kernel))) (k 5 7 12 0x2b245c991361b86db6ffb626c9eecf419eda9baa170a685fa6bbad28a0e835b27ddd9f0ce6a6d19fc17810b7dab4a26ce042d56c170eef6ab688d50b89bc3b4d833f4f1eabf4e0d38f1158691ceb866b74e3cb1d99ed968b5355c0fd3579ab13afec534e7ddd9ad603 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p17 : Impossible (0x202010100200000000000000000000000, 0xc8268248000000000000000000000000) :=
  (s 119 (s 110 (k 5 7 10 0x224f6b50151519c10b36268a6accd8bcb22681e15c32a6335d5d70eccf53042cd89e2e2c1e35b8d83eebc4b9f83e1d97c974c1fe859cadd4d7e1e566a97aac1f03f5cef349ef020fc054ed6e1c72b9f61de245bf05cfab389b8b85dadb5ae58160dd58774ced384b9f2a7f5dd3 (by decide +kernel)) (k 5 8 13 0x44d1f206a548b72bd4f52cac5f94939cd979cc1d39b67c886e59a9571dbe7e56258295e1915b4787249b910f52fdf5235b0fc2b052bc36f17ac88fca7651876436e6a4c3375f4a99391d40b30586fea471e6a972d6b95fbd52db46b82dd6eb34ab20f75c6fe4c8e4b7562ea9864af35bae0b2590e86aa8d30ec2b52674e560fc1f4d36eb41ab35b68df05f940d8b2e689954272b05ea7cb9cb318bce7cf167691a83d06f97c3baef6b179644db2f9ad9ea0c3729fa60b60fc0dcf86096e3318bcb106f0eeb2a65349597299d3eb55c48915382e970774da6fe60e2cc16dd36f51ace7274f3d6b3db2c4db95c8e741666b74feb92c0b (by decide +kernel))) (s 91 (k 5 8 15 0x2c9976583fe64bba10d12e78578b25d52e5933b1a07cde7361696439b532cf9f54f99f9e2abc2b35e22a7c339bf919df16e4a9ced9aeeb65f244dde82e9ce2d8b9590cb2b8dee7e53a0986d566d323ee4c9b970905bc772f99cac8e015dd3d1ea42f054e13366e59b3caba5394b4db4fd178b55c372c099cd61eab20fb5f4f5b5871d033742e7eac3d83ed302c86e5c8d04e579bf69e28c7e0e8c21b4dc6fa3e66137f355856e9266a3 (by decide +kernel)) (s 83 (s 135 (s 116 (k 5 6 10 0x5e5d46aab75aafced02c5b9656fe1dd6c53b40fcae6916ec4eae6b74ba51be11285bb7df348d5f3819edfad6b8da0595faa6bba68903e4b (by decide +kernel)) (k 5 8 12 0x4a66a1235c16fba724d36b2a4dc9d6ebe41f3dabc7262e89b75b866d416603bcc2406ece2681da6eb3f5a1a07e5319b779d384dde1357360334c264f1675cd199ed0746e92671ce26d37e601f0995b55dc6731f9dd33a64b49937f57eb3992badce466e2efd5874819a25f71dd6e1980d6ba4e3762f2992c9a149aca6ddec38062cc1e1ba857baf8adb5ddd381fd6d3536d931819e6707b2ef22dee98dd86b6deaf99c6d83adef37099a6e9f5d339ac322c69ab59d761b250701a281d1b88d5af398266fe0c3d5be0f74f09f1369beb60bd37e601f94dd22dd8a6f75a211b847e722e99d37583e5f93629358b7e1740190e0b (by decide +kernel))) (s 139 (k 5 6 11 0x19487eea63bd3a7398134189b72b9274c7fa4c12949278dff6f335db25d8760321ee56fedb8dfc6a7372e76838cf47d5b6d61cdb79bb0e03bb3e482a3761de8c0b (by decide +kernel)) (k 5 8 13 0x75e3dd7657520db5006d3418a34dd66b592d39b6bbb3c1374f870923de5383fbaaea50297962ec9caad06759ca786fcd19832c06e9ade0c0b3c1374f878ce69866c3fe35f6e375e6c4fafadac37275e639928b7a2e0735e2d838007098278e6b51bb17d5b2bab17079a91993650382d3671e0755bb3c595e3d57073487186dd6c5e6b74adecaeac5c1dd4d98d7798ae149aee9f96fb4181eb725bc3bbfa4d31d95fafac8d70983c73af1bdd8d1bdd99c95b2704f899076afbcd55138e54c158bf5e1c9ac15d60f57f0ee9bed05a479e6598e71e077944f50b349ae5a2d919039b1301e331dae5f0f1055bd5c77ec340e84dc835a73e2d97cf7516317dcf0c06c3d03810d4d608241b0a70d03f171965fefb952603567b936774feb (by decide +kernel)))) (k 5 7 12 0x2d497b8369b65d39acd65b7ffcbe827275937e653a67eacb5f9a7329eb0ec86098a34d5cd9ab9f65e280369ae7c1da6a33a9bf7e025cb590f99cad6d16fcceb6bcd5640cd937cabf15974feb0612092eec9f560ed2d42105ed536dd75add66bda7e5e8c1348713bf33eb9db37dd0e69d745e5933 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p18 : Impossible (0x1002010100200000000000000000000000, 0x2c8268248000000000000000000000000) :=
  (s 119 (k 5 8 14 0x19a896e66a2dc16c1d437302eaab2476ef89ca62f2a7cdd7e9ced53b7302cb6a1f559537535b8544b7c533238d05ae76c8736e6b4d56cbf4925fd8ff9804cd7e982543732a7d95aef98ae54eabe1f2ddbc784745acdc5815e6d503c23b732da47020502516c1c6b2db69d91b0316685fd3d5ae7cac1c8270ab9512db9973e1aec23be72b91344b2d6e6b4df254e532c759670c46c2d6e2d70e06f35cbf93775a729422a734dd758eaa78188dd62ac0cb6adeca94ca9e537c95f03e9e4d12e6edce29b288dfa370f9bad5a664c0b55ecb11cf1a83ad339a87e1e2454eabbaf068f08e1b5411e7307a3cc0139cc1ca889eeeb35cb5a747aa4c417f94215eaa258d6dccb9eed33a874c8dc4f933e74a54d0baad8b (by decide +kernel)) (s 95 (k 5 8 12 0x79a0b5550b3678a0b41990c368f1b2e3ebcd2d3037664aa35a63b703b1459624c9aaa1654fd23c0daddcb9ce60f65b3c1113a1b65b7c1e3cc19ce669ce0b4a9f566360f8b81ceb32aef22cef2cb55d16ecc1337c8d32604c950b180411b671ac637309a37f5709aad46c5c671707719526cdc56b3746e5ce1261fc1ea33f678a61fc3c598ed35a270704f5e4a058b3c5c2f864b4133594d1638c26f56b362ceb (by decide +kernel)) (s 91 (k 5 7 11 0xc5aa2aef95a6b3c80f31b55f0e556b8b255b992deadf24c65a0b44f6dde38e5816636abbadf25c2afd7be6ab62c322b6ef05b77b7302faa135581354d922889a3c698b25ac7977eaec6cdfe9eae1fa6124ccc68a7e8bd9315b14eeb02c3337b2826ebf4b1685d56a3 (by decide +kernel)) (s 135 (k 5 8 15 0xbca11d1539245e92744ce6bbcb9715a75ad331b6b04bad0dda9336ebe23619e532198d04ad720ec326bcae43e665b6ef9bc899aa260bdd70744dd1d60904d55d620d8260bddf0ce6b42ec9c25686b95db8439c9a8b782bbcea09ce769a16535db8258bd11d7964ce29ced264deab6ebf37877e044c66f972db079bc39b0d2a70ed69a90c9875a166ce1245c99e935a439ce33024edf491cab9ce33023732e663668d8735fb912ef85b97a520bc5354f1cea0f946cd0bb5f49f2297593302fd24c9bd6681271d73ba70f9b2a5342eabb1c6d61ec539beeffc9d6b36cbddee91a3acc6ba4c7e5535f0d9be99bafe6eb5dbc247ccf8691302f29c6d6562c6eb4c156b91315a1dcea86daf1326453a1be36299530482609b1735f576b5b2b5e326faac2b (by decide +kernel)) (k 5 7 12 0xa99be0f19207ddd68378cd17038cc8d21993e1ba49be5152ecb5b4ddae5306765b0d3bd66c576dbcced587794fa80f55a4bdc652eec727019a2588e8fbba58a8f8191354c1ecbb145db67902201f24fc6ced76705dd6c3586eb326735de4968845c975de4c06664c2b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p19 : Impossible (0x2810100200000000000000000000000, 0x12c8268248000000000000000000000000) :=
  (s 110 (k 5 8 13 0xe4ba67beb3a4d2599b17dce9e8969a56899ef4786d464f7baf86ea637ebd4ba56995387a9badd3639ed6a56b6260b65f16e3b7183f8b176e59d373a381d97b93eeb7baee459c0cb6ad226d57d682cfebd48f38795d278f838b779bacf734c16fa9b3b0e3e7016b2dae9e6f7988b6b43ce1d56337efa6e0badd68f9d2ede5b573654f93c9c1b9e6a3961dad6c3dfbd73764cc6ba4fbc164b7072b51646638a6c3d75bad907cc6b17afda2d53c55a5cc44c96fd60f460ab5ebba5e892a577e1c01e774fa6d1fb9bbf73b9bae062cf721ded385eeba37c1fd729bbe46b3f49b7b2dcc0cac160310f9e946f74feb5ae9255e8691eefff78b304828b78145ad319a0902e2dfeb2a028b7e4b8d69dd34ae4b (by decide +kernel)) (s 124 (k 5 6 9 0x56711efb2d9e7dcc72c3b0e0cdb2d4b5cd6878eb8419bc3cbbae07635d3e9f29eec5ad6a974de622dba56be1953f4c108d83f02de74e16069b4f8b7d2f0ca9dd3 (by decide +kernel)) (s 152 (k 5 6 10 0x7242691c12134a9ed695aed0552fb7fb3802cf93039254dc72a4b64e869f347f7d642a0bc0b598d66e89f3e0e2cc66c1f28a9034b974d6bbac96dd3f397dd20e2cf7307cbc7307dd35ad8b (by decide +kernel)) (k 5 8 14 0x3ab17fcc0cabb1e4b48ff7ea69489c140ee992a6dca5ae7374bae72c5f86d85bcf9f256aeae9ee50bcb7307a2c8e092dbf5d9749dbfef2262ce4b9cbae55d6f3658fb65345f0e06ced8a7f9d1dd654f934a54e280925a44f068ee9ca75963518d376bfae55c5d7f4ede947274b331670329ec37fcd8eeffb9a67cc23d0de6596a9a6e44d6b92f29817e97234c97e618ff373de630e72d1698c870ddb35f86816564b8672a45f95badf9ba645d7f4c9764ed237f321bbf08655fafa729c9ba72ae9a354c9ec58668a470f2c4b35da82f48d7835cb06b906b86e435260aeb75caf9ec595ee96212cb9caa27abc9f0cc76d5685a25e8a666bc2eb2896f970b14d174f99ee73b98721579513f46d376ffbe4b22605b73 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p20 : Impossible (0x2010100a00000000000000000000000, 0x12c8a68248000000000000000000000000) :=
  (s 141 (k 5 8 11 0x9da0f53078b7c967bb966499136e75b7d2a4f92ddec0cd62ce8e9ee40643cdad36c713e4dd2bbda90e367e9d1af34573e0af235d93c5bb9a8cd62ce8e9a280c8655daea48f4cdd681f999671ba7b96c94eb271b4860322605a4d4be09b68ded968faca56e7b6d864164bb05c92fb18bfee79b6368510bc9097762738a3ffd6ebcba70cf36b9f01a49776306c9711c6a07ea021fde0d92ebce198c6f125e8168cf99813 (by decide +kernel)) (s 150 (s 60 (k 5 7 10 0x6aa5faaa99594c3f5ccb2334b3c3c2783ba6a9823852f2bd59adb5ae58172592da29586f44eae069d1b3d5d53fc97362ed38dc66d8d2f31b6b40bb154f660e76e3726ed72c769c1f0c064ddae46dea03e36f5053b183e01346f62ceb (by decide +kernel)) (k 5 8 14 0xb5f1b65fab6dacaca29abb7594a64384a50099d306817ead4988d79a2fac82be3d57ea2dd2f1cd9f04edcdb9563c67c3019ada64f6a14fd58a8bb5c18b3b526d5dcd97962f599ac90cdb3e001a57f903c1b3d08b29401999b3045bd15d1cb19a75f0c6366b093a0ae3b64f62a2ed3279d60c59dade58bd66ab72bd9e84cc1cf7344f17c6396334ebe190efd7d85c99b05e215857a20ced91d7af9f74f076b7962f599aa9795ebd4bc97eb85dcfbaf8cd6034ada6f708e194a76b689f6b122dc1dd372ff345cebe1db3 (by decide +kernel))) (s 60 (k 5 8 12 0x9698d1e00f8e08295d0d2cd67987f001f86c4da6c3769b54f8a76ca50b9d3b9c53dce370a2db744af468b2581e79867d40f0019d673cfd7d72981e74b5e65869a39d18f17364a17c8c07f592dc576d9e89ce4599add301f0eeb7eab5c143255e79eb334e003e4f19ad356980ea6e1c0f89a033afebf5bda4c5ae2c9be068b0b6c572a2d3ba633596ad7ba72580d2b2cc6dbae03e1d73f55af941990192af3cf59c4d2a46d92f35b64682bd0d34dd3c1c974b676b9ecc5e2e6e400c1b2e4bdc381675fd64b55d484b0df1975eabb6d52725b4dc1da5d99b95e6034ac1fa69a54c8f0dc96b4d7200c09e6d03d9ed295e33e1b73 (by decide +kernel)) (k 5 8 12 0x3d626ad7ba72a695cdeb83167f582864ab92dba73cfeb59c0dbae07aae1faad705349579e7acc154bd6458a5e4b19a5b56bdd32a3cd73cd6034ac73a7a2ba157e1db369b94192af6a55ee9eb3950af6b836cae7fd7062cf59f58cd9e49e3364949c0d16f5da1bfad8f000d2bc9ad371998d8a18d3660598d54dd0a9d7305a6953faf86d372a57d207c11a64fc18b3fadb234192af8dd39e7093be47d7acc669add3072f25aa5c59c5d8cd68bc60be190ed12b5f28320b058d064abcf3d664aa5ed3434af25ba754cc69117329392cb6ad7baf034a9e33580d2b9c81ed6d15d0a9f0ed9b73 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p21 : Impossible (0x2010100280000000000000000000000, 0x12c8a68248800000000000000000000000) :=
  (s 90 (k 5 7 12 0x1b245e938ddcb51afdff2e5f339cd97d175ed369dae6754fab25a0425b6ce5446b976921dda6d9c0e76ed7693573f99b73b4da799f5605ced9db3b49b6d4c2a0e1b4a9de622ffe740e60e2cf198e4a974eab049b722edb7476c0c8745dd4ed0aa2e09b2f8b30db2deebb2e530ceaf440db14f73d5f9344c736336769fbf4795aa676edf7988b63b45be33aae16ede55cd5cfbdb87daec986de4b97a3ba603 (by decide +kernel)) (k 5 8 14 0x2698d03c8f45ddff92eec5dedc3ee6eb01fab4d03d1783733b4a685705dd6083d5c08158e40f47fadd784e0fc5a2baf25833483a7c266c9bc1aefd366fd1dd3064b2278a45fd255ba40fa1cbe2e062ccd309624b3bda1de38354901ad3048c7fdb857ba66340f0b6eb4676b4988439eae3961d80c3bda76b81f83c72f09b3594da231212b4fabd803c97758b3fadb245f984c69a6195255b964b7ab8da0bb5cdfc9ba777b67f30362cb98ad62e55c76cd62b45974e06ad08853499dd6bb453fb4e6113d39442e4b02da6ddf55eb369aab48925d5719a5ccc6bcd22715b351bb972d99dedb0f84dbdb54d69e22ce6b2da543573cd76bb266acdc2b4774fb6a8d2ae121c0ad0873f7db7749c5b972580d2b (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p22 : Impossible (0x2010100200800000000000000000000, 0x12c8a68248880000000000000000000000) :=
  (s 78 (s 110 (k 5 7 11 0x1592589b63fbd09c146d81b95dd7923db024b2f2546eb9ae9dd6fd50bd9fc982ba75fb20db4db219b258adb3c66cd7435388ce530716f8cdd9ca6868b79ac1367d0d9ac5bb93b4da519d66e734dc2795f1990f1267f5aadfa69b9ce1309e270921f5382e19b4d1613066a326f7676b07ca4afeb5c705c53 (by decide +kernel)) (s 124 (k 5 7 10 0xd375375e29dab97e134ecd5315c96c0b2e76b17ba314d7058cd83d9e3341374e6bb583d9e09a216f35ba47bf79e0c4c6ae9f1379b072a3cd16f35b9384f0db5d2684affca5cb81e8fcbc9ae425b2dd874f374957e1913 (by decide +kernel)) (k 5 8 15 0x94c25d9b0f70bea699ccd26e84e132b2574d19fd71b5f975cd285e4b2275935b1cd3bb4d2263364733f2da6c258be27d2914f66a50a9b4d3a0a7a9accd6892bfa9f7d33edbf7dd48e67cb5a695644c0bca7d9f5ba07985f28dc26e984da691dd3f5e335c0e8812c7da927f199ad8e6358666f919a6286c9bf195c267c11b95dd3f5a8dfc8b6c8eeb3a526536ebb640bdd704c1f35c53b5b5be68c81f454e56eb9d0532e6b34668526f4db74ecb96dbafa3facb6cde44ed726c5736576ed6cbfd7e581674cb6e9d5325917e4bed966c34282cc569530d2a47302313d485776150f9fa5d85482ec5cd6ab499a39244fc6e320a2be8f4c9799b6cc2489e1ed4691781dd325bea7425a44feb59a2dd46b1325b74e6bf2fab (by decide +kernel)))) (s 69 (k 5 7 13 0x7add1d2e9ae7f5ba6062dc96effbff30784ddff58b3b52e25674c26eb7253a4ac76b170c97498dd2f1dbc3f48bfc15c92b1dbc35265cc3d8ef596a93c6ff926113eb915cf924b7ea6bcbf53611381f56a9f3e0e2df58b3413e5b4d227c3aac56d2d16ee5cb375883ed4d1b2da5de33b594a971e60992e1377d73bae907ebf353464b476df73ac99fd603 (by decide +kernel)) (s 150 (k 5 8 14 0x11bd7acdaaeb20402fd58a8ba4c27ea0aeb01fe6af0582fa01d67d692e329faf5605dad57880c6364a1ca4d308994c0fbde813aba4d560a0321dda87292b366f83e999132981f592e7a40beac15db80ed9eb349b8eb3ef019288debd498018d92a90b9ea2de0a12ecc076cd2b19b95740e2a6ebf490efd36cff3f9bdc63b02756d3609a6f96d97634df2c63729d18dee843baac668cdeaf05ca5d9fd00f87c9caf2bbc66d30897781f94f92e784987ff25cc5bdd6899a62ce9da46f31d2a55813abfcd9ecbe7dd395da0f2ebaad961b82f1721d5d56f1709a43eaf84e0b849ad20cab6990cca843767ea5473e6beb01a33 (by decide +kernel)) (k 5 8 12 0xc6dd706ab11a07c4dba01fd6ab686f108417e45931ae7aed82b5c59cf32503c007791f5eb3f4dcd1aff975601a6957aaf86636eb8307e13c819e7acc14b92364f16f8dda6e37e21082c0695b4d03957e1db3041b2e3ce1e38405c992c9004ada6d5ff3407c36264b549d792daadb2ec01cf305f57480c1d673ce1377e8849124b8da0b2781794f3697771779d309a41d2e38bafd64603fac968cdba30f8cdb3dd4b301f0eeb7eab5c14b24b6bb60952d9cf3d66336401fd7369737175fd6d34abd5ed36c166eb1dfb9007c309acb6791135c6034aeb9a33 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p23 : Impossible (0x2010100200000000000000000000000, 0x12c8a68248880800000000000000000000) :=
  (s 79 (s 110 (k 5 8 15 0x5983f1f75ea447cc1777eb3dc96d9aee8d364b69b250366ae83364bb66dcda6b4d9e7edfd459c0e76dedbbc9ce39a576969b6cfd2078109691dcf21dce50f11ae5db36e7a91e5a936da6936ae76a2de88d9e081be7996ab9b7cbe6ef6f98269ce72878171cf86d35d8547cdadd786f6a879531cdd7f7d30cdf254df99f3654a7c473473e94ca43cd69338a7b9b49d361d134e939ba45bb91a9d655da78fb4f1e54f199ac1e26d7e20df5817a389a949dbc7cac799cd0208d2a763466dd7f799a953e2218cd72e668a44e268b1469a95372dd305a1725a33b1a85cafd4817a9cbedba87c9641b39a04ecb4d92e722cf5ba78bb11b27dd6c86d364f2bc89ce7b31364bba685ce717e6dc784ce199addfd3807b64ab43d66e026714c135795fa719a57913e2d6b (by decide +kernel)) (s 124 (k 5 7 10 0xf4af7f4af702c09bb60f39a57817976bb04ddeb409ba6ebc299e7e8c7984c96cd3e573eb5b29cd22ecab9b5ac736eabcf4a7315a6cd005bf33e7e972e5ce1a95bf83162372b9320f3475a5339a192ae1244f8b (by decide +kernel)) (s 75 (k 5 7 15 0x734f8d372b3539be595653df9b5fa5835fd124dcce8e92e7a346bfd5d3945ee7d6ebe734e2132da5b496e8dfbdd32da5b74775f27f30392cab2265360bddeea6b609c276991c885cc1345ae6f5a23d31fb2c1c5bf6585764325b74cbe4aef7eb48e84c6641d4267722794da6ff24fd1ad9826694278cf933444d87373b523a720b8b785ba10854d353bc135ace9a16d361375e0d76ebcbbc89fbd294cd3875933 (by decide +kernel)) (k 5 7 11 0x7a4088a3455c4d5bdcfb51ae26b6d226e5c3c67698495777d15a91dd29cd0b16ef36ebda6eb0c9171afd68f08ed3539a16b5c4da255a35a933a777d220eddc913262f36cdde43e13c4f534cc87b9c66ab409cedd3a37b9edb3e4ed60404c17e2f4c74e82265592daade35b4d61a518eb4678cdb98cd4da2deeffaca6c17e48dfecd7315f2b3942f19ad7f93e655d73a4ace9973 (by decide +kernel))))) (s 90 (k 5 7 14 0x89b749cdd3ebc149f2d46a7046b70d406436db80e6f97a372d46ae6056b0da01a6b7318f82b590d36b9eb9ad6e57839f3696bd1f3394dd0a8a378a8b0e4a8775cd13459babaae6ee9d1213a4adeeb8ddc2e6f99913748d7ed8b55df6b28abdd156912068983e5eeb97dd36e6a96aed3489b4d5cdd576b45c5974c6f80b37580d0b (by decide +kernel)) (s 78 (s 144 (k 5 7 13 0x3cd960258b8b39bed5fbdd305e2765af57e5b4d03b2d21c4d00e921f3319b37d646fba644ed21426764fd29b789db8b79acd9d66ebc000e93a0025fd9791136ebf912fecbe55d6c1374afd906e132c3a62f436d6c9bf7caba754d368b795de0b2e98ad3ae75853d1ee5380b9f1b4aa6be675971cc84d37b2d8b73e1a616f9774c89ba608470491399a44ca7e99a6e63b6a80342e4b (by decide +kernel)) (s 150 (s 54 (k 5 5 8 0xe926024cae6136d261b2aba26333f4f95d33515b49ba413f2ceb (by decide +kernel)) (k 5 8 14 0xadb5a4c15ac4fd3c47cd99d977d27ce0b92ed3261adf3f0417265d72923c969348be031665b4b81422e69aac194d18c15ef6ed307e5dd37cd9eedda6e0d56f9675daded4db05f69b6d28f92b33da10eed69a599e93349517715ae34db1df698ad4a76cef692853698c6ed376b7436167473b496a1725cf39da59c1e485932b305d0f26453f4daf97a39dbf922739b242e4b46625bfcdd73a4da51f34b9d999af31876d3050a5b7706acce53b4c63769b85beb5525c426a97e76cff214a2b4a97c1b33ae7a95ef336c9f50c71aa6d4ee44e6796559a813e230dee40e7df73240059fe6e99a9ab9675cf31bdb4d3ab5a0ae3b4dee4c71ada3f01576dff337857a2f5c1b33ae7f966e41d21e7fac8c83be783231bdee48762cff374cd7c8eb30db4d367e401d68e4a79ef3 (by decide +kernel))) (k 5 7 11 0x18351235dd73afa9a1bd7d56ee979f6e043e783468e9cd6bb6ab6571aaaa5b0b699c966cfd25b6e8b9b2615361a6a43e6f3b6136a4bfb27d583b5b59db94f6990f2f47eb45bda6ebc63b2369df05cd6c173bf69f9685acd9db37dd0e69d7e5933627e9f254b372ae4b7cfba775ced44e51b885c965b6aff5b2d87b8ca5ff1656037cfe4998adf66b37cb039675cf3 (by decide +kernel)))) (s 72 (k 5 7 9 0x1b9bbed32781dcf728e9e67c935b03227ea2dceaef42e0b99b336ef3adcfd2fc435daaad6e7eb84f255adced98cdae4911f6b06cfaa30c59c2ff930dd7325a7790fc73b379df6ccd9c0c66edf27da9b792fc9b781fa64fdaff309367255cc877f5873 (by decide +kernel)) (k 5 8 13 0x56b375af778023dd1d2e9b27cc22226ef42e0b99a4791778d76b6a91b7aaa875b8b4ad73a23dd783548ede634d2271350b82ed65325e0cd69174282f279ad01ba5d3ccc89eb60b9640777a1705826dc76986666e41ced377d66c8473ac97f69a3e4be282fb9da783818b369a2b4eb84dd0d42b9d703acdd1a6e99d6d7b91bed439e08e6136d79844b272507c4d31ae7bac6bbcf134d86e14dc90f98d3489d93b4dafcef25fd97d1ba5c5d792f068cc1748ed4673313eb772a226e942e0b84c089a43b8e4edb2a22e671dcdbac39b4d84ab73abab27d5fb6ef22717e992f062cfeb (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p24 : Impossible (0x2001182200000000000000000000000, 0x80230240000000000000000000000000) :=
  (s 88 (k 5 8 16 0x54ced162a54bbae85f653205f8bafe932c06f93cd335c8f3abdf3f4df369a2fb2e7a9e03c277ced2a5c920319f5206e3734f5315c6ff57431dc0dc6e49018dfa9b4d31d8b7efb669b4e37ba30dc6acc1aac56e698ec27557594d89bfddd33cc0ba24c86d9678aa4dcf5cc0325dda50f3cb9f450403be764d32add3205a64098f75994a58f2b54f3662ad3aac0694c669254bba03db36961ae7816a580f2b (by decide +kernel)) (s 84 (k 5 6 10 0x95a7dd52a5fa616ae642dcf134fbc37cdcea5b0e76cedf66f97e72b5490bca4abf38cdc6f610b71a6768c6f9d0869d1725fa5c21ccb (by decide +kernel)) (s 81 (k 5 6 9 0x1729354f1e78d7245ce69cd93ebf6a9de7e34264a072541e885b6a77b380fc69b5cf45e6db3e4db38eed36ff00b475fd21e3badcbcce73a863fec81db991c925c03d2bb968d533dcb895c89f33 (by decide +kernel)) (k 5 8 15 0x1636585340f74dce5b4d6897f0994d7262ce103cb7160cd56ee372fd5cea4d5cedb4cad3e699bbccb2b9dbe24b41aa9f723f8bbf93b4a24b42fd469a377cdd2d234bacc9a69934d5cfb5266e86439bb8dbe429df33eef93ee6494f36ed75dae5c3e794a16b9b89a87b5725b8eb2aa5463bd553dd249ff2ca76878178a95fd7588ddc397292e5ad72d67ea87f67c9be1f74a2ac96e35cd9e776904e6e78d2eb01d8e569f7e9b7dcf8a59a5986dc95cbc5ce9973cb6a1ec63cdebba679c508c7769b3b8d5513fdce6d8d07cce4bf5dae9b2494e568d32cb4d43891c6bb5184742e66534e6dd14b2da897e6831e6e580e8b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p25 : Impossible (0x200110a200000000000000000000000, 0x802302c0000000000000000000000000) :=
  (k 5 8 13 0x937d27350b02ed28b7787ff632bacb9097e39c9cd43ef9a91f397817d945a3f0bdf345cafc6a5e2917423da83573e05b8cb6a1f39aa6a43aef91ec43f8e3d00b52d868aa9c19e44f43d4daad29732ad93bb895f3062cf66ab7bee5de97c6d9f396d42d3685695da7ce27e0cf281150b5cdb8c570f0e0c25f395a6c73e2e0ec9be4bb8139d01f352ee9e2e6d73dc0178e52735078be10b82d540f1ad55cfe75523f88381615a6548aa87550bdd9b9fc695c0d03c8e8ae794a9e05f8cf6aa8178b05e342f066a470ab5ae13205a9d154e831a78d540f94a77f1a16b9b92f150fc522f8a85c16b3716ce858d67b46f2502c2b11b0e5303ff227b9edcc29e2e2a978b8aa5a16f972f078b3340f82f170687ae6ccb (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p26 : Impossible (0x2001102200000000000000000000000, 0x802302c8000000000000000000000000) :=
  (s 91 (s 131 (k 5 7 12 0x5536e89b3a8ee64b58965fa2c0e5bcd1a6090ae2c1da2de8b55eeea9c0e5b8ee9e6466e1721db77816350fe4344664a35d2bb4e0f3691e123d1e6cdab92c72e7a1dceeb50e4725439b3a2fd2871a6c5c2db491da69b3566aa15aed71453360bc19adb3a823aa4d9b5603 (by decide +kernel)) (k 5 8 15 0x18a0b7729fb915201a9aa4a7e69a229fb934664354b71c86b4d5a853d466e5da50f6321f3306ce47bbfa6d21ae782db194e2190ec2b0daddeb324c89e2da44b92c0eeb9660f62e8badac35436df32e333afe928535e43ee6a9bae9b553f5e76b7321d8d23ed6c597702afed1ec7d56e5a0e156e141b50f94eb307e0d5285db255c22dc2b6ac07a304af22e53d03c920086091c0b46e5e64b393ffe60d2ec119fc972185604d4691706eb836574ea6a91a6d34e947aa4e975cb9b4d02c010cd477a475a2b3d668dcb51a45d36fa619ed7aa074a6ab66be2f577278aadf58431deeb346e592d1ecb48bb1634f99966ebc951ed35c73969b47d56c5da6e3b242cdc08db02ddab01856a3 (by decide +kernel))) (s 131 (s 83 (k 5 7 10 0x6ad5e3cdb3a730cead6c89372f929c39b8c0fdce71fb14ccfff9b3d297994f5398ceec643b5bdb5c6435cee583692e7a302cd3ddc33dcc66ab5a8edfe9cbccf24697bb31dca51bf25c66b64a8bb1ecde4a336a126a3 (by decide +kernel)) (s 79 (k 5 7 12 0xe925a03fbf33e58668facd1e010e19a3fb20372c87d903a1d736191a784d53d354fe9b0592d766034a72b4953bd9296897175b156d6cdd6d44704b51b32518fa1d73603cadb6a9d55dbe2edb6c575536e9ce19fed65aa372dd37494a1e59f8d23826cc59ca48e6c83a975db9491d7b8d25314c76a7345527cbb340a36a6994678d03a77da7391e6a94ac96bb7cca0dc6dce4b (by decide +kernel)) (k 5 8 13 0x32b40cc135584964b21b4d04b17246cd4b86ebb9c9532acf583cc06ab74e6b4133fb8c97f9d7ec77b590477f8bf12773b0c8ce25ed7ef2990fd53b95e041da43fb1f8f76e685c162372feef078e7ac1fbbb3303aad00934077371be6e900537c8f7fda0db31ee9900e3219ad36745929cd038267f73b135cc4b73ffe75fb85d695ed344980c86d37e9e9ea57a7342e0bc1fad9e4a6b4973b1cf81ba3b2e0bfda07fdb3c03ed74e7eb13742831dfab3703ed3b2f531dcaf5cffafadeeffb90dfef27d96c66c9f3cdcb71e0c0b (by decide +kernel)))) (s 83 (s 135 (k 5 8 13 0x46a9fe921dc1d137486b9faa9f750346765d69a5cde9a671b9a514fba24a9b8ee998d7ae3423fd5d6e370b147e04e6eaa9b1674d3379f29aa7ed30ce3334b1fa42273b54f29b44c5dd3aac554f0da3499b2c8975b561b54fbaf3b51bae7cf6b578cf3209fbd69f26d2b9ba98d2cb7267b4968b94dd674d7346fb42ce186f9c29c43f2daa7db7b2e48234a7e43f71b968b4a7e6b59863b65a74e66d590c560ed585d4f89b79f9c90cb374f5719cd32573c8eb991bed3520ce6e5f695cc83faf4603 (by decide +kernel)) (s 139 (k 5 8 12 0xc1ac5d7301cb234c1be6654bc9765ae5d930732e513746a4cf9ff305ae5c0fe340e33b1505ae4c0ffce9765340f60cfe435d37df24dad00f24c87993a664fba51d98365f2e0abb729fa91c9a2da5fc52dfa23b1210dcb8db95e9cdf8254fc5dcf3b4973d181609f70529b2d5ee2404c53d19292dd6e96ad8a49ba40f0c993ba024c806835cb90aff8abb305b55c4c4762bd415b1de2c53d1b6d126e5ba41bee7cc153d89299275695595d8c6b (by decide +kernel)) (k 5 8 12 0x3a716b160b548b6e5e64bad886f21a66ce4435be92bec0d664e07f912191d2c3b2ce6e3fcaf39bb4737ebea6737efb19cd28ed9624c12e32aa93375ba5ab3271372faa6180c7fbd5c96dd06f89bfdebffaa9dc0e4309ad5635af018d784ef98aba76b120255c8819ba6bcc54abdd28681f237c37b9d0d2a5774e173b5d9cd2ef77b10a80f09bf355a092ebe57ec1627e699b48eefaba6deeeb98c7689dbe2855973748de091c14e22dba635df3a1ad5d89f9d8cf9d67a9435af39a03b1e5683 (by decide +kernel)))) (k 5 8 14 0x1fb40f4bf075b950d653d1ee640394f6fba501680cab2190f5734ae33d595953e77cc3395825386f24ab3c5d6694cab2cca80dcbd1835786585d64989ae7ba01ba5537403be67cc923b6683b6a94b6262a6c0af5584c5468073e694c1e4f26fb649baacad0beda2b1cc55d223f1fc35b4d46ef452f1b639e0c868de23db9fb9306439ce1d968dea7e09e65cd1b97335844d722529d8d62b05dd692fdcbc1a176946ee970e7e0da6b9d4858b9be67aa991be26eb0078cf929dd56b77026192e14f766ed21be32e770eb751b75d330190ce694d56e53759e33d1b97ab0c332589ad780f19fa81f4273e66d3755d2034660a973354fde4332c80073984d0043c66cb5ab85188552bc95ded39a64c7413554f29d816e995a7cf46a53fdbc5ce99581342ec6a3 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p27 : Impossible (0x2000582200000000000000000000000, 0x80231240000000000000000000000000) :=
  (s 86 (k 5 7 12 0x1e5ebfab9fcc32cf3a922fe10bb8d47a9ba89af43c992bba561328e98febffa9ea6e3be7636ef01b89b9dbd4c92e7946ea912e923f339da0b483f54c669df476bbecff773eb247d3ccb99e137e683d4e3753aad55d3d342fd56b7ba6689e3782acc126d72ed3e312603 (by decide +kernel)) (s 84 (k 5 6 10 0x11348bf873a175392dc2ee2fbaad2a2242477f55e0fa399bf341aeda615fa3607ebfcde16d5ae5cfc634e56d57e5235c9362a34da9673b76f6ae2cdf6a881aad63e8d0b (by decide +kernel)) (s 81 (k 5 6 11 0xc41d52e03fdd72e700a352d09913846977ba5d2c332d1b975fd7e1cdeaf6361207dd683739f50c770943806e643c575a83d1c20089f33 (by decide +kernel)) (s 79 (s 118 (k 5 5 7 0x92a7ae6acc0ca6ad350b31feab753d1bae653dd3 (by decide +kernel)) (k 5 8 16 0x6640f4dd66b1c68cdc546803e4c9216bf99a7119e130408102054ff2c50189b054ff2b5df5306999b3fca37020a645f3caaa9fe485e28d33203a670cfd2add8e537998cd89bbcc102c260815560d3319aece16a3702ccd3319aecc298ceef6815ed02c575de78aebbcf1378aebbced77d4c1a666ce76a37020a645bc66f9e612493bcf464ad79562a8780ba60b54f5a07ce99f242cf3f942ebf68943fa983e7fca160f9ff285daed1287f53c4d83e74ca1784cc7799b3fd309d2de9a0dfbc89a589b71e651b8134d600b469b8c29dd639b89ae743c69134071350f1a39f3203b8d94d43c699901e13cc80aaef99f324d6d5192f3093a3de6f95cd9902f4c0d085b5655aac1f421e0059a53 (by decide +kernel))) (k 5 6 9 0x7cb4d7a78ae3507a903d0b19a25a6b93601b0f49329b4c71714a3904c868374ed6a3752badcbc51a1646803cce3741a05a17ccd6b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p28 : Impossible (0x2000502200000000000000000000000, 0x802312c0000000000000000000000000) :=
  (s 99 (s 125 (k 5 7 11 0x255d6a56d94a150a1260b4a6a62cdd5552bf553a968b439faa9c283494590e744e66d5370ab550a410aab75ad552b16703f55573c1683580d6a7d6d2ee4b3cea94ef460b59edf188e7cfbfe48ef5d43f32e695dd3 (by decide +kernel)) (k 5 8 12 0x1ed5aea4a7baeeb75ec7590e6d345961d5a6b9e4705c345ca83990e9275ff344e0e0a2cdd6e9acd72e0bf4c669d32ef5484e57ebd5767f3003ba2c8df9cac936e70936e75d1600de5cdd995644d1489e527452243e5c0ce6c93f3c4d325cfcc802dd9e2d3344c93d3c4f15d9c0cab49a75dce8b5ca6bc80b167f9afff136f050264aa782c162360f40433af54a3ba615ca65478dcd468246f0aeb2178178a17e93766998201f3346ba4bd7b1a85e062cf5ba615a8c94084bdd2c6c9e0e2c25ba615e648e57faa37738930e6e5ccd7552c724b0353e90b3252553ad69574ec7e3 (by decide +kernel))) (s 123 (s 83 (k 5 8 14 0x1093cf96ede13e009a315c686fad4a6f4e4bc6e9d4ed3f571b029fa4dd4bf372605a8e56bed6657fdd9d4d39d77a6a40f4ef6bb04dd4d19026d24afd67094bc59e8f09bf341e2f66bffe9e27f9766fccf2edcc6d8de23b1fb87331ac5957033caabd30da64d2b9e5c7758d3e4db30bc35474c92b9be5ba5cc72af8f2819675baad4ac97eb81f54c3d1d136da45e071136c24a7f4dff30302dd99edaa3dafdc87099fdb5f9acc0bd195723 (by decide +kernel)) (k 5 7 11 0x422a9523c1b07bf789a95232af329963e0a462352a4e84dd6ea54ba5f232ac89e664212b295c3591a61cfc69b536a2486907e6dcd12ecc69f33056384d528278c6bba35239dd3dd705c4d7ee836c8d3e6605ccd74957e7256dae08992ccd02fc6a39da8ac585cafd4ea709f337e6833c867ce559e6eb1a763 (by decide +kernel))) (s 131 (k 5 8 14 0x96ebdd7275835827937587369ae7b4d73c63f65b2e0d017c9e4a712b09f26d7e37802ca674775e9ba639b06af61bd37eb4774ef99f361ba12994d621644dba725d8c33072cdd3ba87ea1365c240f825eecc76eae91ac9407630ac964029541ee8aa8df59758d62360f634ab29bacbac39a64bbba5d27cc94977206b02dd2541bf0bbe48bb6bf1ac26b1e734ab55ba6536eb1cdaa82d23e131bd0af99f3a1b0129d8d138a8d54a80805ba4fbd9c6bf5a042a83dd24615bd32553aa92a37faf5929b2ef4c6b0cb80e7335cad365f9ab488eee7e3581624dd20addcaa0e24b1b758d6196eff963c4988db2bac3984d2db24e7fdb65acb1ac0b2dbeac5fa9ed22ebdf7bb576360ec59560b4fbdd763f5a042a83f8d25fd97e4f91f34a5d6158d3 (by decide +kernel)) (s 83 (s 135 (k 5 8 13 0x9969b04434cb9088d34956f7a5d79cf4b92dbae4775d1b2dbddbabd2ebe656f44bd3baf3998ed96f2d11d91c09caba536dd32e7633a6ea09759a78cd49c82bb7f0db1034c8df216bd1f0db0e9cef616b7a113aafb375f1cef85f463469a63f0211f401613689a745b8b240a62ab5dd3c64bdf75abac6b6ac87aa5054b4776d375483f041ace4a5c15cef86c1c5516a900acb9a167096beeb72729923816faae40a74ee98245b8d1325c6aeeb218ac1d69b6b6d31de7365a336cb6cdb7b3c87ae31dd82eb168c77d4f92b79ad166136e9dd58f4603 (by decide +kernel)) (k 5 8 12 0x15fdc2f234af02fd235f2d05bd4c06081f6ffbbc9c81bade08086a5536b5e9cf1f655caa6d41c8b9efed426034da05b782b598ec1dbc0868abce70c4d71fc1a15ed7fda8fcc076361e29ed7ee833db23053db2721c258e059578a9b5062cccba5ba963fdfaa37913f1ba0977aa02f9c93ccddfe349760df3ccdde0df3afff10477a1cb04554fb4e5782c0bd48d78b993a6d903c69ab4c80c7360901553e13cc82c0b6daa43592eec6ad35e02f99f344a25c635d968cea5f9001da6cf2e427990581694f32b34ab83e29ed2a32f477491813 (by decide +kernel))) (k 5 8 11 0x66580a8b36aefb4afc51670304cb47996e664e992750f02da9d235c07996a000dc6f5402b3be60b493eb416357800eb732d1a533e6536ebdd08d3a555d7ba1ac86dcfe0f21a3590d32436e7f05b2d1af47eb54f82ee499f5a39b3ef24eb609b9417a973c6b42f46ea81efba5319a26f716d92fe78dcd6ef7d3fadd34e213227a911a090ee988dc9b0781c8775b969923ccd72166736afd186d83cb6cd395b8dc0b464b496cf392ee9acd8239b85dfb9f269e2e8eeb42ec6a3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p29 : Impossible (0x2044102200000000000000000000000, 0x80231640000000000000000000000000) :=
  (s 103 (k 5 7 10 0xedcbf160bd1a2ccbf9beadcbe8695e76b8d6b1573da51bda689fa7d34cd6894f2b1db45e73ccca6e3782f948f05f2f52d061cda689316c2709df321aadc8690d9ac97709c2e1b66be9df3b269465bcdf948f6902d4b29ab5baef7a1a8cc39e5783 (by decide +kernel)) (s 119 (k 5 8 16 0x42d8eebb6abc72680a3cd481c52c6f35ab9b999ad351cec4d2e77db85b5cc9366b04cd6c9cac17bee87d524fad129e021c16d34d894e661e93876a1ae56cb95f9b4af21c1724c868cd5be08cf73995ba63de7224cabb2f399e34d1ee2421a83666436ebca44bd96fb93912f3cd5990d526435da2b67b3389b248e0de6a479cfd61cd59a7304f26ebb0d0b2809b964b52b8edcacd69b7ca5ac9684d418ae9d29ae6c76a965e9941ce483fd96a70e5229b8dabb1b4dfe57fe72c358e04d968f369a33bfe52efb30e9c78bcc87a9cdd449bf3ece5eb353824ee8358579b472e5a1ed355d86d2fdcf618134cc1c8ed944c53a9b0503fa3663cc96b01e2042c4b (by decide +kernel)) (k 5 8 13 0x2ed717c3ee3b4f9a74a63b569a8932d32b39a4753d6bb32df29ab050521d92872f9a6dd57ef63120eeedf6e34148e8321a4b6cb0da54ba0f3afd85b5da8712277b7d946e569cda672c26ff52c3930581ce44925f5261fd4ad6c369b277593b1c6779cc86bb74aeeb2324dc4d4afc90e38dd646b4c574f74051272cc098573923da50397c50e43e668b72f23ddfc8705633602178a573585bd95e79ce1695f5916666f15e6836670e1ec42a7e082caf843bce40f0e60dcb850b567ab091d4b3da1cc2bd192b5ef94aee567150ad4b7c9b771bb72b0e649d92e87b929f6902da6b9fccf0604c4b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p30 : Impossible (0x3004102200000000000000000000000, 0x80271640000000000000000000000000) :=
  (k 5 8 14 0x1d3b5d143ddbd29134264b544b64b1c877bad1990d926ac66436e826ba7cf0585356790bc4839b3362f6b5814d227a6efb264bb74952f9acd122cd225d621f9aa44bd9a226b95746f88865bcdd8213463b3ac89319d4d2aff5d56e59c4d70a95ad52153446fd932017b3aa447eac474953426a90abbd19bb3c65b3acc025bad99ea95fc942e591eedb2f9b5233a2e12ede068f646bb7f5dd72ccf9fa8977596e75ca88a9325b622c1cf967ace951b9291682c2ba2fd44b85ea912c399e698fb799278935cdad3 (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p31 : Impossible (0x42004102200000000000000000000000, 0x81271640000000000000000000000000) :=
  (s 103 (k 5 6 9 0x10daa83d326b72fe6757ad70d9eab56f39bb5d561ce7259a7b9ad62fb53930d9ad4cb81cd9665aecbb4cd566cb946e76ef3f481755e0c66c77da55b57ad6d34fbe558dd79b87325e6f395af06b9b (by decide +kernel)) (s 119 (k 5 8 13 0xd6e1795919172bd542bb4a9c4ba5beea99ef61f19ac4d6b81aa7d8d9264aa405dd8158d65983c6866fde6b60b0ad736aa6b95b6702936686c3307fcc1234b9af9deec960fc165b5555e4d7ee19f25a9aa56faa73cdcbb260a599035b4dfbd73739aaed41be7355baba8d72386e8b9bb0dfa6c85782409897532c98d42f8247e941b139a71340823446a13fe57eda6db769b84c0bd2ee268e4776395cfc0da6597c5d88dc9f8e6d22589eeff639ce684f10a13fda41223f0ad49b93a5c9fc1399a8e2988d6c85639d2f242daec5e6391278813fbddf53bdd02bb7d8d78817b1ae402057d3408d95bc2bbedc2a7d51ac2fb7dae6f1b6ed437d976c9e28b6c0e6f54e8b9999aa8246ffe655acd398240989753c646b8e5283759ef83759ef23627a3 (by decide +kernel)) (k 5 8 13 0xebadf0ba57abe46eacf17338cf9ea4c914cad66a97c388df2697fdabcf59cce36b30d549eb346a379b91369b97c0dc1a17134ebb4d5cfb8df3e5d7995c4d41aad72d3e4d22755d8d478b6debbc0c55ac368106d5ee35e1f6368d7144e63ecabd5c2e1b56a4e64f39bcd89a2bbaffb51fbc4db6ee50b5635d8fa6bf789bb555ca82d5269b40a0b918932ca67f9da46760de2739fe393a5dc0d53c0bb4b9016a9880b74f4635813251dd73669ccdd72faa52e132712f05d0d75b39d354b501752604e4e139c9ce3149058e1127a3518561b48b86d42f162e95eb3b5a653399b83c38cce93b534fdc2bd18e4721b50b72de6812141dab4709a3e12d5d8c09d2d61b93f21c15f0d4af49666e415a39da44e72d4a2f3c9085a8c4b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p32 : Impossible (0x2004102200000000000000000000000, 0xc1271640000000000000000000000000) :=
  (s 129 (s 103 (k 5 6 9 0x1a95f73d626d2777eeeb67816e5da6d26b64ab9a71c71b52934b9acbf1b65c8f2e7ff3affb6779f27a947871cf5a7e743 (by decide +kernel)) (s 119 (k 5 7 12 0x177d83b541e95e76fae024fc120b5cd92b5e35b65283524db21c6cb66062ce9300cf470d556cbe0ff49d2549a3304ab059fd7036ef95bf7a0e26df25679c97accd6f6c96b5b96f36e7e43f4eee7fad575adfbc285e2be8b7ea4d5e7e218a69c867eaeaa7e5764f86b9ed9aaeb5bf3518ef61d390f68b49a23b85fb950eeee76737176a7538bbea7ababa3b5da131ac2b (by decide +kernel)) (k 5 8 13 0x317b73f29c8b586d72cb17709b4d4cf9988f6e7e53b46e9048b3d64e54eb5fadcfe5509ed3548b0cff49467f7aad50b996b71fed79b034d66b62e4bbb2694cab2c47bb5dcfd4e1ca76eae7b8e3692fd290925ea5189e8e3688fdcfb9f94e51d9605f8ca6c1eefe4dd7e4dbef9264dc6137ef3222daad39ecd20cd4b1a54dfba5245963bdd51df8df73b4db536cbe5cb9f90ca763ce523cd4816db46b026d356a76ced9a78cda6a9773d84f3382ce6e5e82135cc5dca4a7f09e674ccf6d920ea96ac7990c12e1384b6cb89a3cf46a359a0bf5aae177618ee4b8d39c275263bc2ff565f8c2b (by decide +kernel)))) (s 135 (s 96 (k 5 8 15 0x3d50fa229faa7d60b827136d7ae97ee63b8e01086eb74bba63991329a2dd4ae6dd342f9992d94ef752ec6ae6f1bfaaf74e217227098fe26ed7b28264b0972f007763b54ba2427e384ce6e9c92162366f5cdccec6936487dc794b47767b6e7709e66e9b3dd335b9384f371dff57759a4db9ce76daf55373b21ed337e724ea663bec8bfca7b24d568bfcd6c9311d81371b738770f087410c7ffb4f83cc9fc1399d8c863bdeae8b50bd8f478b7b956c374ef6331ff8c2b8553eacccd9c2a3619f370adafd66b19b6709a99b1e563b66b4a625ded36e940ef63638b9f8676c9752e19c3137f9a8d93eefea921dc334e604751da84f26b33591cfc763847b9b7f55aec6f25090427f09b85c876fcc26a935cd856337d5999b7c48e6ccbd2989743 (by decide +kernel)) (s 78 (k 5 8 12 0x34d5ae1cf596f2059b4dabcb6d5f6fb69a3916784c777a9b3da6d56e4c76d97b32c96645960b67d3335f3cd68ee8c4e66cdf55bb4f6d563bcd4bcacb6cde99aae8b9caedaafa69f75af25dd39caedaad33937c10ecb3b3946764e4b49a07c8c59cf39c9672be45b9cce54faaca6ad73db97a9723b2dce54fdef39a2d2bc0dca919f354d934db2ca466a991c970319b274ce563b66b2da99caee9ca55217906c66dd3d3dc9aa3c734746f74f177ca5b50fa063b04c9f99dd6f951bdd7afdc335498d9ee8dee9d5392feb (by decide +kernel)) (s 72 (k 5 7 10 0x4a6ebf1c72e0a0b6cdb9296a5336b1660a744392d9165e8ca691dcf9dbb40db6790e0b4439dd6db60f051670993d5f45c268b1e65082eeb9e64b52bbed9a5d720166b09a9909b05e1379b34eab19b741447dab3e4b818282cd68b4e68550f94799770516f5cd06a95a0282b1304ad3167cb8d0d23dd6dd27cdcbda52ca6e1744d37a3e468392feb (by decide +kernel)) (s 144 (k 5 8 14 0xf5a2f442788c51cde5e26af3ba4cdd206fb428d473e1425fa447b58c6e36ba6d231b69b69bb7dda7098effd8ab44a0f6e6a973c4fb4d0e074bb590ef36a9e9973d49da6eb8e65b6ebf2c9699f141088699406b65d3334ee9ca6e8136abe8d0ba9e37486e975b13359e5d7e5b2f2573bfdae5e8f527498145740ac13b49238bac86e5be6182367b971cb0a7cc9f45fd68b12f1447b592b110fa7868be56f35cf74d7368cc77a3b66a86dd0876dce56c0fd50fdae9345ddd7306dc55cd88ed79d2549fa94dae7eb03da0ac26a1ca6d2689c97758b3 (by decide +kernel)) (k 5 8 11 0x146971152dd382e924f9c175f1c94e42c2653da08534fb990d56c8a4b1394e5f24434a6cb62b8e4799add3e5bbf18a9c174e4753a4dd2e9899e43bddf49c039a2d3375e56a99cdd7259add321b96f91dcf931df579db1cdf204f6b95b5794dcbeca4b90a7ce5b3235cdda51ba95a61bced02e0bd9a45f11b65c8615dd699cbeaa8ba5a23d5efeaccec60abcf5666a482e5357da64b0ae96a93942ba2e735565839da4bbc96cd73d1bc16b354f820adc6e5e1ceeb818b3 (by decide +kernel)))))) (k 4 5 8 0xe5aeb6decf927535daec027091f9ba1492b307d642bd18104b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p33 : Impossible (0x2040102200000000000000000000000, 0x80235640000000000000000000000000) :=
  (s 103 (k 5 7 14 0x434869b3acd672763dde87ce46ea4496bb21b64de6b573665425a3dde87cdf9baba9f361a6cd29ae4aa031e4b9db07ce48ba65cbb4f33c1cedb105658173b6092ffdb737dbf3319b058739cc941e99826ad13b495f2c1783ca3f3b6f9fa8fe6ac9fc179db9ce89873a4e0d19a8da4bf3f4871a8f9ca68e4492dc6a370e05a0d14afecc0f9b8d3 (by decide +kernel)) (s 96 (k 5 8 13 0x272bdc8be67999ad42d96c0b3d13436fbcb1f9c4d16e7cf2907a9b3da6c97b0358d0098568b45ba1fc9024cc12515fcc0a41c309d3ba29ecdc96d9e94d0bd1e28d35299d174b1a1604c4b4da5444e66359d18162b3417a2ae7dfba707215cf9a27bbd37cac7225e8d07434af4da470a12634f4b15eee3b62ba5309b88b394d2f7323e214b9b4674ba7eeee341c2d8eee751a57b9c47abde72ace16c1cb98539264b6384bbb4d0a6158d7296ae2dc66e233f7ef591aeb9e304c46d2fcdbc1ecdd2825c0c76a0d1a1743 (by decide +kernel)) (s 75 (k 5 8 11 0x1f3eb64e7b496e53b3ca371371f15fc9ea6e4cd6a9ed3466e530a70369b5ff19a24766435c823d1210dcb19b95c2bd922d7291e8c0985709f3f4e2348e8b5a6fd6adfcb47834cea707cccd694fece2360bb485311ba7c1a162582e1f1b3d32c389b0580ab2269b5bbc4d56fe5a3e6709f5820b31516ee4c86bf721bb77562eea74db2b5275cde8c2bd2ce681106a0f5cac8729239a9ad92f8776655913fca9e1411aa7852bf725ce68b7ba3967b7c94f5cd08b3766159ab4d29fb4db7db9733778d371f69c0258c46876aef2c8237342deb (by decide +kernel)) (s 68 (s 152 (k 5 7 12 0x17b50f1a44d04c8d1691c6809857092da34db2c7e822e9b433ee70ae47a5ea573f8a772a0ad3a339cb8c95eb89236e5f031da831ace6a1d9b9af9685d4d1be490b96435005723a1f2c03596f136b9a1634b4fa68797cd48deb (by decide +kernel)) (k 5 8 12 0x3e4688944c9c67e3404c2bc416dbae60bc6778ef3d2c733971ce600171ae9695e0442f56957a46f0ae4743f4dd71bda6817a085bd7995eecc25ab9ab2b9abfb74e479969b23026158e64e19c1628982ae6f4bb4cad5cda37b4b8da69cdcac77a24d158a069b4f83dd0635c2cdc96e9fcb42c94afa22e621b74e4743e55ac197dd2728b7070325a04baecdfc90b1a1295f5358be5f44e12b9bf481285d391bd7f4df23499a45e4f99b1e97696cb647310d5272b7d8c7f96359574304d1c68d923a6d2a82113951ef4391e67d23cfad7bf9216f5b73 (by decide +kernel))) (s 152 (k 5 8 13 0x51d5be4e6a4746e8439c12312e9626d968dfd43bae61a7e912a56253c2b91e979b702257368dc86af76253caf1ac12eb74685a646f4cf335a91d0e1287be76b7ca9f47226f59476049d1369920d604df20983c2a4fa3b4a9e341cc8c098974a4342b1af4b5973bf70ae47a5c4d53eb324dd42b29aa7ae672cc6a9e57c1637cae043a16a3569d5fb856eb395cce58d723a1d270728d63469a17d0e5227233535b8dc8d1674913e06eb74d0b7aea982529668979e72795027e94daedd124afcf4615e979b5ce87f48906b1c9174cc970a12723a1d248eb342b8686f5a93 (by decide +kernel)) (k 5 7 11 0x13b7f2476cc8f47e91af5922f2312d2e7699e21b2a2421ce539be4cf6e5cedadb978df2b8352e92e7f308b655da48bf204ba1b664e4795b8fa9f045791369b010b9ca14e6463ddf3e5690afe7916e73d4d07437ae728b75e47691a013d4f4dd48b662615e96535c4e40bd2d4044d668931ae1d3a642f2273912723a1d248e235cbda53324c8615d07afd3ab53245c48379574344d07adb9a93 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p34 : Impossible (0x2100102200000000000000000000000, 0x80275640000000000000000000000000) :=
  (s 120 (k 5 6 10 0x699bcf227bde8394b9f69b3e29c23ccb6c116da3ec6bb52b857a5b6617ce5782ed47c90cf9d1623badd307b3e1227e705d2d8b (by decide +kernel)) (s 123 (k 5 7 11 0x729ce65df7b4e6a5392f46b17fa3516ed5a71105dde6b7525d97aa394e63cbbfb2d79e7542b4ae4ba50ee83506a73e65d68917f125c0c36a376abbcf3635284725d9745bad0a04f8e4f1cb1723 (by decide +kernel)) (s 129 (k 5 7 11 0x4321fbeaddf6941c8219a6cf4af778168b5d3f5eb1a86b95f574d9605ca40f0c8d615f8fd5001056ada6d374d4b4543873b1ac5e8f529972e8f91e312dd3693ce5f0392d16892a4d9d2e541c26bd372d06796ab498d767a0776a34f2e5ea42b3cb508ecf2d43bbb9ddaf5098d609ecc972ac5c8e87eb65449903feb9d107494a4e5911c2bb4f8e920b25d0deb (by decide +kernel)) (k 5 8 12 0xb375e5251f2bf3bf50b6d8eebc52bc8bc35ff02e67eac5c8ba2409068588df3341dd16e9c264b2db6537a30741ca5a6d9744d995644cf6bb214e615d2515148774dd6a1e4b42f6b7acd44e09a52a63cba296bb4fb9e46b9c89d0b351a9ae55af19b032a56d162341873f5b15db247ecf708e135cb418e489aa3cfc0d6135a90ba1fa796dffcb84cc6c0cd69f75a5974584d46e2c2204d71a8ddcb23d0d0613438c5d521cfad0b11dd64b53377c0eca550b1209a8ddcf9ca66ef81a01ad0a86c5bd3 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p35 : Impossible (0x2400102200000000000000000000000, 0x80375640000000000000000000000000) :=
  (s 131 (s 120 (k 5 7 14 0xe68f55b0424cdbda509235199edae67c73a25894c4ad558b6db15f3b90d25de75ff0250ece0b04824e9a0c72e71ceb321b8cd668976274cd5b00e9e96b4c12ab8b15d423304e337667b41384d7263fda3b304b85a7580cccf9aa4134cd69da51bc062e0ba4aa85f8ce2674d2ecb5504e3a58ed51d76e15ef07d274a8da9d0d808b45ad799a67895abb38920db9913 (by decide +kernel)) (s 123 (k 5 7 14 0x3cd56e44f4d96095a657aa8a2d8fb991f55736994bdeb41e8d21d67118b7772317222e7cb9b7a6685d56d1716056a329b0704a9d3895c4d6ad06e33da736cf65eaa0fb6d894c130a5181773476d94df5cd2f949cdc42bee69419a6cd15ae07636cf434fb9b7518ed41b5745bab717367bb3549b754d96a93efe9b2d040d4723 (by decide +kernel)) (s 129 (k 5 7 11 0x96e77cddcb6bbb9ea738a6aa6700d64344bd237448ed2a6c3476bae1382f065745f2e0e5c268dd286b81f2a51ad1e79f4d7640e6a463902903bae7e8485aab52b9ef73dc529da127bb6da3f971772a97d56e0784d4b25b69ce6ddd383973b16110bd3399a3b90914e0b25162d39f4a4b5eba1e0d167855e6aaba05227bcd1b3766a3 (by decide +kernel)) (k 5 8 17 0x3581b944374814719690a2bab1d01ad8698daaee5784dd8814f7adb2ddd4fba61ae7c1ea5835ca1f85c95f205d1335ba54df67254d9eccf0bb12e843b5a2581eb466b991c0c59ba4d92b77cf30536e8916f69fb2c76b73b9b3cb0f9b7c54f16e475c8b7367659f384883b6c3eb4aa6b95274381eb394d3765beca2e26dd31dac4da692dc2ea7ba706e4d66d33e51dfc2d426e48a73cd524b4272a79f3d3431cdd97d354fb3f6bb86e4a4f9fa6868cc66f2d172381ad6ab573fde879b6cea429de4d1a7bd1b1b4dc1da5db251b29b07d5312d09babad16b983ad48f26b852c719a330ad2b842866d1c2f4268c7389bb5e0b850178bb5d08158cdab (by decide +kernel))))) (s 103 (k 5 8 14 0x43b7d25eb23d674a8868d357bc4dcef649cdd337e96036ffed3573e34fe6e9ba673c2db4d01ab4ed36a7726cb6e7fbc85a1cb2dd335c4dba6a775a3d88a789a83b29cedee951cd7a5ba66f84ed193d5418d321f33855692e37c539a13edaa9b1f3351825420738130f17173a17c799a8c95b2959ad2bc66c374a58f99d17a5913450e7a412e3c40b76ec3ddb67cd3b71a6534fb8d729ac5d170b91d06d58ae5ef5ed69931f927649d9f46d9e1991d32b99eb75bafb40e36de60b3c6699b14453ff5bccc0b51a176943e72871268a9c7be0f53489e971a0d098743 (by decide +kernel)) (s 96 (k 5 8 12 0x156dd784c77e6e44c129c46ed360b42e26e2ae642d56ddfdcf75ccec7db5d28dc6b0be336d37634589b85b74da6e6b0dbc99bc86a9b3913ba61582d4269aa9ccf330a2273b5a6d1685a8c4b549b7a1a7dfeb538d226b97cc81582196d227990ae6bd2e76ced19d0dc86e9aafddfd39f261b8cd5cc43fb4fbe55375b86f396a777b4e763549b754fd72a85e8b0b6a9b1a35da6c2b54a25999b712e572ac68562424ee6c295ce48bae6d8743 (by decide +kernel)) (s 75 (k 5 7 11 0x2130976fa594f5b86a25c0d16eb5877aed2a713c86ed1fbbb751a5f3339b657481aa5c2247eeedd4696eb65f059e68df9365f94cf352deb0ac873b68f9a4cc91b98968d2bcf6d1473252bdb9a66968b91a342aec78d1edc51e9644e66d1731ca66e70c7f620bc9a343eedced3b7a9ea712c96baddac684704a7329b07c2ea7ae6256e6a37ad0b (by decide +kernel)) (k 5 8 13 0x16953d644b4b9c86d518d10f7ae56d7b73886e7b644b4db078d393d6a704cae5f65b45bc4eb237c89e624e869b5db85f4341247cae556f0bc8b8918743757eeedc2fe4ce449d0deb99aaa41ebb9e9073db6c17b9ae5bd6a7b499e954bf2f2ac49d0db9a93c48e1b46967aff86449b9913f4d9ebffc923bb3151a48e2615e9ea9238d4aa130e8773459d91278dd2c2bcc91d0b75426024a1bd61b58fe975a45c4b873b913320afde6be2643486cd6fddd9857a5c387f7ee0a436da35dcd9e2e661d0f33d99aee817e650b9561437aea9a6d257eeecc2f952a26458b595fa65449b0e874923f8d157eeecc2b1595127437ad499d3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p36 : Impossible (0x2000102200000000000000000000000, 0x80775640000000000000000000000000) :=
  (s 126 (k 5 8 17 0x26d96472e6a5595164b4483e9be925afdff3de22ba856fce46834a9bb6cba5b8342bd1ca4098e728bde9695e49d5bc2ba5d9131ad66bad93d0e97e687be4cffd5fd2ab64deba2d7235b6504ac1fd4ee957868575cd34e2819ae7fcd1573587e97a9df39cb4d51f134cc129c87b078e20fb9b8d7bd6f9cdd353bcd42e79d534ccb238eaf4a340e7e1b45cad95aa355ee73953ecf9c85f1b5eb51cf31ad499d389a2de26eb3a504866eaee588d53852d6aab7bd74588daee7370bc1c46e5734ed7a0451abdd3855b6db7fc1d32b5857a31ad52b951af791319af5835ad8a4755c24b25ec216e35d2c5d0b4a6b4aa8482cee75cdc31de89cf0b497581ce49d66c76343974158d6d590d2a5d3f7ada94e93745b5c683d4ae489a1623 (by decide +kernel)) (s 129 (s 122 (k 5 7 12 0x1d26b74accf254c96a91725ccebf8719aa0d13d69d2e8c76fd7d360fadae70a7d7033da55c128ddcf7a566a3a2d137bbfb9728f5cc4d2efc97a39ef545e13be72b7536bbb4b1f84df9a284d71ae42690e8b12d07c91e5670b8eff9373b21b6d2bd36a6dea609b2615e8c6b5c8252fc26335e90b54ba5683c123 (by decide +kernel)) (k 5 8 14 0x94951868d7646f8182688e68d765dd63bd9cad71adb2ec45b77e07e722fb1ae06795aea7c8d8b19b54521d789a75dab11135af45a9dc468a77bddff3a5d5ca1acf6d4d62e468a7372b1273a6dca1ae40c6cd3add2aaba0d422933ae4a1424d588fe765b0552e896ae26b8d7ac4619acb7352f391223b56735ef11e46c722173e9910f5deed1692e5bd2e72849c6eb516ab9d36a1ac1275d8a4765bbe6395cfbf32906b9e25caae652c72e78e46bbae560ed973c69e9b165cd06895731a42eb31b779e58b1ae4193 (by decide +kernel))) (s 132 (s 98 (k 5 7 11 0x12b0753e896bd2a4cebd6497b950745b006b02739420de57893736c9f780eb75006b9c88dbad472a3df9cc0d0674cb9b65d8d91aed24bf1273badd6d91ae07e951d8d7641d4f2248fc6990bdcf4dab5b4da2e7235b4d1e39e391ad070a772a21722ab (by decide +kernel)) (s 94 (k 5 8 13 0x1aa73447bb40bb1329a2773c86cb47240e9f0d61a39f5bee8c4cf6f821b97692eed5e1c6a3c4ebb67b991dc691f5bb4da4d821a339cb8dcb41b65560e4138e592d23a26ef273b1a16136122fdd11b84d25feb3ea6e7d87536f53550adf2235ad195b2b4470ced32b7a8f36adf05cedc2e134fbd13d66e5e6d72b190e8b11aa5d1688dafdb5148e45cd36d57e902e134fb8e54f4a703c5a4113acd696998d53dd3b270b4d29bacbcdb976986e14a740e4cb2d485a4d69b75b69b5fb3a734ed25dea9a87984df0d464c6b (by decide +kernel)) (k 5 8 13 0x1c8f7a58a6542ef4b4b14dab4da7c1182ae54f03aff951c6947d2a9b98d53c0e2992d25ae33660a5b640940cb2d5458f352e72e3cea72ca965e35da468b37bbfef2b7cfb945a6416d558d11b2df38804d577bbfe66b2c5a4ac1d4b757cef3cbcaa568bc8d9654e857bbbe6f9e4c1caba2559af95f732a6f97bee6ce5ab45a9dc47396bc45eeff9ce55375b1edf366903be769a51660922feb3abdf2d5be60f9423ee6830e60a0b7de69aa6aa440fd2a366e1d733578544532e74a6de8f839a8dfe28a391e310e30505be4d395a7c1295aac9bb7c91c0d86a3761a5cd5513f4fd303f1b8d4b1dacdd490068f27971959e6fbbd60cf6817aad46b5dd3 (by decide +kernel)))) (s 135 (s 122 (k 5 8 14 0x54a912690dcfb4da4b98964b60f6ca9354c14177e2268f8272cb9bd6f35cfa1a53fe643721bac10b1eb7529a178d6c342f126272b0361b811cb85ab8964385688a54debaa60b15ca750d057be29a1344811cfb4bd6e4d49b0d0bc498ba2811144b218256bfd40d73e02a6f59733a6a94a43e004c8eb6ca88fee7393fbf92440aed225d9319a872da85d69c53f1dad0a2e60e2ce769130f14fed3b014b04b1304d16990bde86b5aeab74c05a5cce91adab (by decide +kernel)) (k 5 7 15 0x256a91cfb497712d15b6a937ae96577bfa64714d1434a7fccc2e3cd4b44dd68962e0eb91eea7fd674fa69f0498996c1e29a2466fd60b07fad674b212b367e34c9d7253da3cd9b9b31cf82ef778d6b99ab61b85e0f838ed0a3541fb3ade542f6ac39a0c66cacd752e7299c26399a705a6dca2a72a83baefba8567549570ad6f62eab (by decide +kernel))) (k 5 6 10 0x25a6dc79e7108c71e68b1b9cad05bdcd16cb70352d8691c77f65dbe5cee568248fdcf29f9ec6b9f8360b1187343cae0d805348e831af1dd3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p37 : Impossible (0x6001100300000000000000000000000, 0x80230242000000000000000000000000) :=
  (k 5 8 15 0x1140f2b6a95ded688e22e695c3c7946bd601e5995795a7dcbb84d15a05809a7734abc0d56789f39b3faed6b171ced2ee5227736dbeb269b0cfb834741a459b32daaa17f5769c2ca98d789559ae0b7eb1dac5f5b913e663b4b6df7c29a64b4f9f5d8c47a90bc67a4053d58d6790bef3e04854f87c5b8d96f2cafcc96f9a8d17af31a4a9cc97ebc2fc6f4734954635e2792e581e5b8cd71f3725b6e3cbee7dc9754477aceac94e6f33c2ec623bcb9ce6f0c76fd78f16df1cf6711f1683c4692a56c2ade59a500fd23dde511c554ca9cad87efba0dc6799ef2b7ce556998db6e8352e4be503e76dadc2fd56303cb31503c59be683d626491eac0bc511ccc123c6b718aff7b2e2bd5c901f8a35a9783 (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p38 : Impossible (0x6000500300000000000000000000000, 0x80231242000000000000000000000000) :=
  (s 111 (k 5 7 12 0x20dd49130bf72444ac368e47b795e888348ba1741bc5b13067094bc73b7a29f78cf562bbe4c77c9af4efb68a8cdc6a311bd4a113a3afaa72c26b1ec6b8c2b1ae36a0de6fa97ee44ebbb64867e933d90c96a9c76bd34e6eb4bbd57a6c6011e3342ec68de7c2c9646b71a0dea61f26a8d2d5f333188d467bced06f35f47d61b52f36644c26a5e5460fb52ffaea94603 (by decide +kernel)) (s 126 (k 5 8 13 0x2d04fbf27ab19de77ae62548e5e6787cb0f4d47e933d5cfabcc8326c35ebb50280d519de73f4f134126dc6c9eb981319ae23bb65e9a8c2b49a55b786daadb90b3f7972c97affbe6be5a4b5cc10467f5c221f3fac36fd703daba8c9e8ec6b5e9376f05ad5a65e9b8d32fb7d8d6af562bbd319de73b1edf7f926af4f3991ec6b5f7df91b6dc799ce29926c140f6aae604cd62bf5ef5d466339b2b4472f3d4e9307599a5c5ed6bd4b05c5f3b1a66aba63018351a9dd4210006623 (by decide +kernel)) (k 5 8 14 0xf9e4a1c00102bc79b88d1e663d4b9d0353ed1e7ab8d2914a986d4a9ae799a4d2358cdc18cd3e65b6bbb52730da690662dc36e725beb384c6d164d356e8cdc78ea85695fd7d943cd35f55a8d1447e8cea55160d14d6267cc0bee6dbb9e0c5a7f441d96e5998bee7cec5d2b441698ec6f9f8bb663b64317167e4f4698d1ef8b217cf888d89eb3fa6e75502e34e7b6e4a2ccfb82eb78202f637c620d9c29b7fae6b7a64a8a37a280f92e3354eee00bf1aad0a20dc1d8d3cbd371ea8f30dad7967f16fff659cba9b79be7ac9ad5682817a3f5b5ff929004f9998c4093 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p39 : Impossible (0x6000100300000000000000000000000, 0x80231642000000000000000000000000) :=
  (s 109 (k 5 8 12 0x16793e7a5f98f94e6df79a6e096ab7cb349a8c85ee3a5dc8c95cf31093664a64fce4a4b6311f572a9de8f7de6bf29cd11b8d068b536c8e3b49cdd1856ea35892c92dd3f801d73751a03f8726e3f503f8c6e9598e36b9d6f1beb9dcfc188c49966d3fac5bd29172f9e709fade839ebf954b1ac73f7de4a9b9d969526baa61a9519d09ce8657c3650bdb8a5ea6a91ce8352bead95e95598c8b (by decide +kernel)) (s 110 (s 111 (k 5 7 11 0x12dc9a543efd4e322f1922edb6299b32b25b545b73bcd3e54641453518e74f4771978d6d960bb4cb15ebd6be52d7832da4b816b95ae73efd56315155ad96c79594d8e1656bacecd21d8d4623 (by decide +kernel)) (k 5 8 16 0xbb75ba50df7350495512adf95c3f7d50b6ec6a56a96759cb3457196787fccb2eb9594756f3e7aa3cfd52b45d9b2cd6a86a4f9204d76b83ce5ff7ad7836ce5e4b6dcfbcf7d6723252a4f7d6f4b7588de39f5f377cf3765aa4c9459ad763780e756f29bfcf69faba9f31e293b188d460af3782b3464f6ceb2473ceaaf3ac115b707f5f2c9e37889eec3496ebf8311f5953956bf97008fad0624f93037589435f6447809466c2b8d69cad5722ea35473ce4693444d70516702e631d9e55058e31ce05af2b61f656f1a6511b1c1efa3259f2a50d654f1347b3977bcd9e598ed5dbf5ad783f48f0d458b4d848ccb (by decide +kernel))) (s 111 (k 5 8 13 0xf4b9057a41986d5a51b656f84996fdfd2b7831c685f26a9aa082b0692f5f54c4da96b31fa5d75934e7319ce4d771b14dc6a325258a71922ee73668592ce54994d738336cd57c3b1a2672631cfd0b9b2d73cc698c0bd8ead06d57a92e42817b1d5d529779a2f9784db4d8eadc7cb55f0c542b996359a4556b8daab7ab72f69bee04dcea37546f7972ee342c945454cb52c6b2541ac3ebdd5ebd5663c1f266f7a3ae37e6e836fbfa6b35fafba8dc0fd6739bf3e66735e819b9371a8d322afc462d62b7dccf2acd39371a176973adfe973f5e2b95d8f8623 (by decide +kernel)) (s 114 (k 5 7 9 0x214268d699e3ae5d528c72cf978e8b2cc6b2a64b53243a38debb496f8d0b0a7ca79a0a58df8b6925a9cc79e3c5b2ef5a164b7ceb7e2f3361896e0112d72fe3a198f061b48bad126ad77a75431a3c4cb77beef4e69ae47bcd669c5a4df9efc335a0f42cd8723 (by decide +kernel)) (s 118 (k 5 7 11 0xaf7dbf53309a5fc66698eef966bb9d49c9cf34cc77f38de95c0dca40d598d623516756b950e6cd313c1c2b1148d423257cef345b4f8d75a8a992ed4d763252af34239e79b7a846d8d8b92c2e12c62279e56b5a8d55cf35e7b92f9c6f4ae1503564b5882278a71da47661e55992cf70a78ac43260c96808cc6b5893 (by decide +kernel)) (s 90 (k 5 6 10 0x25f1547351bb9fe7aa2573e080b1ae1d4a9111c785a9522239c0fe66737438d2238c2bd4ed70bc55cb1ae460ae7c25ab023 (by decide +kernel)) (s 78 (k 5 6 10 0xbeece7e88805965cfa9cbc0bb1bcd73e5f83448158c710bded321a6df011cb6a8f1207b508aade240f55b1b932cd9285f8aa7b1e042663 (by decide +kernel)) (s 74 (k 5 8 15 0x94c76546948346b05be4d770f5c958783f4e2f45b7280b9a6a771a83489a0f15ebc8d86d9de94fe941a0d91e739cc52cf8a0e42ad9c6b72684ce69cdc5d92d8260aa015467329df654f8b5ce5441c87265953a09134ce6a223b44999cd444768933fe68a28ff326655a28ff3c5b1d4c4539d0d4539ff34408734adb661bad7413b9de28829d8282ff32679cd069b7c00a35e4d4682e733266a8377bb9d07206bf9a0d73a1e40d14ec170e3455b9321b97c91a9025f15872b20af95affd802d47a3 (by decide +kernel)) (k 5 7 12 0x2bd705fa5534640299e08d44484279cd06b9355d1a267917cc16a9cd3bda673591b0c152b2f9ef8340f6e4d775b34d1fd70a512d33cf395b24ae17f5893357aeaba676da67fac768df20099cdc0590218d26df7d669488b3f266b14de0b74afa61b72fb5aa4c50ad199a850b38546c217ce6e4d6734de982ea509f42e65b506e53fa0162186e3 (by decide +kernel))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p40 : Impossible (0x6000500200020000000000000000000, 0x80230242100000000000000000000000) :=
  (s 111 (k 5 7 13 0x16375429aed4ad36b9721a34e6dcfdf990d1e0f74beb36b41b85d13859134661971a2a1fd28a8721e93c4adeacdb2acc50657eb384d8d7a68b5495bd525466a9ab7a20d19eadc60578cb165b48bad6e342ca6e37821cd573a75356faaeb6e12ad0ae15b57e9fee15f00170666325a8487c4e0c4993dad158f5404f120b457f5fbc4d5381a6c3215322603 (by decide +kernel)) (k 5 8 14 0xc917602a85807481629924ec345a07c87af8ba2c30c0985788e6086aeb76b02f1235ad3f04d5bd3e4fab8d56e17aa6782bc170903c060c49a0debef2435f9e17d64376b0dbc91278fbbc897b1b7912ff77924dedcc71a5e9d7d8f930933df5e24edf6c31c8ff5f8423319726adfcb198281624c1685790695ee15ac9e6c3d1e38c65c649bb6c264f15c0bce60a0cae6d973d86cb73daaade9b65d55b83371a0c0af82bfe83428c5f566ba5f935c962f392cb22cd65d683824d8f4e4624e33cb5ab0afabab14d13b5bd33503c05e6dbab7067236181331fa5f2f9c675fd3e75e05e7791b14b26dcf16a3e61bd8ee46b73bcc5335fe7d98ae74c867b7af2601faa834e7e9c392c577afd7d66c7e44c860a737cd2d31e8d8623 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p41 : Impossible (0x6000100200060000000000000000000, 0x80230642100000000000000000000000) :=
  (k 5 8 13 0x397d7f2e590d55aa7f2ff3a7cbc0f061979352f2cb0b499604e96a8c0663c5aa2c8c6b2ff001d0d5699cb202b22bbafdbe707697abd5706e56038a699abca9917835db3344bf84df2e4d5556af7ef1ce1857e79676f2cc319629df6d3207c1353d0eebf5a3c03f705cb74924b366c8533de99268f009ce198a6bbe74d053553e791393f628c9244534a6d1796a35e6534968b06a900f4aaec9ba656966c528ccd8297a6432ac52c49270a7fca648b42c94cf3196704372cd2d4665caa603c663349983a6be5c9dd7e79aaf701bd1812dcbdc64d73f066581623 (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p42 : Impossible (0x6000100200020800000000000000000, 0x80230642100040000000000000000000) :=
  (s 111 (k 5 7 11 0x1ca940b41988d466326b8345d89f5ce4cf0023ce68bce55983acd39a0ec6ab40ee156b7725aac1681701f0c9681e32e30787892efc71cdf935503aad8e01f0778962ee3c4e25b992d578972f14508403e1e9325a0705c78973b7701c35678365b39a3ffb90e1d19a81caf23a1623 (by decide +kernel)) (s 119 (k 5 8 12 0x5b1c734e2b9f877425a329486c951fc2f9e2c1c5406eb5894cda51a1346c6d8d19fd6a97eee2ef82dd2e96e74b03b6e8c652cc9d89d29d0010e39b6dd6e89bad1314cb2e96a60b14d474a6c44c575a63cde99ed2e5f713d06dd624d068b6b28ad3a2c7379744e0e03926fb81c925cc4681f83bf238ca6965cec4e5681c87c3d27d99399f140764fb304cf8a71e2408070d59c2dc4973e3dd783 (by decide +kernel)) (k 5 8 15 0xc6e975601ccfadbe4cbe7b675bf001dd62b7cf74dcdd660391aad15ac4a675139f9e5378ecbe4e1d67740339afdec681e4b8aec6a324a0db9f81457c9c6f5360be322f41e2ca39bf2ec924df32a56783219276802ce85838c64a0d92adf077fde3c8f2c99d4dba5af8a4356bc1334d4d12eb4fcb32c16df621ab5eabc13d679457a3e4ab73526016678299e030266350b178311d6cd7ebd8b8cfee764cfcf6565f26a3785d60307524c04877dbe4f52d68021931a9c56a312e335340808a04998dda6370253f978a0c32d170e0ac321a6594de3e1c36b0cd4480ac332c0994de3817c3f9358a30198dd2ddd38136430de691e6febc780e1de691f44d60db71e6ace170fe5996895a3e40687a3e16d91123dc4bc1c5623 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p43 : Impossible (0x6000100200020000000000000000000, 0x80230642100040800000000000000000) :=
  (s 57 (s 134 (k 5 6 12 0x3672b913cbf5f54178adbec0a45b12d4fe782de44f31a3d50270b4addcd2439188ccb29aadf0a082b56c64b33426b5e14f162e8b25aae1896208b (by decide +kernel)) (s 141 (k 5 8 13 0x15982f54a744817f5afc93966c6a30ad92a74db631fafdec013c1b0dcf6e93649571e3f303a8c869b6c7752bfe0c5ea3226a90aec517e8c4ba9ad46788d91a05cc9448c0663a56c82fa44f01d7edf9e22a54e66e0fc4f83c7990c9689e746c89e5ce948be0d13e0baadd3e99180d47aa599198e86a96becf0b8903e240e39bf260e0eae79349e0ce6917a15ffc619ae1932654fb6e0c860e4fcd4bb80aaca6a312c8b (by decide +kernel)) (s 148 (k 5 7 12 0xb220468290cc4531cc0fc857d7a981f563bfca7322e8d51c7d7a5d2f83f0a01e56c340f89adbd01e6237076970a7a665d6449b34b07d8d4ee83c3dbf309a8b9cf6d1683a52efc3650190f126344cf1511f1c0874e6859168a28d534495301a23cd173bd3d48023c420e2b (by decide +kernel)) (s 155 (s 108 (k 5 6 9 0x19364f1601e151670ac153ecf43d55503d8f0116ab35f14e78b8e1d26a90af058a40f8312df215da8d239febe185a0312f0623 (by decide +kernel)) (k 5 8 13 0x52e0d74d533a65c74ba5ab108f64e9b53c4ddf2229bd3d510c3ac894975ddb2ed70e9ba7069d3a2a18e75895d93af41a9ba6a9c2c3711278a769b04b572a1f3c1a75e85b1bb9ac0e498264e8a0991e2ec16eb699a2e5ccbe4353aa1ad776848e29b0c071b517a1d3a583c7bd0d06d77e16c9d046bbf0b64e80e6fc9f2f2d13261a9ac93050a763b3591244429c5311a75e168f7a1e0ed1b2f43c9e93050b534a4db8596765f44060d8b2b4586d0c79ab33483230accb2556f849b60b0a0cd1ef96af0c501695346603b1e24bbd64a8d4d5a8cece03c1c3ab35c955be8c2984d83d8ba3f56977e1c340bb80c4b35fee6a55822588c8b (by decide +kernel))) (k 5 7 12 0x14a5dc150b9d2ab8583d2dd4811c9619aa28d465a6f1b649329b2029f966a97f0b6e39939f07314d19d0db4fb0d3e71cc070b15c887b5cf7557a8c26c6d11f96f4d13392cf14f2701b0cd4e6cf3ca4645d1ebd10218f2b45e99960e262be0ce6997e3b5551884b2500232ca1d09ce14c8b450b80022ef461a274efa0d245a0e2b (by decide +kernel)))))) (s 134 (k 5 8 14 0x6aed4f7452ae890a7f5a9ef36faf2a3127d90bc4baad3133556b2d56cb9bedd1856a922ea9e17445f461425a8f55e823f2c17544ff48518f46135a809aed3069f648d530b15e46e311996335af0ca3741d6daaa2d7691656e5463cc63351ba1c32d7eab1e44e8be1638576913bee6982e8fe025d2d321191643536855df22a69504b51eabd0460baba712cc42d9388ccb9c99dd6917cc959ea953aa34a1e3355bd17c04b5488c8b24daa5af0ae95f7a9cd2d7953a94e24ef314d592fcb9afd3a76bae7837129c44e166b88e31c4cdc9eaaa459a9c47e59281f27d5027e9053a0110c4665c33 (by decide +kernel)) (s 141 (k 5 8 14 0x40d33d1ee6d51508bc530a7e2f0f066bc75496786a3bcd1fc0cb35a3cd4bbf0c8bec857c147967070e2b09a29a1aa5dc737e4ee69460253f49bad4da5de29470b688bbf0a1af34c8560312d94d68fe0a385aaa15f97636963bf0c48135ab01dd659f28c99659bee6b6412190afebf68ac0d4cb8a60391b65b8c9b19a8280cc7aa67dadc8edf7ea9199c0604e0681e8b9547b578828b088158e4c7e5b285187ccf2aa4096031cc0d22e25c56a3d585f65100e17d86be912d1263a2f2370ac364f6365bc9ce98560a95f255489aaa1755b1b6bbbbfd9a9625cf355abdaac60a4da6b992ef39ca9800f85aad16c2d12ee807c3a1c33 (by decide +kernel)) (k 5 6 10 0x266fba3ecec6a245bc2718281fcb25f9093c7164e6331b45d2ace070270a073502e868348808f3119970d9fb207a1aa5394066b8a3f06f38589c347e00188e2b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p44 : Impossible (0x6001100200001000000000000000000, 0x80230242100020000000000000000000) :=
  (s 99 (k 5 6 10 0x62f2c9e3588a516295542278b14a59a379f417dd116213460b71d164a347b4b8a9f18964a3525a56f97eea912d8b (by decide +kernel)) (s 85 (k 5 6 9 0x72d1fcbe946f24a20adc7d94a539121f7355eabc553d092d4bd54c8130bdb20993d4ba192997d54eea376b4191603 (by decide +kernel)) (s 71 (k 5 6 11 0x73bf129eab27faef3f5ee24d52e8bbe69962a26537964ff5e2a3a9745b14b3b3cad21bc7ccd41cb3a3c4b6c837dd06dbe44b939674588e13c91cf264d0f1942fd9c2c5853 (by decide +kernel)) (k 5 8 12 0x4297d2b16e7f5b3824298168a43f93c8bf4a2dd4883f88b7de77cf9529c7b916f6799be7a025cb3a2c73474da87868fc2e2c8bdcd1fcb04f7247a73b18e6a9cf59252bc2ba145897b592865ce4a21bb8dc2149544e9444b7dcb8e17105aa553c5856ace66c1fedf52c41585304e47ef845cd20590d93c9607ebd5d16190cb8c1215c0b44944ba2d062910859b3c4a6d0bc29c2d7159a04a15d1625ed6cceb2535c20c96ce85e345dc00d532dc32e32aef90a6335cf4a5444c1aeffe5a9f8d142cd215a0f7367f4812070f2f668f015dbf1a73e51001472590eb35973a0f142d33578264bbee83659b644f71d166cf7214a3911654f46ee1337de58e28bb1928ef61ca6bb5af22745897b5f73 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p45 : Impossible (0x6008100200001000000000000000000, 0x80231242100020000000000000000000) :=
  (s 76 (k 5 8 13 0x10b457e83337da6d0bc487fde6ad6d42bd7832a9aafb6eb69b31cac658f6668786467eb7ba9d62b3c6e065ab55ab58a6e32c75bda99998d59d6d63c4f49214286b8ca15df2a75fd71942316a35b568cc1682d36639abe6b29b55d6a131c74ed70a849349b774b5b1346498d4f329b1c8ced7f5a31c0cede7cc9199e6b5b0dc6594eedde380b63223f9a39cd9ed6c5ca6c6639c676bfadd219d39cd3a7f569b39b35d5955b5683 (by decide +kernel)) (s 124 (k 5 8 13 0x12a118beeab37991173dd626f69ea4e8a7321d6e3654e806634c6b8c46a83ad6b84daa0eeb626f972e8ddc50d498db6e8c7268725a873269ccc6a1e10064d86cd7b5c2547c39542d4a1cc89ccb6cdfb5b0d5bca8a9bef35cc4d709b595ae6c49a68351b576a07b5039d305c68eeedfee35c9982a7a9cae1b54e15cd61b4c9cf3c4d1f690e3b4ef54d97366d685c2937cc71b3ab3da77f55ad97dadf69d74e01351bd3 (by decide +kernel)) (s 52 (k 5 7 14 0xa9aa74177c3f7f0e56ef3a6ae555bfde75c92a6f366b808589759d5a6cb9aacd7327dec11e3e2c5d732afcb7ddc71d072a75867bb82e5d9ca6c17935cf1aeeb6a68b9d0f4b5de96947776fb868818d4e4f16813badd2c78512fd71aceb7a693400dfc48704eb4afd6b301b887384d43f1fe8a99b3 (by decide +kernel)) (s 148 (k 5 6 9 0x19a4b7868345b84d060b12b24ead6a9548970bc5b172cd26be419a0d22f47f011b8eb6a2e3d9aa42e257084d42d26c1e146362ceb (by decide +kernel)) (s 160 (k 5 7 12 0xeaa79abbd46ecd5aee8eb75c2302a614735e932709bac16a4d83d8b3acb373dd18614e7c339a876ae1377937dc6d76aa4b3fadd2e9e1dab56d4ef2a79a7506fc76271dbf496b9353d666bbadf36782251aceb9e68cc333dc332dd06ca8de55abe48175262ad49e0de54fd37972d6af235d8eeb1585afb4db521287809e675973 (by decide +kernel)) (k 5 8 12 0x8350e8ae3f4a824ebd3a56bcb9dd60b6d6f369792f26ebe3da973153a4ada9a30ab4fe8ef45c6935171bed0a4a1a3ad06f4e147e80114a9a2ad741b8ecba0f0f12e6d5cf6d373e364a9a9e79a2e1f6a0de9dd6f9557a646f16bd7bedf254821c64a1434f5ea6a568385bac5ab539927ba500cebc4d8e6d06dedc3c26ad02d5df33ac14bed56f627a6e3d9bc0ea133dce9681bbc3275b565ced52bbda77ba529c64b74837a621b25b3dd2f85e9b9e46c26ebf7c2cffa4b9cf39543bd3bac73771b (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p46 : Impossible (0x46000100200001000000000000000000, 0x80239242100020000000000000000000) :=
  (s 106 (k 5 8 12 0x1e9816b9fb83aa0719de77ae1f341baa33bcee83659f56f97c8d69b413e6d9221a467f34fabb1a8fd25b47874c1fac1327aa37c8d4a700b5dae7e8018130599a45faf99a039e779d0ae95336799d32583c88f4d4615fa55b86616b5e14da9d6d04ad0539e7735e9da42af235c8c138b9dcf6cb37185704c8f472aab59bb5e14f55e9e28091813bcede74e9c804089907bc805ae79a4debc09a9e9a8cc6093380708933804c8e6ef87dd06853ab95a630bb1da4c41623 (by decide +kernel)) (k 5 7 12 0xca45eef9023608835d25cf81131bc0b2db74fb60ed930a35512654ce9ded5a3ef74d5a2415cb855ac468a7de176f0216d81a8d538f1cf1a857285067b5ad304ca91311a671e6ace551867cb54c8ba2a9773d473ce4603452ae140db234e7a6b363f22e434e08ef245c1e27e3649a241789b963912d14fb952f3193e614d06b9fc6c1d59c8cc604f14884b76f3a623d32701d0f8b (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p47 : Impossible (0x206000100200001000000000000000000, 0xc0239242100020000000000000000000) :=
  (s 106 (k 5 6 10 0xb4b853f244e0305cb9539fb2c4e5f658abbfb58598ed227d3bed1e62713d5d576a62cc7059e5ef4aed28b50bbd22a2d25da71cbf19e4121fe3305c927926e313207998c6b (by decide +kernel)) (s 109 (k 5 7 12 0x46b9f69d388c32fb789828d577c675b4a7fd5f0f26d2194d42e35a73d3caf517006374e0130ad168de8a03b4da5b98168b6578bb972ba30ad13696ee7346fd1c0f53d5897a9def4bd588fc6cacae5e49cadada2915cdd4d235b9371c0d25b6fd592f8c140695e26abda4970bf1b1663 (by decide +kernel)) (s 110 (k 5 7 10 0x1c9f3c0da1ed5defb52fec99f6b91c0d46726ef4ef05d4db2c4fd6a96b1182a771e765cbecb56046cfd78fb327d5a5b54f54a9e37d1b6dd572604c971bf8cc70baa4bac778a62c741385e27ebf7e856fea54d39d0c6b (by decide +kernel)) (s 116 (k 5 6 9 0x2102048250754630af0b241e1a52b1ac76ea47ba0c1369a3c6946824b1dbe7838278755896ab27cd7a9b1690b66b9e6b952528e5f998ea75503a503cb3070af8723 (by decide +kernel)) (k 5 8 13 0x15b6ef74c8f574e414416891db033db77a8e699a4126ccf3075054febc544b65999b3c51adea547ba25ebfd15257eb464bbb1de289e6348fa24689a3c6ac9a2657eb4763b827c9c566e6ccf689f74e582bd74ced26c957a70b529d2e78d3937e7c9364abd3b2653d9572785e4da248d39a0d195a1a83b5dbf74497f83609e16a95afe5dcf2a3b5eb41039198ca6ab74ee37a2c8e7b82eaf9fab85b3c51c175b4126cef26c3205355811986e34c4e39e734f97568e3591cd24dc76d161b68e35c0fab555bcf356d3b030a694a3fad32b921aa91c2b550668a6c503ca1a0e4b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p48 : Impossible (0x6000100200001000000000000000000, 0x2c0239242100020000000000000000000) :=
  (s 132 (s 106 (k 5 8 14 0xb2e14e4af79288d0b25c6ff9252cda2472afd98598d16c0c5a21c6e97189b1cfd0dc3f884688fcd7310ddc6c124ab5826166b62cd9c3c515c956f367aa7ddf38588eabb1dcf5722089e27de43de85be47ba27aa16a9311ad5b166382e5699cf6b138f558f33d8cf2c7cde43d1da05b8e461582cdee12bf4a1e5dc0a143d39bdf698492d13c7f8288ec2b05abcb2d598c099ed02e7c85af97bc0bb270b0a3fbde45385aa7bc79a8c76ba99dd4ce35b25d69f42fc92e75751adda497769b423e63b5cba1273da6fb5ef33f149e49ba5c7097095f8c6b (by decide +kernel)) (k 5 8 15 0x2344c479a3e0f2b60a06a518c86e7366ca6cbefec1db2b689c0d944ee34186d3ee3424a7414a4df75e1aa53b88e075598db2ffa6ab953ee436531a44e3d96c9473f71b56899f339bb5aa04eab51d874eba7746dfa89726e5e28d6b4d077588d73eefa5c6c4489ba5079b54b92810b331d1e7925aac2b25253a7e12b24edf771b578162a974575f6436a933afe3d98d723b8e937596f9d13f2c46f2ed61b6afe5bad5205ea8c639a3edf097381391d2eee6cad36e9deab2502fc3489c8e0639259399c09964b225da77cadfee59cdb196476c8cc7e3c447d58e76f22ee346876913a1b2df7f61b77211a0f8b (by decide +kernel))) (s 135 (s 106 (s 85 (k 5 7 10 0x75ba99aea84cb9fe54bb3a2c13d509f9c14bba2a9685bd76b52ace9986f1dd16c7e372c973b9265bd56977aa6ad130791c275f929df6982c937053d1e631bfc917ed6c9209bd5130acc682fd551f385b277238d3e724d86a175bdc65955a7ddab1e663 (by decide +kernel)) (k 5 8 15 0x325933bd64a2325111ce15e9cb053bb8f4b9792e597184d62ed73f334fde4492ec56b407d1a53be9c8992b118c736136d3f3cd5aaef99cd22fab34df99f3e489f92e355bd5fb4cf98ad15b34e289ce16ad5d31771fe4cec5f56999e2370a79497635c8121fe9abecef469f6789737261ba9b5dd9de90f31da736da7dccee3854cbde858f3254498c26bd6c5c17f9be5973e19dd5a8067b6af71d4d7396d11a9cc0bb9a4bfea63dd4f998c299296d319640763fcdb715b1ccb345f6b31b6cc9b8c70544c8e7934b6e87e631fdae798263a884cbee19aa75360bdf2898ce16684471ecdaa13029c0e4615be49473a03b182a6d15f9d7b6f54cb98f245777d8061592a4d3af237ad2b (by decide +kernel))) (s 110 (k 5 7 10 0xf5a2ee246d17f51cfc8da27dcc860953e8bcb1cbf55aeb24281cd39bc286d9e4ed7b1b1381a4372ed3e9a3f160ba1ed7758e514f699e87732182526b173a71962f5596d5afd5e32a4eaa79b9609453a7558aa5cb6ad7718e4b955cf3dae47ea5360b65f582ee6432cc92d623 (by decide +kernel)) (s 116 (k 5 7 10 0xe4b14b033070a6fb66bb55c7d1a26f3616b1f030a68344281341254d4bb5a2795112cc28b5cad04cd627f0eabe4b170dfa966636bbcf21526210dc0d81a21bbe771b04826b9d2ae447f5d1385bbc1e95188b03fac29c970b4e8b49a15b35d69353ce564948397be9bc9e83a9a66ab81d2a1c0fe1a804fabe0e15f6546b9e090ac4b1af8723 (by decide +kernel)) (s 118 (k 5 7 12 0x4c8d41d6bc25ab45ef9aea91bc89c1e46cb4a6ab72a60a9946e55c776537c4d7b3058192d9ac1be79af66959ce0b8cb9115bc942ba55536a2a64a15c7307ed735d2eee3b69d819b47369baa38c29f66e3f19ea1e5a65a735239a73cf56e8418d6a56639d1c98d1dddd75a9c994d6bfd9ab39e6f9d5a1de5cb0481ed415bab9c1985349a0c4afeb (by decide +kernel)) (k 5 8 14 0x7234cb75c0d8231f563e49576c9d72ae6941d558cd3bc5ae03598d43dd70d372c8df752a87d1a73b5dbf3455a250ae7b5aba0c6bcdb05c6f92e9940e5dd764f176f5a0bee6bad5f2ce1429965c513a98c736794c85fe9daeab756aef99a7ef3af54ead5bf3b19e42baa5c65952cf68576cc2e7324d55ad635baa06be79759f374a9f058a34597afb2e5a0f898bd839676b83d46ea5c83c83c7317683ee64b496df352450a20e99b2ea4fbb8d2a7b5ea4a7e1435a8d51b34fe72a53b2a7ac89896e99ee9475d7207cd77394d1be7bf0bad6996506cacaadea919a246f52d72adc89ddf7b274ea9068b9342b85a3598e0723 (by decide +kernel)))))) (k 5 8 11 0xb5950009f73ae54ef026159a40825ea468002d63dab866798642bf66abd19a656ff12ec33c4d16f730267598dd3d93249755437da7df0bce0903c16f8c4b5491fce23850f92c96c97972b243c99d6b4a3ac14e681f0375b3dccf271e66444a1e950beccd1d73648e4b1db679af4c820cb274e683f2dd682d23d7fe1327e2615a2b6d827171ad164773df5b9c2cc7f58d0b0cc1f53706c1e34a4c088659aefc5c0998cebdadeb (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p49 : Impossible (0x6001100200000080000000000000000, 0x80230242100021000000000000000000) :=
  (s 99 (k 5 6 9 0x18a1350f1ae113dce3495e2a9c668f77004831a154555c54ee44c97764e3325a1783959512d8b (by decide +kernel)) (s 85 (k 5 7 12 0x12b4af72d3a136d95a57b969e56a1763519284d43992bb82539f0d4896d2e7e1a9013a9ae72cf0d86f777a4714b518563928d44abf8f6962c2685e13472e554c73c362dc609172bc1355dcb4ac4bc4555b813509965bb9666090e73ab352397a32db57bd1328342d4696426d77d3a0cc9c36a0ac8b (by decide +kernel)) (s 71 (k 5 7 12 0xecb1057adb5554520e6afea67b4b86be321b8c268312fece08cb168cf5229ea74a4321b024bef2a35385a15d19b8d07eae706057c5ce95faa37f571e0d0b4562091328cbe6536fbd568a278871fe5abfe487e711eddc60f8679da0512c9f67ecc9f4424b8c4b4ad55088f4c927d68d4fd48e6c2a663517768eed15c982481b10bfe68d2fd4773b1e3c1c2dc4a97d912aaf8603 (by decide +kernel)) (k 5 8 13 0x1e9260e5f9b6df389e97708a489e223c68ae739be7019560857d59e446245a162b7cfaaa10e19d3f1615865bbe80c9a6d76ddf89e32ad5f4ff32562c2b45a4cc4b6cb654b06231ce81d4e2420af2632d9fd52f0389615f73218a4d58b88cd283c50bc532dcfce2b446059aa1747af73b131ca57c33ced12b859d94462925fe160c06398cf5e05d2e9c89068415f144f73ea50b6bad0078385b87aae1b33452beb3596a6e7418e499c3651c8852c06737cf598ae232242fb99b3 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p50 : Impossible (0x6008100200000080000000000000000, 0x80231242100021000000000000000000) :=
  (s 95 (k 5 7 11 0x5ac5c16b1ed58a96758bca6eac798fc2b11be5d48934e9d0d6efd5b52576b54f5a854f5a5cb8d2b1ad954e4af4eaf6501b97bcb9d4bc365e1eac06959eda5a57813ab3da9780d878384a0dbbdb7076af365b55077a21ec9864b3359660ff4832c993d18ad574552604d156baf227c59654e99e211cbcf554e6479ae361aac5ab3d532e44757525da656af9a8c2b155bc6b75b26160ceb (by decide +kernel)) (s 125 (k 5 8 15 0x166e0d97c1d9a6ab805e7ede36aac1d558683789da936d06ed36a7b35c69d5cee950644d55ab9530fc0065cd06a1c6f95be1d6a5ae6cbae707693349a9d3406a6a74d0666f073337575a34f505af3f6f890c9a9d30f2bcabd41ed4dd40755b6585a14feb2e61358eb7d2a0dc4da0d28da8dfac6b52e09828a147511d9a4736bcd11dc45dd406ccfd223f5bd7bd2d1df9177501b332518cb7ab32e62a957df7bcb2a7befbadf6be6759a6113ff575b72b12957a1cdb1352fc69b32b977c44bab62d09864949446535c1d6b5d2dd4e933bd2ba5a513de576cb37a276aa5e0cab61b67ebe728bd5b73d07b546837afada3bfea6dcb269966ef5c141a73aca72d6d5ea37adcb (by decide +kernel)) (s 83 (k 5 7 12 0x24eba1edbb97f3630d62e6b84c3c5d93c5d46fb5019d3a5ebe36fd735b128c1072b7a0acaf09ade9d5dadcfe9965e2985ce6d778a52ecb255c96e13800837cceb9a6a3e276aa344f878beadd5c4244b2cea92ff56f980ceb518a8a9775ac5773a5eb9f0e94e969ab1af46ebd7b9f175e2fafe1913 (by decide +kernel)) (k 5 8 14 0x114a88785e9c6d79a0139a1fab4c8d4ae042fc31501813952e555a80c4ff5b6d6d57880c876e37ab51ba9a50e64dd4072a14dcad65cdd4e9d40bbaf1635a96d93bc0e0bf384c1d0e03ab4da77a5e5349446534eb5ad46558275ca6a53121dc9e7009088fee7e8405a813804726cce132328de7c05a9cf698223ae7e5b53884d946f726e36256633d11d73f4229372f46b983ca6a0c5739a0abe1f864b5d6dbf1375ce7eddd74603c56a68d9c5f36ad68d151a0db54ad06e75ca52d0ed5208b1f0dd712e76aa580d09a2db7455a4268b791084dcea3b55ee97a3749a97b8d06fb6eb22d53755ef7d9d6fb116ce684c54eff66eaaa75e8c0655913 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p51 : Impossible (0x6040100200000080000000000000000, 0x80239242100021000000000000000000) :=
  (s 103 (k 5 7 13 0x424dbd4db61730af693aeb5a0d1cfb1cd225e0f182155cd13cad33b4a226d2e66ddb2842a6e3d4a1753ca6dcfc26e8fc39783e1d2d2211f431cc69915b2eb812c29ae6db9d01bc17232583f0e0b69364830d4bf5d13f9a55e1d4b21ae7b2e745ac06b922e5b5d586636566eb44cc0b (by decide +kernel)) (s 131 (k 5 8 14 0xf9318378827c176ee2b44f92663b27dfaac70b7dc012d25b5dbb6764c62b9d3ee64385c38efd08a789272241465e480f06c4e369d0320be5d64498bb1dd90db9d9cde2edc42c86e5cad13c4148b6c2c57bce8f2b62767251e30d4af06b5be672dc85cbe29d8ed6a5f83c1be445ac5c8d9640152e056e7a912625cd74a4a17ea89713926db40b92e1c49dbf40b9ab9c49f1372fb3d37eb2fc114df315c789cec64340915d2f29ab58a56c598c6b (by decide +kernel)) (k 5 8 12 0x2f956e15d86b1f07b35f274e54e69b342639beafd2398292a0259ad32b04c6f5685c1423a77cf1b491d4bb891d574bb8073c9d169edbef63721ac09856eb456c93a9a75c56f57735ab8f701b96090ea73d140e3ced224c140a6bd18287930d2dcc7324e56ab8072c1c3be429c856e15c97c85390ccf4604c4b15159ac32dc3dac78a6f4df6f258737e2c591341a24cc69073f1402d797ce66b61b5c9cb0f0769459ae47a3157da85c0b8edcd76ce549b5453454596e54d172b31a8aa4dc9c635de52f19af44a61e0d141c1c8c0998c148bc6de38f375a6098078f313da5df8982b7342c872a85c0814bb8ad02db98edf6e87bd73a60c4e76949b8a9311660598c9804deb (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p52 : Impossible (0x6000100200000080000000000000000, 0x80279242100021000000000000000000) :=
  (s 106 (s 126 (k 5 8 14 0x1b682dbfe08001bc6d3e12fdf885eaa51570a56d42e742ef7cec6a305d48e1360635c6d2efbb41bc8e36b5e030269909a35c8006990694a3a6235e9df6c122d84d900209a8c2b3da24c5af0044cd6abb799128433bcef55dbcc49b0a720d384853cf47ab9c24c15cb6c08a3d3064604d269a42b04cf1d77874c2bc6d2cd077a64bb81af4be6699ef077a48d466325a44c7889cd1682fd32ee0a21b06db3338168a0cc09be70699c0b99a44067834ab9d351bd633609f260198576a8570834e981565f2a7566a4b66b5c280850164f0623 (by decide +kernel)) (s 129 (k 5 7 11 0x2328ab4708b871add5280719c4c8d1fac851817e3b5a0794d90e3070e8370f24eb2bdca6d57566340c71b93d593cd418ccdd7cb1e6633506e4c2c8170572ee71e28cc6f5ecd31f8f7b4ab77ef24e382047b9cdb27833506623 (by decide +kernel)) (s 132 (k 5 7 13 0x516f876219a94a584d6bef9c1cd7ef05460b30ed5f4fd98e472fdf892b1ca32fba602f166c58e4f295827f903589a2c2ff39e4930672371ecdbef671c8de51f715972466a3eda6dd33e49cd0b2cb505fe463dc9f7f3a178dbdcd548082afb359c1dd67c9e93955270a15f940d6b9530d7c1ca305834e363c14144f64af5279264a35a56cb52b078b1e945c6ae6b (by decide +kernel)) (k 5 8 18 0xf49e46f90e76c86419853c109d382a916d4642536c826dcd375a7c9ef25d6d81a4dbf206ec585384c892c1c0c59c649bf0b0525a372da4df9ae7364b16615e36a3739bec1649783fafd28785790235243cc7215c14657334b6dc27f503e4b17523eef992d3982a5243ccc769b4bba6d2adcbf24fb8e42bbf3626134f905034bbdf31aca68524b71826cbfa55bbe7cb7bdf99658b9646b3e6c5ad60a934192ec7f928ea1730d25e0b03f08bec146367b7cad9c0c6681e39babf790eae701f5f95f6c8b0561350f49a993a6e5fa419bd6958645bf37c67d9c28e4cf04d6b00cb5d4ce3cd29140e17ba98c45938c853a98c41f325de3590a5a1ac9697709a1580d32b463be71910d9aae34d901856fcd14abcf7c47325c29ad257d725b56a3 (by decide +kernel))))) (s 109 (k 5 8 13 0x4ada44816bb9263181339b272c96647038dae7bcdb2165c998d96ce9cfab85ca9591c6daae977e3855be978623846808e7b674e2395e2e05dd52abbe2f477e844e7a30acb2b792d93d2b03b9c0af27346b0ae55cf6e328d68c4b11e32cd575bea6ba8d7c1c9db77f3a7bc813aa62346f01cab9fc69598c4982fb57991712271d712e5cce45c869c11bacd493b6b976912dd416c671376dec8ea05d2ed06f5f14c112663026c3 (by decide +kernel)) (s 110 (k 5 8 13 0x1af035906ba32592d2b04cf354e9b2b57d68a2420af29ba9c5f8eef2815a6706d7731fa65c9d8cc7dcc86cb0cf24f4bf85b3a5e3d2e974bcd7876cdb98cd524bf83290ed970228976ce07ebc117d6c783f54be468cdcbbaec9e596ca3793f17775a19faf8d17cee7c160c945bc108d6b0549a97a2f0d329463c3a6446e5a28179d14c787f5aa738f046b5eaa771e0101297f0020af1eaa27ef1cff977dba7925e69598c6b1272a97b50fbb2ea46f6ad6b2b4520fc33063905a95824ce221be0e46c3 (by decide +kernel)) (s 116 (s 129 (k 5 6 9 0x14a68d485185ecacb874add53b8168a15f8e54d324dcbeae9c79c2d5ac3ba8534acc6cb52939eab44bd398790a37af552bdbcac852cf23bf73ea6bd149282b2670c4b (by decide +kernel)) (k 5 8 14 0xf9cbc8b9a7e8d6a6c9707352bc268eed07edfd638a584d1bd8b4ae16c9e978ded5d4d3592fd60b056dc1e78511f7321fae1dcb34c9772feafb74f010695cd60a9dd2b0ef58b384c1fafaa85b35f2b71b7350754358e6694aaf12d330e36e0f8dd83fb3a5ea51ba39af072b72b535dd0735e6afba39be63930fa31e6b957341c0e47c3c5c3884428cb8331dbedf59e6f9b67abd5d12198ec79da42ba37e4c9f034ac1365d62615d8b5ad47d9bca9fc0d621c6f1e89c2d28fa3259b2d120e190a1abe68b2b71b87ecd078dd83e279e39872ce6bd6ca35fb361be16ba5f3c0ebe6bc1bd3 (by decide +kernel))) (s 129 (k 5 7 12 0x573c242b9edc39b19bb90adc3bd7031663946f7b5ce2cc2bc2b9c168b3c1fd769139cd0a73dcb3a14366e73da3cd6b848575a6ae332a25e334b518e55cf3ce1e418cf20c6a1cdf934cb9f542823bd51cd99d79cabd2933cb9c95398f04a13230ad2b (by decide +kernel)) (k 5 8 16 0x8d1db37a2a0f14410d390a0c026859a9a91c2994d0a067b9b911d26bd62ce55e846b135ae548c96d1e6139522651d90b40a20e0695c28571a6acd4d5ef166b4ead5ab32db85ef334eefa53559ea8f33194dcee675cd2edce97e2e7e716b348b7255ad12a5c1895da6c9559d4d4adadcea9ad32546f0a47dee14d6f251a34b9ea9a56d454d15aa6b9e63953f00e7035353a2e59d9e7699eee7c5c1b52332575ebc18e731c6447abaae16b3e6891d39bad1c8b36a12c29827af064ab5695fd673678b7d574abbaa4dc3b736264b679a56a35156b6e7d72ad5e56a3 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p53 : Impossible (0x20006000100200000004000000000000000, 0x80230242100021080000000000000000) :=
  (s 111 (s 94 (k 5 5 10 0xda8dd5382d5b36ce9589b9f66d1661b54927cb32acf3466f4c4686d12f874bb7cd757a3dab (by decide +kernel)) (s 61 (k 5 5 9 0x2a07b5a6fa2330ce73c5d4d7995e19152aeb304632182c7c4f820dd09c280a1c5013 (by decide +kernel)) (k 5 8 12 0x968f520a497258e7fb449eaf285fbb94d44f98949311d94f57284ee760aadf3122aec6eb573c74182628759eeef515e160ae6cb513a529a14ca9ae4ebf1a0c5ca176334c712f0666d13de8188942ec783bd26b911bd5a261bf2bd785e2d36e9dc09c5ea7129dd1d730783e09e22cc4d9e3b5a2f5a1312c322ac49cc409f56cac172c58343c2c12aeca5dc400c1829792d8ad06258ede4e1f86615317a0f8bccd92d1f25ca7a27c7375a8281ac5785ae4bb88325065a54ac0763c1db33063b8330f1983c2bbf351bc5836c54b563b40e97c7344fdf734bb80819adf705c76ce0b12c16ba9d15740bbf2d05a55d001d66dbd6509833b1af3 (by decide +kernel)))) (s 99 (k 5 7 13 0x295cf2b23508016cb51744a9d2e0ef49c2f5d17af91b39b01f6e66f07353667c925a27c881a05e66bc7c5a9a27c86e6ca27d77f1a8c160f4bf4c099446c35660addf6f04a1ebbd90e688d46882706f4fcb1daf904f9c6b0488ca9cafe68b919972ae18f9552fb2f5d860e155be3b5d8919ad675aa70b120cf15bbe29ab7782f428bf18975b5ce736585441d1ed9c188e2b (by decide +kernel)) (s 108 (k 5 7 14 0x45a9df8bb674741b38711fe64ba86c8efd3bb77e28264a97ead86a2cab65be561fc5eaf0d4c9989e8361819af06ae642a62345b0c642bc980755f19ac108fb990cd40f47b1eaa7c8093988c14ee8b91f03e8c4f068789f39e6c774bac3b074e6f411b333ce8a0d9c388fb99b375bc547c72090ba6dd04a94a32af130427d0f6b (by decide +kernel)) (s 114 (k 5 7 12 0x339ebf1363b42bb175e13407de85a1341b59eac03f7c202df6a26d83cfc7671da8acddce54dd72b04afa5b65c09f81ae541923319cdf38df20b6e5f5fb038ede20101cc0df8b23a5d928660bd10de14e56540b312381d0dd66913e395e8c2c774b9d6d97faf84953c1de93d4e243a5c892aedcd4982f964b641cd7a1b366623 (by decide +kernel)) (s 126 (k 5 7 10 0x151ea3116bac8901025ebfd39cb563596d13c96f002c13f4dab6bc9a7dc26e4daa4f3cad17061b4d68e35c8c06fb4cf1b412bccce04ec7a47754e6239556ee360743e2ef2a1d609c9bccd31e68024b3ac905198d120b746544e08ceb (by decide +kernel)) (s 132 (k 5 7 14 0x254d9e7108b83fd268e2e531dae4e136f99b445bb560eebba23446e66c122ddab07794c76e0ee2791b356a6ccc13b52a49b75bbcfea182c36a8d499cd55daeebc71f1c6de391e68684b754ef4bd588fcb450be1e441cf22076993eb39a6de86d93e1f56737bb8d71d07c58ed323ae0ff4b92b334cb85266339bd788ceb (by decide +kernel)) (k 5 8 14 0x9804d0cf38b8a27d779a3732afb5a6dfbd6ba5a52ae800b85aef64f1b50d74a87839004a97f3a5ed435eaba966d1beaa372a6d490acf551bea8de8dda9ded44c0dc6a966e59ca07891530a74ba5f5579c2a934afeb92db6d08dbdc21a2ed6b5f780ca694d0a7f7c6dfbf927cd88c620eb05b8dc9bbdc924d3819c23777efd479023c81616c96a01adc97636529e951e47764cee10db3ab1c2ac9935a8d2a1ac4b45a9c1211f96a3 (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p54 : Impossible (0x8000006100100200000004000000000000000, 0x20080230242100021080000000000000000) :=
  (s 101 (k 5 5 8 0x5e6cf8f708e6933e28d99af1e4396259ed7ae1c40b9023 (by decide +kernel)) (s 74 (k 5 7 13 0x22cb23170eed14510eda3fcf69ae4408ed11dddcef14414ef144f11a3a5b0f82f132a65900bc4c14e982dcec77ee5e8d0261b6ba35194ef12a1dfdfef14d6eb866b236a75dd25b3dda994d19fef0cf7f3c5d2e5f1e40eed55c9b2477e6b6cc783b47973b05b9c74d94d6460bc2e76d4d86b24d98f2c3653b21f8f13c24010edf5a2e104c0ac7e71da67b9e25d281ec34d9e37ad0b (by decide +kernel)) (k 5 8 16 0x172b95ce46f8bc1343dc9d3c73591f9d5515cf6528d6325af79d136d9215c17078b78704d95ef3ada7e342da9a2e28cd0ee9e1c865908b656e0e02594ee0982e2e1dfa373bda6e7b2c861b5df5388b5b9d82f66e7674ed6e735355aef141e586c9b60a040bc2e76ca61fc591b2bde7573b6a7b4f164137cab85d3c390b9051ddd7767b828108ec1477773b051e12d9ef73b6a7b4dcbc78f20d783ae081b628b1da27f0ec3653b827e351b04da010ed1e58fcf7b7b2f5d94cb72c4b41a87c4126c9212fc6f5a1643 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p55 : Impossible (0x8000006000100600000004000000000000000, 0x20080330242100021080000000000000000) :=
  (k 5 7 13 0x3ad23f17d6b8073ab18915501168cf95071167f002d1e8bc7bb916d4275986c53c5b93a8556cbcd08be212ddd6e568b0576e731992e45f11d5b3466f4e72f5e06bd049ce60689301f14e5abaacf322f878a3794d52d5792296a6858536cf736b946ba2dab (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p56 : Impossible (0x10008000006000100200000004000000000000000, 0x20080330242500021080000000000000000) :=
  (k 5 8 16 0x16be7058a79c1237b57abc9467c99e7224bd5e49579e720eb51f27546f86faa37887e6cb85daede69b34ea2c9c87523c8dcef07e0f1aad0c9925e2ea8df43751180e6689e23cfc5f261bf9c0f757af5446758934673f4e46a9ce9c8d9e4801f108d05519d6c325a0a8de698397f8fac5576ad5d744f36654d72e7d03c88e9763b50f1e1a449cd3072ff1f5a9665b6680815b1b664bf9c988b686221b0f95016792650112b609034d459957e742dcd0ec7dcc86a9ebfb225f649b88e8766d867abb92d1e3738607e3d9b05fce4c13c86d0cd223666f9aef03ce8a0fb99b3450b8727cf42ce697e679c2ed768d933c85743e38312cd64b72ca6c17289e8b85b95591b8b76183627ae2b (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p57 : Impossible (0x8000006000100200000004000000000000000, 0x10000020080330242500021080000000000000000) :=
  (s 50 (s 171 (k 5 7 12 0x349e68f459e4c940988bc1a80684ee68d2ad9ee7e14d19fde3b5fb8225be48501da036da64f398ed3252ecf255e489713e39f3600feb82ca6d17de792219a034ad18ad061379429bd1159d9229eac49f325c16d9052e6e249e0c568e038b (by decide +kernel)) (s 193 (s 119 (k 5 7 11 0x3b476e46cc9cb697406a763d478b1b6fb5a864b6608882ed30b1f04ee770e2dc5b91b21ad4cc98bb1dd86d41bf4ca7643ac9ab976dd54441765da2ed971aa9a60887631dd9ae12a977126aa8339b50a76aa837388342674d06a1d06a841a35e0c12f5f8b1da54aeff5b93 (by decide +kernel)) (k 5 8 15 0xddae5ce80a0cf142cf6f8d066cb07b27cf8342e09a2d3ae8b672ae1f3891e5eb42d13a42c5a389d3858b11d9a9a9d329dfadcfd7362fffeb73bc5b61b29dc275ee7ec5f8f9229faf9cd926561bb583cf3836a6fb6c37de0ad4ce9a1704c870f50829eb9087c9ae1de0943c57e33278a9f0eab9b6c624c4ed776a52d86f3bd29d3461be77a53a623bb9d9ad8e461ab53321a89e20e994ed938743b9321de6d4a9897321db15f8c5289d3e262b93066aaaa0563c62a6425c245a1603 (by decide +kernel))) (k 5 8 14 0x2f005e266b9cecd2efe90b46113dbb88aada8d3a60af7d29168590e97a84397ace8e950f17f8cc9a2db6f052b6de08abd9b04e5e288ddb25f0f6458a44d5d1d1c131db878f22236e1ec89a9b9773b451bd0f2a47f160ae7d0dc2f0653bb1ed563aed4b2ec371b92f89098ed4a451ad0f69548d5dec1619f9c460c5476bd3e2dc9d0f142b897de8a83754a41b17e1783266eac9c3c178b70e0b1ddca084b4ac9227c6d12ec286443580cd255c969d46509f9dae1624f90ae40c8ab43019cf964f3a04c5153a5dc1609057a6435926cd9254de99cc16a804bd3a5de0c136e2b481d18bc974be764f56b4c9c1953facd3f78eda3bd3e523c6680d2b35b0f9a8b305a14e2b41a2401ed4382bd361ac3a1f1799b (by decide +kernel)))) (s 171 (s 28 (k 5 7 12 0x1b903ca81cab248de85931b2536086b09b2b0de099d7255201cac37f1c93a1be5fbbe61bf9c1899afd92dc3f1392679a1bd6a954c736daf517c1623b54da55aa99000333dac941a17391bd3345c6f09b833a66a03a19177950caa72264a8ce7058303d4a9faa2b1f2bbad8a82d2a79cf062b7aff55192ce4cf52c07f59e5871763 (by decide +kernel)) (s 17 (k 5 8 13 0x1ca578de0a24359340f8752e561bf9da84729162b44b0a6b982e87eaa9629018edcbe54931b24b3591d0e8b926f9dcb97c5e90c0f43b9b214fe2c6df28de8dd1a3a9773b34d1c6f29a53500532a6693acd2c732e0e3b668a17467117302e9694ab3503a9ccab247367777a8afc609de0cd1205dc555adb69558edcb931ae878b17fa81eb5bd0a9d64cec7ca0c64d2957dcddefc0532cec11148a2ad9d8c8b7b98bcd9b5dde95eb353ad95a86bbe629e21bdf327bd67544e0b (by decide +kernel)) (k 5 8 12 0x21c8c6464e227946d937ced68980e7377acf2a25911579349315632db21eb55b3e23bfb9f94e826ca64b501a1311f8d96d49b66934f13826c9326eb677513ba9178301833044f64c977acb6b250645a178ff723a809b7dcafdcc931af1956c89ef2bc63bdf3b9da2c7702c5daee2d58c18eef4535a8ab021aca772a791bc29cacad93953e77ce15195f12131da37ea792c332cad728a3453b55f055c8d93c5b93a1e37de4264cb750190d13dea2b1513de6c675933 (by decide +kernel)))) (s 119 (k 5 8 13 0x11c6fc1155ceddb738776aa84e564e0297ed951bc5c0da9eedd9b8c1785b327ed11dd76dbd660b73c0769825cedb2fb5570b664f1dc76fb88c76e35cd9385b6a00f17e3bb44a764395238073edbe257c17bb6bbb03b2ea6de258ec863bb958540ae70478fe70e17c573990e4680dcbc9bfc91a430a653b0db8e23585341a37a1d441684ce9ae697e8b7bbb25cb7a21c3c4fcf121c07f0a329ae4142ee75c04e7c635b93 (by decide +kernel)) (k 5 8 15 0x5ad14d5710a5ce44e64c53142a6ad4d1823ba5b9d80cb681c18bc4b75aaa77c51d37ac44e6e70397e70a77c9b5ff521dc9916431dab4db46bfe5e70715cec28666b179b0a68d6757de08ab99a6c452be4b8d625b25420d3bc6b7aed64bdcf4a74134208df6a372bc0ea7b51260b50ee7a5e1d2c900e2b72fc76bd79e593d7b933262986e54e780c19b25920751b6476fd6c9c1f8ece49038968b80d60b90d92755452cebd7f6ce99926e4d5e94af21f8c18f5c3d7c20322d0b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p58 : Impossible (0x2000000006000100200000004200000000000000, 0x8020080230242100021080000000000000000) :=
  (k 5 8 14 0x10ad923c14eb8073d2fa1aa8355f3a14fd472d29f8f3a19321990c538a9f1a193179f288b2629a3e0b0fc9a208fc18a7af8511d2d53a294ed572980ec6432ac1118991d20335565d01cab04a7ee472f46eb4a7f854494aa07b1d0c14bd147993312fd669bbfe70e74cd548ebfd74a75c415365a4c1e6f5bedf3d5bc337e0f06b918be1fff303eae1200eb47f97bf1a230b5ea7cf4af815365b87e2353afaf7a6c374bf5f09d1ae67bc02a665bcd25a437a61a43a8d9c57e3 (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p59 : Impossible (0x2000000006000100200000004000000000000000, 0x8020080230242100021080200000000000000) :=
  (s 47 (k 5 8 16 0x765452d17c408498991f464b54325e99978f73d97af10212d192d0546c97a66983ccbf1e2b37207c92f6a3cf12ac5211d8b319aea44fc53530d9908ccdb333cab314e1f6149dd50c47629466f5a353adcb465b4784745a3c239560463754596c556d56ce74c860ade55c2d9c36b70070c0bd49ab37366435cb12e87890d8a3664972d1864f8a7dc8938499654fc653b14f5154878913924f990d12d72c5f8f12ea67f9cf99a71277ad6c598c96a9d5746c92aecdcd9e2aad8d6b557ae8794c330dd54abb51ebf3fe4fbae5a8c598c36e2b5aa409eba1a13148a579d90af027a06759c5eb155cd0c0b53c2d1cdb8254c79bab270fcaf43231c33355bdebf1933 (by decide +kernel)) (s 37 (s 116 (k 5 6 10 0xb933b5116e1e6721b66e7ed442fe70523828291c47773b72ed26b8598f69a3a1720a230512fc6a5a28939ea71e133 (by decide +kernel)) (s 94 (k 5 5 9 0x296b247a330c9dff5b4f4c5692d25a24c880ee5cd62d1f6be1c24e9ab (by decide +kernel)) (k 5 8 14 0x6e48e439cf34c1e6365ad5fce556a07b96cb4c6a5e2f9ca9c8f20ccc9b6ddbe1b9abd66be772ee5d0d92a7e5f19333cb9773cd70f25a6df6a8fe005f6d2ab9c6a9453bdcc1d15e9b9372e86c9c3f97c0164cd9204b54b059ada6084b4ac0629d3b27c76925a3f0616ca05d0ed40f53e2f8c99e66d998aa9e85dff973981fa966e6934e0dcb15b358978a25e8e998be33f5f295351bd78a7410a765bf78932192d93ceaf23b6ebfeb3df39953126b92af9df084b697665c34acccdbea4a8e592d7ae2bf1ab35523cce2946c99568ae7e8d2639f0b85c33859097b9eeb859564345d70ee5924c7e3b573a1f84652fc39d18d1646f5dabd366db88d8e1b68605a93 (by decide +kernel)))) (s 27 (s 110 (k 5 6 11 0x1b253d8206156db500298d4fe03689302d175a1f2daaed5aefb763b49ee599c73b560ea65b2b9f15ab3c4ea3305a2a0d16cf0c23b25cff1dab1cabc1a9351ae7ed71daaeb (by decide +kernel)) (k 5 8 15 0x62dae46cafc5b9de3c553e85cdcec19fe4ef319e4ef6a6ea0a75e295fe36ce5e43559a2d0dac7e17e598c87b9dcf1d72d4d09f9c96f9c411f46dc7cd689fe5899ac96475cf111c47773b51bb95660b87526e4dcb65de3281f44cf38be086bced44b9e4cb5661b5b6f8debcb31ed314b27c664f554e4b7c69792f1c0bc55c95312e0a65f470a75dab6ba53afe1a946ccd530adb76b8667b449f7f24a9f64d9e2a17dad99e2e2d8d6b5e64b55225d92cccd9e2e592da27ad59e3f7a2aa9b1cac68305c1a93656adbeeba1a2b95c816746aa5854afcb2da7b6bbfd6543af15c9ea2b51b254ec9a19571e6b9e117e1cd3840463f1933 (by decide +kernel))) (s 17 (s 131 (k 5 6 10 0xa27cb15b3901f57a01aef4bf4541f9153553bfaf7a703709e46c04d7ffab0606e736cf1654c49a249937bd1964b4971118ad00cccd9ea4a809b372c569577ae2b (by decide +kernel)) (k 5 8 14 0x5694f40f4711b9b045b96aa44e7f2a9723cc78e2a580c5192f60a768e15831d0f1367266e9a381d4ee903a9e8fc445b964386629238a74789f5aa4fb247b552fa329dc6d6a22d21b93318a4c9e364c54b9d76a1043a18a74fca4a0cd79f288b2629f5a6355b3d0ed7aac21ea93c272d1453858cdb194ec53432990c065589f6ce43745aa8dce6334d8c48ea7125178e170e868924e8c4fb6726ea3e51262302f120766e57e2d866f43f5a6c9a26689d18b434503d1fe6d1ca760b93de68370b72c4b448ad0cd5992b62f5666a47c5293c1b37f974bca1bb8ca9722febb5444be592ca9daa97f2dad463b513879372aeacd92c9367cb87c9153e53af73819b5a931e64b54f8a228624deb (by decide +kernel))) (s 116 (k 5 6 9 0xdb7ce797bcc6b933b5355727835c3d73633190c1509e772dc91f1325fc70dcf2f598f69ae68fb4f0c9323f3a978a5e24a71e133 (by decide +kernel)) (s 94 (k 5 4 5 0x3961935091fb97a6e58a43692f56f4da8eb (by decide +kernel)) (k 5 8 13 0x44f83c8938ced7350dd970fe75ad06f9cebe525be7266f5e2c310ba225cc8ab29ea9e04db6c70463557542eaae4c0bdcd8e87c93bd4e3c64f8c99a2d6db6208c6ab62868a9e3bb6d3bec64cc7378b0c42e5469026db638231bab281743753bd4e3c64f8c99e935e7ea2df8197644f15a267f12267f14339ad95cb83186a44f25be38adcbac81127c6b5f279324dc3976225ae5c49b03af964f8a648f736631d03c1824fafb2e5e95cbd0cd483ffc26654deb56769b523cce29c3c870cf97944593c4e975e28219576a4dd4e20d36036d174302f172c3924c76a8ab5c13240f8341a6463c26492af4bb41e314c542c81ee6cfd70e4a75e0d06093fae32632ba9565c943851ee49f19332a7b4f5a93 (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p60 : Impossible (0x800000000006000100200000004200000000000000, 0x2008020080230242100021080000000000000000) :=
  (s 101 (k 5 5 7 0x1270f5bd26992a80e4e959ed039d3d182a9570245783 (by decide +kernel)) (s 125 (k 5 8 13 0x8dbeb79c1d6d31e13a5de48b9c52a72ac92add73e598c5365d93e7b1e23c6f504cf2f52a79b1a13d586e05de8c7b4f298a714278a9cab1502e6aaceead51b0df9debcb72db2ac41a47dd6a370bcb26d8a5792b64debb3e3826235e91a5ff660be7329e5f8f69b536c882244548b463b8a5464db2ac26d7fc92aceebb3e5ba51de785b4dcb0ce47f2935dd305b27067b6cfe77a11e5c13218a478c20bda8506aa9b532446a594dc2ec9f3c167b584560ecec911f4d2391603 (by decide +kernel)) (s 161 (k 5 6 11 0x470eaa6347ce8a20bb72c4699e456dd156ea4b26635cff71502ea0c77fb52cf2c972cc99e54f3ce0cc00ca69e4a80228d7f352d269d76e29cc743 (by decide +kernel)) (s 53 (k 5 6 11 0x259513e099289fb4c52a5b299395115f897c8cf12d99448b6bf57f5eb108bc7903425b533278c96084bb4da863251bc4f95cae5dc09b65b84b4bb9d351ee68fcaf4bbc743 (by decide +kernel)) (k 5 8 14 0x2554f460b444fe2e954e6b17f8c0ed995e2e8655a2aa0401e80505aad990d62f01f8dcb4512186dc9a4752e74da84297aa05d450c3688d51a2408c30198e9416ee44f01fe6d7fc5e32af738395559dd2adaebad84e23a629e29ad57cba5d1fe405aff8bc6e5a6476c5e03f39ed55018243b100e8d94d4ebc8c8e6424d2e97c1fab22b01f8dcb61be783c46f1743c5d8eed1dda8f9667db3b22a784574aab83a5c27c56af432b6f64a51661e964b8afc65582b951c1e79e2e95412df1c13d1a23506ed6358cd53e56c16a32ae86234cf449164b409bc86ef52bca07b1956a3553521bd6a8137a66aa79ae1704c331e53 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p61 : Impossible (0x6000100200000004200000000000000, 0x802008020080230242100021080000000000000000) :=
  (s 177 (s 108 (k 5 7 11 0x36d155ca9fe325be7601b5ea0743a2d10da45e9e46c1d53f5f8c9883adbe744abd1e0b4a3cd1227cf447982ef98adfaf7c71a0d0689f92f41db83dfafb4fca07e3c1f0fd60f13c97808f9247eaf3de6f3e7fad076304fd79f93e7da6c30603aca2d7af2ecf7901eaf7f8f07d90a61ec08d0b (by decide +kernel)) (k 5 8 13 0x16be742e5dac1446e561b47be0ff4982b33ba448fe3cb11a7902f95cc679a1f16934ce05cd7c675bd385aa36d822e6d5b7b67e9396ac099ae9e150bed0139cd0c063bdc1a05cc60a27e80009d0f8bace9ef20a637a02675b0cf3671ae3d2a2f28d62420a9ca80cae59c2947d1407ca3594744b10e3e5a3c6b142c29fe4c51f0a9583471ae466583b78204c8f5923ede935ebb00266371b9791f540013a1b28ae5e64c2e5ce1c2f9799029b8dcbc9691e6b324f32482dccfb33860ebcd486cf475923e67599d66f335a05e6836eb42c8b (by decide +kernel))) (s 197 (s 131 (k 5 7 13 0x16b5972f1b4af2645356f1b70709f2b237d1ec9fd6990075a30ce57d15fda5dfaf9e4701eb4372654d464b89f11b65bf2ddbc588d3ade9ecd33b97ecf2792ac2a623b2610edfe0902f4bbe49f7e4cafde7cc29d6d91c24cee5cf805f2b8a66582de480df205d899b096a9d09ebaeec1d415735b2f41e956c7f5da6976314c0990e2b (by decide +kernel)) (k 5 8 14 0xb9226c8efe55099550d724bb454e178252cc769319485727432602d8bc09b9dcb0e2a86f46a4726c6495a19165cfe9be48e4da554b452668ad5c5385bd50d1483f8733a9f690da63ca42b93a1c2bd133526f913ebd1139e84437c936c99c96da2785782c178bac8911d4e83a19733a74b03b235d1df245ca98dab41a4741a4742f7247b9e678d4ab6512f462914c54537cb0d93595ad4654c462974a8d934755474655af347974efdc8be5a5aa73193219a6db4d8cc51c88cf68c77451726e0f7960b1dda33b1a8f76e227f1ddaae53a3d165590d548fab4ab4684c34cf51b37430cc6334afb3a9c78c961d0f9412c322c09d67b21b547434089ac953464cc1f109603 (by decide +kernel))) (s 142 (k 5 7 13 0x4753354b75486048a64588d1e227c689cadd68f764c2d2d2edc7bb60f0a7e365adb6fff1896573ce72470245332ed7ce79253a740cb848e87917bb4d8f5e78afeb1499c1691e87b5faf9e7bfe404f74acf24403868b79753a734f964bfad46a5e23d2ab1c56a315b6b84e785dc5267f43d568614cf69299645de2d2b54c56c3 (by decide +kernel)) (s 152 (k 5 8 14 0xb943eb2b942f12638278a16287956b9222ef5fdf1b978a1ecb7cf8a1655936c15cff060a7f8933e53151e21704c87a95ca255de417396e5fc68aa4af7211a57b965edc98289e0985b42f53d9f194fd55ef5529c57bd18dc9ae50bbfdae50f14af755b2657bd18f2994f50996a13d6444b21cb61b5ff15ca67933c89c998c86a5b24f2a3c4268506b8270a37a337a29fa2586df0a8f299e4cf2315628d09aa81772743b553a0fbc93878132662b54fcb0956bcf1395dc81b6864c15c6fbd0c88cf62b4cf421baad8cab21f668e44ab47b1813b4aad7e86715f6e082b6bf432a98589603 (by decide +kernel)) (s 162 (k 5 7 9 0x2af9cf2858a4f26598fafbc83cb646e6a3b57bcd365ccb3503c57e3fac524744ab5513f8cd245f56eaa8a45bc271aae0c4bd1a2680a4cf7cb891c8b2acd74f8caa17ea74312f6b05af9366eb56996cd667927af6a61a8cac36be4cfd5be5ab7c80d92b403c7f5813 (by decide +kernel)) (k 5 8 12 0x40dd563996566414f2cd7e592dbba8cd78ec901925b99a973f19e4690ba0862b42feb8da2921a255c2aa88fc66ac724ab324f9625e8d13405267bfc99e811156aa85e8e25ed60b34adcc88bcbb7c8d8e659586dbcde7c29a5457d604c52894232d96e1f54fe33ca162b3932cc7d5d2bd0243bccd6a72db647a323503c57e3adb8157ce07b1a17f5caa3e36cb778e0976ac3ac891174a6c34e072e2bd1f284d33ddaccdb1957ab4712f6b71a85c99476da4cce6eb5cc1b3f2e284d32631ae5982a3e4a9fab4355a39100e8bc48528e4c12c09e13 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p62 : Impossible (0x800000000006000100200000004000000000000000, 0x2008020080230242100021080200000000000000) :=
  (s 47 (s 141 (k 5 7 11 0x3593e28ce158ef912d7307ae5ab98f898bf5ea7c953239af1096c3594a9bd799b666c913cc3d557477f73f1da54ca72a278abd684e86bcd72c75cde7672477a3a794d094305150ae6362d49d658f5399e558f7afcb (by decide +kernel)) (k 5 8 11 0xe1b279afe646dc5660c9feb05e2633e6c93db808f37a17caf5cc8799b344aa88f1a2556ce23c7b4e9691c4e69cbde845b0f72272212c52a196ce25e362fabacf814cde25d2d10efd082943caf12c8ddae5352c14c9d66e74aa1785ed60be5aab6ac3c2783e201e8f1a0277c9311b16aa7c33e5e582c6b5e655f2897fce9ccbc9a19b1d051f8e57af8499ec34625f2866f99f1d64b8aef5f6493e35555f1aa99e31aacd6abe7655533c6311db1773be50c99fe3ca7f924b06cb1f137f9aeddb314f658674d0b21953 (by decide +kernel))) (s 37 (s 99 (k 5 5 8 0x56d3e1b11314a523f9c18a32a7f93af6a6735a1a93dad1476a5ec4d560664ea75c5013 (by decide +kernel)) (k 5 8 14 0x125b6dce90cff307b260bc7aaf5e043ade9b2bd1cec424c11bcf6c8ccb34f6487648fb4d489680f0715aa86d070f2a7595ea3b278945c2526435a95585541d301caa908680ccf6bb5401d5654e981f299a9332ac86cb8504493afb4dcc1d2f83f24ab3926092bd73ad4604cc6aa3786dac890c95b88d55ca7e2eb1ae499276a1b9ac13335556e3598e862adcd4f299fe4855d931524924a98f364a1643bcf28933499669661b7ecb9715f8c476985c2ccf597e551ca3bbacaad0f29a2d2bf0e8590c8b6c9570276492cccd9b6733ecdc1426beebdac93b045595c84d68b7ceabe7a175953e57f1431ac109a23cbe244280a57858372c4b (by decide +kernel))) (s 27 (s 109 (k 5 6 8 0x16d13f9d16817f3d0c1450398c409304a840267026081286c385d0caa5eeb6b22cd2cde0f47a3c36f0e2b (by decide +kernel)) (s 116 (k 5 6 10 0xb4de6e7ee7f0cd323c482de6e76cb61b72fce85a2895687a23dd29cb219a4c2e7ced4d144ab43f56dcff286321936d1a5f3f0e438dcae4731ed321af5d9ec956232392d51933 (by decide +kernel)) (k 5 8 13 0x950ae9b56ba2e5e502fe7b5a85f0ae72b47b9ea13960c19df2b374274f0d2680c9362360e3bd21d1c5203a2c52d5f5203a1ca837c684c4b82c54f6977dad55eb9d7026a993bd73668aa712496a91a45cfa1c3a51521d672b936f6885916294bed247f0cf6ab312a4dcf5a6180c15ebb03ad06c676b34b332543cf223874b6b46b60c660aab3455260372d52f5c57838cb574d2a23e240980d1449988d4573c49b001b3311b55faf06088cb569345b693366783b45b3e38316e8a280dc689153bc098535e77993f669d6ca696ac4988d03b6d02e75b0f520a04ccb56663 (by decide +kernel)))) (s 91 (k 5 7 10 0x15325c26d8d124b001a32a03c268cd352d142e0b97ca13509d8d06e178309b0709b6cda94f1b7af7a7aa20cbf2f1e2e54a9572bca81cabf1e267fd54261348ea41b6fb80cab42eb32b95efb95f591ad80da8450e0b (by decide +kernel)) (s 99 (k 5 6 10 0xc34abf2ed6c34aba4d066d76b4c88a4cc09d730505c2cf6ede041ac936cb55b9f0b6b65cbce0c92ca9ed5ac501351caa91e4450e8b (by decide +kernel)) (s 59 (k 5 7 11 0x4640ea5dd70b4cd1c6b64f97111c52ea2352f54419e450e559383355a7506663e201cb395a87f8b39111df27799f548b52d32379ed6adae87eb487b0594062938cb9e6ab59d58c06a34488528c374723643dd5110cc872ae4c36a166352c4688dcafbb40bad2ac371af1764304c5e6cdd275c46c1e34a4dab6ba186d43c8f751ac5fba8d653a180e8b (by decide +kernel)) (k 5 8 13 0x6dbca210b93249ee48fb9fe34309a224bd9d0b7ceaa135753d16924ebb930198d16b928604c192f6755b9c6cb38d50c868de224bb97e3fe7cb79555266722d1b3a2d35e2458ae77fce86893345b848b724baa70bb9de24ccc609304113ad51b9643551603005a90d572212976a4cd76e2a30198f149a63a18131ae8ef62f73e539761922346e7e434868dcfd146e77d921b73b9ac87b4dcff2d52f412717e38670a2986e7463f5488e498a44396437c09e0be533e285243bcbd7bcd8e5e30c09fe7f265c578ec667b (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p63 : Impossible (0x6000100200000004000800000000000, 0x802008020080230242100021080200000000000000) :=
  (s 177 (k 5 8 12 0xbcbe4a83ddb9e2b7036d7fdb874d0f64a1e2315ca1ed29f8adbeca7b58ab10933190c320c0c98c32193191f6b9cc6deaf6a1ca5eea36960b2ac86859165b4125dca9b1fb6eac800bcf2ba5bb78f381aadca9d9dac49d0f72c7f5fca55fa849de4ab997793583bdfcbf932c8654e2b24bd57fd935ff35ae643ea13d72c929fe5784a7e74c870c53a1fd7e30c9240e7966f15eae285773ccb8af2c4bb491ebff55d29fc6d23e5387336cce13566fb5e2b5b6d12f4ac31ad79dd50f9512073a61fe748bc32f56b9f1588d46d0450b33dcb77f7e082ae56166625917a3 (by decide +kernel)) (s 98 (k 5 6 10 0x5ad9d1907927ced4a57a21e305431acbbe268be259bd1782f9506264635f0f946f239246ff19246f19b2312c29c291ccf127c679ebca8673ad6b (by decide +kernel)) (s 119 (k 5 8 11 0xdda699ef95ca824d9253f239b72a0f3e1af37298dedc05b2e43356e4e487ea37da7294bb0764feb64b270bdf3ca34cf7cef55a4b239535190d21a3bb9529fba84d538d794cab955089127600bc4811a4d9b90ac1da86b12f46082d83a6646ce0053ae472ef83bd26b929f9a9b0a994d0682d36654ccd92dc8fe77d5aad9d1940f6aaaf993c1db3325a14b9fce7efaadaa82729d83a78b94aaf9933489fa35e7834af2382bd6a4f6b (by decide +kernel)) (k 5 7 11 0x1e71235aad17e3816e914e0e0b3ce83ce27ef3190e5407459ac5e4b54e633c8dea98bf06f5aaa4d36ec964df3ca2a64321abcd188c79a2434c647d5a55a344d67468350b22eb2f40a0341ba2b6df30bf5153da3acd62b51b0d1c4411f124722d0b266e46f9529d7b46a46532aee7a539cb24ca91685e8e36ee4876ffbcd2ed16e9c49f8c4b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p64 : Impossible (0x200000000000006000100200000004000000000000000, 0x802008020080230242100021080200800000000000) :=
  (s 37 (s 116 (k 5 6 9 0x7644eddf144bd281ef58821da4c7662847a3b482dcfcbbb9e43a56a3664b90c9b70ab7c16d324b9ef427a97e3 (by decide +kernel)) (s 94 (k 5 5 8 0xe5e481f8b8ed424e06b5116894481326ed022e1eae2c5275bd3 (by decide +kernel)) (s 61 (k 5 6 10 0x2274765b98112f9db275bd76c817d2e679871932cc6796eee79a9de637ac869f0f23cd1207d3b0c471904c6236b26721e8c8b (by decide +kernel)) (s 160 (k 5 7 11 0x8c9e4a37cb2475627b9e1a25ebb7ea24095fb81a47a1fd624d13bc8f6b64420131bedbed59263789286c3e51bcf2e4236bf6796e7c9e3b579e4a853a18960cf118a7aa4c72321a55fa8466592d1502747108a2cccd9a64050fbcf254e9409b96a925b837ae2b (by decide +kernel)) (s 50 (k 5 8 10 0x3c92df3b9772f52b924f9c8654c1695079b5d0d1c202e524db24abcb3c5fbc4b266796cd1f39926259668c73149af652b8ac4b018a4f243448e29d1867c664cf6ede543da04f5283a18a99caba26bb92612fac998a52f602a82862a65f4e04d488d21ed62580f3360b792478a1573db5ff21b5e25c8f6ed604e868ae7e172fde05933452bd144b21a67d2c1e9515b73d502e95ab9a947c584322c0783b (by decide +kernel)) (k 5 8 15 0x95a392d1192d13dab1d18adcbb7dda891b265a278e01cf8adb9b24f22590df398c86ff723ed0d50c4493754a3afca848931f8ed205c19b2c11d08deb068fb7f2a0d318134222c52c7f5f4bf586d450a396caf5e291e8ee7bd596e89c661bee48f19866ca04f144b72e95eb8cc375db19866ca04c49cba57aeef7cb5c960939e235ebb2db8d15d70b5ce1e23e5a33f9639d005344a276b4572d148ef589654dd40e4751a25fc679a3b9e25a25ebc190df3c65b99d7837af33a315fabc78b15e861b51695610a6ef6e315ebf6b0679039d764cf20cafef9c9988dca6dcf164b981481cab1dceaf467ca629acb968582e7dcd13c0bc226643c1de93 (by decide +kernel))))))) (s 119 (k 5 7 13 0x6ed35c2f9786d2a6433cef76502c36c175fb7525b14ce804cf24b40990dfbd0647e495229e26701a9419d3666694beb247fa0ad23d11d32e6b9f1886da5424266933db5ff21b786d0da23bc4ab026ccf077c98bfce55e959619824cbe2c3667b59a82c7b1ad759aef3463ede04248f31ad79da5e8948e24fef61a54c16392418adcb04fd1a8002996358135662923f1daaeb (by decide +kernel)) (k 5 8 12 0x2a87f5f79b4a1f64c8bc6bf1d7158a43c460edf796c936c021f1a22bf06859162a4df5768036b050ff7ed0af5624cc6430da1b50b05cbb5a4721a43599e2bcc0663353074c785dae00cb8a11eadf5b77f7e082ac488bd19276f8abee4903a1e25da5eb05a0de95e90b82d920b9e25d2d87ac123de7477906645e0d941b91fc5eae97b55e6ac6af8aadc878e975601ed5b4c93b2c12fc96180cc604e720b78b753adeb8ad339ab9e033ac5bfdb5cc3e55e5de6bfee782e73188e2c49ae44f6da63c8468aa9f2e4665ae44eca436bb2993c4f1c06e5c57e3 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p65 : Impossible (0x6000100200000004000000000000000, 0x200802008020080230242100021080200800000000000) :=
  (s 116 (k 5 7 11 0xecb2d12fce8b92168b4abce8a172be72e0872c874a69f1a174534b166325af79d3534512af1e28bfd4e210b34a9cc64326dc29a50b9a4c794e16d307853c6d4d1424654a37f472cf36c55b266321ed32489c7ba52e59408439625a96435e8411eb6f54295351933 (by decide +kernel)) (s 94 (k 5 6 9 0x12a27c2e5c8f467cbb7aa409aa48fe2c53acc37ca4782f17c923a9ceb466f4f148fb7ce7144980f9449c582e78df09c2c8be19ed01479a548d7d93adab (by decide +kernel)) (s 61 (k 5 7 14 0x112233f950ad53913964a05baaaaa81e8653d22d2b73c0b150b9882c5265c988a030677db11a97ded3a82c56da4060cc8b6d98cb2489999b365553553d0cd48b4adcb8c9d6d4c531565e4841a99ceb1dbb5237af96f8a952e09738311b4bf24b738cf5e4598f0b (by decide +kernel)) (s 160 (k 5 7 14 0x7925bc35cb3cfde8df8350d7c92a3d7cb05247528ce5f281fbce46b7229d54b85febe9a37e046e54cab92c9512c59d6a3e9bf7f0338872e24a3741b096a8d5d18d6f5431264b54e434064341245b6a716236f255c08a33ad860b9cce236863790dd3f2fdf4b849e312c19ccf34629ea931c8c96f9e1224c4665aa95713c42a78017caddc16666ce33c01f3a0c1b96a915b837ae2b (by decide +kernel)) (s 50 (k 5 8 14 0x1e695cbb97c92a2257e508695ee4e4d173c08a7643c1bf7d97fd4a93cc46fd781a54cb99d3f513e06c9fb785381b27e8d9d0d1592e7e160f14c64cd11ee294aed297a9c884b65c1735c2574301e24af43f128790d123d65172f47a911e3326699005e550745d15c68e0dd6ea5bba8d1506aad5db9d4da75ae4c8654e868aaae7e160f14c64cc5297b0652ae8a8312d9426b9d2bc14301e66d134ae5c8e8f8cc99af1ee7a05fdc6f230cdcb9529fc73426aff795be655d0d171383c5319336cf2a564368e21b9ea816f9b0da35188474fc28e161b9575eab404b22c0783b (by decide +kernel)) (k 5 8 13 0x624c3ea3689b9e45d060821cab73b2639e535cfa9a49abbd118f0b866295aaa232a68dec93ae443b4cce6871ccab6522c54490271146d15cfc29513ca36034c8a54e2414ea98a452259735c916e22ae239260b2dc170b4543c80a74b854a85ed2294d0a6e5b2bd744d7227c3e328dc29dcde389654e3275da78f6b05a5020cdc64aeb794bf0a1981c870913da40625bd2abd571c8b923d0c56f1c8e25f8f078b0dc14cf72cd4eb51a6902cf267915bf7cf15b967906e75b5345c55385345c1a331495f1de33bdd14ab72e940b42d14e9cec34182307599211c4b7acd7786b24ebbbad7724dcb0f287897cb1cf0bc1de93 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p66 : Impossible (0x20006000100200000000200000000000000, 0x80230242100021084000000000000000) :=
  (s 83 (k 5 8 13 0x37d616774b37a3e55af62e8649aaf47b6d6bc6b92615f950fcb458578453c34563cc629821567053f4cca8bb18a6b6d545747b2786258b375054aef32a25e3e546f55f0dd2ab05e80d629ebd45cd63c6bb1d171cf54b2d59cc52c963f5754d5a3e511b75926462932b1b2526d0c6ba2d26c892629cc7895e5a976aa437ba456286b2a76a3785334c1f459a48a5641d7359e78bb2746735284947e5973 (by decide +kernel)) (s 95 (k 5 8 14 0xd48fe0cfef5b9da6aa8a4302157b9a145d9d96cf058b7dc8cd4bec60bf4a225416d94bf00d61982d5ab78d7b4d540550de559645488578bfa69346b075354865d16e335f1fdcf354f58cdc382b8cf30c5af69dad7047022de55ee58f2cfd7a1df7f59105fab57936a96149d1785a4d11b85e1f954b801ac47bb92caf75608ecab11bfcf46291522e2c1669a0cba2c4699e44aa335587ce48e106b0ceb42d4b (by decide +kernel)) (s 80 (k 5 8 15 0x2b20a13f586e2dcaf51ccd251e491566c551afc7eb678216f2a5cf1c2d93a3f105e668d5811b4bf500817250a71635c934260caddcd8c59aa907509f455c1c93dcd8dc65589789d51afc6e1f07b5126ab8531be499e4f215d09950df6325a075107edfab3350bb16bb6abaf701b6d19f82768a9b8f086b12e868361ba6d82d560f41ac4358962b233cf1fcb1fe8f766fe5e732c95544ff19ad5715bd74bd78051b77f5344dde49b13f4d59c37525e69429f160f731cd5e2f636582d09aad7f77ba8ae667b139ddd227fc4877a26981e96cd721c078664b7554f888655a2d6bc059f17a5791e1b81f0673494abbad0b04e1e7ef5f9450c8b (by decide +kernel)) (s 74 (k 5 7 10 0x50bfab6d2ca16072ad464972ecbb5e49e5f8e565508e4f9375c5a334b91574724c1721b24a54afd1d8e86eb4ea2a56a988d2a65de54aa8620b629c9a13f2f1bd6eb601961f09b694e5ca16a734b0ef265d8ff2abe1e909c1623b50da9cc08f409f7e2ce779b3b9342fab4d4abd18a91f129cde87fba3848ef423bce1e2b42c8b (by decide +kernel)) (k 5 8 14 0x52f7a1033516c473a5ebf1756e705e3c59225b65ebaadc629c9a67895eb9978ec72a85cb343738504b65f3caa77aadebda6c5f670fa9b87a5639d46001ac3d6b3595ad5cd515068a85a33d501d8c59e34b778d6836ab46a33c0b5838e73f513fcee4e68d4a3fab4a3e84fcfcb54c0793c4112d79a56e32ad95e8aac0062bc5de74f0786d43a5669d4c1685ca86b8ae5655c992dbae2d1928579582e4992deff6832e7a5d86d51c1e1b70fe3fd2aa5fed693d4b9c28c706a812ace2b5e64a85eb249b518d625d0ed689610dedb6286fc24ae95cf8505bd74a15d68d34ae70a213d1b4382c4759a50a6b559c3d1caef2a10bf00025c1645973 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p67 : Impossible (0x8000006000100200000000200000000000000, 0x20080230242100021084000000000000000) :=
  (s 101 (k 5 6 10 0xb337084ee4b5da62f43f909f893bdeba095da5ce074bc4f457add6c71c829695ac4783ddb240467f4bf2027b96e903a8c2b (by decide +kernel)) (s 125 (k 5 8 13 0x1923ff3525d8457d7eeb2e5d7f64f807ada3f85bbcd53cabb5fc1351fa928b7ecb3112a9f9dd93f58e6d06f24cb667e4f9267f250456acd06f64cbc4c1e4a2bf2fc7634c82d533af236368f37a1ac87e373e4b573a65cff3671ab53e6c992d06c8fc6c96af55bd6090e958276bf53aa6af6a251cd8edceff4cccb6cd7bade99adae8ff3934d96cabf7b5d9f1069b3ab21a0d31dd7ea50b9f3a873689dabe64b85a963b5a8d62b01a0c8b (by decide +kernel)) (s 161 (s 119 (k 5 6 9 0xa1a0b46f566836eb46f35d95cfadb84f545c6d1bf2f5592d099e55bce48ea299a33fad15cf9382d92b4c8e9778a9f11ae6982a29bca97168acfeb52d36b9f611bcad5ed4f4eb38791683 (by decide +kernel)) (s 131 (k 5 7 9 0x22d7a10a9b1aabde20173d13158d09dade4ef7a6a932e173a268b8aff2aad4cc8aa4312d5234a77acabc40ea725b5de04576bd4179c1a0d6501158e6fc9b270f8b2446a5b24c9e2651403667bb6db99eb955b1c56acdcb (by decide +kernel)) (k 5 8 14 0x16aa75c9dec35521fd778115aafdeab83470e8322d734350bfd68a29b1d82d44df3c2d0788852c1238a5abf57835542eab4b81fad4b64882241eed048629eaf0639bf26498bcd4bbd53d6221c3c8b41a8354677c1aabde22976aa55feb649a91683ccd8379027ebf78383c54b518a6290783bf542e0a9de8a5a28a6c7629c2d06297af7923d0783f26ccc26d504d14d56290189ecf697764d56290190ee948bab079267e568046aced555ebb2a0ef31b54604c8bbac2fac943a2acc5375a6d23c2f6e582a7c46b427a3 (by decide +kernel)))) (s 53 (k 5 8 14 0x166ce29ebd73671251d16991ae737555c3fda076386dde09e210fc9a5419938aebfe5b6728df177147529a75daec1a66a3dc89e45606bd19ab88ef6115ebc6942fa2f1e1f974b145a35a1b636260345fbcfbf5491d6a7bcf1e4b6bd0a7a1aceb7a68d2ffab18ae35996ab6755b38975fda5d8f56c4e46d6d73d9fab3674b24a77ae2bf1b27abc5046a0b48a92eeeb6c88e97679928af67518e67339c5da2de2ec36135eb6ca041bc5f538da04a5d8ac1c5407b58d743 (by decide +kernel)) (s 41 (k 5 8 13 0x626be54c12c1844f4a03c5da3873a61344236ff8104d152fcbc1dd2aab13454b3267354a552bd74bb0509ad4290190ee55a99287a5d55fa3c074b6704799d3826159289e44a91044adcc688f2d527dc495bd2b129569a97979cdcb29a43fa54da9b4f98967382615e8c136bf56e8b4cfcf8406999290eb05d188af5daeceb538ede3d56d3233ade9eed4bf76957071376cc17cfaedcaa3233a665a2ab630addab92192754625eed23b524bc78b8afc6eae7ca8568a8ae5850e6f9a0d15cf0a1cc777035a33e5b2b9cb0c4395463d7f361a7df2bf9a34556c6e5a9689b3e235f1743 (by decide +kernel)) (s 29 (k 5 8 13 0x71b5ffb5ea8fd6a97975771db7ec53ea05b963bac9d2162d5b8a6eb844fc5ebf2ed77b483476f538a5295743daef6ba82b21aa89f4a45b2542a91f75c2a3cb72f153f0d418cfe960b0af46c36bfabceaed51bd6d73d4bf5538e62b418282f568951f976bbacc5fc5f8c145275cb98a40769d18cd6c97334fd6305ba60f4a41b970d823ee7a9aac5305a5dd174309b4a03d0e7834a4329ba30ae1e2dcd2ee8643bc48e27bd6317b25eb257bd0e0c5fbb5ef518e6fc9ae512a2c6acc148fe5b96091d459d936384b0ad86a8b3d0fc76fdbee23b099375c77480f46b9f1b6697ee7d0c478bb (by decide +kernel)) (k 5 7 13 0x4ae853db3e24bd1643d13c8887b0c1ae90e5a7b42501caed70025bd78f269651be8048f45a9f8427b55b390ef173e178e8655ba40f67539a82d56f1557ad69ae4c9d2ded46ea7b180fc6d913e2a3a1d2b65e846ca271bea2b372a21d80ec64372f269a556c6243443bfcd9e1b1c25f8c2b (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p68 : Impossible (0x2000000006000100200000000200000000000000, 0x8020080230242100021084000000000000000) :=
  (s 101 (k 5 7 9 0x150a2d03873a4ad72143bc2b34ad5abadb271495da9d70015fd6e348ef48a25ae6d789900aca9b25e9d4468919cc9a5a1e934472032a6a31e6fb4ebd51df6a20a9829def4e14cb31a5436457e3 (by decide +kernel)) (s 161 (k 5 7 11 0x892233ae54f01597a29f1b5cb35b198f13398fc1facd249fc1ab4f463b2a7435192d53aaaaa96aaf5d07431e7caa7552bc8629fbc1b6e8b7df8e6a312f47f9327a2a6154ba56a352f43f9126f13398ed9357e0d47e3 (by decide +kernel)) (s 53 (k 5 7 10 0xd38c53a5c629f1355a3f871722d72e753e57c62be053f1331a67fbd2d2ecc2289e49fc4aac8f514d47431574d9345ce59c2b15ebc8bb814625e8ed510a6ca49bc71c3ff57a229fa957aef83e5e5e5ccdb33c4e82b2dbd7f96f4d7307f536738e731a304154bb32f96d2ff428d4b1336426a4a54d46f5c57e3 (by decide +kernel)) (s 173 (k 5 8 13 0x21b3dbf5eb91c88c68974cd200ac52136dff6382bdcd0c4bd1a24d297b05c926e9401d451771552cc775fd2ab1c352f62c3dbd4530ad72e7aee4ac598d1314b3a66ef5bde82ba1a8f96a8eb955bd518ee1aaf28a781d7181f5609d68d950e094bfcb2a7b98552e1475f93d3bc9880f4afebcd7a31b73bcf2e1ec5de8c714ccb55c486aa6c7aa3c76f0e098385faace2415c57e3 (by decide +kernel)) (k 5 8 12 0x116d1e895382f4dda65f8f13628655b27103a8fce79a5fdbf62ba8e86aa07f0cb41ebbd7bb4afac87ed410ef94f2f5f17f33ce28a2580f4990dcb847be8fef4b9d207d3f82182dae8a52a7e3e546f15ecfa9bae4557cb8a9e63b8a00d4615a4ddbed6f9214b8e7450aad120310a325aef645efa2969537a0e4cbf198dd217c77a50bc0e49b53eed24e85e03103cc8e0a7b57985fcb6abe7421d2dbff85e0a95927e28a31c8e6698e5cf52d12e7ad7449b37ae831e743e58da4aab63219570857e57efcaa4eeb85ce7673b90ec615aad8f582821897a3b54571ea42982fb7815324dc6dfce97316bb45e16bfd1c53e58ae6cb49d388e969bd3d4b17204b66b32c768ed2aea1e8438afc653b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p69 : Impossible (0x800000000006000100200000000200000000000000, 0x2008020080230242100021084000000000000000) :=
  (s 101 (k 5 6 10 0x11a778274c311a074be4e22964e14ccb470fc7470e038ac7357c8dcaedc722b33e04d0a2d1e5327cf287895b24ebb9029d7f2c2b5a6eb4a437a04eb2a6b93be29cf853be282b026a3 (by decide +kernel)) (s 125 (k 5 8 14 0x45c39a55257e0c976234cf8ac2c1a3ea8af05cb4c80bee4b40e4395a19f53f03901c09a8ef277b0d56795f761b85997eb148af526a54d47e3b1e26bbce5656c99566c24daa8ca9b65495284cf699f15bddcb026f58aea6cfd9c1c56230da5b586135ce7112f584e0b2ca9de8e744f573261e705709e0c554f20f467f5cd6d44dd68cd73e4565d60c977a92067f45eb0db67827490de915e655df36495e47c2e6991629f2eaad4d1821a2bd79ead551055d93a9ad4678a9d604c154f55cebd53d663 (by decide +kernel)) (s 161 (k 5 8 13 0x46ad73223f913d69990ab95a5fe34b98bf3f1a5ca599257c9147c9a96642afc7882edda43d1dde3882ef69ad33222b175cb17929a68cef293593d4c9be76351de526dadb1a8f0988d7a114bb46c8047a9a6a5b0d3c81e976eb549bcdd6dafd133e977d584d5af39f380d478372d549205cb28a45b7a51f938da7b5eb248135a6834cf22c54ba9ed2f4ceb52d5580170198dd4b8c535d1bcaf9def45926ab4bbce84d56569772b34cab52f149b5435a9cc743 (by decide +kernel)) (s 53 (k 5 8 13 0x1944e452bb5cbb84da2e72a169ca99312ef3c71a2c81364dad53a5720cc13b4d53ead9219f2eab51c27af5147f01a1552e088b0acd6ce097ac17cbd73cbc458b4947588d79bc00963b6e71eb91bd15cf919d6f4ef2c346b7da27d2eccb255cd177973b173670e2bf188d1a6cc9ea9ba9df558873ae57241b11af4b4d73b4d7264dcb31ea85e0a25ca89f836499771db1555813ada54025573aed9c8fd13658b6e02891d32e62366bf4d800452cc556a39546f2455c5daae1782f8b2bbedaffad70252efc743 (by decide +kernel)) (s 173 (s 95 (k 5 7 10 0x2a6c9e8f064f538e5e9d8ed54bdad8e0b16e8a3bf052aeb36b4a86b7a32cb642f7b5ca98b5cd1d168eecb255d16e30da5559dbc8759d04992f458137ac2c5709c5ca47e5e0b4751eaa9029e9b0a2d4b (by decide +kernel)) (k 5 8 13 0x65ef103368f33c4ba5a553e0e9709f1266ce00eadbb8b33623bde9b0dc4d4badbc1fb36c98332e95ea8f2562e2bf1956992c8de05db2a32ad16c1fc54aa096ee6f37e3827ab67bee67a9729e99a5d2b656886cf384ca9c17c455d17ebe783f895426ed637c1fc455b1743648b014b984d9a72b22540e234477a35549b6c1ae8fca09a3813a5dcd28b52cf247a53a01046e56a349aa711f953a426897a3c26aa35fe5e5bad26c8c9689745dacd74a2dd8ba5d828d7c16e697712e8b79b9535d28b762e69c16b92c98eb3af353e2b9b023b5e78ef3eb6cbdefd47a3f2c2b (by decide +kernel))) (s 29 (k 5 8 13 0xa552dc81fafa551b6559271acaba3f2f1956235452817516bb11bc583d577f96d62a05ff225e8d57457f486aba00787f2b5ff178dcb15ebc5669a9e236e9544b82c369f356ce95de54e25f961588d4c8adf3916bfe2dce9c0f041039eaf1376cd56f771576f7364c964bd77b4e5eebd87b598c52678501408b97948b21ed61b697021540865b6830318135cea5cfa16a15973a5a155d2d61a25202bba01a8e97072b00fa1cfd4a8f3c2ba0b902f8792b9352a80ec66321df2c81cd011b2361b3dc06659a855011ae7e88380e2bfcda6bfe55e976636cbc5351f8d123dd06f8c478bb (by decide +kernel)) (k 5 8 15 0xdccaa968b54fa582f8a8bc4480ea71a11a67c5285593ed3551bc964675f42aab7a2f68b4cd6db99e6b1580fc7eb4bb76d16a7faf9e0b0dbc5d0cab5c971269d310aaaa54dc89604c072b6ce24a7d1b278eab65e464bc236c8d69990d6dbecd32d570f1580fc6e5caa9f9409aaed71e5a58b9a62bea0b64c09606b2772a43b05c64a44d30db4bbd669e56a4d4b09a27c178bd11c15f6cdfe37563c4aab51f96158a6b3c49378a87b5a4d10d8df04992d9d8fe973d7e503b0d26cd7324063d0dac0982c6d8afb4a4df6edf558e61bd80200d4663 (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p70 : Impossible (0x200000000000006000100200000000200000000000000, 0x802008020080230242100021084000000000000000) :=
  (s 108 (k 5 8 13 0x850f1391c32cdd0fb487916ca65c96b0d97694f821e743a51ef4b7e8166fb5b6447595eea483a4ddac8b41cacac1e1b59ba0c4b1064f462a07212a57a92b2bdc4b04d5ec08bd1fa91cb3a30ac73a070559965eb42f554f83ea91cb3f5d4f32818d609abf865901d0c099ac1e8017a5f88d42cb3c726fdad83f1c0ba3d5b8e48c6f521457f581c3f580d8982ddcdbee0e55cd4a9077a01306dbae70a6cb834c8032a76911b973ab7b1a0c46f157fdcfb08b44783fac86cb518a74a53f11ae7dbec1fbc46430cd9c45efd09d5a2db3a2db388d0b3664b796a84fc103afed1ff7c510789ae13bef2485bd7e3 (by decide +kernel)) (s 111 (k 5 7 12 0x4267caf4a35c3aa06b1f0ba266980d951bc1189af944f5eea483a0e1238d09e20c9e8e1614afc221c215cfbb14225e8dc6807a42993a1ed66b638836d1e5586dc2c8f4a37953a5cbd1a653347b8cb3d579738df7cc36e178349bc5bac12646b3acc788d02471ac272a5deaa0b2c98f8a8604d15ef649cbd72b2a53b958267b4abcd205e68e1db37583632ad1d190d0b (by decide +kernel)) (s 114 (k 5 8 12 0x3e4983dfb2236ee6a57ede135e8f58821a262bb1d9692d9a6b972ea5c10f3a1dedf22bcd3670afb225e8f520a1689d025a2509eb06bf08fca88e69d18560a5ddabb203a1b2d0a84e1d4bbd305fa7a30c76c9eabb5216630268a370ccdf47a1053bcf2e16b912ef3f788d1347a10532a7cb604baa8ffc928969368823e1ba9001e56996552784834a3ee712d32e44b8598e144765d86d77c50f95a6372684d9691e8f5ca164a94633a783855afd985c2c480998d56e7b706438502f35b65338373ad7ec8137ae47e3 (by decide +kernel)) (k 5 8 13 0x8c2f9675e7fca174a07a5b0a159d7a78503c29d604c168f287b5d7f4832c5214ebd570ad581304a664659b2e831e609abc46c8fc70a276eeb9104335f1f978a17ebc14944b0264b8702fe7319e687c58e5b69f7cae597266302fa350be8db3f5e8592b118ed297e270723f19d6f4dd2cb95b3242c2d536db45ce94bf5dc7c9839532e70b676af6b6daa54a3505fd1330068c35604e069732fc1a79cc2e26e94cba1385dac0988d955ee1555f4f95d0c061b48e081333d2d42ea9fa0002743e2f11395f0b8af701857a7d4850298de8099d6c3 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p71 : Impossible (0x20000000000000000006000100200000000200000000000000, 0x200802008020080230242100021084000000000000000) :=
  (s 125 (k 5 8 15 0x265d74bd2e25d88dc2c36e0d6c8e6c77accee8af23a240981d47835131451f8ec6993bd4f69b481315a77c51d75197364a9eab55caf4b88f14f1bd62ae584b7d654788af5953e8ec6ea8347bb0c2f9563c188db21b4b220057371e0dea11e1314e96a8d1b0f558b22f56bd79d555bc0d3bf4655ae7125588d44836e5a289564db6a64ac36ab6c3586d56fc9a0d5c99794f06adf55e25abc447b4f54cf22458e75a96235cfc226663 (by decide +kernel)) (s 131 (s 108 (k 5 7 10 0x7246ff075e0f3fbd7f4d34302fca0702ec4dea977cb4bfb4c5319cc35c947fe75dd83e2212beb419ae10952947c44503f68897f3e1eed93e0e6b85efbe17d75b7efc409c530190c1befcad4664b6d2e5efbfd7c9a190c968894a9b0d41bd6a3 (by decide +kernel)) (k 5 8 14 0x229de4b52fe1c9a3b15d6c16246ef56bf65b5fe1ef947fecce3dd6e39da6cf2a15bcd0cdd6efb7ea55d1686576ba765b3dca9e1ec3375b466b5b667b9d2d697e7dcd528efb27f5bad5e178029ab7a51d7a3b5affb934153ae71b487295fcae325a438da77e8f29e3e795fa9fcc962fbc4ce63b2ce0dc996db7ec37b16456714e06a345e04ab5e27fe6f073eedc25aecb6234cee5e2955f96ede2dd4fbe1457fbf7681333da40bc8eb2b404fd64b65fef3e6a33ade9ecd33b97c1a4b5c9c6d65b4311d930876ff8da478541b430274bb4636fdf882d0c0990f11af927df1383adb23d4aa414f9a5013cacc714ccb (by decide +kernel))) (s 133 (k 5 7 12 0x8964029d543682a312de90688fe282321aa89e2346e583b48a934a779dc173b9d7ca01a8de91367dbd13036ab2c9d68901a8f4615c6d73c283691c6ad36fb44d8cf6c9784fd5c98df6976b23c520b7dbc236b9066d57031dac35868eedc8b4de9a0e86237fbbf1173f09788a21433b35fe714c86b9aa00e7daf5d39de2981c2b51933 (by decide +kernel)) (s 135 (s 110 (k 5 7 10 0xeb4b471ce53e513d09ed7393e10e11cdd6d6b5254ae6e340b96d23c338a32953daefb659d3952dbda82d0e2a074b07ba54f0ae06fd257b5916c56c771cb91f69d321b2d15a43838ad8e6e5c2d0050af6b6a62b796c412f3b48ad8664b4fbda76865590d17fb92f4ab61b472bec604fd52f61b43ba9015a33 (by decide +kernel)) (k 5 8 12 0xa5a53a34d14574be58564b9cacb172ae4dd2178968c6fa3795e43a18e4999a4a862b6c538e563b91f69a992950ea0ea98e6f5daa9e6745221fe93009a652f7adcbe529cc9267bb6c914ed75253bdaed45b86da3b370a78a9794c2b5260a2b5eb3be962ba50bc8b04d115bea5c84c52785d8467685fe9c74a57e5723bd3eddaca9d0cb99d35cc91cb896a42f5bf83170b4ba3d49872645babd172e5f440ceb4c8642b2652a646f0af4715b0db4f1e074a617254c08e4d86ae62854d86ed70a04ce9e385e09005e25a3a1d564b672bd1299b3956637526623 (by decide +kernel))) (s 139 (k 5 8 13 0xe586b91cfa1c01a1c9338699dae510d9265ba0da2f0992a5fc1f998c72679bcd48e677a6a5ce9d2aa42b19f94de27e7a90beb215431af730373471af962bf13d704ee486c3e1ee58e6523fa6834e99734ca302fbeea9e8ca1fac0c542f75a1fde35d2d1bfa959c6bd70b31b5629e522fac9706d70bb7993249f7dcab7c1c861a5de4657c9cabeda2eded44bf59465916c36d08ac2e5605aa5fb5b53536180f960f4b420f15c2d1f6b0580f4eab (by decide +kernel)) (k 5 7 11 0x5ab0d23cf0b8c34c980d131461b359974bf514c1bca475e78c5332715ee4a84ee7c227856d913e8647a50bc73431ac7365df86322c72a5cebb56e40689b48511c4bd53231e8e1400edd065bedaffc53121bd3649931ce5214fbe27dc76316c29d32a6c3a1c2d9735cae6ba3c2e505c7cb0dc48a9c2e0c4764322f6b (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p72 : Impossible (0x6000100200000000200000000000000, 0x20000200802008020080230242100021084000000000000000) :=
  (s 142 (s 126 (k 5 6 11 0x103792e5f406d3a75b68f2a85f2766e0dd48fe2baf8784fb33ccb9aaf2a21fba5c65a245be4eb0a6895075f948f97997cbc59d25649e5449d7c1f138e2b (by decide +kernel)) (k 5 8 14 0xe5c409ea66a551bd778a5a95de497626ae29917a9448139bf96c0f3ec91e6bc7a97cb8448531e74b47bdf148e1e24e3ddb07853f1c2f9c468448f3cae79ce48e14391ee04e299968aeb729b97f23af3ae72a6af227f1997091d0f22ef2bde971b1ebcf15fd6497c81364d0ebfa0444d0c8bdacf3b5cb83923eab1ceda6cf7cc872d12378af578566931fc9fe5e39e7393cf976b5cfd5cff9a2ed4073cd2b5cb336a7ba24596696eb9ee03e1f2b92372e617b54aef37982bf2e5e253cfca69a4dea4501c96eb1dcf36311fd769eaf69b6689e115c96eb769ae68cc7207238d32d63deb8e7cbb5c56a3 (by decide +kernel))) (s 152 (k 5 8 14 0xf20e5f3408f3dac36d5e2376879be7ebc715f2b1457a5bbc021feb8528fcf1ab2f9adac8ba9a899ebb08d8af83d5239f6bfa7a923b0d02603cad9691c724c02735c25bbba92b13bfe90c56cd714fc665821b4eb7cf2a33251c8962cfeb29a398b3e57cf26bf30c9af9187c146639bfcbf3626e954b1f04f941aac5375a33429e7cbf5ad6ebe46a6b15c792301e2085684f475a565b53214c58e711b61f1bdeb6a6986d01c56a3449a70e47e8d96dd6e5bacb5d7147c99ac794ba764a8cd27df86e9f2ba1ed6c3 (by decide +kernel)) (s 162 (s 141 (k 5 6 10 0x386e9f726723e8ddb89f553205e04ea74329df0d05464417aac9cc6098aafe829ac5d0f29e0d9cad014c9d0e954fa3426aa234c75922d0b (by decide +kernel)) (s 135 (k 5 7 11 0xd45b9e4bb85634236d9e22df824dc1fc9f09f2ed3e780e1db36e7a983c2aeb72d7316e7f5fe4f3e55cc1c2f632bc9b9a56e965be580e1a33452be724cfa872f91fd9aa5156cb499fd74a44010b471cf5204c3ef9fab2cddfe44595fe4a7f397264c09b95f800826cb402275d04662350b1cd8e5f988d5a0e4c7f83eb92d6b (by decide +kernel)) (k 5 8 15 0x1e61d4f8c16d9c098ed1dbc7f263b5ce03f3fade7ce0341fd715eaf54d32d327a7254cdb39e4571f73155cccfeca19e3a128186e78f9e582e7261f9e70eeb6236b9ad623778d5c5311a2378e236b999eef31cdf215cd3a5b95de6d5fd645e3f7ea40bb9e174e045af2b85ebe174735b24f8f93e053a556ff7e0f9237da758691e49f0e1263cafc6658a51289cae6bebc92478a66b04c9e8ef337ab7bcb56560993026c3 (by decide +kernel)))) (s 172 (k 5 8 14 0x236cefb4cfe798e66cd13e75ae8e8dcb1a0ccd56db5f993d3a3a743e532409c5322df205ed340799b7bccf3eca3e169a2446f8f2b8a665f2df38ad11c0dca019e5d698fab61a08565b52bc679befda6dbb708b625e8d9204d475b478895135d5bed9eeea47b0d01e570b3901993d182addc6e56ead55c32604d86c374e07e2cbe681026797ae1309c1e31da05f97c7959968b0d01b0d03a1cc8d5e9c163813850b22f548e87923cd2a520c0715ae44fa0b4b9f572f43bad827c0706f8d69d73b54bc4a837351fd70b8744e8ebfb15c2f14d02e7598532db9f646fd4a0ed4c6d594ee55411e178e70abf2264998f122790a1e53d5b1034cbd5747a553e8d099a5408d31d648b42f6b (by decide +kernel)) (s 182 (k 5 8 13 0x7922b556f3de97cb6ee2111e6c354e6449ce7e35a67930aac39cc57f3996f98da40c645f568933e243f6efca4c8e6395ad47bb44e5b73bb7109ce68667b0d7a56e6c8afc6892bc76e1f17f8de90bfaff245a082b94c2695e402f42b5cbfdf731a8d12e7b114fe7389fa3d13891a31b1794d556864427437ce0d42218e508c28cb6a9cc94322f6b8529f932abe6b8931b93e50dbca2ab5995f6c1a39326b82ad322de7385b3c2f2686359246f22dcab9ccef5b9342659c27a33f2709cbd0e8b09b15fa95b9b26b3c81c92633cbd685813 (by decide +kernel)) (k 5 8 14 0x24745eb3a55c3d072ff95cb96144cc79f2d539978e94832dc3d1dd4fe314f842c548a726598fab1499f9638b953f964b6e6a384b2407e34495ec9f1bd217f5c2596b2dbadc7754b73fae12012be0c370e071c9d6c33cfdf0354879c3f96dcccb81afdc8e89572b65c2b81a399ac7235896459a7012855012e36be7a9824372cb2802f55bfcc04b1ae2bd1e24929d92729a6d4485e25924c7a3ac99c140e15ea44b51ea48e085653f44e5ff5f2996d71a17aa89795a13a1ba4cfee9aff95647dcd1c4bc4af9512d185645ed7aa49018aad324c9e6b56f55cb6b915c16bd8e7cd6864c140fb7ad3531c36e832f2b09bd5e093a7325a7cbba556d8ac07f5813 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p73 : Impossible (0x20006000100200000000010000000000000, 0x80230242100021084200000000000000) :=
  (s 106 (k 5 7 11 0x45be1eb8281761a0d3ef65e48148b6a346f9104d46693e5529f16b9de9aed50c33192b1f2aa5aaf9f120cd2bc4f9db20cf06f5c2e03483311c2857ba09ac59a58f338564a0736fa12bc481cc60ce6857257af05a0d0ac9494066df42560cc8b (by decide +kernel)) (s 99 (k 5 8 15 0x3281ea414ca5dc2b236d92ee14895752ff9a2e7342f8a8453c6fc505426a7e0db681ea46386e4c5457398afd3478bdf14b3512e1d1679aa6cb29771ac4b62c9682d773640fcb47970e6390eb4bbc2c2fd36e017e2b22321e29e70b9f06b54e1e232ae2a2b7cdf699f0bc1c67ca4703c595bf5c086bc1210b32c334580d5b6e3b5a1ff4db82597706264ca8f4ce0f1e188c8ba563cf2a7e0e2b (by decide +kernel)) (s 85 (k 5 8 13 0x6595a959a2a9fc3ebaa53ea977522531b75b93e48cfeb945928ed17d92662de9d4de07378ff4cbb96dfa32b939afa00b6a61864a94b44d791eeb53f960acaacc3fd60a64c26c8cad8e03bcd8fe17c70d0f9219e1a7334d1dcb81f0bd5aa66b99006c3e2d5285e3509f84cd9702fe0c619362a5c9f5c1c269b3ef1572f9580e866592c7799aa79cde19a58b0c94d15462f3b1da3026a354615a292d42e15c309a03550af0485c298b12cd269c0cb94c0b349f753d56d4137154b01d0e2b (by decide +kernel)) (s 141 (k 5 8 13 0x176857160cd29ad4db2a40635009a76fd33c54aa3e64b58f46e15c5991bbe60aa72c83a35025ee4c6aac7d0cd72fe21222f89e2a978503e0b08598e47225c73e1a2d0ae8a2cc1a3c648b71a8d5389e60734354b5e0018458e497f385d1659856ac29e46ef9965fbc9192a313cc7ad37a3f558ba1aa5380897e5ee8288be26db688c032a95408c2eda2dabb1c3364b2746279274e6329be48b5403450a13e2b51d2a9eaa15a172ca9cb203d1bed961f753c0a2f542f51a25b174374ead773658f0866b50012c76a1c1bf1645b33 (by decide +kernel)) (k 5 8 12 0x39afb59361b56ed4d4993639f30cfaa1feac5b530ca1e2f3278c9e8732b0ec57e5c0c73a7f205816d22c1612348b14dd76c1606564f57cb5227e1701b03202cd20e0cd64b8afebacff7f2fbe2fe4997ebc98ad464913b0ca99e44129964514f4f9514e7cb67250a6088ff07f59a829599029799273248b10bd0fac8b4c865c6294084e7440b009cdf24901fd715a66fb8a452258871bd385118d0ef341f688d3992953a680febd4af35204d0034365bef074571804e6ca6485e87d645f2ed753c9429bed322513e069cd3231894877076513c291cc139584e65fd7158271221c6f4d999b3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p74 : Impossible (0x8000006000500200000000010000000000000, 0x20080230242100021084200000000000000) :=
  (k 5 8 12 0x8a8a34f4ef2e005e7ef45c18d624db6e9d069f742f528435a2742160ed2e0c712bf3067b97afb9126435e9830678c0b9563e554b3db6951e315a0cd2b8c81f25c15f32097784e5fab37f251e0debd4932cb9e499d5e1cd4280cc46088d1ad140f838611cdf978707fb37c9b3341b7590eb28a57b33bad182d43800663b5eba0d53c020d0b22ea68a4058fda8f495b12ab9c540b0a699d0c76a1ac94c3ef5e5586d575825e94ef44bd848c2b (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p75 : Impossible (0x8000006000100200000000010000000000000, 0x20080230642100021084200000000000000) :=
  (s 99 (k 5 8 13 0x2186fe74ced3c4b1f05caa9f8be3878325e173d29c835c9a972351aa7e1f12e5054588ed3a8c53d338316e5345be0facf295c96337e9e8eb66b84d4629de903e1f964b72b8ff7d4d23d1fe5e289e87f0b3fe68b1a52c96b0c51660b7dd82964b496f9d0ba1c3c1996f9aa2ca1e834e955431ad968e5dc19833db5425c2a90662322f16ce7b46ba573f9c1895faa1e2df14694bc1b65ce1346b1262e2b (by decide +kernel)) (s 85 (s 119 (k 5 8 13 0x25ee162d2ff8897f936c7616559a9e49774bf9270f170d8db4bb2af734bf926135fb90eed2556bfa5de31ddcad19fe139e33d02b104d46970728cdf9a292ec2de14d73e099adf1cf03f892623b3c91cf887b4ff70a24d990eeee763b75364ecbae7c37657e7b9b190c67b9cb0f8cf73843b1dd6506a1dcbea6792bc0906c9e0805e1cba5dda54fc50183078bdaca7653776c1249e2d86ea48d2eec5d069b3a5ded1f387abed02da5de56081587d06f53dae2c977897d660b55b3f04664355ba828f8100bb5da13b484daa6a2ad53fdd16ff70619b9760f6977aa6a2aeef643b72c7991b0c9e3352ee0bc4a5851aa72e991b9605b93 (by decide +kernel)) (k 5 7 12 0x2a6a9ebb54f21a650b13d868f3c659bbfa67abbc90f439fab4775cfca7477d523d8c2bb48ce84cf6251de1ebec6859163b4cf43f544bb002057c9c1d932fc7c95dae799ea589779c487a1cfd58ef602bd543a164580c524714e8c2fd4897f1f1629bbf810a4876913c8b4773d25922131490d16977e4d8ed3214826ca5971a33d18562942e2b (by decide +kernel))) (s 71 (s 141 (k 5 6 8 0x13287b2593c5c09856391552f12cdf062594f54f8206f9a270e5cec50d16d3f25cd52f326278a1008ac8b (by decide +kernel)) (s 148 (k 5 6 10 0x2543a270f43a8dfbd2a4bf21268aa7be4060c86ab3f232c920a17fbd1507056307066a2322d14ce16e70243d2e1cd60980cd70a4bce0a1c8b42e2b (by decide +kernel)) (s 155 (s 81 (k 5 6 9 0x25ee120d228a64daec17ce231763bb4467fcb8ff3de64bd45f9e2ef969764348a2b1c488e8623b0c9261dddcef123d0b (by decide +kernel)) (s 73 (k 5 5 6 0x1cb55b91e67f448f8a466a990c91cd8a62999a3e5bd3 (by decide +kernel)) (s 69 (k 5 7 11 0x8a5792fc142f947770e025f93339d65cb8257a164bfa5da6d054e8de198ef60982a74173f4532222af0766aab0dd19b9726673ac92fd15f9d2ec276bb508d52a944b8eed08990cc530dccf6f9a3d29f98cee96fbd2973b053b (by decide +kernel)) (k 5 8 12 0x352bdcba11ab97a3e2b975542cab1204ee66950387c5ff2a8e49d6717e0588ee1c04c45acb93ac93309d820504e533de28a5c995623bce69b44916d3026b97422ac277cb399027bbbf8811dd2ee56d1f152b0ec9a512765dbe50c47773b42266ada3c292877633bc5c9be3105368fc9a25e75488f2377cf56ff796f4a39bcbab0ab64a5233b2d9a7f3458cdc1973d5b044219a6186f60efe6d1f9cec653b45a535ebdde2b69ff20a745a50a4488d0f063344f045b88eca71a990b76498d03c3346783b1488fe103b93d5a07bee4cca7673b1ef3 (by decide +kernel))))) (k 5 8 13 0x214591a0d4389360bb46b2373cd52965962d47c97a7966985c0ad16a5a0dbadd2c59175344ac2522e743a96c5159ae247b511bfd609121a9169582b0d86d9712c3c5603ddbe43970c9aad46e964ea48bb2fa3632623314a315f2d8ef156e15748cdc68a47e9dd2f5d2a8745a0cb221ebb044cb91a2e9fad92836db1ca229a95e0d46a9e9779ea680e4998ced559287d1c34329da9603ea66a14351664b5cacc73fad46c003a5633d3582ffbf51ab10b37da8dca6c73fac964f009589335fa354ac8b149a80d87ea7942c03e40bc0e2b9ca9f8086b33062f567e465b13 (by decide +kernel))))) (s 141 (k 5 7 10 0xa0445a47d0179a99e010b12fc6c9d46f1701f0a1b28e6f2eca27856836eb22f72e7b1c5c2fdcf5f890c550b12f72c791c190a164583c7bf7040b29ee1f888743866c9c78b8130bf723bf4205e8425a0ddca0b4dc2c4e4bf0ac85f89927159160e77153252ec578ba1b33 (by decide +kernel)) (s 148 (k 5 7 13 0x2543b2df783f168be48d1fc3cfc5a0d43d0c49a66ce4dc4f6526e23a065b2d06e0a1d0b048f4322cd325c153c2859866ce4c6cf13d5b9d9c479c9963b4ce17e37c110e6f2e995676742dc71582789f6e9e0e8716e95c049aedc44b4479bd194499964af5c668295a0cc845a2d160e529c715b33 (by decide +kernel)) (k 5 8 14 0x4503e38b8776e4c54f888f153fcf62f562b9d92dc8f82723f6194ba2f3ca7704f1367fc92e2eff28b8bb12c776ab6772655f8cb6f8d593cb6bd0cbc76324a8d4503956a312cb6bd2f28322d0bf5b2495b77f86626c65583672ee8d163bb4da8b68f11d86447f04c323bbb9da2d8651e8b70f88129669b3c928bfe66b65fd5b1956e4cd7862ff752ca7743c4e1d1f2cd4ab45b7df39672e68d2e425513f96a593351b794bcf6c17d1ee68bdcb1608243b45ac7f8f1769b493e63ae763bb45fe1d7dc8287e21adff346bb68b29d9302b (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p76 : Impossible (0x2000000006000100200000000010000000000000, 0x8020080230242100021084200000000000000) :=
  (s 47 (k 5 8 15 0x14b4711f94ee50cc80ac6689684e154e440cc32c91e699e0022ff1aa72b89ec916053126aa458a3997943dae19fed0ad38e58b559144c5d93aec46325ac7d0c4770a359546bf43474aaa75fc6628bf229dfafd1514f0b4049aae8c96b1e4b7cbf1e5365beec92a724ca033674b47c5a5b4d9951c4778c80bca77a9538648b067b5b3307153f00b335a3f2893e522feb28eddef4d5321069160bc59a80d866a04a70ca0d76a8da3a978701c56e59e4cf8a6512f950b8336f919268f54f0c46136c1e419058b7b4e53e6d1d09a97caa096f8f87837acd26709a936e94bd5338530ae1fbde90af5c7982c3c18642baa8f3060cceb (by decide +kernel)) (s 37 (s 106 (k 5 6 11 0x3499c554f850a6797a30f8b1eb8a5e986e30afc69d722ca749af58e50e0722d2b5cbd71ee958aa5c0ec3c18ad1c80d4eabe0498649be3983b8c97afbade9833 (by decide +kernel)) (s 99 (k 5 6 10 0x8b65da381ea7e292df1f0f062b40ff5363249385953f1896e364bca1541aa97a1a2f0feea5f1649dcecd54bd1d09ed7234cd1ea9c1d1c1823 (by decide +kernel)) (k 5 8 13 0x5adf1a55dce29d0b0b7df4639befc28684c728723d923cd18af17f8d97cf4116d8fdd6b53a51cdb2e93f267935a1ab3f212629dc98d523982ae87207a50ac8ddf36dbc4dd3c3a1ed70cd57c0240fc5c5feea594ef1728e42ae87234a7f63dca615d651b814120dcae1598d5499b2df714d8fc49c70721bc76265be6e0a9c9431780cd9e295f4749a6311edced94cf8a47a194eca6f12f85cd3d2977e007b285743427b5b3304152126446a25c8859cad070747167d71993f9203e51266bc445a56190cdf3dcb8f94988deeb7a78aa7e4d17208817000c11045c5b0ca6a9cb3e72241aedc552f0e038adcb (by decide +kernel)))) (s 27 (s 106 (k 5 6 9 0x85c5d1865558f2373ee5540bd5318530acf2b9918e406958aa0d318aa548c060d06b502690ac59c21793073230095833 (by decide +kernel)) (s 99 (k 5 6 10 0x42e714f0d889453c3fafd6dbb2b140d52fc2e4732a6c936729531e6c9f2363254e54fc7f93632c1de9f5fad1ca989305239ad0d26dcee15098336b (by decide +kernel)) (k 5 8 15 0xb5bc716e14068b848f1e30d8bfc78be0ced911d012653d510a4594f71509d0f6b8670a8b4cf73bbc98fceb99f29c2b93fc933c54ac5e1c10aec724c2ee45b85d1e197ef33d012763bfca9f9449fde492a6d4d46bd0869961348b689d04362bc763bf512ed4cd98e5ab8b723e15522bbc522d8a992c77a3c5b9d8a53bdc85e137801684e87b5b33e5e562c041d52951cde9d465a4c21c6794b9f56d62ac7f252fc003838cdfbf950bb0f6be563de9916f9459f7f2a564340f4761a2b022cd40f158285ee725dab6f759e68316f4ec7608923ba5e0b0c3374f4da9a24521fb6bfcbd3c2dcb (by decide +kernel)))) (s 17 (s 106 (k 5 7 10 0x5674e4dd32292e6e768431ea9771552f74a585172f5c52f4c371856795591800be190f592e250e0322d2b5cbd71eeb9048b4ac14520361e0c97ef86ef7a629864000ad2b851c916d5833 (by decide +kernel)) (s 99 (k 5 7 11 0x5985ce893a29761be59afe4e4fd54fe08b8feb61b97c90915364b24d99248ec9a19531e74be7c57e64b3632b129ca9f8fd697cb367a897288feb2a093e5c552f861c48926aa5e4839b9db2a13a1c8f6b (by decide +kernel)) (s 71 (k 5 8 13 0x1934a97aac564bfdd148b76386370314b08ab67f9dcf9c49917285e47fd7b912eaa45a57a943857c115a3345d9a8b47ccdb37bac68e85c2b71aac57e2a391296f4cf37b996f56336c70a02f3a2c76d4b67f9fa9ca57c9ea127a98ad1990d5aff479eade9b13058f5cb1e90d3af5cfef466437146ea3819e56bfd3a7cb22358ade990d92298a64d8fc6370314c55b3ecc1de99b3c4a4db9d83192178295830a763355207fade80c577ceb267c4917c4c153fed22cb9a248feaf6b (by decide +kernel)) (k 5 8 14 0x10b0a53a094b2bd2690d52f2353e1429856089779e005e0d7a2250647b2479a0d8bfc68d8fdd699353127895039e2e408bc4dce29d891ce46ef98e789e27168b702f8743dae1982a755a2c40f2afc7d9d173b72e4d4f45a8b5499e6e76e4a2c869d3414ef14c7ea4c2dce53d5b2fd872655d0d16e2619a2d31fea98fdc99564aabe71250c0b3192dc7ab266c93cfd32479c0c92cb1595364c978b1780cd98a5085783326950118d52948b516e46ef9d2f13c5c51ad9970e87b5b33 (by decide +kernel))))) (k 5 8 14 0x6529f9a488c1a42f12d1d2c7702a1a13d48338cbd1011ec91e68362ff1825e867f3e2f8a1a2df388c49c648f4498c7253fc591a53b14c7615a13a1ed70cdd30be5ba7cfc592d163d37295f9db6d0d0688c49a3c41b40e05436194f61847d4c676b0ac8b75b07f39121d3297e001c56e5e268e578285769ace935498fcd44be166372643494b8d4c2819b24abb29571e7e099bd62aa5ee94fd533853e4ae5e9ea5430dc6179e55646aae006178ad7ac7245a56b97ae3dc52958a40ec3c191754e4417ba5eb82d127e3252e3573cb9c2b263d60cceb (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p77 : Impossible (0x800000000006000100200000000010000000000000, 0x2008020080230242100021084200000000000000) :=
  (s 47 (s 76 (k 5 6 9 0x32396ac36c562b534cb6aa2c32d5ca4b58b8ac96f9c36d0ccb1ac52c9f18a91e4764f8e198a4cf62a25a1619551666a31ad3e2dcd7ab6f24db0c72779571c9dfb5b5663 (by decide +kernel)) (k 5 8 13 0x12bd973d19e1dd243d62efbee599ba6a9865ebb0fcd570508352cccb72f94cfb0c37da468866ce549af422f6bc2e8ba5302b235c99ec6b9938320bbdaf56705dbe0be186d0a6ac59aa5ef95e3b2cadf362e54cf6522f2b907505aa7948b01c7157aecb5cccbc1ae7410dd3a80ad949323f1ae486d978af1e5345a37aa729f9d09931d2197bc4b29aa76a29d37ffa5ca674c864c42fcb1485e8344bb9fa0dca684e2cb9dad462f1e639b9c0719a23fca5118d1344e982eb21b5ebc1a16c33c99e0be5a997186b9227a62582caa4d11db2a379bc4e9e53a2e56560f7ad09d0d4b (by decide +kernel))) (s 37 (s 106 (k 5 6 10 0x3225eabc9112e19f3d462cc330719b018f1c83791b8d328deeb7a683526aa8337ad549b387ae45a564a675549a6390002b0588ebbd12b34c801836194d821c98dab (by decide +kernel)) (s 99 (k 5 6 7 0xb69adaeb26a761a994ce0d3355c4b519531cf91d785c3ce646a4c946faaf6b8ca5e652b15813 (by decide +kernel)) (s 85 (k 5 7 11 0x20d4c8032d06a0d02ea22b0adf3b7bd00ba0df1b29268a51896999201733c920311a25f8b31d2a17dbf542adfef5c09eaa1751e24ce43b05a59dbdb354d4f4c09b8d24d814794f72236976f5d168938daa3f1d0ed38467b124341bc7857b912c8b (by decide +kernel)) (k 5 8 13 0x54f73d1e7e39717ef5f069d3a2fc96b8a7c7564924a3305a95fe413a715953a5550ac09a3e711be781c5fd932cd6fbb87a6a37ced9f3c0e2fec9964af4d999b3a50af89da6a9c3cab4552f4785e590025a968b47fe6b2159d31485e0a5431f5789e3d1f590aeab7c986ad5347f2f741403866296cb67c9dd51c4b30c953b6da1986dbc5a4d82c2b667b582603224c88d58b9a901024c8859ba5122dd28b5b39ce28e3e2de992f1f19ca124974a6a74c4844034acd4bb88353003448809c5b0cd48e0c6d2bf460c8cc60e1c8b044b054690cd82332e3287a670e038adcb (by decide +kernel))))) (s 27 (k 5 8 15 0x5a477f47dab26ab73d1056f934d0c954e23b19d25c6b7cc83ae1b44f0da63b8182c53b4e3eca44ea46430dbd78a5abed742f5323ce61350f09bc309b2334d1d8fa2f099ed2ee228e444b6bbc1d960f15cabd3f1d2ee542b8e68b0c8668e35f2b1ef5829d65ce69c17890a15124ea4ebb406e59a419b28231bb4f9278573657a65cdd247ad71dfba686ca03a2f076b7b5fbd9e0859a0d05dac1249b36cc9f6b66649cbc6b2cbd6199075b8cf68efc6fde11c1959276aa3026f4e5ae6bbe69c1c49d6a56674cd229f27b5e1663d57a104721ba309b67652ee15d2d1614519a6d2431df9a49b60b07ed305a5a2c2bf1f971902ea97175e304f5e97caf9c2b45038173188126088850274187697afa106ed6458646f250612b17c38af8b (by decide +kernel)) (s 99 (k 5 7 11 0x19ae4e572eaccf8a74cb24b9da54fe31204d53f842ca9be4aba895a2ea813ea54d86e575fbe5afc75c19550cc48b30753a0d22ec9ed6aa2dc86a5769c15dfce65826fb9f1164b45a63b00d48cebf5b3a1f15813 (by decide +kernel)) (s 106 (k 5 6 10 0x10d551bde9a4d6ad51af12c752e0306d906663044bb011ee5eb9086e679b251908559172a2aa7918a98c520ac322dc2a2d02fe1e9c29900bb0c1691763bfcc2bd78561813f044d4c2b (by decide +kernel)) (s 85 (k 5 7 10 0xb491e8b4cf4009f289792fe34ce1e67552272c8699e1687948da25dcff1c93866aaab63d502e6780e2318353549a9f432ad26a4d53c3317b968cf5592c99a68ccc067cb92615fe64b9e426b1ed5c17b94ac4b (by decide +kernel)) (k 5 8 14 0x397d648a9c2e1994d354af0f6ca9655e249b9aa5e558964be725f3c0e2f7cc507b9963361448438de99a7cf078bcc812e1e9b33366a9c3d26f2a57830f8265bbd154bc8c2b52c93478532cb56e5d2a595617c2c16d9927598c91f43c9f96170cdb3242204188dc5987c372a31b650fa025b33daf7225c8b72f4d069e78f1263922d2b850480f89866a078af46f1ea1ce8aa44cb2fb9dcc33dc95604cc7f97a3041a65c8d146b02d4bf7994d52679c2c06c4dd36de299385a305ee70986c1674e170a0bcb45a2a3cf185aa642d7552a705e2ecf2abe71e58c484378bb9de267849488370b2664364f64cb64b270b73bd3366db54805d26a8f1225c6dc9a43dcf9786e0f115604cc60e1c73c5a5e3962c8bdadcb (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p78 : Impossible (0x6000100200000000010800000000000, 0x802008020080230242100021084200000000000000) :=
  (s 177 (s 143 (k 5 7 12 0x417dac534ef982f0f944bc347326cb7de0e492a600d99259307c0d852c801ed6ccf97ef220503b0f12cc5222d13c479665be4d40715b9643454060b62b04d315896136efe479214f57995ec902e9689743d5a1424458d60a018fe046ab022ceb (by decide +kernel)) (k 5 8 12 0x7c8f76ee19616fb2ba0d63f736187b5864499eda5da1274a078a977b074d0b7ae950f1190e3365f2bda58fca10e3395c320b42b0c98c87b5d2e52cbf5fb4194396d619590d0b22fd5c6bd309a64f1e0e35ea946fc1af58e6e946fd26b96665cd871b4696b9517253fdac79c3f791c1bee4b4b9f0dac49d0f97aab689f43eb3db0765a1f5c5e54c3225e29944ba644f15b3336609ba41b47893063689ec4636864332c320487420115b96743b496fd649a1f7957ca21f2629bd7e3 (by decide +kernel))) (s 98 (k 5 7 10 0x56fbce7e9c2853562de978f220fa5c2b04b47bfc0923df925f35cd56f154e0b1acb986d8a80874246e4dd24b0be635ea98c29ae60f304733dd245a0d61c59e4f2eb70bd50a6096bc77773fdcee70b29a14f2990f725df2ba10e9d0e8b (by decide +kernel)) (k 5 8 12 0x9ad91bcbbf0fd40f44c16a76cf8f07eb2b75d176a24f01790d7a18e568ad5f2ddccb958af06f5926099391afb973064721ba3118f3bc91ef93a8ac70e8788c88f698c860b4ef8ab5119168eb2f539019ad7604bd33ad06d77f0f15a8d868b429f2ccfb3e799f14e58a8906bdcd2e1278df24721be37adf34b88fa0460b74e17a0d42c8b12f76d8772bfde471263b5bb94f4863ce57efd586e5437bd593c57a6e75b7ef2a677c1bf7952ab653d64e533a64351a2044344bb9fd2e533662893960abdcaf02d512c6bd1da752428b425647b91c668289c2cc8a5e46ef982672a3b1ea68b878a27d2b97db59807d4d6da0589635d29577acb9ed743 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p79 : Impossible (0x6000100200000000010000000000000, 0x802008020080230242100021084200800000000000) :=
  (s 177 (s 37 (s 106 (k 5 6 11 0x45ebd1ebc9b62347bdf38388d7bcc229e647f4d46d540dc68dd6f5d12f437e2a325dc98f12b068ac40cc49a24705a17e8f526931bd0136186d6e3e4875943993468b0a35c2c1604c8b (by decide +kernel)) (s 99 (k 5 6 9 0x964681fe049badf0a91191d0bfbc93e76513fef47ef42c87142a659a3df39787b59e44f04f9e4645140b25813 (by decide +kernel)) (s 85 (k 5 7 10 0x5e672c7121c98c0f15a364f122d6481ee5e812d140e0f16630261b712431cc77d182e7e27f90c3181322f17bf78a9edccfb37ba127a3c5be6edd04b4afcae432e689e1ed60b1c135599026a1721d837deb324822e7c329b25d2f4c0b02743 (by decide +kernel)) (k 5 8 14 0xe5a3fcec951aadf15074712685f5824445e8454d36e572619c411757ca25c531464f46396533e164965a3c5605813dc8973233d29064f8c46f922f7225fb22732e944f15c264257a645b333660a67236f923fab14a8da1f0c53b93381345b157ce143866cbb9026678522c66b0dbe6290bcb9e8f168b70723f7cdb227820597344f0e86ccf6b84f222466b7deebcbc51c99ee8ee70546f75f16891652a57077a72a5ec4d1649f2a371672a57f58930db276a2314c0f7910478503813a1c5b0c554f3390d5af2c5203d0f0fa933d7f40f87a1c8d76d1f0e0712c1068fe721826cc466586d565d19fecb83049408b2eb0643042b85e3c09917191044874c8822c3a174b2dfb3e752f0e038adcb (by decide +kernel))))) (s 155 (k 5 8 13 0x62e2ad7b18b74592ee3d4b37b52cd8cdf2f9754c6c592d5c9d477fac99ed30c8dee78573ae70b4acab460f1a73de46f0a7ca37a2042cc5429e0c53d7f2f578c92cdd46fdfe4d48034adcb3cb1fb991b9f56810d22d318530583cc1e78b4ac2b29ed1eb205d8f83f145be0ed3078d050ceeb9c219f2c56860e59e2e5ffb94ea3b2d266e919b8372d96c6d3a76901d1c6b3a5a6ca67cadf36541dac91cbb05cd0f068f971ccb9de4ce378a5ebb4a111f796a318eecf27c92fe7910a78b0aed2d99268b6e777b4bba8db9cd58eed725dc269566329db757879122b37274335e273c523580e8b (by decide +kernel)) (s 119 (k 5 7 11 0x15b65f1263938a02829d32ee23129f80fa982ea408036274b0766ee46983df305c8b98ac1ec7c36bdda0cd763af39c99f0580bbb6d2a6db07c937183c34bbc8e2bbd8139604ee7a1b446c0cf6b9169ddec870f31acf23c3db5ffdadeb (by decide +kernel)) (k 5 8 14 0x2d3d7de5f3b5d9722d93f4c9126a97db35e297cf84285e3912d99ed74b795a7b5cc98acdd49740374d86da25856e58e58e67100b48b3af462bc4678c80e29c3b9fa364bd20d22c19b270e6a0733c4bc5c9eb42d86d6d29de281d09a2b9cafada65c598331563c13a65b62864c16c57acb9d7b817577fb2c9908bca76b5b49b78bb4c55a8c806e4f103b37249d2f3d1c8d0533ceb69a16630270ad911a3c7897462b66643586df22b0488d8be29926f7765bfbbe4017306cb89704cbead898e7af720977c88c8d7decb4566cdcb8510e5f92678a6f58e529eba2e1e36937d6907853660cc499d7e3 (by decide +kernel))))) (s 99 (k 5 7 14 0x4c9d71c9d70268a6aa5a9e06d964be5c724a5a5603663b697eaa6ca5fadb9caa1f14d1ddbe31dc88efee76993592ca776942c86eb6550f8a77bbfe6893cd2ec9629fde7913c2297e478a153950266b2a94c521c631be4a9c78dddf36bf5529fa152eec3bf7dcec87d962f3caa1714ff9d96d92090a91caa9689f3f9115160a2753fb2c0ebc1df335266ab0747eb0cf97f953e88cbc4917c3 (by decide +kernel)) (s 106 (k 5 6 9 0x25543d7257cbd7618162b58fe1cfd0158e64f2aa5ea89745ad7b0c2990dd0a18f8331a0d6185f92c7b27870608e133fd97b4da4cf654439582ebe178b026890ca1cc9a30ac8b (by decide +kernel)) (s 85 (k 5 8 15 0x32da20a92ecb62bd86d3385c0bf53bdfa0d63da4cb96f0a55f57c1b6f2c9314e179005fa9d4dd480b2625224b90dc6d1d0bed65cd16b6dc52add217bcd6cc8e2027439265cc5528132dcb22d8a48e142902ea0c60ac722a5f81744ead9351d0c97cb89ebb2da389325a4732fc6d4ed267b499ef56fbd1cabe502d19ea40b91ee7d2f8e368a4e998c52e5cf36ffc1bb58908743c2d544f316933f901222d0b (by decide +kernel)) (s 71 (k 5 8 13 0x32586deef72c7eac573bad7ea2670b0a04f9479f5345a491dfb90b9b2deac92dddd688ec671826643248eff436da18a7abdae7297912a6fbdd3d3052247a80fe2c030c145ba2c9d8b450199645b06825f794bc8bdcba40b2531bd3041518f187d96c91fc665b53c57af77cad2388d06ddf05a4d4ad1596defef84ca1b3795b47a2f0635d660a7a986589833466295a1254b41b028747a2d149d3318aed19f234ca5f4aa7e0c0785a24952c9203a3c14acf23dd2b15862a0a8c4bc1a293114060cd0b (by decide +kernel)) (k 5 7 11 0x24da595a9455854738514a5e55e1669ba63893a697e05dd22524a3e4ab74024e8605a2a2c97e4434cb22070fcbe04b458a92f0b471245a169344ff932226a7ca4c13cc2a68e05a295785d298c3c090b6666cc10cd1f23237d5cbc314a1e0e46bef89e1d0e198a7125df851c0b6c95217648f87d0c4bc522f856ccf6b (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p80 : Impossible (0x20006000100200000000000000000000000, 0x80230242100021084210000000000000) :=
  (s 68 (s 85 (k 5 7 11 0x5aaaf8ece8b5815ea40ac4954a3edb6f9bd6b9a3ed42b92f4b85fa5b84e0528def721581633b648969cf2735ebb18a85f835eb3bd7315a8e97162e8653ba5c2fb363d6dbd4f6ba549b6321a4d63e8e37b55f3b244ba50af82872b5ebe272b5ef42e0b (by decide +kernel)) (k 5 8 21 0x12da3c2b9cd23f0639dc3d50968e2da3c4f56e5422ea6950cb8936ee55986549864a991649b9ad9227d6dfe6ca47f1456e4476ca47ff3b9df2447eac1522d8bb567364910a7f9e46f13bc23e123ff999319b2424b5745d4d0a2a81e2b1245e7364b5342f96f928f8bc4f4da2445b16e974e73862a940bc8df96899fca808b3660bc514c964e8c4b1ca8e9738b5ce6ad7ce7f3d5affcb28ba562e86936970645ed6aa65c58913c8be3952645cd6cccb36714dd69b50829ad6734abc05629ddf2f4d808df2c1888b3ad10cd1f220f12c15f99a854b30c9aa1e65864fba1e75d8deb (by decide +kernel))) (s 66 (k 5 8 17 0x899e6a45fa808acd41aac72a4fd68fa56ac1eaf82ab542bf57e5aaf0646ef98e54be0e5aaf89f2a9706ab9e7f9b1c33dae14884a336fd3145ee7066ac4e1926f72a045288a3cd2d59170ce6b5db67f5afffe7c623448372c3324f8f07eb6dc72c58370a6b5aa5965923c5a3e084bb0d9bee4983ad78f06f5fe50fb5a9dd8901cd2256e8f9685a335c837ada85e276f6bd8b31c65ea46bb56f6a019d6a9f530d47e10b6f54ebb552eeb85aacde02afb1946e95afc5198e4a3f4a67b24c1992fa745df3a54da4986745aa6ce15bcd5a8a638a58b066291c926026198c29a0dfcd2936e96f9946fa40d6a6b962a4bc1b33 (by decide +kernel)) (s 74 (s 116 (k 5 5 9 0x45e91825485724cd414af4647369ae444934e688f312 (by decide +kernel)) (s 125 (k 5 6 11 0x14a6a352a6a9cd80225fd659b1c9156aa379a65769a73ac8f34661b4af82c3e06ede7414c12276480f0724d726a45c73 (by decide +kernel)) (s 80 (k 5 8 14 0x2914e34bc329d90e94d31cc52c78db435274b3cdbe1ba8d360ed9e70dad99bd493f26b992e3c14e5ec3129a74b1cc5a3a335216679c19bedef524d699cd20fd7e25b2cd9bedfca39fb62d649f396d19c54a18d66a2464446b15bd79db29b0c14b33dbd12bc73f6ca3ad60d1c6b5513bd779be5c2e934a3683582e687fdf12bed9822599eff6ea95e25e179cd268acf714fd66c15d583b0b0d8ac05a7b5b33456b648d7a3 (by decide +kernel)) (k 5 7 12 0xe552f249586f244eeabb36c7c2384535d73fce2743466ab671a9586f2bb4d39e3c422a18e452c3a0a4e399ccd2a72cad6c91ad169d68910295605d934b0c2b45a25b33e503d1bf285293a566e7524f738a67b952a6231b1faad3321ba69bc0dfacb3630195623b1cd50acf765fad9264f9628d98e54b94db1d56d6ccc68724475ff349a6b74b58d0e538c0eb427a3 (by decide +kernel))))) (k 5 8 12 0x190bdd207a37c1a4d9231f2b54e56efc02986ef43bb957a0cf012dea8eef09fae081a3341a837ebb0eef14a9728ec9362dd325ea9d28f749261b6668b4af31406b96785eacb78e22d1266f85ba519817458676bd9f01a90eeb2cb8b1e35ed329d9a833ac81e8e39f9530098267b4d8b0be574c73aced7c2c0b5add493b44ef4119daecd966b445db1b3769c16ea3ca02906fa462d19a939563c99b5d9267e4ddcd01ae59aedaae8ce8ba9ad7f5795e2c2b927ebe2cf41e6c913b99e22e39853 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p81 : Impossible (0x8000006000120200000000000000000000000, 0x20080230242100021084210000000000000) :=
  (k 5 6 10 0x1a595998240317352485312d9687888dcb79ae376bdbec01af8d57850d94008d6b7c895a6c60debbcd9c10add5060f19abd6088ceb (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p82 : Impossible (0x8000006000100200000000000000000000000, 0x20080230262100021084210000000000000) :=
  (s 125 (k 5 8 11 0x59b53e76bd7e75981b1ce4b64951123cdb3e4fcdd4ea28f992d03c97630533cd776e171592639caa8d86605fa9f186a83bde99a70196337d5cb8aec7e307b3f9c3c87a72be332c4b2db24344912d06f9e0a65fae1e2bf5f51ac9225926463bbb7d9e4cf8a3cc972beb83f512f0b7ebe7d2c832cd62bb7d946fd7d46bf512d9365ff2678969992f070315b38a8d6a7fe5fb9f249566b8d6b58241365e43d361833adeb25a09b26fb601f353ca8e6f2eeb876676b75bd3349a6b68b39a6ca6dde86b1590cb283486834e996512acf46a58ed6a8a01a0c8b (by decide +kernel)) (s 89 (k 5 7 11 0xec9def4a95afd933fbd26db6f1cee36c4860878d96189311aaee6ef6e97e6f3446459a5d2016b3a0bcd64ef5ba78ea933f8a46434062355b2e0bd04645f13d5a272214993d5a272201dab9436de162e86b17afdb9efcfd6d92d4c73f302cd2b4334eb51857a3 (by decide +kernel)) (s 53 (s 119 (k 5 7 12 0x66f46f439a8d3d28e56afa5d9a64b8b0d697ea0d325f4690e9cc165cc6b1cdf93750af63d60e43a56c1635a2d162aa2d161d319be3a2d88476b995b079771ac736bcc9215d46c3753d8fd4f385f19d99e3260dcf45bbb5cbb49270be51bddb030499319d94d21da6da5fc1635964bb8dfea64c1bd6acf178eb50b9e518c82b6fb1aeeb (by decide +kernel)) (k 5 8 13 0xfca9f6bace837a9451669da490a6a9ee58d6e9a5f3f8aabe1dad0dc8f90db9db96ea3545dd42e4abc4e69e58a45374e5993c48688ec734ad1cd45a2a943da4c9916acee8064bd03c46ad22e544b52c1bbc153d8dcf06cf74b58275e2ed79210d72c6b0af46834486443407158890132fd62b626e929a6402c366ae91266a65b135ac86f16e6c37b912e64c4c6b9512f146cc86826cf804bcb9c997eb15bd78ad100e4c7f0cb005a0debc26eaab7da6c56bf55b5fc5319d90e1ac01d7e3 (by decide +kernel))) (s 41 (s 119 (k 5 7 12 0xc70f88b7cee5346f19b9cecbb61b21a9635933c786ef48ddd6599af2d20b452dd65bc90737e4fe6825199a8b38e3acb79553d198e6ed924666490ae378cdd5b2cf06534d4b9f0d59b978ade35ab40999cae2b96acf472b57cd0d28395e2d8b (by decide +kernel)) (k 5 8 13 0x116029657bc476cf12145ce0f849334c0de145c9704b98967b46f3db277e6c954b5602c68b53275c039625e2b4779d77ac882ba52286946762912ce62924897b344e442433b71a7dedbb10967356777d19fd87e97398cf69739ad3a552fcb72c10559822795305f3c79ca98e2a3aca699e73e488b4c77ab4bbb958e96409319ddac277bf3c592359f3b48964991e7321bc5857a3841215fd69963f2f101faab7214c8a1d6a7955bcef7a6ab5475e7f1093e4d282d16a5b2c8f2d12ea67bc2cbd72258323c19978be7aa40b164bb3336619c245a25e3e791cd925b97eaf5c57e3 (by decide +kernel))) (s 185 (s 29 (k 5 8 13 0x303a49959742983ef28362c924919db24476bd439162919c0926eebd18a66bd281ef3e59bcd55e6e8b05fee1b68bd9b241272ce9cd752cd305f27570304d31da0e1ea14b56c590fb34aa5fd26deae090d068b50f6992606c6f19d9a60bd18568a93260ba5fcab2786c973ed74603faed54f8f00115a0fc6cae7fada2d06ddee7cd795b1f5a3334cab165df172d134d2efea8b82c32ca3378f81b348de49b72d72b5c968972c917a3a2d0743 (by decide +kernel)) (s 17 (k 5 8 13 0x86b576262486b576260ed99b25d6c5e83122b321b75e32dd183b517ac1db33ecab321b759d3bca1d8ba5b389192208959964efbaf46b9beee790fcc74d75c90fc9739ea5c103ab68bc448f474d72c590e5656fb9f312cef670503d2c5624f4615b26d203b4d57e73a3daf24467f7e2a7c77b98e19bc005f3464568321a03d62b82d16d1fea658973e2bb1bac93d783f1b64d355c1b1b2dd68cd168c6bbf1245ba1b63c1b9e836ef79a43440b139cd69ca857b4daec88177840cf605a352c97a99c2e3699fcd303467ab600a70b92669b1ea518cf60c59d1743 (by decide +kernel)) (k 5 8 14 0x522313893ac1db33358bd0e245670dd68bae047076ccfb2acdf68f2eb3a62983eeba5dd06c58290d8bc8688c895998d007575e8c87b35c87b4bb121fcd373d4b82a5038a54f29ab4136eb72ce98cd62c87691a844b39d9d9224f46158280c1ccdc92aceeb156b73f6bead3a21fe14b3c6a819da6cdc14cf062b566142cd46e1dcf5da05fa8d7ae0dcf1cd56f46d31e31233f1caa26a1b58887895a7e1cb4db0cb3f278c775e639b25a4b7f9e9e12eec58649389b2fe735a6c9818527c8ccdf256b90f4a361673858bc1d8cdf3d57d8bc9b96a37792cf541b64c939dbc4e735a70e662dabcf465b57bf8e8b666c966e6df11afd72f7acd69703f5b27c6825449b96acf146f2ef899fdd69be16e5dd743 (by decide +kernel)))) (k 5 7 11 0x2f28b6d4c77e7a8e16286fb9d2162d59c309d314b1775e244f3daf5f6504811f976bd54b5602b263a084b7aa522c2b21e248f47b3713d56ef22f119f99fc4e256b75d2f96e5dabf2bfec9e4a09074da9d2435cf5a153aeab60321b654615e8c736bff3ed7aa7c62b4194db3f0f7263a082f9194d53ec3fc4bcda007e3 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p83 : Impossible (0x2000000006000100200000000000000000000000, 0x8020080230242100021084210000000000000) :=
  (s 101 (k 5 6 11 0x3a42f34ae6e77c43be28f9b0c55bdea86a725aa7c56a863ce127415c92b59af2bd0c8c70ccd783d7e3 (by decide +kernel)) (s 89 (k 5 6 13 0x222ac595c36b26482bbf3b0bc29be564c2f057af89a8e158f8563f6bc1b1b789a8c8bc5c5151e6735555daec9857a3 (by decide +kernel)) (s 53 (k 5 7 14 0x5a44f0ce320eb89ee68fe1c5c8b2dad932f9dd8625a30aed70f6b6af4cc8f9e4d7ae6425ae4d3070ae8fe1218bf1e28b066ed3921f745a15cd32059b16633512a5867b7e4d65ce607a0dc8c65ce8b5ca8c43678cf225b96e95e3f2480f8586e435cbf1ad75b68f93883c98c1bd743 (by decide +kernel)) (s 173 (k 5 7 12 0x53d45521ba669069c26d7e6cb0d89461596d5555126c598dd714da059aa240ac6b5bd28cf6d12e4a98281ea31274325a25c1315e28670b6aa51fc2e33606cce6b456b357ae243ac32196e72c5350f4f955617ab62c49c24cb867caf5d79ca545198dea1264331b4a25cc8a9bd7e3 (by decide +kernel)) (s 41 (k 5 8 14 0x29b4eb5ec93a6091eec006aa458566aaab59a9d74ae5aa8add7204912895ad92bb6c396b425bc26e9902588cee1ce7c451b14e2b9f1599315039d615e8ff23370b639667378e56b1c9d6eb40f25aa38674b44ea08619dc9d3d30c893651e2ed12c76da7d8b8adcbf182e1014248ea7fcbd732f19f321a39fc90d463cd1695786fe762cc78e383c55bcab5586e6cda0db9cc86d821a96ebe775b0ff9eab78e733cade558d6d571207aaf9d1268e6e48434da0582ad77ae24658afc624e5c39dc36bf2c10c0fb4897a385b3b1743 (by decide +kernel)) (k 5 8 13 0x6d1e28dce20424c4f46b91bca5cf6b111f162ea35abd190ec2b0ca879a7514f4cd4cbf1e2e2ef35262ac55f3bd2938e78aa419daed53e48a6e1c1fa14dc1896f09c073ed225f1bd85e5bbf00b21dd2b171e78c2e868d9f8bb2f5e20425a349bb7a823f17bd26edea08b21e225fc2e519cfc56b15039d7a30ac3201b280fbc2c5a8d92f4c160fc065f8f153aaf8c93e71c9f39260a2d0bceb1e6695a5c91e8b45a15b166365c58b33aad9f0e6ab5b179214dd2f8792dcbec905a62aed12f46a5ce5406f56be4d12e263ccc6950d9e3a2e8623b (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p84 : Impossible (0x800000000006000100200000000000000000000000, 0x2008020080230242100021084210000000000000) :=
  (s 101 (k 5 5 7 0xd7cf4172dcc54ef7ab3ae4e82b853be82d6a3 (by decide +kernel)) (s 125 (k 5 7 15 0x66b94161d13e30b54c37c4d931ac13793bde9993641845825e91414ba34dd416c91acb2f432448b5af699a576c900a2e499f33ce82a0f38533fd970da614e44995e7642ac110444355da7ad860a670fa012f4f1996d97bfab41aa9797dac8b12d548918137ce4912ed4bbbd6691222e0b95f38906d2ef677afcb1498d8b (by decide +kernel)) (s 89 (k 5 6 10 0x1499fecb8a76f8e0670b0dabcd1b26558af5ec9059af148ced2fde0b0da3dc158bf2d46ab779161582a9deb (by decide +kernel)) (s 53 (k 5 7 13 0x179c5cfe19264634278af5ec91acb3c324c8cd2d7829460581b1fe5bac83ae542bc56a3a5baa3d33243ee243596786458563354bdabd70532cf9de5ebea4cb12ef267c541eb9e1217394c86f5e4354615f9683449d7f16c5f8d5304142dcc74a99c024a991bd7b7a646f7bd4743 (by decide +kernel)) (s 173 (k 5 7 10 0x1d378854484360e437abd18654709bbe8f1a49bc322c2bafebd08fcb67c8cb3e60aca55e799a64b8b206678960a67c541eb95c97319a15f964378b62fc629a3d8e2b25c2bce6d646d78a8c5990ddcd1e5591f0b62cc6ea57ba966ccf203695ef4a312429514e6a5dea9efdad5412bdf6bbcd8aa2768af7a5192d338933a74590d50699283c9691de8c7b5b1743 (by decide +kernel)) (s 185 (s 29 (k 5 7 14 0x51d260ed5829bafb335d16c176b83e29af4324d305e17ec90d19f8ae9352cd305cd3e2d3f666bfad1ee0b0d4b82518a8911615eed6cd2eb57a6647cc78cb87d4a9667897e3148e644d732756018e2df26a9c48436688e3ce4998d72b95c966f69aad2ddad576af36ab0376baadd1743 (by decide +kernel)) (k 5 8 13 0x4580932a3239aebfb07f1317a3b304098ae2f4e43d9ae0b1d4b8251da772c76252645857791e1245be1096c983c86f16c5f8d556bd2ddacb3fb9dc97362c86b7781bb5d1743448bb335d16c17838a6b5583f898bdc89fa3bcc815ebc064346bd382cd7d5b51e76ac352e0947eb5eb888b0af76c1f4b8341a24e2fc78cd7ad62f19ac58b33d91de91215de8c752d73b933cf443a2c554b90d92788b762f1519a54b9161598d7355f25ab9dad960fe2da6c5b270f3cc290d49c2d904493a2e8623b (by decide +kernel))) (k 5 7 10 0x29a57ae544f53cb6b0b24a896032489ee5e8ef3d98a1af4fd91552e0a6bf67cb518ade44b22c2b95e2057ae647ce54cf1e60bd932c4bf1d6d2399e7a5522c4e24861555ba2d722dfb2679e886b916fd933cf443a2c2a6b2da891c79f9663 (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p85 : Impossible (0x6000100200000000000000000000000, 0x802008020080230242100021084210000000000000) :=
  (s 177 (s 143 (k 5 8 14 0x44a7343847bcacad9363fc32b5097e5f67b343019d0935495e245dc6fe10244acb0bbe0900334c809a031075b0cd7e9f3e5d2fe7066b23bdb88576913fcb1dddbee13270501ce629a13ae09cfd709f2f0b7885e8929ff976fb28ddedecc9fe82f1db824796e5c0cf379ccfb33525e7cbc2ccb1c89e59f3a03495335019b709a27ed6cccd548148942f2dcb21a3caa13c86dcf40ecce8635c5789a575a07a1e0f96560b15c1e13351cb96395ac568090d734f2f0ca37829ac570bc1600399346957ba92061952fb5a0c8b (by decide +kernel)) (s 131 (k 5 7 11 0x3512a3ce5e6b1fd7f167489c3d97fa8dbf595d0de9ee682d7f9a5454f92ade9588d990e158feac49bad12114bd5478096f95d4da3d0829b0d048f344b9ef425833903fd654a1e0d12b5faa4665de4d7eb0cfd191534c907f196747f04489e276666cd86f28f33baa4e9ad335e3c1f970e03fac92472a6e5d2aa4ab90cd444537ae2b (by decide +kernel)) (k 5 8 12 0x1692ab4897d7865f23cdb98e47720d62616fb2992713676ad8fe5b793bec7c4c3daef2c7b562c49e2c29d33da24e940f61bb7d7fdb874d0b7af06f24e9ebc5325868588c868358a690a0c8506593ca6398efc59421c2c2833298677215864c643dae13954b94b2fd5ae447797dadb337bd047427b4abe56bcd46d2dd4165590d0b22dc68325b8d44ad6f4c96826ab326db6196273832a30cb2f5e28b5d86953957bca7fb58f3f556ff791c968f36b12743 (by decide +kernel)))) (s 98 (k 5 8 13 0x2f327beee78de0a396ac59c3e7cad3a91059e44b0ac0ef6aa41d41635973a51c937c72d5c521d091994d923244b5049f1aaf9c4a8635aac1c5b8a4abb563360ec3318cdb561f2997230a7f94621eb9e9aabe7f57635cd0c6b2cf0f1b516616635ac5334299af8945a8561b9acc7b913c890b4f0a67f14578f298a5555b8a6eb72f7383f66eac318a557c788b7c231ae48b12679e8c63bbb9dd29163e355b38b7dce1663ca62983d02164319af4cbc7da50f15e8d1225f8f8532cd315f8e96e88b0af5486b70bbb50eef7225a325a4711ff8ee7e1b54fe1576887b9c4897a3ca6abe109d0e8b (by decide +kernel)) (s 119 (k 5 8 13 0x376d2e57fbc8e24f76bd75ae4b5b9cabd773ca7e431e78b5b7c75b70ff5e0de037f6796b17a5ff8c02d386486fc1a75f07f5d93548162e1ee96be49aad791bd6dce36fde548535b2eacfaca99cdd68fcaff7e0d2a755becdaffb34bb29fb27299d321a8ed2a04899538de53fd5121b152b58254f538d794cab355024c4d8c0bc1a079772ac491c868166cdcb14bbc1da86b12f478e8c785ae29fbadb9db9f0cd9414472f309a55ebffa4f132455d9619e0db1b3302cd38b852ced6b371664bd9601f691dddcfd5394db239fd22132e625fa84dc2ea744e17e1e0ed225aa6a6a97237af5253f81a0435031469138351e532af6b (by decide +kernel)) (s 91 (k 5 6 12 0x56381f8866d1ea924dcdf8354f0bd0999fe5bbed39665caf65bbb9715ee6d34bbadb1b64be8c49f8f143c8fbb449e37adf2f9a5d91f408c12bc96f50d69c2be5a47d187ea60b42c8b (by decide +kernel)) (k 5 8 12 0x12a17df77485f64daf2ee791bdcf16173870b87fac853817ea2dcf37dcb9c1783c1a434ce430512e17c245e8d7689729fa1066d5329f8e8b51b152a652a24c17c61582b5c4bcac9723be54f2ad466349b27551acf2f96e667825d5e99d6f953e2bc1bd6aa493535c2f7ce2b504321abcd188c79c2a1597ebc8fc76f0da75c57250f11a0d0bd726390b22edfb141e5a8933190e576f9cfd6e9b52e6148a52ed54b82d7fc29c17ab5f25588c72b5352a64c8bd1a2579abd60a03359be0e54d4e665beb8890ae6781cf309b8a14ebb5e66b3a61b7a9e99d6836bbf878ad46c3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p86 : Impossible (0x2001100300000000000000000000000, 0x84230242000000000000000000000000) :=
  (s 109 (k 5 7 14 0xccf28896e641a153d48326839aa61ccbe16ad3cf42cea3539a9f1d00ad1546e158c46136f2e322c97dbd9c2bcf41e9e2241a654f8769138d6a9cdd388f52a7f1d8e86977eaf015aaf9ce6b9d2846a5bad45fad479c97eb977ea0da0cfc057b35c59ce69110b8312b11f0d067350faaa048e3f392f9f32e7a564a1cc1823c672e353a676f5035d0e4b (by decide +kernel)) (s 103 (s 110 (k 5 8 13 0x2509b97a5386079ad51a6a3dd125441b9673477e51b2f1a1172ce1f22b1cf71e268bab7f4b97c241b0167ccca6f2500d0b994dd665341be5e8306bb463aeb53bdb339a63b41fb359b6dcfbca659aaa772a20dc66b526fb1c6a53cac69c3b1aad12e35f927dc6bb8d46b9f45fdba8dfbd3844a2e2cdf267fb1f8cfe39e951b8d072b50fede171c96959adb0d519e24afdaca68b3080bd32df0733cadf6e5606190db657721a43fb6373f4ed73946725873 (by decide +kernel)) (s 118 (k 5 7 12 0x5a75beafa5cbdb33ef2c15a45d06e329aa5c24ddd67ecaeee5ea5a374c8162a2b53bc35db85a9f8e52c494bb73a685d071d8d56fb21f63f34c951f365cf794a9e81870df371a570b4199e6ca52059295e05e196917e66a39ced2894b9f098685873 (by decide +kernel)) (k 5 8 12 0x6ac5cc967dedbdb658170b6bbef5d4655c76eed9a22d53b9a240e795cadb2a3b9ca3a1dcc982d7392d8e338dd2b1a769c255bedcb807b8df6f63a266352fcdb8787396795953e1e245be246720d8e6a1abbcaaa5339b2c8e617635dbf5f129dc882cd2bc10b6768d7febb538ca68ce9628739a8169ccd66b91352c66b9c0f25a5a7972b0fab34e64b879538cf6d42de9d8cc6b732b16d17967b3c5a9dc88e395bedd6854d2be1a0cd40fb1a545541acd1cee3359b6ccfbe66c9090763f495096b57b241a566b79be0dc639d4bcfbca506e7d502d4b41b87424c8e748ba8e768cfd42167dd56b372a6e30e6c3 (by decide +kernel)))) (s 88 (k 5 8 12 0xf369f3da40b7ae72f7a51cea5cabad02e55e9cacb779af3659ad1e99530e67b7a8c699e7dae5e826473ea47ae39a6458f4c0b149d7ea41a05a9e990e635b0e146ef34f2f48371a8d7bd28e7e533f8178b979ed61d1c6b52d329903fc78b432531aa405bd61ce4bc57283e4a379db8dc3bb5ccf304f95ef8e605a164340f239ad03d0ba38d665ce7d90ce507b2c6a329ae03bfaff74a55093fdff6a330e6e00bb4a379ca1fd9d8fc729618accd8bd25cfb155fcbe59aed46632dca9b032e87836cf88d755fc65bad3cbd811603 (by decide +kernel)) (s 85 (k 5 8 13 0x734a812182d4cb0ca81c6ee5e8f161ba77cee85c47ef340fa342ed3c7f4a0fd325b9f55987dfd283520e30c2690b24cb1f1787a342b1a8d56c7763ded2ae1cc16b9cab92a0f87c92541c2e71270b0c06cb495af44f2f078253a4c978bd19467fb59cfd6b9b8c09c3ea7dfd569873c5f4ad3abe1a8c2bc51c97741a6402f878acdd088b9f794fd7253a797a97aa1cd86e3554082889b9ea6fa4af5262340b52d3365f03e72d587392c768a91ec8a9ca652a7b0e4b32c54550bbb39c997d7896da8781644cd6c941603a1e64abd4dcbf972f2573e81936efd454f865b496cfcbd4b0e30c968d7a084bb5b29df865ddc657396180c8b (by decide +kernel)) (s 79 (s 90 (k 5 7 12 0x41b4bf3cab3ebcbe68636fbca7c50f667971c2ddaf0b5c7e73cd0de994f7dba51c193d4d90f0c834ca9de418935cb4ea345a6f6dd4e7ede72e7d37b4d8fdb89cdc6aa54fc6831da7941c37981b7cf6f85dad4a7e32a6659e47895ecf36e6b468491e7c995bede59a50cff19539db1cc2a2f4b79229f5272cf93b5ecbebf268bcb0a9fb36ca73966ba8d29e5603 (by decide +kernel)) (k 5 8 13 0x45948d103f3d5b4c1720eab7526b5f59a3325a5dde91ba1197b3757488ce96c2acd3baad33fce80a9c3948ccf31ccb9acd53f85af27ca53bf9d07acc06bb4f29dd075b50f95b2b7cef5a1233e59efebb4e16181665aadaafcb74573d12e78c7c19a3d9a54c1f92d18df8d076b6589495a83f3b67ce55e866580fd9ced42eedc73aedf19de5d96ccfbbe5a8fbcb24bd5639cd539ed61a326b8abb3b667df66bb712efd72cc07ab467530bba8d019cd2a0e5f8944e15346a3b4e30a989b4f99140d299d6daefe2dcef63b6aa1b2c6e69cfc643d9c946dcf0af3bd68371e2a734f0b7334de72add39b8fc7b35c3d6135af73c2e1af02d867994f73ce8cdc14d700474c87aadf59090fdc7e775a05a7392c56a7793c0f32d4b (by decide +kernel))) (k 5 5 7 0x2924a95ca76bb876e05e2a15259bcb00743e54cf9dce95831eb (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p87 : Impossible (0x2000520300000000000000000000000, 0x84231242000000000000000000000000) :=
  (s 123 (k 5 7 10 0x4a89d1964b21cf861354b0f23653a02d2e70f37aadcb250e1292f3315714cc571320c9a73c48aa537a7c302d06b00e6039ae74ad0e734cbda70f4ac940f0e7c311f6dd4af381badfe8c959a0d6ef8a24c862a3c1220c54bbf8c3c5799e0c9446d972ce17ccf8663 (by decide +kernel)) (s 103 (k 5 7 13 0x19546a568b1dd07558fb7653ee8b6307570b0e261cdbe71fe6cf0b2a70a334cf0a39bf268bccc1fc2f93d272952735b2a2f1f0b94817cc0e6f4d150eab58ba8d724e6e3e06106ca4d6a73e181624e16c62d9e5267b675ccd5387373345766ea47ce77aa5e78aadce126e095563b855ef67ae7a333de2f0bda85c18e33db35b299394a171ce5363a97451388aa37a6c3 (by decide +kernel)) (k 5 8 12 0xf1af463e2d931d0f32d06b6da6ee725fbf01992a1741c34541558b8238c359a87d0d4afd407c534518c6cde9d8d47897af2932d56bd7d49960cc971ba0e1a292d4621f2902de9ea586a3742f920599763f1d8d164df637e9e824df699fde9ab74683409b0f171746ab414b98101332ca6ed73ef65cc7af33716d9d77bc92db330da733daabd36188d63c248b84dd1f833dcedb24662a0599763ecf31ebbedb1ed734667fc4a9702287a6c3c192dad1638b2d852d56382ce17ccf8663 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p88 : Impossible (0x202000500300000000000000000000000, 0x84231262000000000000000000000000) :=
  (s 103 (k 5 7 9 0x65afd09b2e9402d5636f501789450e78b832afc6e2539e2a93043be2f0f59b97a384da439b9fd52f01a0d73f46fd6939e1cf87e3348a8162b89a6ee3e198ef215d56f1f120376e79ebd47d6ab7529cd0695833 (by decide +kernel)) (s 95 (k 5 8 15 0x1d92cfe2ead01c37c6396534281b698f4be78bace6b65a547aeb5f54cf11e96ab3199281735c27890921993766ab513d7b13d511cacc6e0454f4613d94af731d8adb7f5467534cb62729bed2454de804c46de796f5f24539c60b429c33d1aaddc6a85331d83a5f46bcd5662cca6eb3c2f4b6da4956e04235a9a4cc77cdc798370b15b294b5e94f1459ded639730a705a26cf9be5264daf3225b29481d86c4c57fbfaed32a7291e58d71bd31ac16834cca6953fbe12f4d96e89ae6e65c0d44c0db211cbcf48c4f53d795361e0c16a57b3d82ad94d33f5af4dc7eb5ce0365ba330be6705c3 (by decide +kernel)) (k 5 8 13 0x60daef4dd384715d54e76b4a9e8c566fb2a6e4bfe5b8bf99a43c660ce5566dcfd947f76c1bf6ba73248de0385b1068dfb4ecb65f5c6f49c2c07ea3fac98dfd6e7e9cc6b4acb2b5e6b8eedfd56ba5fc5a0d4e7d6e355beb55692707b4d39a0dc6293b741bf5b8cd682c5fa6953d19a81d4765817e375a7355bc9d068f5373fde73340fcdc875b792e741e8d3c90ce6f57c3ecf1e4a68e6fde8301b97934802e8d97c69dec69cd73f86e335b0ddcf3586ee790f473302f4b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p89 : Impossible (0x800002000500300000000000000000000000, 0x284231262000000000000000000000000) :=
  (s 111 (s 66 (k 5 6 11 0x93b93255366ab65f2489cd65b676b5ff4e68c9d6428723919de77bdb04ccf7190af296ae398a6390a76ce321799eeb982d9ad2d2699ef32332d86fb49bf20068500db2aa15f0daaab (by decide +kernel)) (k 5 8 16 0x4a82d82ca92ac32544e93821a7ee034c649b3d414d9499685e335e68aa785197e88b92993aa32e66f9e6f8dcd698e0b25e3d08c0d6acea685755b05a9335a49c67d963aacf7aa9acb98af1d29c61582de6eadd4867f23da6db997f016ab733da739dbd36fbf125769964ed422e70a846664926fa10fbbe4c771596ace1549eaeb3ce7aa647424a1e2aeb79998ca9aa8aa1644d799249223b7ca1199964c8acf589cf19ced63cd02993d2f79ca5a8cb8df796856234736ceb98e74b8e6c779dc735cccf779d2d863933fd9efb5870daaab0563ca57ba1665d13848ad55968a45d85528dced9b1b635c61598c55abf12649be42a9c1e49d605723b48f072ab5c2573580db1b635c615a530cd6c28575580cab (by decide +kernel))) (s 114 (k 5 7 11 0x3e4a8d68121c26f0f16176e5ce478a5de4e559ed39a05a1c598566aadc1549ca50e9dce6fd605a2a10122a1f87630af18af1e133dfe98f231545614cc54e98285e9cd07a5be4fb9e66fb2e130af70a2e6f902e13a7e1f6096d721a6694dabe66334d74bca409d83dba5ef367813bcef2c633bce699b3857270779bedde6ce159cc936d91612d027355cd8663 (by decide +kernel)) (s 123 (s 124 (k 5 5 8 0x42556f214bdd38833a75b53b8ed9beb9b0e1aad6d9bcc62ae3539a0dab (by decide +kernel)) (k 5 8 12 0xabaaadf54d98b772bea99f99aaa574ceb9eab29b142acf305abeba67aa475044dc9e6d1cf7299f2542ad33727aa15dc9ccd56bbff4744ad96bbe0b133a58d62e6cf146305114154b6a667f5a7341c2d0e7a467f9de1a6743569a27ef62f09a675cf920ac4e9bb2ad3726ca1c4e6e384b5e8775bd5c331ae7d59be9bd7331f3332709d785abc5c9b4edc068a74beebf791f584d3270d42e60bb9d305bf5e66d99d679979439d7bcef0ab9844ec62379bde4ebaa913b198d79c8d0a59cd36782e46f0e46d9f1d54a70592a56559a7862a13322ad83cc365c167092b5ff5cd617accf6d779a632f6cf73a1734571a273b9d725fae8984d6daccea87b47fb4cd438cab20e81f8cc521ce32bef204c59856c3 (by decide +kernel))) (s 126 (s 96 (k 5 7 12 0x8c977ea8c9f3b2aa71bd792d5ee55b8d43aad15e9567cecba6a1cf96555a8ec78a95cb8084dce7a5c0944ec6b37aa15615e254fb39a42bb9b2909b443a65419d9ed7e590f6c53ab24de7305b2962755db21e1d394953ae65b6c94709553e6e3489d566325ee012f7d6565480fb1a1466ffb4af52cc779ccccde14b3dcc0979b8dd66e3b192a5623 (by decide +kernel)) (s 141 (k 5 7 12 0x564194deb36320ea6d6a7c9aa72a5ddc7cd2eee2899edbe551668998ef171529966cbb6d039f371928d655e7386af2ab182bb72eee136e10f85592851fba90598330acb69d7a2f8bd4c66e270e49b507b6ab2af171274fd2edeabb198ff6a777db8d5667b9da63babd802e16c919d2ea178439da0595623 (by decide +kernel)) (s 51 (k 5 8 13 0x4be9cefa5cc7513954e1566924f96d5ef14ce6392eefdeab31f8d76e74858a7c3419196669cc460b6b22cbed84d71db40bd132a8c8b3ce7e98a272ab0bc2684dde65449fe4acdbddaadbe663f94ef2c6937d6d13160ceeb365eb3d5c824de73849d0f6913aacc71b7924b4bb993336ccdb6d9d0f89326bce14eba1f101a9311d8eeb20abdd56a1752734ca142ae64cc669c4d8e6af367326bdc47e35ce14162cd6215009c2cd77932615d73 (by decide +kernel)) (k 5 8 12 0x3cd81a44c0b99eb223852eee3e6926a27434ab8549a031661588da1b3588da278a0dc5985e4b496926ea8c6e37e82f1039c2f87f1bfdbecda17e9331d8ec46d9f29c6735fe873c5c73dcc16904205b2f1998d798e46692de1c830d825cc72391c8e6d1367fe784e0b20e8cd0a734eb3d434d8cc6a344086b60f9498c0e0b7ab0ac46d9ec4e3307e0b15906257050a7078566a23a66599e16679ac5182a71e674ed9d73 (by decide +kernel))))) (k 5 7 13 0x2c68df080e52bde0b92e71acaf9da05d673bd67a9d80acc759eaf596e7234af95ae30bb1a508c76f571cd37fac36f1c95ab9a67cc56bca996d1db3ddc87c1eec65aba67c9d53e644dc63378e0b56ca1b7eb256ae99952cbc51b8e60bc2ff55dd22695cd7aae709a95bcd6bce9f64d9aed7227011e7aa95fd68384d779492d9f5ce524b4deb9cd6d5d56a3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p90 : Impossible (0x2000500300000000000000000000000, 0x800284231262000000000000000000000000) :=
  (s 73 (s 103 (k 5 8 12 0x91b4cb3a512be443771f85a7933ad238e3367544b50f4bf173be52be184d10fdc6df6b9c3894f56cee70e556d4cf367b2ca56854ccdb333cf1cc29385a74ebf59d337a68a57c7133838c620c31b5d669b9137da05b7b5742c87ab1c448158d568337671922329934e6c385f4c2917bad906e1310a44ebf61439abb489871cfe38481fc62635e70b4ce45ce6871cf0a56cb6d770b4bbf1c2036a68bfdcaf02b4f0ca7b6773e3cccc679baef89ac074cf4b (by decide +kernel)) (s 95 (k 5 8 12 0xaccedb3eb3a6ef5e66e3fcaf84e27c73f8093f04b1b0f571b928178a87e2a1f05fd9b53ecf67336ab40b59d337af2b82f715e8902b1b0ed6def71716f7655d861996ece52cab5dc7292ae4b64c9629b5394b711205d9f053341b7b4f992dc1ed761b67b2ccbf1ced439640e44f92ddf5bf37821e64a3cf1e6d2239f1dbc89ccfd2c35e62a7922397ec877c0fcdce9ff3ecf9c07b33c81dcb6a683506e0f36eb7e16771d8d43ed20d72113e66cacbeb99b666cbe4e76c16b31e74cf4b (by decide +kernel)) (k 5 7 12 0x22b2b2b53f26cb2149d26926b04f69b876e05b2f5f64ca6dd0b2dae7c52a78b14da9e2a2f0e99d8ed6dcd49a3cf68fb52b6a76b5db8166acb14e4ac665b2a266f1e00c6bbadd0fd7c8d2eed487e000876307982a072cef001ccec644e66bb703ed6ef00a098a4a59ff675655d8fc6cb0b78fe4c73fc9d273359406acd9682a2f0fc67940036a6ca39fd27973ca1d59d3372f4b (by decide +kernel)))) (s 66 (s 157 (k 5 8 13 0x2c83751a95d8e15c26463c5af5cd6e3384861916ca2a57856964a03586d9c619645aaf011e2d5541d64cb31913a5b795660ddb207c678615e28e506b35c7125387a5a0d0da95f89d9ca5466b74b31b2ced8c88ed79de559a2a9311cd63982fb972d06e918eb3cdc0b8564c6231cb642b86e3773f4cc70b07f32464599345bda0dc0b35a8ad795709aae0cd56c730ad4eb3472d5f131bee5c694d5fa3a12fdf35a0eab4b2c916ab63b85ee37d38cc72e3d2d1446a36cf22d860394d77e3ee6bbb57378ed73a520ebbbf4550be6b7a6ab1ce2852bc0394ae1e97334c197e3 (by decide +kernel)) (s 164 (k 5 7 12 0x9b58ecb5c8d48053d77678ac00998cb335d8ef422d06bf7d2651182b1c54cb22d76aedfe675db2d9bedfb33191326eb9c94f9aed73fd3874b05aafec32fc6837d2c3027833e2ede447ae13488c311fa58f8b6ab22d0b2ce9e44e35f241f24c9426d9718603 (by decide +kernel)) (k 5 8 15 0x1aaa7ebebb994f354c6e74b3285befc4459b39dba791193bc99c0b9976192f1c2faadb2db529a9fc0a992831aab04ae2b2322ecb2cf9e142cb26b5b323538ed539160344b0ecb85d3e148b02f3b74f6adacc9b138452c3550bdce88162aeddaafb8ef42f7e7ab3b4cb4a6639ac966f45d2ccbc6793531910842e5335d8e17aad4da17b8d2b35ba7914de81c6b0f9980ce9be7c03c5dfbbed6a03a8fc05719f02324b1c14c98ad9e0394e3742c8b4e6ab1b54fa4fcc2f1c817e21581b3433f4afb649b24cb3155198c92035cb8f26b01bf7d930c16d8e33b82c7332645913 (by decide +kernel)))) (s 59 (s 157 (s 95 (k 5 6 9 0x336eb7cdaa373e2bb095af51d96ab67f6feb54bb3c7905d8d1eee0975b966c129feb773a13ece294ff5bb8e6b0afb383 (by decide +kernel)) (s 110 (k 5 7 12 0x8aec06ebdc098e8917d5b394daaee74bc460cdb36dc55abd582e271955b55ca997b068aee6b218568ad5e351c26b8c158ab6c6b387b33591f99aaf12c68a7d55849166d56d57e29ac86158ad9fd75b88c89fad712f84b57e3d2dc6fde3c71b1decf3dbacd3c89b0ea88b (by decide +kernel)) (k 5 8 13 0x2a6d84bde92992eb6f9f4f419e6bf372cfa78ad9f36f33d3c46035811722e9689f93b932754c08bb2c728a0ce527c618855563b6ca4b2271913872c6a57bafc678bb1c64b815cd72993d2fc5ab94ca4f9d7766b7a7e3519e42685fabe3d2d06e39499633b6d2e325e98ec1d841e964a23f23d973711a2497f601ba242b10673596766a57c486935cb7a78906afc6a302e33535dba0d5264b8cc2b1c9978d6692e375185f8b83d2c548bc1fcc5542e1591723 (by decide +kernel)))) (k 5 8 14 0x2114a0b1ae731bd3f5252506615b1d96b92adb4f13766996381331a0d0dac3119647263159191765fad77d1b268054ce8a8aa5872598ad568ae1698297745c68ae7d633301addc4112d39515318a646a5ff33a60ba7c223224262a6755b078d0f7bede7257592ce39ecd12206644f7699fd39a36cb02e4d906bc5b55240482469788162736dba539635f264665f8ed24733ceddbc46c70da7463d549696236cf6391603 (by decide +kernel))) (k 5 7 11 0x148f32f08291e64d1992c9f5371b80d93dc6034acf3a7a1e524a4b5db622d7d2c8aabe1fafae978d54dbfd2a9524b0192e9e4464dab352029f2fa5e520713af3e66a348f324a48f018573b71b8a63b85644d860a4405098ccb (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p91 : Impossible (0x2002100300000000000000000000000, 0x84231642000000000000000000000000) :=
  (s 110 (s 120 (k 5 7 12 0x1c8975af19d0223257d91894cd3a385cd67ceb24a57ca68b9894a508f19e8e06e9ecf31b2c71cd6a371b8125658631024ca998d4769379f3d4cde7dc06885a6e3b5ae35b80d0e765d564b4dcaf5db37e1639738e55698d6ba5624e4b (by decide +kernel)) (s 123 (k 5 7 10 0xeae7d371ce0e4ad7c121c9b8fd6d8dfbf93676adc63b53843688e3eb6a4ad06635ceb7f0aaeb279c2d1669009392de6f9e162faddaad308562ccf2c5f0b6a6594ab1a1cd155b82eb372d56a72c69b6162e74c67c943a730af468a1cbc857a7a488ec6b1784e9b9624ecb (by decide +kernel)) (k 5 8 13 0x16d11a3798f9287aaa4eb76a4543d50b36a7ab67f5f2ebc4afd56fc5abf2e59925bd79eed3a59ccfaccab85b223f5e6cc05d662ce99b292d52fac6263b7587cd954beb20acf9ac96ced78edd5161734ad06336b9c7aaf464b416fe4ade937864ab79f740d5d8ce6d959d96cf4382f2b518cd2ce9eb6a5f25ad30539bf7a0c8f29eac946b950264ae7ea6e7f94eac6bc615cacaea55b952ab564bae6ab56fb1a35aad0adc9b8f93ac0bf546bb2e57550f258cd2b31d65171bd91cbd3c26bb95ee4b7faa576fd73c39f8fd71ba5e6311893 (by decide +kernel)))) (s 118 (k 5 7 12 0x1ca22171bb855ad58ed5bdb2d5d372acf319f14189bcd9e697e32dd0557e8ed5e56a345f3eaa3741c34dcafd543e168ad595b8f4b45550234ccab61a470609ed698f0b1a709100342b55a57d576a73de496e7750234ce373269598d16d22325518e46b79ae7a5e63f1893 (by decide +kernel)) (s 130 (k 5 8 18 0x15b74fe4eb39ca3358f4c06e6d11ea752233e634db6e3722e94ff5b9567374fa1ba7ef3a221729a5cf56957a35da5cc2c06ea74fde603689aed50559732b6aecec35068d359ce44be8dc068b3d67d615f2831a91deea46dad5dcdf4e5685c59cb3cc957d3ef7d1b85973f49534e35cc9a579921d57e65c91ba5173b1a9467a0d58d70af5c06a873a0d31b5634ccd9e0b47dbea70abbec42a6aae34ad1795e98d06b52cf221ce8a224d2be51222a2e3d2feb45d21a64a55e2858d52c211b561ccf20c6cb668be8dc6e56a73c8334bb180dcbece5965a954dc97f8fc209cf4ba48d3d1d00ae534106857996eef4c6e936c69598f970fe5caecebb711da35faefd13967b319b2dcb8e321a54d2b6db841cc47c3 (by decide +kernel)) (s 134 (k 5 8 14 0x695ae391498e146b9148d768d7da67cc66e8444988d5190d5ae34d76a2adc5992d12eb4cc6592bf4f84245ae35cf691c4b9118e732dd133f912d391b9341a3361753d7981bdc53d52bf599164b74f8434e86eae8d467cdc7aa6346998d1aee77272bb792a8cf992fd0cd2bfc3564b75239d3d56eab96e34ecb0e73919a17a5321a17c8f333922e7323699f395a611292c4ca955a78c8cd0af4f1a4a8518c6fa722d1126e4ed68d719a45e9f28f9b8db22c79ba596469d275bc1117a779af348bcae17ce2049d97c3 (by decide +kernel)) (k 5 7 10 0x256a886d5e34f546faa2565a25eabd3ca965c7a722c69953459a42e1ee372b90e365b19de624c25aeb6c64c769de9365bab8eab21a7c21ae7b2aac72e7918d335b678e7c50cae16cf1272931fa0dc4d7371aad0eab51b8dd56abd3e10e4498d32a7c3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p92 : Impossible (0x2004180300000000000000000000000, 0x84233642000000000000000000000000) :=
  (s 111 (k 5 6 8 0x2298de677b63244a6655f643bd5e2cc17db95e2c39bf7911ce95bab9073d1f2581ab1d6b756169e1d8f2b (by decide +kernel)) (s 120 (k 5 7 10 0x4356bbcda65a78bbb7fad194dc2cf9a2f1fb375f1edc2cf2cc86ad7c4897d887cdc654f13cde96f8b1a559f785c2ec693676b964356be976369b9d1cf31ad755aed9bd17c74dcaf61b2de6fa1be3c2dd6156ba5624e4b (by decide +kernel)) (s 123 (k 5 7 11 0x3d4550ec5f93cce4b0066610e74c5598c5e59ebadd69d332ae12e75bd8bc22babff0c3a62acb55b5365b57d33167e91da45eeb106e5245ebf64b6039e33cd7f7c313afe9d35e6f35078ddbd86d4cf241df135d33c2cd681feb35e3bcadfea958335dae128970b0231893 (by decide +kernel)) (s 126 (k 5 7 13 0x9ce38ff34e7492acf6d5f2073f4930de019b4deb30a45c0bd1892d9d7365b3a54315f2adbf0b384d43a5763bc561a55a7c2b1d7333de20a85feb2c937cc3633d4d9129869a1d319acdf589cd06635060e39a2aaf33a4f32c995fcb235ce7df290156439da9cc26cd7a6afe1817b5d7f629a7c231b83c5c9b54c66ab769635cb3198dc1d56f36157b9f35a2adcaf092266b435262c19ae5c8d6b (by decide +kernel)) (k 5 7 13 0x13b7ef43bad568aa5c3859166d4d95154b87232ccd8ba4d5bd2a93accf9956cb578b3a677b4f9c3158be26dae0b3cd49ba810732da2c2a2f72dac5f136d725b3cecf527359cd627de83aad1b2cf77ce5066f37a27f5e5659e381e5984d95732c92cd789ddaeb4b2d899ac8b3fd72b94cd73cde6ab7ca9ccd7f5ad7092a20855ae824b4ac96a0aad3e24d5cbf1e8dd1b858150c39893 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p93 : Impossible (0x2004100300000000000000000000000, 0x842336c2000000000000000000000000) :=
  (s 100 (s 114 (k 5 7 12 0x791ca70883cfd23de06ade7dd69e361b0493493597e7badec4d6824ecb35e63ad97a9a6e17910f39ac26cad967ece5e6fd982c59a0c73ec3ee39162d32eeb3473834e2402633745572278b56f9ae7980da044c34bba1d398a69be2da268c89fd72a61f4aed91662952e45fbefacdc4c33d491ea4ecb6b5d96c3 (by decide +kernel)) (s 126 (k 5 8 14 0x2e688d7667ddb39555859b674e5912ed431c8dd3916b4e16987f59a73eeb461b99f5bf96c764ba75bf4946c374f359a99fc97069c48b5e90139e64ab7e27c86adfd4e1d3f2893c180d7516603629edc5883b2dd972931ad5c59ba99e5343c2c4955b1365b29d025dc2e435c9856a3b1acb42bd3e97895bcaf6dab7e002f52e5c2ba1ea72a46d9ec5cf8a31e1174ce5690dabe0b02280be532941a3d2e550f82865b752b4db22cc8b4e743746946df6f2ba319a3350bb979a72b834605d0f9579879672b7db57d7fea9a331ea6cb296f9cc1645913 (by decide +kernel)) (k 5 8 13 0x4ed8522e986f13b4e0bca25b6ecc2be11664addc2a5261f2e18e8093845bda45bc3785aaecf82c2b4b848cdaac8bf553892cf149f7255a735cf3d6633569293e557243354e6344998d9acb3b654c16f84335690b65893aaf122492d89d0dd0a735717df19b65b5a093e1a7dc48534fb9179598d14b97e6765a9223e735e25b6cd09392e79ad6ab35dd67bbae9fd5d582cd89ba9f3148916996d5a10d19a45a7322656ebcc1e2d79add6d1f945b86dd6624e52391e7a5a0feb (by decide +kernel)))) (s 88 (k 5 8 13 0xbb7a6aedd3d5bcd629cad69aed21b85f49aca5a64bca24ef26370bd2d068ce524bdb2fd58529aae4999b179ccf7c1a453555b9678906f544367bc976b5e6db0ab3dba4e1599897c1dbcdfa3390d9ef27e9644acc86912935a6b5ca486d5643452b7ea448436abb66a4d69e26f3ff5cb65987c63b699c61c41b0cd6c2f3335b2cb1c30914a926878c3c2e6299956d9a24295765df68a9d325a6cd29fa4e8c7eaf464b4a6d9c79be4aba0a1bcd22f4ce5d19e7ebed79ad26fd761bf5feb69b0d6bb5ac16f0e7859cd31aade9283d2c46e9737756198f14d6d539652506c28624ccb (by decide +kernel)) (s 85 (s 129 (k 5 7 12 0x1992a2add5bee944e68315ebeabd4b9013d5a658dc77a8b73b82c082bc623477f897262a8771b55c9313ecdcffd71bb93ecd5eece1aad1aad6eee5dcf6a02674d1756b5637d1da6ab98dd6604d9692a55cec7fe94c6fe32a66387d40b301b438b36abb9f59aaed59d359a54eb30b438d40592eec76891dc843afeb77f03fc1538263931c4c961bef59b9fc161b46fe84dcbf502ed2d485c2b4e743 (by decide +kernel)) (k 5 8 14 0x8d3a19cb34363b6588e7f9c699e4abaad76e673cd0d0665d64cf40f6fa7d22bbaffc53b2d4dc66b5c32d0e64a6394907d46b53a1a0e168430d0d399299cb6d0c89d56c331a793e6393054e15fbb2f56cae0f9d5634df2c5d387ddcf092a6cb55eae379bc79bced38dc368563dd851322f46498755876b65b8d3323186d86160bc244d79c2d4ccba1e165b5004dd5a3a0c7244e1b0c56e6cb76adb29dca9c322f2b (by decide +kernel))) (s 79 (s 136 (k 5 6 9 0xb9bc95aca6d0d4e1f326ecf3b9bf5f0c93bb3696b8c956b3e67b7e906d5ba8e6d9eab9d064dd4a2d70d863b5afaafb8d63fa5ced5db7756be599f35a57778bf64f9e37724a70c8b (by decide +kernel)) (s 73 (k 5 7 13 0x164cfab608c50d96d3f0833821e477f6b4cee4fb9f321357f25ced78c6b4ccc41d33756648d9673b457f5ff79b5fbaf1e433156a6833a65906fb5e59635816699e85a7c089e97199ad3fc2d73e52dec917d188d96e3dcc654dd586ade3fd3a6b3967c2ab31a63599cb24b1a70b15d286dcf2a350b1fed02ef2cfb34b629a532a7335817709b2cc57d9a0ccb (by decide +kernel)) (s 143 (k 5 8 12 0x16755064a13546fb3d571a0ec6b843f0aad864ad79ad6aec343b2d57a5b0d4a15709b7dd87b73ef29ead066592a1e8e59338d35da8784c62a95d050ccbd52ef550b5e94c26c3ace59da632846adc63b5cf54b5a8e126c156ae4be3418a8af0c6955e97bccb30b4b8e584c96d5435584df992b5e94f550f54134b2a4c942b619e4cff2b486e34788454ea8698aeaa0cd6ab3e4c51499967ccb315d8e4b7559ba0ccb25b5434faba264ad79f75da7de6be4a375da6cfa6ad07547b6c68538e96d1ccf3520dd503ababb7b2bedb33aad86f3668db8abf055298ad37ead0755a5bedebd56bb7fa3e6bb4a9ba99fca9558d31dabb4a9a2df709ac3f6e8332cab (by decide +kernel)) (k 5 8 12 0x96f9f09d35f9a5354dba9fc66d3ce978e63ccf319a1e079af31da4753e370224f8d49eab0e5538f722c2b3e64a47aa85fe229f24d996610bcc333d2fabd54aface52efabace59faca4cf40939cf1c13962edf5b66dcf5467a4a3f670db753a5f7dcf235d189467b852ff2e8aacdcb1dabdf587dd4ed5b8ca6b9c970b6bb56b0996d665e5f88373a563b4fbcdf543b4ebb5e834543d56963484cb318ed95a8aac72dc6534cfbee54d174f326083f674ccab (by decide +kernel))))) (k 5 5 9 0x62da77904d46325b4312f8abb56f318d375622d71aed5bddd47b816b33c9882f4b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p94 : Impossible (0x2008100300000000000000000000000, 0x84237642000000000000000000000000) :=
  (s 136 (k 5 7 12 0x15698910bb59edb3f4b62ea36164e552ce799a8127bbd3afaad4b9cb24b65936cb2e72ad6b2cb9d1b66b79f3464eeba4bcdb3275271930158b3c4b2ab74e8554f07a9bca17406bcdae2cb0e6352d862348b852978499701ac306631d24d55badaa5db3dcb6d93132a4d6c06b79a449bf93f42eeab5ff8a756036ab61c8c571ba9e97ad4248b8311285d8c47c3 (by decide +kernel)) (s 143 (k 5 8 12 0x1e6ef06bc2db73ee391bf981661c9acf6c2469f5fa34580cef2cdd48a9aa93754f1a69931d56c3bce3719afcc96d1069996991af34cb6caee4a67b4cc736182d6efdb5cb318df7992d772aeeb4ab8d3e38e6d95de383933db0e898d66b54f55a352b4c6bccb3d7a8d53c6b30a4d8e2a6732f06eb5daaf1a6656be656bdb3a9ac5e5995f99fa0e679c0d22603779f0e6b75167084d9605ab7f0c26cbf4cb9fa61365fa56b80d3ead66d92de6356ae6f0c2b55a669caad870975aa4ce82b8b58e43e4b1d0bec8d32e72961d599723ccd268854f8f7929aa355a447e657aae3773873b4b9d2f5ae1cd60a57d24afb6f5cd326b8ce39aad252ad6b51b99f66eab54999ed8623 (by decide +kernel)) (k 5 8 12 0x1191055c6bf1cb23c6565b675ccc6a9473051e696c3e51eec0cb94d5ee791495573a962363fa4792732ef2e72ae27949654779c1de6cf50232c82d73957aa118d3d9b0b599adf236180d22e3c8552ef4e4e65d332ae15e6a9d0bb8d94477b5c4a6ab85c1baf3246f911b0fd364c24e65964b20360f9182829134211b0cd4564665b534781a88e15922f42c6f3391b0d06de5872732e998b3 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p95 : Impossible (0x2040100300000000000000000000000, 0x8423f642000000000000000000000000) :=
  (s 100 (s 99 (k 5 7 12 0x1b2d90a1ced3956f750ad49a6568a31882e99957cb0b41d60b0659680d3e915f98e5ad863bd49a63c15b556bf70a6636d23bb82c19b5349b078374dae4f9419ece131d33166734f21dfae6734a3e49bc5a3c2d0f2639b41bf7acda3e0efc9a4fd41bf9d59f29e497f63b85ee6a4d568af8a3a738cbb71531d0226bcd958f1992da99ac115e697ee0ccd4c74cf0b (by decide +kernel)) (s 119 (k 5 7 14 0x189c4e0c6886967f99bac2d41baff14bc1eb87b5349ba3edbcc5bc99b962b89226b37ef63a13f4fdec7c1ba937402378fa5fd2a4c46913298cd41ab5fd361cd321a6ce16893d3e95e6a461e8e17561c96058aba956240acf2047986e2dc55496b922350bcd3360b302f078bccc868563463 (by decide +kernel)) (k 5 8 13 0x2ed2e2cd2efc355ab584d5a2ae11278a45ce82aedc785589009fae1f65f39a3cdb3b4fd53bb2b6769b91cdd1d9605ea4af59a24c2bf1a6d76365d944d1d9eebf5fa9b20cd87db558d9da6e5acd99aeddc8f2edc737e4d56d3088c7d267b7538cd3967ab302c55db9ad22fbb71e156b3613a312615e9679820ada1f74cc1e14ebec75f6146d293dc5874ea6ab74aeeb85c1e35d5bae1f07850d78ecb21bd7a670e5ccd56f02f9996daeeb422e39162d7d32ef09b25bdd43b7b39243475dd6844de805a0d19a3370eb5d7ec26c5394b1722553ead8663 (by decide +kernel)))) (s 88 (k 5 7 10 0xb982f5b548e59cddaec16fb18cd9dbcb0587384a4d61eadd1ac1c9a96b9f5a187302d06b9c74eeb85a3311ba729ab78728f858168590d1e79d76e112d2081ca929dc0b127431af128348b8178ab7d8c26a92d4274e53449d53e67db7d2747a5a7ca3651daade2526c1339f4f452d06c3a1a578b054545ba96b585e2d5741b424e8663 (by decide +kernel)) (s 85 (k 5 7 10 0x22a28f106736dba539fd953ec725c32cf6e45fd2877666309b2dcabd2426cb341da40a4ba1d6d4a021531e2f8b6e8e6f17499cde1e7567337ce5c650e0167999aa5c1e635e6736b25ce16b918f1b28700b6a743c2e5295e7f553d2ff56198cf6b774055c47a84dad13b565d25a8f2addcbd9b85240585273a1893 (by decide +kernel)) (s 79 (s 101 (k 5 8 13 0x9a9c39b437a46eb92af24b97e7ea8cd0bf57a1a63b42b1e6d6b57bcdea12ae8c2e7ab447e378aba56631595a4980854ebe2f8e878be77ad07e9e533dc7129f9ea8cf1305cd6c7362e05a17c924dd97ac6994ddae7de1ebd8708108d3a7e2869463f67e91a1e74bb310f2463d9b3b469c37dd29246333dfa7cf27a33a1a87b6f73529d598d92c0b52ee7a343c98cf267b2d957cc8105315b3e328ce502d0becef71a645d03f97c66392d6b (by decide +kernel)) (s 73 (k 5 8 13 0x39de3c2c5785a67a22533672b713bb4d8365186752c57db8afb752f87c9f3a2df7b4b3119f0f52f434dd7479d08c72cc73bc731ca67a66f9a398d1a532a69b447a8ce385dc96cd256bb68e49fe5b0c55cf97cf369d75cf56c3f678b716926da91bcedd3deb4bb3276f73e582cc6a5dcdb4cb324ff2d87dc6fb0f9a55f34cb0f868394a1e66d1752e16c2df35ae76a3702439ed22fe7060d329a35af3117f960fb1ded3dbb654b95ab598d7994d1aff2df3b5ac289fcd967edc561a273b77b8f259a96d4e4b (by decide +kernel)) (k 5 8 12 0x172608b92df19a50e6287edc06f108bf8ebd4b152ae793ca933cc1683e1a2fa9474f39cd072b50f2504e56a1ccf2cfd9e664fc593f4b8649818d4b1db0a54c54a6e372e5f3f6fb379895cf3d5a9683a6655c2a572ae2bede56fb7e19f794f5683bce2984a7995ac969ad41f0e330943e973b52bc2847ccc6736872cf798ed29aa5c028fc4a5aee160f92aeacf326149fb78cab21c6e0467527c33e6791566e87d2c54abaed11f8ed666c3549a0cc7d5d131db99153195345b0edf7bcb0fd9a2598a4ebd4b41957a3 (by decide +kernel)))) (k 5 8 13 0x1151bacd02ed235c540bd2ed204876c81e85d0ed3420f063d7db4f30dd59e2dadbe433ae32d126ecca3a8c7ced3ccdf718d94dd2f65b2a6b7dadb3d8127609431524ec1286a58ac13afe5f1ad70598f574fa1e919a3de6b06ef5ae456bdefcd0b99b3b58bb97a78ad7ac56c177bd998ad93dc82b4f15af5bf31a7ca25f95f389bdfd0e09a13d9fa459c22dc2bb9a03449b2d8ef67933b4ed7f5daec34b15af5fb3f5a6dcb82cc1980dd390dc25c933da72961fa7d285d0d6b86cf49ba7b3c97763f5cfb78e413c64279a1eccf38ccf24de39d3355be74e7894dbb5c999130e605853 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p96 : Impossible (0x2400100300000000000000000000000, 0x8427f642000000000000000000000000) :=
  (s 129 (s 119 (k 5 6 10 0x10a6de787b4ce55d86d539504b67bd965bc96b0d99b1325b95394a33b139666a6790b7caa573dd5586a59ed6bd3be5e83 (by decide +kernel)) (s 128 (k 5 6 9 0x1d4ce4c051da05f3254d99b13b4e0f38845818e32e5e7057aeb6b9f34635ad7235c39ad34733e34556ee798d4b (by decide +kernel)) (k 5 8 14 0x501ba5c438cf6e06c155749c72aa5cf3551e270a889ea3a66c29b97b13c518fa9fb26903c438cc6db6142b9d391cf35ae55b6e77723388d2b5506e21f6db79aea4ab9dd268d6c96a9ad73cd66c261eb1074d861b63349626cb617999d30277945701c626a38502f7354615d546b450608ca98d39da95d7ed42d379ee9488d3ccb91cf0bcce152b6272cd126751396267b5ce67ec8c7e473cd6f8513a568acd72fa5b9e1799a32dd5ba5634d6986dcbd2fd51a533bc8d73a6839af32c5e54c6cf3055ada939aaded31ade3462f194e4f73dab35efc1aad31d735bca69d7aef79aefa58d35a6a4e34c981be165bc2ad35211a57e3 (by decide +kernel)))) (s 101 (k 5 8 13 0x129f4d9017196a42df6917bdb62401eb7b50133188db3a4d31837ad3207d9faa04f15a90ba1fa56fac9170e71962f63f94d2ec8b9ed22e8590d86d0cc6d9e813367a8d41817213988d15bd1618a816831798b96185ade631506f099eec16b91e96c3438edc96969f7c6ee7ead3275ecb3dbacae590f089d8d36917d2c5556b955794c530a66348bc8d6f948f126b5013b3f4f8ec663c5067ad76eb340bc6f04b1bd78831cfe759ae7f3ced3ae83eadd4fbbb73215359a5378bb9d4ac60c153ca64e99510b9a5aecb118d3 (by decide +kernel)) (s 136 (k 5 7 10 0xe531a8cd4e49d25855a68cf4b85624b794952ab296a7852bfc29fa5cf3254ca03c8def911b13855285963139e6a38513cf34b4ae86be659b17416dd43e5686f9a0c5e59a051e22216b9fcf2cc97ce83d2dab0db47aafde67baab56e324e92a568dd6cf6d516b946f3049b95b1fc2e96b53cd14aeab6a5c2a91a98a39f4ef4318ea572b56e3b9bcb55b8549bedc6b24da295a97aa1cd06c3 (by decide +kernel)) (s 73 (k 5 8 12 0x1ca8a4711c0ce9bbdf8b4079495ae82cb255a117c4699e8e333326fb4cbc29ed6270a7cd99c2c17468f1cd4b71b1de8f67a0d79ead4639b53533da0519a0f58288e99b0e92b4b5d48f6a0d3367c0d60d46315918a9d741af385a4986d298ed4d4cf205abe741a3e79eed463155be474cf4bc56618d41be4ab8a91366eb5c3a7873aeead3e4a9b6489a975b66f2da04dd4fba09bd768aa1297659d38ca111dd8278482d0262350b319533da7b6cfe384e973b65b98c89af311a795ae74f14e919b3f8e3365a59e54f319136a6d9e63b744bb1eb8576f2dd3264d808e32947cea61a7de696fb2c89e331b2de6f31a83d2e998d3 (by decide +kernel)) (k 5 8 12 0x4a54e8a2773bedc1f343b88c0b90c34cc1eb9738338cc8c16a4d6af67a560c118d38cb9de6cb046d5fa54bf5781bd4688fd227d2df69e683133ccb72a7a4d580d03cc6ab8c06a97ab639cad58d71973c8e52a1554b91311b0e32935ce1c626a7551a1165de50e7b719e0d73c1919b2f89f8e32b5dcea50fb3555aeabd58d6635048c898d394a9f4aa6ad74d32016c385b3de12b5bae97b35cfb340f5ad867973d475e0340f3044c69c8cb6f844f82a65b54bcf7b2e969f7b6f0342be952ce6b53a66cf514953c0b7591b0cc698d4596735e96cb658e7528596f37ca7c6b5929e6599e5ce614b4ac1834c474ccab (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p97 : Impossible (0x2000100300000000000000000000000, 0x8467f642000000000000000000000000) :=
  (s 126 (s 103 (k 5 7 14 0xc4a9e4b876631735bab95a96058cd3ee8b8239ea52985670e60aadcf4919b97e0c970bf84e6605a0f1a4bf3c7399b4cfef51cdc63367bd8d2e7cdf521dfaefa924d91302d0b255ee05cc15aa78ad5aec663b1a335c64bccc1a4d263318ba4d22f89319f335bda63166b5c8c95cff4a6529b6d11fd8d4e64471817db5381dd14cf6f5e9d2e600bc2f14a86b599eb34e6b70bd5a39b6fcaec7c3 (by decide +kernel)) (s 100 (k 5 7 13 0xe56f402c9da14b7fa74ba1386337d3a5d09c3fa65ccd466b8f536c3ee2c5ac66af741ba4c2b87a942f6c5bcfbfa54bade6300b3752e7895bc9996dd391725d2e2b5fba137a7c3ca6935020d20da9da117d27e9a1ae31a427c3fa605e2e1c7381c7a942e60fbb6d52e2cd6b1cbd11709a4dfb241f0eab (by decide +kernel)) (k 5 8 15 0x126c215c21796669bd6e77cd53506d9af97c224ce998c9615cf6cf12cccfba06cba8562cc0b8562faaf915a63b667cf5428bbe9cd688fedbb5fb3759cd3419ad49b9581f5fd0a297cbc9863a1a597ae596ac99c5399a95e2bb5e07e8f16ce5ab326a5bcdf481e85392618cf9a92d7e9da417d761ad950834755f0ec61366954cc62fabe99af97fa7476ccf9ea970d334f574683b1ec244e6b9932f3da24eb38b1cd54afc40bdaf46a5aaa0abce6ff703ec6856d587341a45f2b86dd3fd303d66e9eabe18d73b46a5397ad61caeecf703f1579ca4c565c6a4c59ae6aba4dd389106a537cd965605d25cac1adca02c6b7594cd33265e7b449ced2666352cb267b5207fcdd38d71ce1526acdafdcd3a1a4c8a6f4d0783 (by decide +kernel)))) (k 5 8 14 0x21af3658a583112a834f9ca44bbd29664ea8b2d5e9994f5e72247ae35f2546b8eab0fca7ae23e1e6d61be7b1db289d944f63b466ca79118fb6531dd2785d6d96c771cc169363fee27046dce86fdeca43b65b667962f49fbf85d6e738243734678be14839f782f0e39bcdb3b6d22f94d9a6e30e356a395b7b4f982998b316df05985aa8df8b83cade68b313824533e4cd2bba6cc76e2ee1bd7ecaef6a906699f072099a962b70f0b45985958bcc266230e659c5ca1ad86bb7f6f5523edbac7cb53c3f293681e4cc47c37a78b1b63692eec77aa9cc6f41b833511eadf0d4288b95fb3d5d5aedce5aa69b8ebbac42a6a5a0dca03dab14461cd06c713be252bd1af584041cc4fc312683 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p98 : Impossible (0x1002001100200020000000000000000000, 0x84230242100000000000000000000000) :=
  (k 5 8 15 0x1ad0e512e926423a5bbd0a93a5d0f0af246745ca25c37cd2c377b1146eafe513dab4db794e77912c46e325d6fe545f2f0e19ed62994a1117a19ae367c17eac334b759734db4089ab29b0d294ef69edcb6dde74f26a16e31190ec6d1fc1143e838cd9ea91ecfe913d47aaaa25be5ce59e1dd743a563c8b29ae97e6111f26a73449128096e311ed7dccd5abe691314a16a46b4bb7e0fcb6a0d66d5b9d49874a210b95af13e1689e2371c227a27ab02eeb44cb4a69b78e47bbdf20dc8eca0dd39d8d949259f27e58309af9aad36dffd36d96f8e05dd7433522c8681ee5f1499c2642ee6a25c0b21ba40ac856f96a3fcb77e397774b773a226cf12605d550c4ba4d1e39b5849f2df2e77c8177588dcb (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p99 : Impossible (0x1002000500200020000000000000000000, 0x84231242100000000000000000000000) :=
  (s 111 (k 5 7 11 0x39a39df27891079a4eb3a5acd1b1a8c708329ae10b2ce303bd8d718d3b1a142cecbaa5e4f4e9fe9dac1d80d0db55bb1e4f49c2dd3f59e16d4e174f44af3dba7e16b377b90d222664d660a15d334406ef792313faacc1633515a7ab55eaa2ef792313aca11692a0b1cdf93cce9e237bb80d21e0eeb2b48a56d5e4f498285703 (by decide +kernel)) (s 103 (k 5 8 13 0x18b87a4e1749d52e78336951d75ae068bfdd13a474c99eaa1ed5dd5296b98daae078a6099a2a2b500d2abff9d16b81e2e2c53459264cc737e4fb39ddd9897c95764f1267a1aec267a59afa439d25a9abe17e9d3e925cc1595ac87032ce91d66e964cf077abaa8ad4f0b01a4ad7d656b21c0f14c11d66e964cfc9e9301a35cc1110976bf74ac12e725c2c3982d426af59fa52bc1f149980dc641c997fbc5a95e0f8a034c64cce9c2e17b2dbe46895fa439dcd2619f07e580da4833d365c8216d9238d37e79b74bb77edbdb76b6e59375bb5094af0cfb69564344b958b4d8fe70c4e7e94034d2dc7abd79d726fcd2d21264c16a164c02eeb (by decide +kernel)) (s 95 (k 5 8 13 0x3663324c86c9ccf6044a0dc93ad58ad33dead86e05e938c98d33f9ad13b2c8699fe6b658215b2733da66443712e058e6c868376cb564349867b1da25c0bd27e4c16b5e05acf968adb18564340f7c81626c990d8db65cd10f56906502c737e4f123b9bbe2d790c0b59c6596c5702f1364fcbf5b602b766fb60986e2c10b3aa81aad24fbac1466b9993126c36d3e4b8c89981335d5c3d961be1f806b769b11a4dc28a6da6e185fe61989b278325d90d5bdaa0bb1a25c72d5f8e5cc86816334b38591321b35a2595a955f62eacc9b8f4b (by decide +kernel)) (k 5 8 13 0x3245f56cb74837e192c0f4dd634f329cda251665981de5ce5b5db817e972f35c3bac1499856d92ee135a82889e25c6a326d94efd3449e4d76f359cdf2c16f935772f69aace432e43eac0b8db092da64c0bb4911abb2db2fbf775b35b2df2c0b91a5dd6a6aab81e2e94dae720d8575ffc7d2e3c42b6a7d5f0c95abf1d66bf1c80b09b6340be3d56e5d3681eb34976432620c56d7fd8afbe2b4f99281ee5c87577ddea126caddebfa5784debd76972bf6c4e3b1de788fdec05644dd595c70404d4cb4fbb2d5a7d5993751232deae6697089f9634f4b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p100 : Impossible (0x1002000100200020000000000000000000, 0x84231642100000000000000000000000) :=
  (s 111 (s 83 (k 5 3 4 0x165c09f3984d5723 (by decide +kernel)) (s 72 (k 5 6 8 0xb235dd6af918815a562f17e66057558ba2ecb7196392b16135aa92c2ab12cc6a9d007711b53d5528cb0f558b0cb5e25966460ac711d33 (by decide +kernel)) (s 39 (k 5 8 12 0x11c14a67871173c82ae99a21dc158b30fa50a870158ba260b4a232ae066340844a5903ce1694420f035385aa78710f4a65d337576e3cc9f8664b965298787bf9a95bddb9c0f0b7563eab168997959243827851a067b9be529b57c2c46d8fe922721e256b2ce244c79dce06994ae0ab5f2f73caf0769b517180d026f745f9ca5f8f37e9c661a9e164a870ef9952c158ba4ead9d8ba274a21cf20ab05055a70d56b155e67b9bdc4bc2e061b50f55a1d97058cb538c8795f93 (by decide +kernel)) (k 5 7 10 0xa489fd3ddd68969324fe9a9e16196c8774a6b5030533f2ba4ad2a494c983122e6eb87067994392b17092b1625b56eb0712c273c8d2490ebfa492183169d17d9202a85c8c464ba364849fac949324fe9a9e16994392873d562e067b58f0532f2b1cdf93 (by decide +kernel))))) (s 114 (k 5 8 12 0x189fcf576902fd25dc32e019e0f7d3e4f079341b90df2f839198e122781e04dd748ebe5a2eadc197335b946b7b6f9396258ad86f34eda146ce4605d0cd70bd3d9a1e574b9b4874099b6633959305691d39658adda9ad1329dac148e3ce8749c205cac1528384cc737e4cd692554df2a924cc87d9a1d2708d48f95f2da490e8133c1dd270a9247cae924cfc9e9385c3e65d48935d5b738539ca6d283a1f9623 (by decide +kernel)) (s 116 (k 5 8 15 0x4da87d284c6c7aa56badf39d2a10d161ced3edc06d9633f56ea05f0f07993503c39da4688784e0f879962c4b15a95e6b8ff62995e44355bee692f4c760c19d934e26d4e58cd6fd0256b03f1ebf861584d25a05e654f40d5a9c4b55a23acd397263b384e0d566fa2e46b17c596ec45aeb5fed9af86b36cf04f5634f4b5498d8afc32eea96aec3a8775bcb5d986d4e734cb68912d83977d526694e2981743bacc6e1f94a6b1396e7cf4cd66b795cbf4ed6830e74ab4136950b1a3f34daddc2f02453645d76d9f3dd86a1e5ce864c02dd7d38a4ce6bd9b9930dcb73e66b48b2acb35bd69c6d22fb78d10745dd623 (by decide +kernel)) (s 94 (s 78 (k 5 7 10 0x18ab5d1c3be5d9b0df38aa5ea9135535ac3c1be5098aa5aa9ad61e0f1770cc368afee7a9b457633b6cb8ecbbe9ea61b5d9c33b4d108d221d381a347a241b05a07c6d93d562219ad3afdbe552d7d965902ea206b3717f47aae1314cf7859cce8b4cd6e120fc54af837cbb361c537cacd82c0e5953 (by decide +kernel)) (k 5 8 15 0x2d7febfa44d08b34a5cd47aa996bc4417c34787344ed43e7934ebc934190c56c8baca7aa8b20f15a07c852cf99ed5a68f772e629334192da542f8689ed7d288dc70b4f6c57deea32e1300b4cf5713e46c4db2881220579b475be73f678b82112ce99cd2a2162b50f6de8b21a536504f1d0bbb38271ad439a54d06435f3297ee07d571d09bb305a9b40f1165a882c26acdce607be6c984d5af649cd0659e3e0fa988d31bc7766fb66905ca6cb3094c5713f79c841c3c7c1b1331a6a5cc569710f9370605be611643acce9c884c89dd09862321b96f9c5b23ab92766bf1cb8ecc0b556adc6cb058233503eaa52235a6ca5951a285953653573f8e05d5028908ebb9a91cd5474a5b7036d442e29be4c9b0f6b (by decide +kernel))) (k 5 8 14 0xed13a3acc26e0f17c89fb98262ba536ac56d8d591dcc7383144b2cc8d29a970d5eaa55d055e25be4aba0a5ee1310f7fb54ca659db75835bfa153b4f73b693341986c461cce6adf2713bacf761a4cc0bac8ad5ac3949b6eb4d00ad1252df2236c7f1421a579ced60a216bc1d9aad1496f0e793d26596a2cb5096a9abe47595bdf3a5e083988f59b6d5beaf93856c344f7772b2ef77b1ae5b7313e730891bbf97d610d1cde5f59b58964be4d66d0ad5ae460584dd635761a3c5a6e78aed66364eb5d57c3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p101 : Impossible (0x1002001100200001000000000000000000, 0x84230242100020000000000000000000) :=
  (k 5 8 11 0x7c9b7aa6a7cbde452b46be252e56b227f572b796638c7259a189083e729aa5a654c39f2b9eafe56adf3457923d0fcb558d659e2d4b3db75f9a151ce6346faac39b0e9287be519d25c7594cd0df305a287873ee74a5783129d250fa4a06ca6439a168ce3364128cd96cb805b962943d321ca18a497e294e78a4342c5a1b9635dd6a9e531db5cbdcdaf71aa65bc3ecdae5ee6d7b8c4b85532cc36b8f8ba4f7772bad8b (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p102 : Impossible (0x1002000500200001000000000000000000, 0x84231242100020000000000000000000) :=
  (s 101 (k 5 8 14 0xb48f77b6fb3da70ae5c169f38572f0a7ce6f1edaedd2feceea4980dea01187a34af1da5cedba263b55b22398aed14ba4de3e3372d133a30af3da94f6785ad78a87c2d3ee6ced6a3730b5ecd421502c6975d8c1275ccf8ad679aa2ce33e1baf501426ab84f8e4615ae595ef1a72054b9b2c8f1ded09ae5c325a34c4695aadf4bf30f11a1eab61215a5a2d4af8c7afb287e377ce1623e180d55af58d355b85b5d56bf1569b7321f375a230b92605873 (by decide +kernel)) (s 94 (k 5 7 11 0x533599d3cc98a478c4cac7629af33a7e644664c86cbedc4e448e96cba780d22e9223426d90e11e034458cab227695ab4ea724b810d79932ec41ce570bdf739aca44f9389bc5838d3098e6cfb9cd627143538c584eabab01a8c2bf0bb1f8db305d86c0b19cd8ae079cd8af63f1da56f256163ec87311f653b9cd2ab9dd658f82f078d35322d0b (by decide +kernel)) (s 129 (k 5 7 9 0x1d3668c8f5435298c65a21525318f590cd6a77b4ef745cbab5ad1724ad16a177bd17f3c372c6b01ab5c783a21972fab0cf5e041a61cfc76b5cbda7f257fb30b5afb3aac5c168b5c7e4798d663 (by decide +kernel)) (s 150 (k 5 8 14 0xc40690d8f0cf968a344c5884e92c780db3cabde22898b109f8c66e12176b497c9e73663c3ce37e2d2d9459856895ee75bf80ed2e0af0da9998ed1efdad5ad8296236f3ecb50ac31b35a0e68d9630f970f692eeced3f9a75dc6b5ad3fa709f22be93ab6040658bb9146e3acd9c475e041a63991f8db2a72a7be922342cc76aa67852181032845b496d77c0e894b1864c623c70aab432e3254ae56b81ad96f90dbb1073f1ae7af2a2cdb6ee1351a1619f2e89ea85e6745f19e609290b35be58b309b4c09ab4ccf85c536515b1ec53ce22869f7bcd8739061b853ef09aac1b37d3784e333e69cf19650b3670961aa743d865cc0b (by decide +kernel)) (s 157 (k 5 8 14 0x45c50ac87a0463e9b9d9717e39ba94bb29e789c5e33451ed9ad45c677cca99285e6461e2f04a32e33c50bdc61cc15ef229a3202b529344c870b9ef3d94a66374ff2c69bac1f232264a07e2c26ab918568a26ce05e36980bd35df3ae7de69c6a331a7dd18635c6b7bcd5a0731a769752db358563b463f37a5723f1865c89736f5fc4c5d8c3305bab80acc655c2d05b5df400b7e98e6bbe7dd8b71829918619738e74babb8e1cd62cc544e450b692d4d00a4698a64655e20a3482659d13817a469c82afc663588afb5becd6fd57392b1763f48f7f4b170598f0b (by decide +kernel)) (k 5 7 11 0xa417c8415799ccc13c51a59cabf1f6d0cd8d72c7c882c6bd259fb0192279157337d9ad663852f447b21e8761c2b1e6b60905fb31cea5ee3873264d8839c2d0cb8e1322245d0b618b314e2806855e660be204342afc78a509d158f22d0b15b0d48985ae20b62cc785b53 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p103 : Impossible (0x1002000100200001000000000000000000, 0x84231642100020000000000000000000) :=
  (s 109 (s 98 (k 5 7 11 0x346d1fca3dfe1aad9caf318f75cfdab3a0c86cdfc7652a70b5cfda41cb3c4e8e7dd636e0d427079aee374475daeeb71f9e635f79a676aca9a071c0d4049f46ee3a686da2745dd6398259bd5c0d3af0bd5a931db071ccf7da4d7e31c8252b06723 (by decide +kernel)) (s 94 (k 5 7 11 0x13264954215113751a62e99320df61b5589c0d12a78374a0bcd7e399a95dc9c6a576ad1725add65b9f74047d170982ed4324160cc36d1f69de114170b493e39856f3f69b1de13c5a276903f56d205cd3326f399ae7c8f548b1aeb20ae5ad743 (by decide +kernel)) (k 5 8 12 0xd572ec5c73b401b4de038cf9f2d5f19e511a57cad5c2d2cd753e648b22645d36ee5e0e09227e951d0f979629f96a5a0cb2950a8a44e848e127dd055e0b76f1a4ad76d5ec5c169f3e541b5639fae1b48996686a9625e74f9cd72371c2a99a645cc8d5e16a1e8a99b8d4392daae1aa2cd171ad29c0d4bdda393ee0bca7cecb745aaf2cd0891d3301a0a55b32e3b55b36467cd4a06b5b0cf2eae38cfd00a855639e542e14e4d1f38cda1fb30648e17ebc2df1a9dd41b31dab423f1aa54f432a7e9f4d8f76857854b2de8ba6e59910394f9c49cd6037968b7a2539ad1191335a3543e5f2d061b4130b5755a67b5aa56b1a2265991079ac722c12abc36fb711d0d87c3 (by decide +kernel)))) (s 111 (s 157 (k 5 7 11 0x232d7b2df62964b44c31543e6659e241bd06bdc6c5de736cb74397354b1ed5896599ae5961baf53a9d7f4f56a4d8b91aa712e706e54d120de430c46cb48f891ecb25a243aa4532d77546f4504ecb0666b444650ec0af8c954d321b6426b5082ac4b2dbd7fd69644ca6b9e87b3eaad0e6b9e83c4b0e8b0e50eeb (by decide +kernel)) (s 164 (k 5 7 13 0xb25445ce4b8454ea9864b5cec5f2a970cd172e60ca4d17aaa3c6b09bcb558964b5922e61f9a07311a0e56ab123d961b50ee34958bb2c19c38b8af2392a53c4d779a15ea9067b58d089e8d448b9f7b274da2f34e1991c3319b3ff3b4d88669ccd6bb7fa6ca1e68430da9ccab6ca8d1ac4b42e54469d75272a5cdf355b550eeb (by decide +kernel)) (k 5 8 14 0x3a6e644513438ae73e955bab1e19eaed2eb6394219b8d2ac8ea4c56ab112385411b682dec3251290c5a345d26fb752d0e5993adec3254392a1c4b75ebc06a9391b1745d96eb30406f4b9482ee35385786d9ae3c12d4b42f334bf5057e650b13e6be6479e3992ac19a591320eb1290b875dd73bc249baae16ae871923ead0f120dd0b56866348501bdf130cc1feb439a37c4d160de950b94d0e09ca55287b206685ab35e869cc970fa592f0b639a241f93e1745dcdea520882ef2d42039913b9d96553a7a3a7a13559bc68db496c6b595644f3245c93eb446eeae3ccd160cd52e7b654eb582c3ecec86ba1d96eeb (by decide +kernel)))) (s 116 (k 5 6 10 0x2a4c3e5b669a503bc2894b18b2af0b7a6d12698f38eca3df26d43659b16b95cd70c3fcb34c39aed7bf8635eae17ecfb7e3b1617967494a6258244683 (by decide +kernel)) (s 94 (s 78 (k 5 6 10 0x49b85eaa8f83cb32c0cc9d49b96cb85c46daed5c26fccf69e5ab137ab71b1cfeae133e785636cb9f69f3d165423 (by decide +kernel)) (s 100 (k 5 5 8 0x5dae7b2d5aea7cb773c576ba2f14f2a59b68b12dc6c36ff94d96dc6c0e19f872c6b (by decide +kernel)) (s 133 (k 5 6 9 0x5973ca8b2d404d525b668a5d4dcfb4a9f6bf484d29dfa609b9610d62592dda2e4a4c69f740a4e54b99d395b024d5d26084643 (by decide +kernel)) (s 155 (k 5 7 11 0x1e76808634327ced295ca94351b1e139a7bb60bbb3466ab4a04e0e19f3ad36185d66d97a4d9709a6ca64cf996d4a01edcf054d4b49a37d823b3c1a04f0bd25c46da2fc6dcef1163135305b033e60953d8a5345030b64a49b36d131ad95382c77ae409aa342443bf77e094f1668a92e61358b72e53649a0d683 (by decide +kernel)) (k 5 8 13 0x32d25f665350f2aec358fdcf6b3cd2953025295746cbea729023137ced6e5da78e73506f9618d6cb07a52a6f9a52aec3a9d295760c4dcb65a52a76942618d779bf4e2c1d0b153ba0d1ea6d992172d331372df3b592da5a2735cc807d5350d763ba5acc1e990e75983c38c4d299ad53c0f838653ba0d0aefb8a5cd8a159a735068454c16d978fb554ef79b6cbf74a01e73498b5e94a988ec77d4cd6895dfd56f3f4cf17858ed89b965986efed94e605aa81312848ba82cc207d86d39826f3e04d96a9c4b9a72932635ef3 (by decide +kernel)))))) (s 103 (k 5 7 11 0xbda6de56bd63b458b44ad52d59668f7cb81ce8d7ea8f9ad0a9dcd717bbfb82516deec7bbe943e076fb1dbf5df3ee20c39aed1afc9d2f73d656b7ce97820e6c3b4ad7610b6d338c56b1d0a05576942eb4bb58e95c8e95522b50b15a879739670b6168d6dc75454e9295c66aeda2ce689372d76d1e1c7ad07c3 (by decide +kernel)) (k 5 8 13 0x354b6c2db6e5471baa6ce0694d4b61a8775aadd62bd5ed5b0d1254f3f66abe1eaaed8523b5ee33e679c2d8bd595b47e2f61b95049a96a92cb93049b704993f3826ab2a70b408dbc1f5449a0c39e2a9e1ca2f49c2e8986736f3391c6d13a4e1624e18d65905aa7f9ea8a996586792afe9aaf86bb5b2439a9c6c5f64f697335ae00b0cb86af468246995eb1e755a0c4b31b07b4adf57b0c1375a169369657ee6b825668d625fd9f4cd3914f162bad3c6eaa41555f0d12548a74d4bbac2dee1b7725a81baad3f1b1723 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p104 : Impossible (0x1002001100200000080000000000000000, 0x84230242100021000000000000000000) :=
  (k 5 8 12 0x13943dabd32b8b837adf2f9aacd4f888b52d26b9da8720567c5c1e3690ad4eaa87bd6f922c6b52d86b903d723592d9561be5c78332f54554617ccd427acb217a11164b7902fcef9cdb64c96e56abd5bd65922f072a43fabe08b902c4b7c8ad02c461ce57882fdc964196942ec7f92c8d615a8c96e6deaf9254fca73cad16df7dda55f6bfb34a64b07811ad2a7b7b1e0ce69b7e2fc6aad9f6e94cb217871cb2c85e35896f9f3c665981f3dcc876dd43fb74a70b7cf55f85a1c066846ce3307870d6d8cd6e01cdb3148e588f8779429c8e6f27a40a9cf9fb99b656b97b4f86594cb85185edb4b285bd6358e692e5bd224884a158d625c2dda71cdb9e5cee58e46be2d8b (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p105 : Impossible (0x1002000500200000080000000000000000, 0x84231242100021000000000000000000) :=
  (s 101 (k 5 7 11 0x85beedb52996dbee6ccf699e405639c5fc98c7323b66790af233c831a34cc76b5a367a05cba88d0b5c8d30e7b36ce95f0b138399ba3343ff295c26e16633ce9e934c723c19adc187ecd610a6b4b8f59ad3608e4982ed302c5426a93f2b6e898ed6bddae7f875d2cc057c3 (by decide +kernel)) (s 129 (k 5 6 12 0x9b668c8f4b921e8dc4f1d968d321fcd6dae4666a4f21aed3bc39a3473c87a58802f1dedf284e17c83ed41a10c09ef4da23066ca0798d73ad68b46b59b344be372e3c6666bd9e1f9663 (by decide +kernel)) (s 150 (s 73 (k 5 7 11 0x10a95fe6ed0d99e64729c9dfa459e2fb6ea9565dd783b35a6794ee3c5af559e56bba9139552e32298e7541982783b61b67b179cf365ed36fff0ecd69bac73aaf27a4cd51b8b026ff785f2e63b85927c3667c9b3f27e19bede648e6299c65ef101931ad301b1cfcb (by decide +kernel)) (s 66 (k 5 7 12 0xa40844856514d9663cc8c148be4edd4ced92277db827e3616cb6618f2e1166b36659d33d65c694b582b16a365353603303e56a5076b1717636582d99e334670c9f701ac7c8f8889a28a59b16476ce15d64784e329931b73f1a935526ea577354316e7b2ec24d9f0f130ce3cf596acc6159ae114fb953e12999f2abe5b6cb147ce93cfcb (by decide +kernel)) (s 59 (k 5 7 13 0x3cd85ca56935542b1ca9de8c764b42fb2f166ea411e535ca7372a39590a7f1a3a5d4e859cd0cd134a796234e6ad3fa68a8b65b30c799e2d6aa17987a62ecb854614d4a7230764cf28479a6f1c5c9e508c7781464355422a620d9c8d6244d974906e44dd4b22928ddb76ab7a4fe6946aacccd0b1e7f945754a17d98e71a0f4c1ef434d166f49a9792856a7f1c8f4b (by decide +kernel)) (k 5 8 11 0x6b406a966b439bf0891f3d09e27ddd54b0e266fba52cfc484fc65b6a9b2a504cd6df2cef484d0bb6e977aa5ae037cf2eff911ca4fbdf14990cd6e93c877eeac7c13752da95a97e34cb37f242dcbf9b888cbbeaa9619b397752666995278b15fcb31d27c9b3c7622e6a4883725667e90ae93e5bf3a484dc0c34a6990ce9232edc2b71b0919e5949b6c006c66cb63930deab16e3e2d153a1ecbe71e1e74b0ae93c745b2da64c365cc0dca9e54e979b70e7b90ac5f70a2342f3eeaa6dd2bf1ded53a17e514ef9d13 (by decide +kernel))))) (s 157 (k 5 8 14 0x119c5b48320bc58252ccdb334c93682071836439ece9349b27493e77cc5646a4db6833cecb74be3988cfd776ee761230ad3255c39e592c6647493552f182ccdb33b4b9cc42df3b2e7953aaf9c69983e67991a9395a7dd4eea6394b1ea731230acd691c8881546f330d6a331a68ade63f2cab8c81e6b546f17638cc171903f5528a378bb1c1666d96f8ebe7067248bdf3b26537cec43b48b62b44cf2a7e04bb85be67cc331494f8e46a4e337c14cadbefa8cf99e50716792ce97c349a630acf24bfe3cdfe58b301b4ba47f7de0132c1eca1ceb38385100cd1b4ef38cd2ec08d4c799b6668ef11b7f8d7219e70e63f2f0b (by decide +kernel)) (k 5 8 13 0x85a87e38a5e86b19a63f02dd5d54bac8303373f82644e169930cf9f3244f076eab5cf2edecb452bc1844fc9e933585a13587c3667295a665eb10ede1367c57f1e97970ab5cb36cdaa148f53ec126e56c233950be399ad0ef820b09b44c09b6d89b779cb3ccad387ef2561c734adb345fca122f5db35fa7ede527dd8f0cd76f57e9a2947d3696de2e89f9371e2ed74a71d26a56c31660b4fbf1e16997e3953a4d973378e593191315b9b65fb73cd9e1ccf22942d106783b3cf1e9365c2db3c89f93d266348bc64c0f7aadca459b2877b3fc66b58fc7f6eca1cf33619f6e6b78ec3650e783b7c82de3953dcd97298c8b345be3227e4d99b2fb74439f9785b53 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p106 : Impossible (0x1002000100200000080000000000000000, 0x84231642100021000000000000000000) :=
  (s 109 (s 98 (k 5 7 11 0x3d247a645984e7c2e10d6d4c16c3c0c58e0a16cf0599b752be326caa16615c3e5d3305a97f049aa7d1741d776e6f9fa964ecbb71f28cf3689a1305a54d038e66f9c19d495a262952709f3831c723819cd85518a489ca95731dec049b3055bf4bf1ba99d4f0be3f2f2b (by decide +kernel)) (k 5 8 13 0x392cc8c72d4cb469a8fbc0c48e379b67e6489b542caa9c8889a96831cb9e355906186ad16c7ee7cd48dce6b615cb55c2f4c0f286b52c142f2cf177241f28c623673d591754644d6b61e2a7102360f97cb2417154494b4263b65395ca982d9f95e6b6c9731daa5ba9b246953b5b3597296abee436e3b569c8b4d2d4b427e33c84e1bce6f5e35e7d211ba4fccf324f89d80afd2c485a6ccf23b60785358d019c24768b7ca51e26c83992e946cfc76b4768b7b5a39bf26cc3cd9d4988cc7c3 (by decide +kernel))) (s 111 (k 5 8 14 0x257125def33555e24bbf666aabccdb33048266aabf2708d032a4b7e091a66c6239ff27996678e678ba5744e0e0a2cd164f95a130489dceab95e0f9523a4a2906ee7b8c1d470ceeb64af7b53a504c8c6995644c26f5ee7a4e50d749703425864af0c867af5055c0ef245f2b918578915a4d26d99f3526281c6d62caf32a7baf5749aae183b9e408dd4d7ab86aba488c737e4cd654a9c9a985a2d17c25c957038dac762cad7305d17a2af076ea0bd5c355d2447e4f499aad1a956e46ac4d4c268d603511c0d99a173963992d253df2af354b2c8e6f2fe952707ca61ae7af2221197830cadfe5c2a66b1fd592a5e9981e529375aae4663 (by decide +kernel)) (s 114 (s 103 (k 5 8 13 0xc49e72bccf5e0c7da631274975e193325a6be76a66b27cae66adfd783114c624d136bf84f1ec36ebc72264cf120b95d67af0618127ab438ebc326639bf27191ee4715aecc56bac9ecbf19e586fd79cab251aef40cdd78e4cf0760a0a55f9d946bbd033a4acdbbf81eb5c3267e4f499af0ecb0856cc8e0bd241bed3ccdd3394f5f7983c1998126ea1ce3933667e96ef3915b75b6a7a6c87990c94987de14484c91bb351b4bf51b191bd96d61b65e9361b24c8663c6a4e14bc3983cb (by decide +kernel)) (k 5 8 13 0x10a2c25ab37c18ff2677ae99b0df3bd36de39e6299b0c795e6408c12d1cfb1cc72d64cd151572c5953404b503530b85ecbd645fc896d25c78f0ef2e7b2d64ecbb95f1ebd09c53f1e5679b9d0b6bf42624c6bb6ec52c25e4bc2b9f9c86f5ee749be5398afe4d97afae695b031de614afa670e17e9f2cadebc1a4dcbd66bad7659302d6691c682bf392cd0908977f15c1a4d2bc194dc484c7660411b5de7364e4bfd0e6126ab5946d4914fc6638cd33d395bd723357afcb9f69b4bd704fab15a05ccd6eecb0415addc0b9273342bc9cbb2ecae5e51f027190d9bf0764e66a113229f8c4b (by decide +kernel))) (k 5 7 13 0x1ad4a71a27aed1187304a907312c5e59b1655ca6c03c8deb9a51ae89cad5a7c371a85cc32947601865cf0e89ae6598d72af5c76596625b1795b8de3b1064c609cae3bd619838e72b310af58d7d912de68b206508d068b4a944d87855fd883840f9cad0d61cf3691f16cf14f7ae5365fb2e84c6fcf3d990756b09af7c1f16cb22bad6b4d5469ebdba0c26d9794893267d79af8783 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p107 : Impossible (0x1002100100200000004000000000000000, 0x84230242100021080000000000000000) :=
  (s 106 (k 5 7 12 0x33f5b9f2f94f3d9689d1011301b690e78196bb0b3950e60a4a3146e0f8785b5324f9f8e4b432f7913a4f8c69e3e76a36716ad643c7ced46ce256b7529dae72990e09baed331d33c5b797af92c3789cfb2fc66b295bf841379a65b4cc624c3244d3e66910d50b11d248f49826a4e7b2816036c7e3bafb2b7ba44f6385c1933 (by decide +kernel)) (s 94 (s 119 (k 5 7 12 0x18b40ff0cbb790c9bb34d596765b297761a058842cfbb2916b1f9cdde6c9fa6e79ad5572d89aae39590d57ceab64e7334c6b81aa6560e093ef45986c32a48cf162b2a6e3628079cd8a58fce690c0f6e73360feaf39b1fb1339b64433a6d94a11762e7362bc110c4683 (by decide +kernel)) (k 5 8 13 0x1e9b6f67ee649de538047b5fb8adcac876335acb670e396a92ee7348805b528c4bbcdb76282e0952e13094262791335267a5c268f6cd1ef350684e9207aad16559178db67e2471e6248584dcca1e8bc04cc47296db89b4fb1f27c69106bb2de66cfe2e9c4491376799bcfe08a35b043ccd2c571ad9367da58bca65b5a9ca5dbd8c043826198ab9a8dc3305c6b1a636d56cbe94f352d9399d2c89c0d18a2a74acacb63b9542713b2d1b3f29c172db739172f8bd649b66ac5cf9678941321cd7e3 (by decide +kernel))) (k 5 8 15 0x2b43867cac1ca6a961c63f32a790f4f237bd127c6861b2e51665ca58999549f30e6c4c97bd73478d67902a3c4b5488ccb9674a1dcf227d1e65a532a6093eee346f1ced13e1b65483837c1c13c362e927dfb34795323b2aa4a9f5665e567b4884c0c91cc78b53274e86997db34e1bd70b59cdaa5cb84302a182439d4a46502deb1ac96d87bfaf82f2ac797325acaf7d8c0b12fd3fb6f989ee74312e92dbbdae57344d295db4a9cd1c3999623e585a1c3e562f8b41c2e17b2f3994e17b2d90d858a2133cc57f4f1b729b2fcd279951e6872f32def285fe9f0e6b959516073456ef4b15cb9d2fd781d5f0d0783 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p108 : Impossible (0x1002000100600000004000000000000000, 0x84330242100021080000000000000000) :=
  (s 108 (k 5 7 11 0x3e5f219c5c261923d0f460fa1f7321e2f2dd6e734a22eb643e3d8778ed4c4d29b67062db0d7df96e35d7f2be1b13e766873626e5c0ca6d1daacfa4cb00b62ec48983e8fca43f24dfd7cae195335a47e0c50666b48f83cb3645d13679ce30571b2cc45a1683 (by decide +kernel)) (s 106 (k 5 8 15 0x169ce0cfca3ee7be1f7ea2a26466668ada67359cd42c468ad9be3285d738a58d46c348f04320de53439a91376cfb1feedb3e99b28d453953ee5432605bcd99a9c8a68b4c3e5c3ee5432763f19e594c99e5ce05ecd22ecbf5e3b1e97890ee2b78e05a2d866ad7273f01cdb291ef99f795a2dd38e0d78f65f56ca53649e176305a44f49cd73ccf60ce0b11ccdb6e2c23ccdb9c479af32476cc139a066034a818e701a34c89a249691d38a339b5982fd5a26c8540ce0b42c8b (by decide +kernel)) (s 109 (k 5 7 11 0x3514e289623441121314deefad551aa89e35e02ac89bcdc0e7e2890d68ead9f65f491b3f29c139afc7e9f04ba581fab0992e45d164dd82064c9c160cd9503966d73e0fc0c4d53047dca9b59e4f37cdb225c7fa67b44f9af95b50d743 (by decide +kernel)) (s 111 (k 5 8 14 0xd4441126a964744cd65b78b9cd21aa48e348265b5cf042da5b60bdcecb6c1206439ac19aad1e9982f32c484fd7091a41684d26aa44734e1ba591d568fdafe6a571a40c46aa5c79366b89735a26cec5d151de60b41956d9b3e13ef9923cd31124f33ab0cf542f7aa4db71e66cec58332272a1c9513f162c93749de6a9ea19a5cc185b48e9c9a63cfae54b875da842a4af066a344b571a52d9719b5de96c9c13eaf12bc19c16859a94d1acd466a8eb305a939592ea93aea32e6a99581b5743 (by decide +kernel)) (s 130 (k 5 6 7 0x9c91caf94d2669c500b09b390e016dcde6ca4862dd1365de69179a7959d394b9f4a45e7294d66b96c4e7339809cc8623 (by decide +kernel)) (k 5 8 13 0x1d69d1560f6cd9ee5d9740bfa5f6c161c4a763d02ee5b1359b63f83d5549528505956d962cf3d44eeca04ef990df27350f17dfa40f1087fd359a57b110e450d1e7b5ca5f6a66c9b133cb31891b9e54b51bcd463514d52d895261fb6705b640f59a734c9f8f86359f36cf1db22ddb3c36512c5c62466e5b644f71b0787129e21c520cc16e5b13a4b9e8dd52a5864a6f73f9a57a539cc1750e5c16430cb654fa5cbc38c5b8deaf9787189986e927c52624660b5c87ddab3cf0c6b819e60fa2c0a983c6f3cc1f814763dfa01e210bc5a241f0330de2b3315987ccf2a5b12337cca5c6dd6ecb0d7d143c937f4d1b3cf2a3813cd1335f2be1953 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p109 : Impossible (0x1002000100200000006000000000000000, 0x84330242500021080000000000000000) :=
  (s 119 (k 5 8 14 0x189727a963130f29119afd7e2ca4bf726dc586be96e739fa403a695a979b702a4462c4a0e68311bc7810a4abeedf1af445d96b9a1a53fca10f6b85e3fbb81375b208d724d3227f4e187286b8dbc5b672a7283c19d3dcb560bb786d03c8988d87b921bfb5ea89b678b95635ce5cf4bc546b91b178b394074fc1e55287bbdf72730d1644c6b5c8160f6587c30da51d7ef6145a51e48bd10906b91fa4db8774398459188ccb (by decide +kernel)) (s 108 (k 5 5 8 0x3cd3671fce643cd163c3c1ae76864266291394f8c4719149130cf8f8b (by decide +kernel)) (s 106 (k 5 8 12 0x329579c19e9523180d0cf8e09e20c966cbe70647335b3812660905d246a39c2c1e042ce33c5c8e29e4e9644c97c7198212888e664f0b6a78be982d326799a479ac06baa97e33c9e419993c608899560beb7ebcd18c59ae488784735067d923cd18d122052bfb263d2c89a64cf11b5e92e362f1e174cf16cd191ef238ed6e71006d3373c478cd5cf7bc4033126ca249bc06993c71a490eef9e73202913da67cc788b2cd66461933 (by decide +kernel)) (k 5 8 15 0x13922f0b2d2a022381089cd18dea13d7d95772af95e33ca91e5526322635ca95e0c76e4bf7f8cce998cd337ae468915b053961c3113942bdc23a276b41b53226b352f59ac393cd60b944aedca9f8c47837af53e68c8a9c0a99bcc8230666b2b239a3182b1cc8d6a0d1061819b6782fef4358e655fb2ac870b870270b218ec5a591322c16e9eaba7ed0578bc136935ccd3260cc13b4349a318a91f64152bc4f87d318162902644d14bcdbad264a9dad9af8f0ac5f8f8b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p110 : Impossible (0x1002000100200000004004000000000000, 0x84330242500021082000000000000000) :=
  (s 182 (k 5 8 14 0x2bdfe911d248b89d0ed4e113c171270c805f388c998ac371a4172489c8986488641522f45d96e928713e06a719851af0525808e0645ca7cfc70562e0ba8d16e0a2de8bb2fc365da99ae504ecac46ce0644c4691705f1993e2c56525b4898170c93b45cd4598cd09b9b6591c1cd90624dc3c2da9d27cf05cc824f1c3c2d87c0fe19333ae924b5052706230cb0e2e2b2db8b6540b64c178d7363732cf008cabf0c15a83b60749f395362f1681eb9b1c79608e430db237cf76055c56c8ccbe49d733c4721a75d3997702254596f5dd126cf007309a6588d0743 (by decide +kernel)) (s 193 (k 5 8 15 0x898641131522e8c10a9d248b89d06d4d182e24d529523d223266a913cd02492d4c330721a16895e621a3ecb68943b53870422381926cf47a38585edd61b2d021bb528b82644f128a1664c8b0cf9da905cc83b61a2b2dc2d4cd7282732064d9c0c89f16195ca1c89990d4d45992df394dc124c73a5dd87c709ac5e16d4e66e1eca6402c186049d8778e07d8266759e506013b289c8b8b8ad13873511a2d4b2fae1c2afc391b00a8c5a3c754b8c16fd765fae05a26c71e58e04654e430c768a95315b2332f133c47454e65dc09b2c4e9a55ec8872b43864f588d0743 (by decide +kernel)) (s 204 (k 5 8 13 0x44db9a9b7626b362864e1b11571db804e1dd89068cad24468390c344a813454bbd1c4e9587107c9f38307688e46659ed43864d56b15a2ecb61344e87c0d4c9245cc86a5ddaa874cc32872ee191df83309a35c223c10322d1a6f2763fa70f34c0a9c3152ae8a8362f8b8576f1caba0a4e0c462a838b8acd7cf88b714e16858655668c78a662465c3d0f6a704c66e34de0b6540cac4d4c56142f6198274cf0b226cbe7429a6522e84c33266a9dc06d87d864cceb (by decide +kernel)) (k 5 8 14 0xd712276272b80d70be108f86c455cd44e1dd89078b0b8788e922741c861d25ce273cd378213791a241ad76b81195325a5df56977a389d2b0e20e86d7768e24d1499c8ccbf4a1dd588568bb2da3841344e838706d4d186e0b4ab23f2a73d2a67e92ee0cc02ab9424188e06458679588a9cd22b120e5227a3a2b120e86d9f2361f17891afb1382079a1de532ce19574149c188c32c107171586572872266405a1df01a8b31cef1d959489cb329b67f1d8a3980dfe4938ec504f0b6a6aa0dc566bec99cf2670bd80d8278791314de441110c89e0c9d3399a4bd2a79cc9893c70e6b58f61f03f864cceb (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p111 : Impossible (0x1002000100200000004000008000000000, 0x84330242500021082004000000000000) :=
  (s 182 (s 137 (k 5 6 12 0x1b9439d266d7876ab59278ec41c4384de3b55268ba5093675b53c2c768ac8e94474a879045c22b23e2e070c8100ac79174ac7f160a2732f2b8645e44788aad6759339cb2a0e2b (by decide +kernel)) (s 57 (k 5 8 14 0x3591cbf5ce85cd936dc68518b809a52664b62be1e2498633591f8ed5abb58afbb48fcb14ca9ce62b6ba4b9f845f6588c26e2c9518d3c7aa210b0ca507286e7356af030fb52664b7ce4b44715f0c56daf8f12778c7c9721740c7694ab5c1c8eef70a7b7cf43947708d726d4f0b86408a5a5c2c8b0cf9f8b81be5ce6b23cac96991d133b1df2be5f263ead92518d528b9b9c138793096c57c391e33cf1e74d5f13 (by decide +kernel)) (s 167 (k 5 7 12 0x5cadeab8f0d960f5cad651bf19278fe7653265cd97ce8593487ab49b7b973f6993019d2b9cc357b915a75d2c1fe3e54573f0f19737c80d21936356cb8f6993019baf1e74d58dee93f5f82e57255f8f87f1946f960fa54acb9be485ae1dcfda64c066d93bdab25df2ae7ab7c9978c19c7c4e1ec18f13e16f91c13 (by decide +kernel)) (k 5 8 14 0x2b4178a15cbb11d769e3c57e3b5f39a83326193448fc48a9333ae290ba4ed36529bd5f7a4926f720782f8dcba1e2b9fb58af589f227223e513d972a8cb1665a6dc3f288be5e3c65a98be2c16e1ed5d940f126caedcab9333acd5121828290dcb0ced68bd6437924ce4e1b68e2332e729795f8445d660f9424e2e920b5abe1699f3acdf39931267996e55c999d64bbb1dba871f2434f2210b8a63b78bcfa4ecf152bd851f0f14efc3ed6c789b18331da81fc7c06b6d385ad7235cb1e85244b03f136ac3648970b178348e55e87c3b5c3e7284c7d8d96f987d8c198ed40fe3e035b6a53f72c2d6b91ddedd438079676132f978b21a3b4999d7c3c53bf0fb5c3c9963c656e178331da81fc7c06b6d385ad723b1dc13 (by decide +kernel))))) (s 193 (s 137 (k 5 6 9 0x25139d07759a7587ad7395292f4b1cd2b255a7a64a0dd78f8a618ad651199605da81203cacd43f0d89a9c0c3e13a26763 (by decide +kernel)) (s 57 (k 5 5 7 0x4e433c59d125cfc22b04cd627c6632583e2894ab25b85d0cf387933 (by decide +kernel)) (s 167 (k 5 7 10 0x6dbc04f83e327928f8ad2e684e4963a529ac7cb1b225957ab24f0bc48adc4f8ca370b676512cb9b648e4d8976993019baf1e74d58ded16c6639d26970785f2830c4164bbb5b3a1f89f3d9c49eb860370fb0637591c13 (by decide +kernel)) (k 5 8 13 0xad4c9d4561e4982fc6fb41b930c98644b0f151202d0bc526fb58b0494d17ae86b913c36e5e233c89eea952325be70db431199739c222c1205fcfc59e70f6af2903c498a91fb2ecc999d68a24309bb5a2f5f2f1c4be240899c9c36d1c4665f2916ebe7a1c5ca41b897c4927c56599333ac97763b4cd9d9304a7ad0700bdda2464f2d2ed0b9489c76f8e29e221d9b272ba2d02f1a8f86c34efc3ed6c72b70fb18331da81ea5895ae478f281619f3b250b757aa1f0ed70fb1cb87d8c198d3219c3d6b91ddef152bad22f5ae44f7591f288ccb0522e12c5c59e70f6af49f389375b797664ccebb1dc13 (by decide +kernel))))) (s 108 (k 5 6 11 0x14ac7c1e1c15c1b9f540b3ce244b4629a2f9b190e1e58ae2fbfafbc24e254f6982d21a530c9e5c99b335a0c94b64a9e0cf225b97c3 (by decide +kernel)) (k 5 8 13 0x5517c3539c0915b805e38625fa58e0b607c77562f1c8d76fa6ab49cd5ef2a7897bd87c3c4bdfc74188cf39479c2d1499ce7ce25a2f5ec367bfd78c192315b2238291776729f192ae78e4bb5cc93a4ed74311996d930fa295a254fcae1612268b4345818650fa195d1385864810d912cabe573983591e1645c2c75dab5e2f2e5624def99a26d9c2f8789b3b2c1694c5f174982b5aa444c5f1fa6cbd9f196192fd330ccaba6679c8cca3b50644d940f3266b4d473b93f61b1413f489e59a3c78e6d4f1473ee1cb82d8225a34ecbf4b0e99e16cb7cecb4c9bcd8afe7b2c49c6648035864cceb (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p112 : Impossible (0x1002000100200000004000000000000000, 0x84330242500021082004008000000000) :=
  (s 182 (s 28 (s 108 (k 5 5 8 0x92518439e9205a349f1b9f01972aa9b7f195341c3 (by decide +kernel)) (s 106 (k 5 7 11 0x990e127e570f6cef319b2c9274d940b65ceedc41d25321c24da2d8e0aa536c973c1c36a785a20dcc32e09ad668806e64d16520f81f79204bbb1d86609ca5cee788e2779b2322a273f1893a481eeb80c6eb8791c2d87c0f3543d6be1933 (by decide +kernel)) (k 5 8 13 0x521a7913c46166a47139332a7c7956e1d0bbb672f83953c6c5fcd53e958fe05cc76b2896cb2302e5687056fd70e70c4683350cf02e62b6286402e183e1e4ce388d874943c307d250ed4f0b8513f2a0ed6c8c49e64aba0455a919330513d57615c72b23f1c2d29d7b263c0511d0f2b32d17398450c977844655c0e324a1346b6a62ab7c1781e170b2033d78304216eb803244fa1d0b9d0f2b22c554f62b5a19e0c3c530fa9eb4c72ae06caebc1a92ced6c73c2e13e7b5a631269960d9f39e4dbd0d8bcaf8b (by decide +kernel)))) (s 108 (k 5 6 8 0x3264887335a9dece1c6a02cd58e648a1e83a2ed6f9dcf075536fb454c93a45d084e8325a4b5008f07c3 (by decide +kernel)) (s 106 (k 5 7 11 0x1737fbdad02c06a1ffbc281704f72cba58822967b35aa585de9249b35166fb68ba5006f045a67221ae140b8278b2cf0b6a68837ec810c6d91a9ae3264d16b9e37ad12906b1fee539817e312699ccd86c0f3531e2adf0b8391e2568d6d87c0be1933 (by decide +kernel)) (s 109 (k 5 6 10 0x3952fc552d0e234cf230e6b8a2ca2694a5aa52b0fe913c8d6b61e6668c2347e289e0644e960b4845ad2a735e315f01b44743e1e339259103b4ed72a7e3053263b72ff3b550d8b (by decide +kernel)) (k 5 8 14 0x2519b23b9be3122b48f7ce008ca9f1d869b716f391629e1cc49b62d0e4b3e18172b7d26dde839ca48f497af862341ce504cd2249c166b990b3393e9c274c0b6aa4ba98e4624ab9cd7a41f0c46c3f9a37ad3ae5f0b2781acd2a7e3259512dab62c56aa5c7cb64c74ccb321aa91226694cd6867cb93ddc654d1a563dcfe3953143cad66d07ae57a1ae66f296602c4b8515aa98664af7b53227e96521d25eba188d06a9848372a84d73d404a5d9768baa70f1a766e0c72332c932919b0dc6904f953984d1044d0688abde498ca0f1770cebf596e8f25a33426e1325a3c4f44d0781a986476b8f0232344f771a0abd7195488d0ba08381bab1c158b44cb7563b1217d9c0d543cac8b (by decide +kernel)))))) (s 108 (k 5 5 7 0x4c872173e0d1dbf13679db223ee76b7172b83dadb39534a7c3 (by decide +kernel)) (s 106 (k 5 7 11 0x254cb143994dc1ae58b0506029173a605e94184d65a269435ac7e3b299704f1659be639b53c2d72cb097ae498859af79cdebc460cd1692fec7f2b04fce6312719650e1f3c7d2f7b93a4e1f60f9c931e42947d0487c81eb5c361933 (by decide +kernel)) (k 5 8 15 0x56b8472b05be7c5b558472315a47c56267c16fae7f989ca9f1c2692e5f072a78d8b4ccafd7e3b1173a590059a8731295c86bd7c311a0e72b7b0dbcfb538ff5c94e997305a05ae78f4b03c3f28982361d250e79a392d5cb1794e97d223e3a1da9e172be7153cc161c844b3cc8fb223a1e570b0b97a2c9733c8fc775d4499d06570873a189325b0896eac791b2957051e1131193332c928a0d10cbe7ab850f1195703f4a1e84a87762c0d4d18ee2503c2dd6c322b538db1dc18c76242d12d5e87959170f5300de3411d4b73bc5a55c1e571769c1110aa9fc0368d316d4d963903c2c76fa4a8c5e31db43cac96cd1e4c624f8b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p113 : Impossible (0x1002001100200000000000000000000000, 0x84230242100021084000000000000000) :=
  (s 90 (k 5 7 12 0xe91cd0c73e4278e7caea87f4cbbd2e204f4a8c2bead544f22e84e913d6ba84211bf5c6f81d0eaba525a592a7e72faa12f8ad38381b136c993f314cac1692d97c629e5625d292db1e0c867344b17187168aa54cd9f8cf3676dae9a3b9705e260f0e623 (by decide +kernel)) (s 130 (k 5 6 10 0x1b4788791f89a88eb2d4208b92d6457336cce54479346b3d5dd6859164315b6ff94912bf6f422528913c9ac4859169cd114d1e59bbc2b2268f96a3 (by decide +kernel)) (k 5 8 14 0x2912a3f123952c6ba5a3c6926e1ecf62fe747ef82a1b8ca99668f2da1b6aba3c269a91754f47aac7b78a97be635a965953c6f420e7cbab2c2ca9749a3e0ef4992daa667b9a3a9371b0c125c10473dab42a6d749514771aa95e134f6b1d4b0ad55cbe2a79d34c973cba18d68a3782148d6d5d18a65b71a3eadd6d5867aad4c8b52e07ab47108c31b2d4c8b61a1775a643977a678a0838e32ca9fe90a12ef6a938ba2c52d7f97f2c6eb42f1ebfd29cdef5c852128f5426d528d09722fbd54cd5ea3d542c937431ad8b25b679e7cf96ee0ab92d12ef383a2f946b3ce1def42ccb (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p114 : Impossible (0x1002000500200000000000000000000000, 0x84231242100021084000000000000000) :=
  (s 101 (k 5 6 11 0x11cc9839a2372cb6b9f84f7b2b2ff7a5da13f30f11a56cb8789c39a8d49b7c90e5ae4f263c2f070a7dcf2b799d29b2dd6ea79b1d9ad5be09c8c2b (by decide +kernel)) (s 94 (k 5 7 10 0x468656a68c9a5a648b14a77d201ac7d9c421325d3ecf8b9c4799d3c41165591325ea9eeb8ff7e635d32ea5c82e1c51a66684711635a2d1e117c7fb64476592cc1351f0c2b39aea57d9711eadb2f236c8592bdc879a7322d0b (by decide +kernel)) (s 150 (k 5 8 12 0x1af788d7218c06a65eb39a04d2426b93191339ad951bde85d2692e373d3227f858663b589ebb1c2bd0d7e30c99c29f2134c707c2e97dae35b8c9477eb5f6814e58e473e395aae146f46769f3a56a580d10978d0a71ff4c0ae39d138583c142bb5be473d18e22e5a577b6a887080e6e34513e57bdae3e8f9bee80c766ce15caf6b8c87bf9826a5e9763fc85f295398f56b9e66a964be45cdeb1add666f565c8511cada647e3c1956db5c9b37dfc3c1385b3a8df280dbb159d33052b6c783666796c98d499adb1c7acd9cc615a2e17a225006d8d1e06307e58b331b5579d3de8af2268a34b973d58d156cb77bb2deadcbf196473ecc4ee47a3e342e52c5e7d2fcf9d4926913a667901a44d69c8df15598f0b (by decide +kernel)) (k 5 8 12 0x35ef2201a291055913471ebc68ab3dbd7d9f0397e33db673c88c3305d3bf9722d0b01b638d48f7bf89f5e8e9ef444c966932b5f8cc69933937d1617077ccabca8739561ded31b1c4ac32f78d60b7ce1cdc77b60929ce936142b618b3ccbde440349468ebf915644e5657f68d32af06aedaa726e5f8f13ca5e23acb373582e9dfc991685b2ad7d5aadce792a60358663c2da9a2df04b0798e9349f19872cd699e40574973e055f39a98cd656d9e1446e3ccdb3375b1202b757db63c1e59570df7d3ecf80d73370be75270a15b2cdfe58b3eca4deaed3d595ebfae7b93f19e7f3e7ca64b74bcee4cc75949a6322785d33 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p115 : Impossible (0x1002002100200000000000000000000000, 0x84231642100021084000000000000000) :=
  (k 5 8 14 0x22449dc491688428d22ff26783225d8d09ba44f1179a55191655dad3eea945a212db688f86d9c24ca8a24a8291b9f29a29c8d64a85f876395a212d8bf184d1bcafac88e13c5ccf11765c2682d1aead16b56c709b87f0c09aa4970b46c7c784a97a3ff34ce36d97ca921cf031db95b17e331cac51e6a56d40a6dc693ba960a274bc26a5f83b4b86d1a456accd88dc1db3354817526e311b07ca52e36aa47379704b334e7aa04d6b61c2d5e2257f2259853d2a0cb9f0e12eeab64db6c53a3c36aa8eef2905d297709ad58d775aad97f49476af5189613556c6239bc9c8d66755c2d5a7339b395a6b7aa95305a2ff31d03f1b1743 (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p116 : Impossible (0x1002008100200000000000000000000000, 0x84233642100021084000000000000000) :=
  (s 164 (k 5 7 14 0x17b548f99c913c4a5169e0df2379375c60d4b11a671bc954a8b61a4d73aa48ba139f06f91bdf38352ccb2522f43d34349a2ccc2839a4d7ce5ed5c285c2b568625b16891ecf0db478d6ad9615d2619afa4471a5174962d1afff5213251a00d2384d4a7459567b54e8df1158e74585644cd4bb8843d91173b14d32386d4e68594d55dbc89be6af82d52a5cebca973aa41d0eeb (by decide +kernel)) (s 98 (k 5 6 9 0x21f49b3d21cd1ea4c0692b131cc936adb3db509856ad0c4bf4f67b2a4ce994da3cb9be60fa5a65772266368f6e1f10639b279a85c89e97d5dd71b54fd41e76d83c8b8f1499d71cc175275723 (by decide +kernel)) (s 120 (k 5 6 9 0x1d4cf24d164901a8e66d99a9299c21c8196d23cd5e4af3efc5cb6cd615b654f9a3db35c78832268942eeb (by decide +kernel)) (s 142 (k 5 6 9 0x1deda5c9a10e5cbd25cb8566051577b5cbe174cfb2640efd93230e07952a17d0aee9983d1ba650f55abe86e39a7cae4843ceeb (by decide +kernel)) (s 43 (k 5 8 16 0x1522e35e36cb50847dd556996ddac4d1c6b41be4c94f2cb52902a8b55429553e8a861575d96e15495913f49568775ba42ba66d90e4deeaa7aa568385952ed98e459b0f668e459b8d5272d56d4a5dd6cb4c266e972dcc96f3e7cc898cdf2fe9bad0b49acb569558cd526ae868381de48bde5aa85e6e8f755222fe941433a68f9763aa48f75a1795c2fa68747c2c6d81caad0e6c142b7c95f07dd7cbcb45852933a70b6ddba42d550e628755d269249be5fad0ed588c5dfa68f1ce247982eb35e5a2c29499d34ca1e995398663dd2aa0e8755aa4388704a0d1a85dd6d588badaa656c9c16ab6a52d18387343fa7aa8f3a297549855a1d5621866b214b8832f9596a12a85ea7d0eab9583aa506d5e21c11dd75fb (by decide +kernel)) (k 5 8 13 0xe794098f11244e55d2859259bdd60c726036d0d1253b868f94d1244d499d339a878aba4eba9c7883a1d56e99bc949372fd6836ae86ed1111377a162385e529df2817ca70a44dd2f9c1a6436d1eeb52674e16693285b8d5a5deab77a0c12a74c986d8743aade6cd2a439a36eb41b574929eed2139623bada257f642b22eaab7b8daadaa8639a382d562169dde9368f0505aada94b0e2250ffbd402ea873038d89dd683e4ae4e9f529779a1798a155d250f11b0e72a5c41975fb (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p117 : Impossible (0x1002000100200000000000000000000000, 0x8423b642100021084000000000000000) :=
  (s 114 (s 101 (k 5 4 6 0xb9a3952715fcf27c4e278ebb56b4ac3823 (by decide +kernel)) (s 136 (k 5 7 13 0x12691c29126311a67a1a6cebdeb053ae232260b77baa54a9b2a2e5311a279251f13d97ebe1e418dc68b2028d4c6216b44873b2749befa3f4f15bcc720c6ddfcc6e0c86f350bf5714fc689e5d446793da23d2783b4718da6782c48736192efe01447a4fc985428d08ecf27c723527434ca130fc75491d53d59538585467446bc35acf3d437f061a8de6cc3f81061cfcb (by decide +kernel)) (k 5 8 14 0x42e57b5a67226cb43253cc8e0f8dbe7c1ccd83cc75952f3970737e4c7691746864a5c3cb1ea5e0eed29926f926febae4cfe4b5cb10c49a7984d61f93d27cb0b94d76b9e61c99e4ce44d49b2e1fcf43cb39b337ab2e1ac2c8fcea4cf3270af97cba2c268de219bc0d19b44badf93526ed4bdce993ca57b5430bec936c2ee126928d62544e8b2a7e910ddc6689c8688f742a1a0c36b1068f2a5c21cef3f5d011e144fb58b339b1b7c78584d7bc968d3d78e8bc1b53e535f1a8d822ae968f85f295e8b64e6b278a7e33cc2e0cd7cf2305c3f9cc02d0c4799b6679348ef44b44f899f070b87fa4cf05c8fc6a4e14abf28920d9514c783f2cf27912cf23ca3e4615d33 (by decide +kernel)))) (s 116 (k 5 8 14 0xa5101de9389966c5957e512101371be1c13e8bbacb75a7c371bc775a218d3299a2755d2ae1c96635b2896c5e5779e3b112de12b58b5c8731ad9426b1625e244683454079aafa0a3c6839be5bb9e5d6ab73c6ee84d72a5cb8b4c56fd79ad070f062b5cf6ca1f810d129ceca90b88dc68ebf5056392ee25a8ef393512d4e8bbc8d3d2dd6ced946e343cf11ee474c88fc6f3ae15a93ecd1e14f9faeeadcca9b1173f4c1d86dffecf2220daba1d251ba1f1a391d0b1a08eeb (by decide +kernel)) (s 94 (k 5 8 15 0x3911a35a315d8996063952f392e6cb47bd56b4c32b78646b7cef189e287c88a72a5dc3355a8c72238734d19966c050abe568c219b159709a636ab6a8a7aa64f098e54bd52d71c99187899ff12af542b8a6136a98ba5dca8e51ba51498e4b99cd43d1be25c6aa17a3791d56d534d4bec880551c16998db2e2186091bd0a485951967552bd9310c38663962ee376b6573e10d6d4c14eb82d56c59137cfa508798e549cac1c368eeca4d077afb7299d32228ce6a1755a65f315d5315d4b619f1ab29bc711c16d9d50af0fa59a5fb163c1cca586ef3909cfa9b960922f1b60e5451b1346688e068a7834eba8d125b77ba60f30ca70a88590f55ce5952e0f84f90a17d92d24dd90d683 (by decide +kernel)) (s 103 (k 5 7 10 0xf4e25a9d2c0df2d5be5f387a4d72d061cc1614c6c1d074364697b8ed327bdb59f2685ad70dedd22161cd868a85df30726077b4c1c9839bf26db71285b6dc1d84d7c873f27a4d76be70fb155c8667c3 (by decide +kernel)) (s 100 (k 5 6 8 0xc5b7dd4bcad570b145beaf61fa6cbe4ab4d3345c2faaf87d91ca933ae63496156fb2dc0fc6a95485f4cfd2b45bd84d32baad8b (by decide +kernel)) (s 91 (k 5 7 12 0x4a37b972efc76db07c235b9d8b6528fb9eaf256adb6b971db2e762c737e4e16bdcf0f809b55f0c3255070cd67e9e56e7f4e1637eab1ee782f0772ad92efc30c84da2f85c371f93d26590ee4b7cf8b4123ceabe1b2b2c737262c2b (by decide +kernel)) (k 5 8 13 0x272d7b307357b0d6605356a452d52995a521d354d570a7de2bb56c39c95286a659b854531e557c354a9076c29531db95f8c768e6f2f43599a77842b55f1d570bf3d2673e6a930399490a15e56d5b177b76bc28505a4d3c8bec9331f45d24b6929f717d92662e56b1e1cc2d768771cdcd1ee2fb24cc5d16d4c95d6f82a6935a9070d5679d5a2e83a4f0a2f55d64f3abe4c977ab7ccb25cc2dc7aa870eec313c34a62fb548f725a3dd4b843982d61f0fa76503ac8578255cf0b2de4d39ac5f53b261b58fe2eb963c89cd36504e917305b163cc36b2a258be26b922735e9345dc31e6cd570fe17965eb1e62fb1cf1c96aa586c5926e10eee358639e1fd3cac6b (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p118 : Impossible (0x20003000100200020000000000000000000, 0x1084230242100000000000000000000000) :=
  (s 111 (k 5 8 12 0x108773264957d1a55d521dcc86777db4a6ab6186a99d306077b9b4465e1325a67e163bd6a016368fc23f354ea95759a2bed8384d29be4dbea95e042a6830bb18ef6bf7f725a872192d35a837e61925a3c0eec554ce9a6553f5e16e7c37c9b7eca0d8b2e6aaa44aa941b16d5b24c6b9cd9a6529e4d2ecac9e26ca64d79a6782b32a60312d32b42a27b1e2bc3a5656efa4c5409b8e943274c7997391aade9b23144a53914ccab0c9edd3efbe94e3215e0b80da6784e41a70bc8a266b5f38dec6139055c0e32e70a72dd6054280dde6557db4a69b42b4ab6d4d3a6d58cd13bdc97f197e614f0988d6e1d0bbc8f46bb6968ed5e216bb709208655e8dd272d5678cf5756ff6135fb983a659f05becf4bc2ceb (by decide +kernel)) (s 123 (k 5 8 14 0xc4dbcd3a659bad2db3a9a052cd69de4094b74b1619659aeeff2f55cf885334c65aac7259979b748bdd594dd970f219b7b1adde8fb4eed299d569945eae4bb3e3544b258e7f12cae5eaf92267a4d95a959896cadc50598cd9fd7b2a9413c2da6d56394d50977580c12fde66bcd8393083f36e68972e2358bd1e2754af85be585dd79334ead73e8ef294d45582d585f26ebafdba58bb188d04d7ff41d3c60add662b4b984de25e6ab971fbe8ec38ef3c30af129b77bf6dc2f837334813d49957ff0fb198ceb (by decide +kernel)) (s 95 (k 5 7 10 0x620cb1fc66984c5e78bb304bedc2a25e604d452d1ce8d0e85679065aaaf715b85cabc910c096701e260bbad3ae4de59d3156b7715b63766bb4856dc678857a331aab77bbaaadde77df4a609c648f4604ceb (by decide +kernel)) (k 5 8 14 0x12dd3eae179ae038ad592dd287f3e46196a25bdb578d5996bb57bd16add700075904db7baeb294c574e2ba72ac16dd7d5c91d7190cb57e4e974cb149798edc2f2443c600d476374d7725ae4c781b5060a65a2d05a264ccdb63f5e4cdaa6aeace7a4e96bf72ac56bf7b19d7597ef77c569b52bdde65a9ba4db77bab4bd64cf763b5e1d604f56ef0526f8e9eebf2f96a8dbae2b518561933f816ad1dff72ce09ea6bcdd23c74a0db9e2d657994f60b864aa39cb4870d02c276fcdb9a276b8add6bf775a4bdcd19630381305f3c026daae5c0115c275edbea58b9a4e9a33d4b57f9007b62bc2d946f55974f37a67192107e5faaf72cc77bac06cb15e1374957d3f9ee974cd39201b295755b6cdbbd6519e294eee4738adc9a8c4b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p119 : Impossible (0x20002000500200020000000000000000000, 0x1085230242100000000000000000000000) :=
  (s 111 (k 5 8 15 0xd525c17e942e331533d0f902a8346bfe0aadf1bdcec6bf7bcfa69f00e2721d332ac06d2dbec3b956926fb6dcc1904c06d3335a7370988d91ad305438e58729f2ebc1cf82fde03699e9332e89ea947fe966af34b7ba24b8874cc156992c8ee032399570306cf296bd29c86542c6e144506c77ce1529e17049f30646acc55ab80da67ace142b1665b4cf201486cb3dcc6e138182c67860a4324e86d82685993051cc12074b75885b0e968541d08cb91a3915bedb574a69b4724bbc6f434cefc0a6534c253c261364683d1a3677c833b6ee97b1e8ab53d0acc16f9705ac159a7333dc653b92d8d0fd8ef5f990c946ff610b2af46e8df26771dda4e66e937b87fce6dcfdf861bb8eed59e3309a0b5bb98e1203d2f0b (by decide +kernel)) (s 114 (k 5 7 11 0xd504d8e1e9f19921533fe8d76e370278e960378e037c9a25cba04284e96bcc737ab746ad9f4b026933198d83d6499ca678d4e701a63f27436c836a0c0698f49d251bf9623854af543da2ca9a5484e99332e788b76ac2b (by decide +kernel)) (k 5 8 13 0x119c3ccb91c28ce59739811de64bd6c719ee03566debcb2e782ce60a55b2d8c17af0261586d96e6492b38cdc20660916f856755aadc19bb38ccb7d22f7d626d2cb8b1857a3d4d978dab36db926f52b52cd7981331f2d926d5be23a1fdb4b29cdf3b5ab775d676fd2396539dd6e355a6309ab7baa5775f8dab7a2e3139b4acd1759d530188d87aac249c6eb76bf54af62755e2159a58f59b12588c77b55d8b90815fdeaabec779bcd5615f0cb387857005ba9c4f5755b73049abf3b98132cecd33fb8c26882ce8f7994f4cf6af73702059fad7ff5619b530bb198d14bea9174bb7711a636db342384a5f5441b84a5f73daae19dd6dd7855e8bf7c975fb84e976ef096ee0431f2d6e397e9aadf0f3588ea980f4b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p120 : Impossible (0x20002000100200060000000000000000000, 0x1085230642100000000000000000000000) :=
  (s 103 (s 142 (k 5 5 6 0x3d4525790dd699c56b9f3990c665364ff2b5a4c32c0b (by decide +kernel)) (k 5 8 15 0x7cb1df259acf4a31ac791c97eba4b5fcb15ba5c16dba92b358c38c8ad2af4b0192d9fe5c56e93f232eb2b4327ee2a74c9456598a58b96755bdd30cabb66635498e57eb3c5f555063b74af8445b1e0ff709c655bad1dfe93b213fdee55e3320d8254fa459ac92ab30715ac391c9f5953aeda3f4bf2fb6eb056b0d16ab4b01ce7cb8add2647ecf97e5a47d260be5d9665c33bad80d06992455b672baa1495e04493dbf5c176dac833acf96c4f4b15de2aaa57f5719252b92ef08ab20d9cd025392fde946368ff2cb203d2db3e5c974982f9665c33afd8ad03a9c1d2c88b25c618a407ab1396609f5a3fcbb1a032cea549f090600d864b9deb3eb45f975b632c4cb3acc07a5ce40efdc8b5a78993df20352edbbd9d27e465d53 (by decide +kernel))) (k 5 8 15 0xe594a30c651d62e7424966d18ca8c2a73dd96cb24a570a07e5cbccb2204c88bc9ca40ea783c39cc24a69539e69465af31cdc2910ad33e9e8b55c8b01ab3e55da1dd4eaba5817e5e0cd68ad966fc4dba5a6d53e9700afcfc50af3d4e5902550ad8743bafd415a78be5832ce503ad361f281ccbe53259ae00e45f649205aed63994de67a04a3c321160320dfe64b9407db66f33d003b0f17940665c33bad8ad03dd3e7c90578ae7d38f0c7650a866582d2bc0e45d7ec2699ccfc5ac72ee45b1723 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p121 : Impossible (0x20002000100200020010000000000000000, 0x1085230642100040000000000000000000) :=
  (s 134 (k 5 7 11 0x1da67d3daff5c572e61b90a7d2f2c120479b67d03b57907c5b981331866ce6785aaf8781e96f35e6f93d21a850c342d91f962332c555215c39ce7c9a454d890bcc28cb1c971a819ab633da5c6a12d525c91b16459264e4b540b64e41b24c9e19dd6c93876aaa6492a603 (by decide +kernel)) (s 141 (k 5 8 14 0x1ea39f2c1d2c33248546458edf3f1703517c589c96d93e62f96034b79bf432e1445c1c59c2a25d323ee7eb639e6367c9e0be5c0cb3000fa5ea6c21c13273c22f59aa43989baebb96d43e6982a9cd3779f742f468d8d2548539125a3ddf4b96408bad966a980d878ac7c5464968a205f978e244f719822e169d026a1627dd00dabc6cfe5caf139b94c4e52296268c17e4f142a3af31cda30787349ead9e40568e979665828de94af71d645bf7fa8b844fa573b57cad4bcfb9c462985b442580fb9925cf453cd10a25a27e0965ce2b (by decide +kernel)) (s 148 (k 5 7 11 0xfcfe6d9fe639c1d1c593e0f6ce39accd327f9006ac945bb5f27fab5e03d2f5694c0bfdaf8199001174906cebcc1446c107207a3439a5e9385b3c80af16479665a244f590609ec77cabcc122e0e1904fb96dae6190103b664a04d5992730553ec477b8081db30639b528e2b (by decide +kernel)) (s 155 (k 5 8 14 0xd5b1ee2a8c120dedbb508d865b72b168987a5e267458bbad83c4fe4d7839b2563e154b820e693d5b3e2c8c2b32c1209d1a36de388db78e68d53a5b0d1638e7466ba59970e20dd8b056199322ed3a0b759b50a72f32617467ab85e8896a165cc16c8d129d8048930dec66a2579b74e737db75f2dba7d7ede6c08ee04aa60345757fc930cca979b51a4dcd5aac773b74e733a64974e73a57265b4e9fb31486ffaac16dd2c19d96031c82d6ee535f9c29dd868c32c751897096d16fd7785b98cdaee8751f0d2db5cd870b77749f381db3b1a074662a2b7425b56a9f2fa432c47192a0a1515d19904b22e2b (by decide +kernel)) (s 162 (k 5 8 13 0x7ad27cbf5f3d0f071660ac7f9f19c50648c07acd174817e7ba6cf01b56f9ae02c0edb82c732c97009abc551a14c16db78e48e4b4cc2db662b5c6990837b34c3f3432433badd6dc3b555301b0c9518d5c29ea05e596455af1520d96619dd6d3219ffae0cd6ee96aebf62b74d459167195a754c07a580d33c387b14315a8f9335a3af31cdd2495af0005c1d2ec7a4f56cf202b05d3d1f14388f4bcb32e935dcd25cd186506b73260344ee790c30594b9c7378e930a32c170816d330535b2e060322f15bb94d7e62a87d189e0a150e96369a6dbb558ed866a65c66098aece96f7e4cafd8240f6a6144e62345ce6a0322e2b (by decide +kernel)) (k 5 8 13 0xcf9e001b3fd7c9062cf141b8367a091eb383a205e7806af15f35c3db4a2381db3c56ad56cfb35aa860b6dda84725f2d1f6ddaaebe8d5356e8eb301b0e171a1fadefe4b9cdbdfc9782f278d1d798e6f960e8b5398567350e27f2ccbc459d9b3886ad0e4b4145ffe5c59c1cc9ce77be3711b39c6639b0a32c18e3e4cb31b5ddf6cf2076dc1689f1cd59d2d778e6b361916ab48f55a47e0d46a9d8fd501896aa27836dd32d5d0eeb85495373942101dd2fced9828cdabf26588e2b (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p122 : Impossible (0x20002000100200020000200000000000000, 0x1085230642100040010000000000000000) :=
  (s 134 (k 5 7 11 0x1c8853c2a8d2dd3d7b2d5617d8de025a9f4bcb65338ad118ad339a88fc9a389b1e267ace908f0760a6705f6ee047e4f49e215a3e5997aa21944f1054e92899614fb2aa27aa44f91973a56ad8bc4b291d409622a99160acb51ba558d1453231e62a75d6955a2a3232ca323badc3355abdb25cc4f1154d1238929d147c9e90cb222a603 (by decide +kernel)) (s 141 (k 5 8 15 0x44c90d5717e91cdd239bd5d92872da03d49f7818b6d9287005b60661b54803a62580d75a2305ba4278822ff980d01be4f48146782d13f488ba51dff578e3289f55438adf9d7ec12beefa47a315e8d36d8d2ac9d047cb796e1645e0ec539dc531cc67ad788b1d8ec527b51c7de70abeda2791f1cf5442a50e208bb1d3321b248e19e2e278fecb2e731b45f8d0195659f2d192d3632d1c4fd2bbdc35fb64d93ca71b6fbc915e15a95e2317d93f5c3dfaddec4bea67b4b685e0a39b7d946c06e13aafd5cf20474a5494d7fca9ecce94b4580e99a8c5247d5b3a7710894e11763b8da57f5342c06f97d2051100a063 (by decide +kernel)) (s 148 (k 5 7 12 0x1ea97820c9e31bfca3ede4f4af85b381faf5fc4ea0227d2ddfe0943a671cd1a23127eaa354c07a5b2be7ef47efb1de900dc1de93c42b6591e5997aa8a7351aa384c35e20c984d0a60ed2e1465aae52013c43e70f2a60322cd34722148243ea04831cd46259cd2cb1373f6d04ab30188e2b (by decide +kernel)) (s 155 (k 5 8 14 0xa1ae5d0a15af04b508d87ab9bd11d9f4b85e488f133967456fb311f93c4998d8ef4a15d6956908f0770a9b5c7b711f93d27885665a274ca656a7da69d1e6ed0939a865856bd8b45abc8b1ae76bc427341993a5d3e91d7b1ae790236180db382e971199645c30fb3e4f93326227f1165b97e491e85c365fae1d345f53af65990f6a3e4f1d266582e1e03699f264e859175fbf53dbecb2cd52bac89e470eb786cf4a90c33da629223d2f1d2e65dd6f1fe1d3d96780df2f8e9332ebf70cc522912d16ca1fe70fb372e8423aa6e3648c81691654c069b74f4340ea313c961ba8a9a074ef4b4aa31ddf5365aa72ac47536169530389f63412bf3994d6a56facea62322e2b (by decide +kernel)) (k 5 8 14 0xcd3af4c74d578d2a3711c968d2f1ed9ba64a4f1cc722b44b467e5a29dfc6b973a0960345cf210f8da6385ebda816d8d49dc4725a24a35f4392db35205badc3346a980d86aa63d7cba4b973a4a6a9cb9d2bf65994fdf75b35c5ae5eebb3eaabf70ccf6ad73022a980f4b01a0371a19cd4383a588fc9ce40be908dd2c1d9a6938785289a2e3d573e9f63f27a4f10aef285e5997aabdf537bf424e6a3547aabddf2ddd39a1d88c9c2c2867e99d0b99cd56f6df4846c30cd7ff7bbf046e979301ba4c28cb0535b3e457ecd6a9d6603e70b2a60322ebfbd5a713d368effaba7711ba4421f4339a65f0fefde96ce7abdee4e7f55fb4222e2b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p123 : Impossible (0x20002000100200020000000000000000000, 0x1085230642100040010200000000000000) :=
  (s 134 (s 43 (k 5 7 10 0x1532296d31af367abf5a9d130471dad7a288d47a5aa6e916a92d4e637ef53d1fa5f968b8056c8cf6d9daf0275370f07d2c0680dcac9869f6e0ae3f26eb60a720cc8fa5a4f174bcb119966a97d506d53c8d16a976b1cca4775b2c9aa5754cb30a56a744cb2a603 (by decide +kernel)) (k 5 8 12 0x10b5912a2ee94f0a3b5af10a3d2d5689c178096a7555513f8f54f4bf2f57491596a6937f266abcc7378e933182b77c6fa4ab74bc9e20370764be4f4980df2c4665d2af032acc9227be687652ee278896649ec97762e46a90eed956fab45f6c5c26585322c52e92ee7b44f237180daafb3671094e9aac92272291906c0693733e1c73b57c2db617312eb6e1c4754e96e91499a9d132e724595301ea89f812dbad4f5354fa59a99d1918289fabfced09d068465c3088e93c25b95354877c4a1e6585354bf7c28cb558df2804b90c591688cfdd355ba4932320d8adc6fdb54f3922c4b3511d53c448d8214e89964454c0649b (by decide +kernel))) (s 141 (s 43 (k 5 8 17 0x364af8e29f868301326e6234603edabe401d8689b793d1a2cc006ad132f920a560a0761c2d160283626ad132f2377ceb28798a3e10321443e40f1dc4b19daa51067e43bbac82c78aa60cee0a170b25db254e2798a5ca3e5b9fe47775925deaa1319a278cec97b85d0e329c7c8962318d831427988c91d3823fe60b1c1626ad132ef9f1364b16ad2d1d522788e2b01a24ce8465cf3259aec7d5738aba50ec4d5d1725f942b5f471065d8d1511902cc6b156d3e745f91ad670f0346c59665a8d0600f4b (by decide +kernel)) (k 5 8 13 0x85b3ef3aa3a5aedd0baeecbedce93942e69d8f5d3d4d0fd19edaefa18ed555c6d906374bc5abf2cd20a27ea5132a3e501f75da53fc2c06d920caec7194ce5ecbe4e15798e6fcb0665ea53ba5f4ac7b5613419c3aeea73544b439930ce5fe4c749e3a41599645ba4b225ba4168bd509641bb9afc74994b3d519c27ea89e0b75d1374c87e74bc7329662bb35a2e0b5f992659906ebf69b6ef4da0de728588f56fb04baa6e914b509654c0639bbe8f0ce7064594da285fbba4274b301d6d2eedde1aad5203e189703496c9706033dcab21965fbdcdaafe69cd527b4062588e2b (by decide +kernel))) (k 5 8 12 0x266f3f210f8816cdd6f0711e2d1713e930d134a11aa4c0536ae4b460e2dfd44f078e6b36af2f5755798ad82d2603455b8cd316319ad7aad3781acdc727eaa6533a4d144eacea980f4b34d9e47282634b5e6d983d27ebb1c0e96037077cb0ba5af3d260a15e2d1c1447e5996a348ff4a713c9208c6b2dbe40fc4c19e74386bba84ca1c634327d8d3e742d9c0e154c96d59908e2b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p124 : Impossible (0x20002001100200001000000000000000000, 0x1084230242100020000000000000000000) :=
  (s 94 (k 5 6 13 0x2df6e8a7746ed42921a3b5f77a52bd29d2c2458d382eb3c5c52470cb9f6bee6191a61cf326b44708d11b9160ce66e8d03e86590ef4712c6b (by decide +kernel)) (s 118 (k 5 7 11 0xbc8de09ebf8bcca2d0a7c5e3250e28d538d71939be3e2c2bd56e21f558604a4c106bb771da9dc6924fc7aa578528c4b31bb5d4e6dc8bbaa0369ed74902a4897aac70ac6ba1a677363b4e2660f0b56a3e1b91fbefc4dad550f47eab1c39aa4199e50e849c34c1da9466cdb34216df3e26d6ccc976f4bc55f3b5873ee7194a623 (by decide +kernel)) (k 5 8 14 0x110a25fedf529415ee4b28ad4f46d86ef9ee459e248f6ae8bbc813de8a2395b2920e52be2d4b0da278d7abf33990aeccccb9a469c32d53d57e47ccb235d699530e69b48f456caee9b68b6ba9a17a4debe96aba2d13b4274ae95527cd0356e31c8814a1eab8b52db237eab37165ed2a61b44eadf669ed56e2766775b959a67cdc645d5af2370becdd6854c973b813373e614ef2378d2ab0e6c37cc6632f5ea8308b41e660b88df3aa5ab0ae80964b443913e32c152d591683e2d8bc0ed96a81749a4f7323a50b691f26c1273dac4603 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p125 : Impossible (0x20002008100200001000000000000000000, 0x1084231242100020000000000000000000) :=
  (s 120 (k 5 8 14 0x33a7bd2170602a5f04633db1c6382d85a5cd4690d2875834912e40af17c9ebf8a40294f7254ceba6655c33344b85cbf16ab646ab5b88df4b79821341817ee43275a5614c0db6dc6f190af39867af455260c0049ba2749fa1591c644b8b65a3c81ab7b0ceb2af46d9b50a07382e3b5187780d3bd2b043992d316f9195619b3f10330c9d2ab83002de195ad282cc78598d8cccd12e974fc5a0e8b94a3794ad7298cc3363c862535c46bab1cab12d1c2942a15e3cfb277de5c680ecb066bd2eeb (by decide +kernel)) (s 126 (k 5 8 14 0x1edd399011ee099305ac4c33a9326434a75b70815e43a679cd6392a1c8b3ba3ac14af924660f1cf5f6189b64288694dd33de6bae60877b00ae5fd9192a12c2c193e8cc8936bbfd78074d2e8ce9f7321ba5d35dc73a3626e9d0099321a5374a17fa74d8e6b1ca51d71cc10571aad9388b5bda07a1ac5ea9c8cabd182b3734c87e75b7e9655991b8f0b6da094fc32ece79d949e8bc4088c33464f2971aedaef4595775ad60890891a7cdcf0a14c4690662f67de68b84f0eeb51a3f9d66ad9c0db25bc19ad09d642929c8e068e786d90aebe47a942eea945580c72633af4b (by decide +kernel)) (s 128 (k 5 7 12 0xd2ed7a50a77c26b494465b73b9d603a6655eadab5ff5f274b79a47763132e4fe0bb2e733ada9c2e17e212dbc1d2e998b3e4f2519831cc10efa58ff528edcd89c1feea873faed74b5e6ca87858b0ca39c24fc72976a43ada982cb41f6655830c533c2d36da90e3249ffa6ab1fc5aac79d643318ed73873169b26b6b41c25b539b475a175923ed00dc2f3c3ac07a3 (by decide +kernel)) (s 130 (k 5 8 12 0x1d2dcc6398eda3db8c406b9db78e256e9b6f8e17b2467c325c2a25ee7b45b91d0b46e34e985dc6d9775b563b4d26cd1dd23672e3531daf5a9a1b4bb059b8231f16769b7aae63b69909d1b134ad14bbba78819c6753fc4e624896aef588f86bb66be07f0b9cd31a7366e36efb2dabdadd319a6e57dd034df471ce16b9c4b6b45880464d9355de39a35debbba756689b3dad2b5cae6b923559a335c8375c88f6be1c274f69f35a7584fa69d3a1bcb49368cd9b56a3 (by decide +kernel)) (k 5 8 14 0x50d0db758f015e6c9d79e1e1b6ebd2cd2d78ed6bd460e96f374fec8fe07b23fb2a75da14aba5371a74d951bdac73b56afeb8536e89faf4b5e7858657ba29b1c74ac7a2579fd48e8b2dbab9c54926cb6e370a427aa2cd46f3458c7e978b54008c99d9690c96b5ea3b5018dee16b8e45002df6aae5c13e684e79a267bc0d34d737da7cc93f4becd466cc178fd93ac07d7a329ae02bbcd3a04d13febc267b697eb9180d5489684c4182e88abdcc97c4d8c19cf3bae6b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p126 : Impossible (0x20003000100200001000000000000000000, 0x1084239242100020000000000000000000) :=
  (s 106 (k 5 8 13 0x3a7d58e558aa656f63af30c90c3255a7c66a329eef763fc77973f9f73b7e8c97cf0755aae5c3ae4ab7f56cb5812a535beabd19565950a36c483afe326615ea688c7a13b20bf74acab4da1ddc0f099824a57a56e962ec6db6c57ff89e3606cb5ce95a32bd46b9c78944cc2bd2eb24c0bf123594d9278b686c0e16ed2c7ecba5fd743606152eed6e1eb7dcdc21adb98f3ace9c99336075944e17b5e257e9cb3859316b61b65d7e9b674744c70b62cc68b2b1de0749a48f3054acab452be547bb118f0b1db5787704907e4b8771e6137c2564cdeb (by decide +kernel)) (k 5 8 17 0x1d695e2a058258f06614e9f6f29bbec614a305b23dac450a95ef0704d7e8e712976a2bb6693afd36068ab4db9badb2f9ed5e70009d8c96ce4deb34404c2bf1e2a8c697ea1e6d4d026240d1642d36e7e312e334b55c16c8480be23f3450a22c8c0856e2c1312db9ba5461982f442ac231a33f21459a6ebb1e963b786e9eb463e978f35c8ca80a0a57d1097f34d83b70f61ce13c3a593b1683f2e146f2504f9f4acb03eeb5db85d42298cabaae9d8eca3ceab71bd7ed7d3ecf1e5d699b3d2a4bb180c57dbaa5d4abb1824932f1cb8258e04c2b29b44ab1c0e65788d0ac4b04b1d6ad6e2a93e1a2ea6ab0198f8b (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p127 : Impossible (0x2000a000100200001000000000000000000, 0x1085239242100020000000000000000000) :=
  (s 106 (k 5 8 13 0x5244feb55632bf53602bc4b27cd88f6a91aa06df6618e7033a739932ab1da09fae4b71a8d12c89c836f35161d26abf26a7c93ef55e5e3e18a8d74838d896facc17ebea432bd2b2cb6de22815aad19568929ff7388fdcb2fdf46a099857899bdb21555bd723a4aaa1384c2486942acb21dc998ac17b5ae2ef427091fc5b7aad9ba509c2416db33a10d2855d8ed6b881bf34b895b0d968a9d3aaca6a57df2588c06393e0e4798e67b8b762ebfa7de6a9bb9c945bb1664e06864b9852ce095105e3dc25c48655856c3c429cbe269be8261f373c0d1e639d3932b3630b61d5663 (by decide +kernel)) (s 110 (k 5 8 13 0x456ee04ab679ad71dd7092bc6683383d2ab307ccd7095c198170983c66a9783d281998e46594ae592bd6b7498db3e4b94db72cb8d2aeb79b528b55fb20dca6dbba6af71c26afb6febb4e09964b6b5f6ddc6d31764bb4afda332cdd3305985c33c4adec5e526b4fbfb732643f1d8db6c1e1c4593fac3039dcc865963b2c65cba86271972ea0876cdd2c1c694db2546b6b375833dac120a4cc1586a9aaf9325ad623 (by decide +kernel)) (k 5 8 14 0xc6c1e5375d0d604744d998d83837b3824b693311d97ab671db4cd16d37de6cf1a6cb2e06a371c676f2dbf7ede6c0aeccc76a531dbd586d04dd58c5688ecb85b7579df6e0c81a8c0ba562e4e1346f09476f9afad2bc7ce7dd686ccc6c02dbb7ad7d67b58765d1719a9a05c47e6eb34dcd169bca6071902d52158928de696d818cd0a06d4ac4bebe4a9f65ca5862391b2829f783d9ec5b2cd66b466853839300fc4425e25458edeaf67c1e1227fd72392fcb (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p128 : Impossible (0x20002000100200001000000000000000000, 0x108d239242100020000000000000000000) :=
  (s 126 (s 106 (k 5 8 12 0x2b7135b72c95e94ef33dea96f42689c0f9540dc0fed0b32616d3af55a39251eae7098eb272ae1e02dc99636509b552302659bced0b32c9332cc9cab5185633498937468cec7243b5dac4c46954f3d1ccd3da4c51c0c13c785e7b4010f6b55bf560afd3d65db965c633478584d79b23266b58e646f67e9c0cb6cad13c4abd1aedc5d9e8c2dab31b2e26ce859321847e1a2b6c69cf522b739e974515a3bbea70a2c2658f19eedd228c244a9ec7a923ede9595623 (by decide +kernel)) (s 109 (k 5 8 17 0x62f12491976609549561535cf6b54960412ef35de8f259a40c6fb79722a4c8e786698deedf6fb60fa4ec77c993a09a19179b8dc3e1baf00a12bdc14168a699921b9ed7e773b3db63b15dd66c864afded72b8792dc4c8c861b63259b1af32ac36b2ede37b02d525415bb38db2a0b35af302663b1ec80562695c16502cc42cd392dac160eb5acdbfff5016b947dd5933db45cf6e1734f564b1ae871923e370204f708e8983d26eb4a6ab605d2d763b4482529ad273c4e2d33c4d2c0ef37eddc6c91d339a0cf6b11d24eb8b11baf1a388b7dd28b746ebc274994b5f4ce46ede2cc168bf675959b79f21d640f5e10b1895295f43aef0f2c8e69c91cd06e2381a2463473692bac91f180507c4af02a2cc6a3 (by decide +kernel)) (s 110 (k 5 6 9 0x1652bad16d73ca507895beab866ab409a7c23396d418ba7aae86359ad06e3360e4c8436d5f5fb2cd53d198f14c50e460a95ed95de0466022c885aaf47b5929cddad3d56d991ad623 (by decide +kernel)) (k 5 8 13 0x1494487f038e525ce61ab46cf0c1763f918a1f54421763f90c4d29a263738f357981e0a602b22ed8ffea40975cc3215cf9226998d8059519ed76217a3daf186ed9902326952c65582856b5a6dee09e0b6de0e99e3ed605e8dfa1cad674dd3345551a83d1d56e954dd1f38592117ec7fbc41b5635a2fc43d33b4cdc0b85a15477c88ef3a7dd68cdfeb1c893e44664c29caa3b586dfae54c9a56e35c6c0e3227eaf791019b5a68fd7234533072658e32b5d48e689fa9ad6ab79b7daa4f6dd7d4c6b8c85ea04a11190f16f177489fb9864ebd8f6bb2e4b (by decide +kernel))))) (s 135 (s 116 (k 5 8 14 0xaeed50664f67c0c1589d49900eb5a77342bb3744d8a5ea50f62c1287a30eb2a76b6ae5e49a5094d63b78e7b5abacc24598ed0efa3626392ab9ac7e33bbed37aef81ba1a6df786b48723d9f2817031dbc725ad5d2d372be122cc96d011a3626392a52065abb7319fcd051af986e1d77b9ba18bc0df2ef084ac8fd9c0f0f6eb78fc7cf07c7de2f036fe710434cb163304b1e0cebb6193ac0c05194ae56cd70d69a0e16db369a8dbbe647d63b792548cf97ef91d3345a0c62b3e2d0c462c170d938572962cea8986d3629e6364fb45ad17031d655be4d68172059c0ff6c92bbb67fd29609fa53ecb6095a6fb52a0e83a2e4b (by decide +kernel)) (s 118 (k 5 8 14 0x1881fb7c3098dbad8bb518d81e134674b696d73a3e1a6663703fec81a578b079a91a29ded342dae6d7f0df6fb494d56ddaef45af30524fd774bc36cd3b9d4c4f1709ec3a6ae998cda119119cdeae7c13ead0fd9dedfee5b7abd50a58c0b819b30505a59390edb9a255b9b36b250aed5dab970602fb785b0b4f9b3384de4f9cb385aa59d156eb71405acd38c90f6bc56ac59d33448952e06f97d9a671dac951815ff69f1ab6663405c0c76df058a7d96a4bad3635602bfa08804dd6c12b4355fb8663b6f3e0ce2ed367cc66ad1f745b2dc05a745a2d1246e149175fd74368abba5e5b4f27dcd6d9dd990c1eae7c8cbb3dacf20c3662dd698a0dcc6d530a703e1a7de0f94c76f5a0678edeb4230dab403faecb (by decide +kernel)) (s 110 (k 5 7 11 0x5244e57931ce4bb94a6c5c81538cb172095f6aeb3db07bed4af1419c8c17885695781b7596d25b84feb4763dcdad9325c248fad198e6bd541ba60f062d3177515b85b15b65fc9b8d3a6547db35cf3d4ad0ad4af25c19f0eab (by decide +kernel)) (k 5 8 15 0x3b4769e4fb8d6737c63ef798ed49b87b04ad391d2dde55f46c841d564a4b77f2d7e2b38ce8ecf986649630c98c4896f1c369f0a8c4c3335e07a925f6ebc6281d874121cca9e1ed96f3032a576ca6c73dba557f71579c0ce9c2d83f287319b45c385a2fab45b16a36cbf09ea74348153c3da671bc2d067c762aed9b3d4ccd2ad515c6321ea44e85ca9157bdefe4863c661966e4ac494c19ab341b2a1e1c26cbab65a935cf0364990e3bbd552e08731d57c5d65af23864ab198ad0af54727cdc3118c96006d802cc98f5ea6489dd2b0b91ce6a559032638bc668b6de380b81f8184d0a35674c121b52b04d1762cd9a0e06a0d39d2927ce4bb8dd3dd2732db81a069f7d3dd67365266e3aaceb (by decide +kernel))))) (k 5 7 12 0x84c959e2c4f0ce1ea9c3c5764785ce472ac176017c7a24f80b58b3acc7eb554394e37f8fa3d13e5ea4c9fab17a5f2419d21709d55623bc9973bf123daf8d0bcb8cf1d890f555de16af4cb2688250bc4d566cfcf8613547cf120b6af6a7013984d62cebdadeb (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p129 : Impossible (0x420002000100200000080000000000000000, 0x1084230242100021000000000000000000) :=
  (s 120 (s 108 (k 5 6 9 0xa543b9fd40256db7c855899a4d2c3aa5a61cd46b97539121725b1eb9342f4cd189eeb6380798d41d5717c3 (by decide +kernel)) (k 5 8 14 0x7e57245ecd148fc4b9a2c773252d09e2f40cf726314df7fabd5e9b6916978974923f8b05b7df92c48fe2ceb2ad733348b953272764e9a118c468df6a49c9f89ef797962614c52629bc70492bb56ae89d0da5aecccf6af581115d6d33fa13c46f17d93ac8b2ae06f3596af3e3c54187585e2a77b2d9a71663bcb2de2c13ac8b6dac14f2cf92170a0e6258aa9d4ace6982f6a1442645baee4b9a4d52f72cccc7bcc527b42bbf3654a785c9247d81aeadb6a9e0712e940e758d7753f0f8ba268a75c54c7d960459df790bcc3705547630438eb54b45738ff4948b52d09a2d3312cabd183a7751bc19c0c70af5dad920926d3bcab3045e170b4ef96ecb6c9d999c9275d921ca5d9bd76ba5ef2bcd468700e25e3d96e663d1933 (by decide +kernel))) (s 126 (k 5 8 13 0xd294b78d12b5724edd653d8acb9cc2e1614e54389590fc6e5fecef5191e62c9623f5852aaeef5c65ef11bb375c06744e9711e8f93f5da809996bb64f8cfad8ec470a04eb27b58a8bc0d47c58652f09aa7851d44efcd0b55e9a5df4e15824bbbd635c6456e108f8669b6e69aedf664b41d304d2d3a7a71e20cc675a25e8c912db5eb71d25ef02e92195ee25e9ef6b9d0bb128c6b8adf38f0426f9e3a53405dfb3c374e3cd4bf342f86e9c78633a6ea092e3d7a22babacb9d5745aa13e1da8272943d68588c8b (by decide +kernel)) (s 135 (k 5 8 13 0x6dbddcea4f4bdf6f1e87aae19ad3a6aff21def237a5ebb4f8d5c974a8c5a1dbf91196d62f49faebb49695dabab8d2698ee6c6579a9006d5d332aed5178f3a41a67726392c3305d1eaf67a13f2ef2fb78b3a43da85746e19ee1d2576ad5c97ea1c46ed5e5d132da8a831dbe5a29f765bb4f24bd4b052f3ae4b2ae068f11d020db746697a297742e134c7bced568ab9e7036bba29566ced616d689da95695e35df8f3ae1dae17b53a6fb77344e94ab366d5a0e957ba91afe3eaba51cb177bfc530faf7a52acd28dc682b727e5e8c7239ee62852532192a5f490601708533666963deb85ce57bd0110742b1ae2b (by decide +kernel)) (s 114 (k 5 8 14 0x9c9edf2f3930a4e976c9befcb3c8c7d977c1f391b943cc86cac463e6babe9ae3a6b571e7237afc24ad06c944e8c534bf2135bad7bc56f0c8f643cf76a53b2437da3c5ae7235f8ed48f14e8c46d2e1feaf722f0b5c93342e798a71f398de7d92678a1515c26a144a42cf3ea6ccf3aa04c6b857ac3b72be7bca0c53a3131a1633bae7f9f3a159e991e66926d24c5c66cf148f3c58bc9dc2d92e69b2df3871e6699262efb6b923e57c75ce09e0d148f3c1a95cd6d2e219d78d15074ce542ff3f8d763d6f992ef445c7381be4f3d7c938d9616f1e49be5c67cd923cfeb (by decide +kernel)) (k 5 7 13 0x453be66d8e36ecdd28edcf2159e5bbca99742fa312e32c7bd60b43b8521366cdd13dcde84679a599a37bd6dcd946ffe711fd715b2be4ab30eb4ce015be8f52f91e795cdf79f6f79c1da8f76e63b5d9ee5886c4ae75a343bab5ecb406b9e389c0713c4b573e3b3a5a6ceee945ad1bcd857adb999381eae54df4340e64c1265db9c2813fac8b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p130 : Impossible (0x100020002000100200000084000000000000000, 0x401084230242100021000000000000000000) :=
  (s 101 (k 5 5 8 0x3d5103ed42987384e99325d4b01a14f078a4a14c19ecd1eec16b751ae6563 (by decide +kernel)) (s 95 (k 5 7 14 0x891a22d819a33b7524dd7745a5a37b7e53332c3215d2fc0458a8d08b8b348cd5aec2edc2ceb7509a35d6fd18a72bb56bd6fb055da8a42bb51249375ce334ce598585ed72b7e24ef42d734b58f8322e09a28d19e6a75926fb1265981399b2c33ea6af7ccab33ad0b3522d4b7519b37a01bdd6419a996ea06f6fc61da8d37da37c323c9a2332f12b791603 (by decide +kernel)) (s 89 (k 5 6 8 0x373b921aaf8d5703158e6692d8f132d17000f4b4da2dc2b8cd82cef8a7acf307e1d936ddc0535ca5623 (by decide +kernel)) (s 59 (k 5 7 13 0x45b2f92679b67ab35b1ccd75d3de9f9bb01314a304d8d939449513588f076a368b8df6ab592c272b44cf41a572b9943992330e72ad58c6d92a7e1c6972e7eda214b4acd6bf7b6e6a9364695ad64bbd9b07877f5fbe2b06336dbad6ccc528a0712c1a6e49de30cae19d97608cfcbfc629e2e1555230da99f3 (by decide +kernel)) (k 5 8 15 0x1151abdc8b555511d2d22eff6aa242a23219a9b0689234ceb474ba34121816960bbdf4688ee560b7ae72ddf4fd1caa92c6690ef837b8d0cd3e416a3a5938011dabde2415d72b5dcd35accf73d7e666b566b37afcce97e58737e6aaf78b78ac40f21de147339b6712a583c5bc53d60b1c4685b246b8570ef7b548298319a19c2d6b75c0878d3b6d2af77ac9b6190af82b98882c8b8270a2a91869358b99e29d0c3cace6b7714c33a4b8e938301a208b4749d3c8b2bde68b8c1334a96017297b540ed58e34d19ad1acae899aae52bb590b58b3551a1abd715a13 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p131 : Impossible (0x100020002000100200000080010000000000000, 0x401084230242100021004000000000000000) :=
  (s 120 (k 5 7 12 0xa9df534881907b162b4bbe20ced42f063176a17c8dc619cdbb910d995b31fea920e0a77e974ae70cc8e3985679516a338cf107f782b2cc637a95ce171569b1ad4b2563a64ea4b1da77886c5685e4a0ccef2cd85325b5b52cd856194276b6ba7df771956aba5cc0a8c6ebbae76002d361452d2b (by decide +kernel)) (k 5 8 16 0xd54f62457387342e0344e0917d7c8d518a50b2ac142b4ca5e8aa7d8c198d93870a2664964995970ad91199e83dc9f70a6e5060364b61aa892ad8d2c9692a588caf550af72c745b06598d93870a267dcc866a07e2638ae1c336332fd74f2216f8a01870b06ae922b8332d89d264bb119f8a0186434a6091e0ea9933307b9c56c9c69bd252be8dab51e2aaaae2fe19c66a980f4b367aa87e3f133aaf16c39cf87db0775b95e118ccb2563c2f39a5cead38654625c5635fe55587abaa5dc6fc0c3c48de6598f5517030e14cb11829a87007a5eaa2a7732d0f0a0186459d63352a1586479292db7ae7003b8a50f52e32c5c56199c8d296b34128711873858f8332d14969365a1ccba5b2ba4d98c33adeb (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p132 : Impossible (0x100020002000100200000080000040000000000, 0x401084230242100021004010000000000000) :=
  (s 108 (k 5 6 11 0x2ae6696b9d8ec48a1c01e8e54a829462592655d99a58e6962d46f5be400adeee4336125eb118a8d08b (by decide +kernel)) (s 101 (k 5 6 10 0xeb75883f0c1381e5380ebb593966ab80c1d18249facef362e59bac41f8601d8623d2d76d9fcfd9d2f131f9001cb9d36b9c398578593d6b3ac6984d0a53e123410d5870cb (by decide +kernel)) (s 66 (k 5 7 14 0x218412bc8660b75b01eaead338137a2b5e83aa3acb6967c2b91c042fdc1bcd249882be01cad675b0e5205670511867cbf5862d0b375b0182802bc28ebd2d17f3830447aa758ad31db8886779d3e9e63f2f5b536ca532f7db07419d78d88cb45a8b6eb70b97ca6460b81fb5b2eeb70cc55a9c2853b533c862c8b (by decide +kernel)) (s 59 (k 5 8 12 0x229dee731a1cc946b94d7399725924bb871a9864914d2d7a6e6eb62798d34479094af4b2da750352f3be6ba56bd06a3b573e234cb385dd4eb01b0e9992a5e879221ec1167cb92b52b0e1d6934e87294e3918367925074a64c3c1c0f103b5e734cbb583a280c8b43dad572eec315aac720a0b5cd2b2c8963cd53bd8634f470a07e2d2465549b815c1a4d0ab19962a7dd4f5a22f2b (by decide +kernel)) (k 5 8 15 0x5aa1112e467e8444a59a9d07382e0bab428a5b126dea82780e684cd713bcb9f649325a9663048d01235cd4cb419a50f88370ae6b4b99d6c301a35eab149dea58f0d62ed5a588422214a97b90e704f133c54eb853bb052c53a41cd099a8aad173a9a2a1db28d631fe6a598f79e8f12233c5355d48a58720be267910aa966324e9c148b0ac87aa7926007382e29aaee110e60ac5a1324e9c882b26d86488cf14d5752d17e07382e49350219e44a598c52b921da3c0e6d3247ab3f2427bcf2b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p133 : Impossible (0x100020002000100200000080000000100000000, 0x401084230242100021004010040000000000) :=
  (s 74 (s 125 (k 5 6 11 0xa5548aff6295eeacd1d4d002de286762294410d738ef3d5a359a90ecd48fc2e09a277fedb4ffed6664589156334cf2204fa9ad508ed799ab33155667598dd6c0730133 (by decide +kernel)) (k 5 8 16 0x42a1c106f76259295e4c950ad39c291f143cf534b4ef51ea415190e9529885c8ac529c4787b01a04c8a5514af918562a67e6606956032481321eaf75057da8b30ae723dc8b31d2b777ac3fd281349a1593311de8d19a33bc2c58e60a45caa289355ae93c1d9cdb4ed97ea4a31bedb69b21a5179baa5e29b3c974f2188c1a932ac9204152bde89204c8979a295e04225266301a07c5c5c1de932cf730bb6954735e66aa4c99829475288a9431828de432ac584a4cc2b1adb258f9992d1476e0ccb05d3c76b560a659d72b6a2ce2b36987c998cef131c5513cd74b2ac2873a7b04cc860a5f80afb52660984bc1d3cafc1e1ec8847fcdd64ec94a0df202b248108b7b9a459e118d8b (by decide +kernel))) (s 59 (k 5 6 9 0x89aae8c256ac15aec073e3fd26ea36f9a22cd18e35ac669b703cad1da0771a0c932319ae094696b3ad2b4570335c22a4d71ad78bb19b27b536ca55ed70b5d5324c9fc783 (by decide +kernel)) (k 5 8 14 0x1e45829cae28d26ba30cd9f00b30cadf830b31ae7174b75ba7e8c32a345a59f0388d92c048d2c5bf3f5d3dea39c36a34c06967c0645b25937fb47c6c924d7779a9cd868d46813c64db34ad413c55a01a135cc977668e1a590a37311e6696e778901a2d122cde666b826695a4264cc399299e746b2cc13bc59cadfdac42cc2be2865f9a2030e64990031639aed42f0704c06ab3123a93b50ae1952f63250ee49c1c162cc322dc06873c185ae4d2238ad99ae45bc8e24429aa812c76bd4e716f1495a130660a14ccb05ae3295964b294c28941cc950badf2a1cc93a72226de570fa9dee3c4c62cd668a9dfa3267998ac2b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p134 : Impossible (0x100020002000100200000080000000000000000, 0x401084230242100021004010040100000000) :=
  (s 22 (s 98 (k 5 6 9 0x313152b2752cd21cf11a16654ac5684d26d51249be45958b33315856335cfa9d3e460cfe68a54fde77b492a58b38ce1663 (by decide +kernel)) (k 5 8 14 0x127785729b6b242ce2b065b54815a680d2d7e66d3f55ed7eb8a52ff98f335b294a126ed4b987066e2fc6ba5caa78309ad58cdccded319d614c15da940e65931a57cb3325ac7370a034eb14c1f55f06d5fcd866a59fa4d9e8cdb259f4648c06937458e4df176034c5531a00eb33961ea469f17a9852662b42bbf315afc3e6ea5c0a48f53c59d689a4f99a8832c0456e34ca387c5170198cd318cd8a0ad329913d33b5faec4a8319223255201e2ec5387900340690fc8ebaa7099e493afc70f5e352054b3b85d6d0a26de3a443e9be59d634cab4af3359e2c18ae66b274621321484699163cd14b8a45343b853f5f1e0f3208b22baac4b (by decide +kernel))) (s 12 (s 59 (k 5 7 13 0x3ab504daa4a7537066356f8439b254b956afc46a67d53dcf7353fd5fbea6cf2435ad6c31cdca8cd1a82aaf836afe60b7b4c8584c5acb3e33500e4cb4669356beaf17145cdc72a99eee27bee83d51bd92237192e2fc5354fc60f46c124d33c8b19aeb75b86e036a980e4695e66292f551ae54952b4488398f3c1998aaac4b (by decide +kernel)) (s 101 (k 5 7 10 0xa5c57e47209a2c90a6b484c3be26913c13c509833ccbb7153be2b461582b033c15ce75973d5b87aae6a391a66a75ff3f9ae70224c8c9b60347ffa7f9ae7b1da88d93ab4b9b834e49a1324929d65cd4b (by decide +kernel)) (s 108 (k 5 6 11 0xa54f34f5e1de09de64b0ea7927337cc52bc6679773ccc770222a9fc5f561ce5468c5a1315d3a81bc124b1cc69857990c857c0f5833 (by decide +kernel)) (k 5 8 15 0x54d3552cd21ce0ba277faa97f982780e62914d8d8b427d924c96a798ed516a96ea43d52db21ce09929de9df16192538c17ba9297cb0e684e1320522f895732c16b05d2cc8eb0ac55168d344eb0676b8a9619aae2952c06bf08839c13153bd153bb052c52ccf20e684ea6977bdb881c777537f9a9663de7a384558b94b9cd4d727705e98c39590c59960ac792b1e85c5215830cb26de35358f2e7535f8694261cf79e568b27cdb8e0826ea0a578109a966a6a84c39866ce8a79c1a96633ce26b0586429c13a4b50ade7cef0a6cced42bae52b4260cd56cbc91dee711aab63318562ced656a6e0d4b01ba2384555df81ce0bae5369de230662ac59b54b09a40ef1aea6a9f83150af801998f0b (by decide +kernel))))) (s 59 (k 5 8 11 0x355d70186e56adfbddf85ccd415aea4b5be48e214f5da4bf662d6c31cdcaa9e0e2fea9ebe3648f34ce2fea8c3c1ff315a791677cc12b4f22cd4690e5bc2b91967e1a5a1465a33d58a63ae526ad332e56ade7597371c2cadd2cd64e45e64b3f237c5f33ae29922df1c065cad6a04d1a7e0eb26d96dc00c8eb99ad8cc99c07a9156a7e094b3fbcbe0d33ae28878fd5bd26df3b530ddab5301a37bc6234af331497aa8d6c94bd14398f3f564936204bf56eccaa7e3062a34e28aaac4b (by decide +kernel)) (s 83 (k 5 6 12 0x59d21a31e640a45f11a56fd2323ac93a72224e9c889b795a6d539dee711aab63318b359b993bf464cf32191aee3551ae2b (by decide +kernel)) (s 89 (k 5 7 12 0x1adaa56b915a75b8ca691c9be6b6f9b1e7415f15f88d96880c39a367e2c935cc735da8b459a1783826035582a475262b81abfbb6649a4d7e38c59d270616b93488e2b666c91dfb1e6af79966926e75973 (by decide +kernel)) (k 5 8 16 0x1ea43a9606298e664ebc514ebc4fcdb245b1e2a0b7dd8b32dd74611d6c9c3ef149a935520b38a5cd9c6b7988eea694619da3858cdc3c73157bc111a175340f8722d4b5ce2e96eb74fd1ae546088cd2947e619d3dea3994d43d2b12e46b31533fa1a6eb46b00c8b0e704f133d169d60a6ae3c726e0ff9dada90ed7464bd02902fb051dd97352f15f91c1afe666b2552c399333516e6b859299e456b6b7decf6ab5e8dd72bde66b858a9de4ccb9aed3bc68643bf24b737ac48d7320262b6086792712ee218675a168a2a2df0b0645a9663 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p135 : Impossible (0x40000020002000100200000084000000000000000, 0x100401084230242100021000000000000000000) :=
  (s 101 (k 5 7 11 0x3768865439971409d3e1469b2e9f3932cf9ae6c02d11a73da63b7d7cbf91f3453999eb91115c9345b801815ec38d960fe780d3cd6bd45625c2a204759389f4b81a2db119960908d39b241aa634eae0681e28e97ba3a4a4f46c3 (by decide +kernel)) (s 95 (k 5 7 14 0xb5153bc937a372f33d8a717798a70b16799220a78919b84298264b45c5867b252ac8766ac7b562f799281e828b8a910b384ab21f9ad4005bcc334361bc1249e1623b5e6ebbdc6686429e16ccc1327a9f12bdf56b8820794c365dca56c18869ab3248d77121d830af1516709b9dea58e47f15dbb672b814f8c853b26eb4cf34e1ec8906ca05a93 (by decide +kernel)) (s 89 (k 5 7 11 0x6e68b8b373e3b51a5ad10aa668b351927c76334c11bbe2d8c66a8cd3c482eddf44e6486f58ccb65c003d2c66c1e77ccdc115bd6cb87be6405329b821d232e1d8c9345ed4598315c1623 (by decide +kernel)) (s 59 (k 5 7 11 0x2726a8351addfc19304eb0eea6b63b5070705db3b2dc24d93d4ef4ebe4014eeb4cb11835de4e208b4aef32c4e28bcadf27b5826ce0ec00f4b7a24eb90c8eaccc66873c9a28b70e2b3fda0752623b56668db9ba47e6ccf2749ebc1458035e7a36f37bbb5fe6a4c8b61d255b8344d7297b8ef6a5192f5e0c4b (by decide +kernel)) (s 53 (k 5 7 13 0x2f2ac520574a8748c869e5b28d0833d948bcacf304350a7b94a75f2c399e5abb5d3c57aba7711ee447ecc22f468e9e4595ef3bc80d7a3afaf554f4ba5a2f01a66cf3399eaec25f4933c059e838613773d5b5703d54a0d22d3ac52e5d80d3d1cae5744d32054a14c1b205876dd29896b1662966250db8d1ea2b (by decide +kernel)) (k 5 8 15 0x310503b1c4bc7af016a838a22e12a704b0c46d9b521de6559a9033a46434f2d133c8b2bdca835b2edb82cde84c334c93626c8effabb734f10d922f46eb74f22caf799a549abf565059a60f7e649d21d1ce183c8b650a01ed9e3b041b6439c0c16b0d53678a531a5510d922cebc58f1a7a3c54ae3595d13dc86433fcd46f9d39d8ef274f59cd11a9f7289d6c305f5daec5e58006c875e96d94387015c88ed79b659982af7d2526458b3a50ae3b4686af5c1715dae9f4b9cf4bd282d63c8f1dd86749b73b5ba79147314f1785c13 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p136 : Impossible (0x10000000020002000100200000084000000000000000, 0x40100401084230242100021000000000000000000) :=
  (s 47 (s 111 (k 5 6 9 0x10a15d6877a339b3fcc97b07ef36cd17e39a457f55df98e6fc9d2e8d7bf17793a6f49faf49d24efd50a759bcbd623b5c89e39b06d7ef1ddbd6935e6cab78305a93 (by decide +kernel)) (s 125 (k 5 6 10 0xc71237a974aabb3419aa88e330593b13da6d7bf79e505307d45ba9596ceb070c85cd96fa88bb364d57c19d5a8d18ac7c3 (by decide +kernel)) (k 5 8 14 0x52ce5aa4b4ba1b0784fd6f5b7764dab5697a30cf1faf026cdbeb2e4b4f7ab180d39bbcec7b29d2e0f9bdb1fe8dea62b23101e0ed3990ee7a474efd588dd6e0f41363bc5f5c5daf363ca433031a74b5486590fc18c06a538e1dd974fc192702979915ca06e6329ba425230a60a5038c71cfe64796ac344677a348776cd72c5ad7aa47b551e9f997ac44176b588568efc6690ee123432b9d8ad1df8cd21dd76ed9a10d2b7a53b1f13ecf66db9ad0a553f272a24bccd355ea6857166ccd7207a30587728ed1703e0b87193bc331585375a003275ad6acfd5bb9569ed9a2e74f588f2df9ea8021ed8e56c78f1b3f17551c97a5e2e290ec18f5c73 (by decide +kernel)))) (s 101 (k 5 7 12 0x2a67c527713e77a4ad0f7c5875cc069f315d6ff35cb90f884d730dd722bbc5fe12ef0b9270a15d6a1549ae457f0a4bbc2c79ea44ec3a66cba78ed1ee34f11ee65e32344e9cfab33034eb8ad1b0e59ae63982c7f5d2d1c3e1366947a8ac4b (by decide +kernel)) (s 95 (k 5 7 10 0x52c7ded5a24925799140c6681f475ce32038926f840758d7d552196454cf17ef45a6e57e142ddf4634d14157b9dfa3b5b8588d1bf2b61cb349bb99a42dce8f798a50f07d1ba3a26935a8abc4a8d779daa93166a3 (by decide +kernel)) (k 5 8 18 0x632a07638976ba4b541c51176ac7d1aa31182e6559a91950690d3cbfccde3595bed2da27f6eef5c54ceb6faa96814689168f734dff32cf2bde78f5e297a3afac06fd02a3366b992f1c75b61f9a2f7054f4ceff799fe7995cb0f89e67c70315151a7c76ad19ad1acae89a640b166f3a0a60ad62cef6a50db8d0d5eb8ad09a2a1c54eb1ae6a9523d4b1f4f100b57b91603a4db75bf46caad7612b96651d4611f1ccd6d6d9d9f0992b2f832364b3e68d841a57b9ebda806b248b01e22361a8e9387caa966ad5058965582f1127c633705cde1a9d542be0f1d8c14c956c00f4b34c11df14f5aaa1e4991857b9bc7b1926a680c17e28e0b11833 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p137 : Impossible (0x4000000000020002000100200000084000000000000000, 0x10040100401084230242100021000000000000000000) :=
  (s 101 (k 5 6 9 0x281d13ad8e9b793c9826fc6e6ca23d2f1a6ef5e348699a56ace1ca49281e14c19a275c332cd224f47348e95e329dcd988e2b (by decide +kernel)) (s 95 (k 5 7 12 0x12746c1149ea991125eeaebbcf3297a93a6655a664e07c9aa4e2d940f1490f78b41d13d9a814b95703b5b528c04d48023b155666bc3156bde62936f8cd62b673ad498b37523cb7f55ee2b4bb32f72bdc0845e572a67824caf691694d940b14c1c932c61a0f0b (by decide +kernel)) (s 89 (k 5 6 9 0x3730059148b5286c1a78fd4681951f8d33fc763e49b26869335bbd832c1203d2c15368b70ae3360b3ae1c115bd6cb6744f5286487fc8ea04760d3382d943be1623 (by decide +kernel)) (s 59 (k 5 7 11 0x8b2c75052b51a646bca4877d41197e375a99a2e8ae35189689de3f117b304fd5f9b7325b18297c9ce947a5c3074e5ab772e649eadeb24c563a34f213b2511da56a3e5b7b5d982b240703dcf56c311b66136e9582a5f5cc401f794987060ab5b3359b6b65adefcf32f497b8c8b (by decide +kernel)) (s 53 (k 5 7 12 0x4a7af01af5f5d77546e970d4e6ce56fbbed8219eff21cc53f4a1bb810978b0a68bc37bca896af1724f26d28ced176b90ee39a4d1bc6861ba27030499ebde13f5c27af5ee0b4cd862902fc5bce5689e566aa78162cde7414c155b2c161db74da95b12d62ccd5989436e34a57ae2b (by decide +kernel)) (k 5 8 15 0x295920722ed487ec9b9f92ede5b3119a5491c65b043b65b50ae34e0ba4a57c059d5248e938029e287314a62b9913d8af1ef368b58b79a0e89c0f72c77532c53d4e2de62a95c6a89e562aadfca9bb2a93b5b34c40af3b524fe292ee99c7334ae56bde6695a34ad6f30ca9311d9a66f83b77e1a296e7bcf152633bc50cad62b358a716a60d333ac876493bc77757044f023bb6e7e350ac78af5c162ce942be64d5eb82e2be491fc9ce7a5e560fa525def295888f1ddd28a60ba524ddf349b7314c7314f1785c13 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p138 : Impossible (0x20002000100200000084000000000000000, 0x4010040100401084230242100021000000000000000000) :=
  (s 192 (s 116 (k 5 8 16 0x2d7b22509ada83ce7d91239b25c4b2374a9cfe761ba5fbd035394ce58b3283f666b0499f14735468321826cf24e574b35f13f56efa7c345ce9eb0511bf35c8b78a01b951453699e821de14734516ce4ec4f6fb5ef11bcf290b826cb66fa541b299656034771cd6e7c40af5a3a3cade76a346a860e65d13b545eb1670c5684d1b6f679a8f346588792c095a644b2ad95bbe9f096ef4bd5bd6c911933 (by decide +kernel)) (s 61 (k 5 7 10 0xd229382b1edba500c1e0d459d2bdce97c33155ae6b04f22b9798ccb1ac57af15e2d0e491ae215b6392c321932f8ab297917231a7b93e59e2924e92d332aff68b385267f582092ee46df33ef2a677522e46abc5e8ceb (by decide +kernel)) (s 160 (k 5 6 12 0x59bc1469a31b6cf21cd2375bc6963401c2654e6950316a146b21cd30d94ce34f8b87d5c68d3fac17934cd1002ce1c2f924cd86758658e471a42c77ae2b (by decide +kernel)) (s 171 (k 5 8 14 0x8da77a24effa78b669e674f2340b41dad57d3cf79ac16692b35a79e795b8d9ef20e90596e36137db8cd96cef14c979bc6b2b15b2e1358f3dd09fd3fac172f86bbad4ecb94a9c16d930ddbe2d4e70e8e69da817b5bcd618bb8f0cbb502ec7fa60b446b0e69aad57d3cd73ced6782a87e56f91e6b992ee340b98ec980d5380d1bd8245d3384d76eae46e6669fd3fac477398616a765e2df56a7f5b24ca798e6ed477e47acd81b0358625d5d0d14b0c4879f5de58b4f59a3b88bd1c136ca542741ccabc5a35f4fb57ac198acf7053afac99e93 (by decide +kernel)) (k 5 7 12 0x2728b693304d9ec11cac1377f7125d976efe59a1bfad136571c8ccb6daf7924ab83e14272b22cb69541f08e691657c5fac5649900056db38cb736cc1fe86bc2f5c365ba26c913a1d192ec7a679148dd9fa8d77a2658c57e9558ec5a33ac5235ceae6dae17951504dd44e97a2d97c39956034068d37a3a066b3457abecb033c14070375bf5933c1de93 (by decide +kernel)))))) (s 116 (k 5 7 14 0x4752036c60993fced4a324c9c4799eaf551aa8d7c4f86b668b9d3d6abc5bf35c8b78a5ce562e9643bc28e6abf403fa8421704d1020a223bba5d28e739658399f44ec78a094388deb869bc21de440c69eb15f1684e554fb659e88f3450f2c9592f0257ea259574bd7bdec911933 (by decide +kernel)) (s 61 (k 5 8 13 0x923b4cf4262b40bacd66d9b2a13e2f1c51a8d04c9e34ccbc76775a096e0d24ea3b1337338b23d1b2d8ccb358ce36b629e4603f575919d7a58a91c7693702dd4afbdb0783384c1f4133c3de2578a91ed6dba8c1980d604cc6f7bb58f6ba5f1311babadd2416c9cbf8cfff94bf25ef1c94477fb48776ff8675779e3d4684ed69b9f00fbc666652f7195645d652f53d1429d8559bf11a61f666fb9da663214f33c5ec75dbb668a37e053e3214ec98aaaa5f814f5506e14f0f68a8abcc8b41dcde381663 (by decide +kernel)) (s 160 (k 5 6 11 0x29cd2175b20fc321aa6ca65ea689d87a58d2930743ce48eb4aa35cd30c54ce34f8b01a9cb2ccb174b6984c619d7b34484f2b466a775059b439b31a5975031e958b7ae2b (by decide +kernel)) (s 50 (k 5 8 13 0x2db264de6b8d07366c9b3ee3eab89b36ff55db04d9ecb7efccf0cd9fd38733c0e6c56a0d9926cbb25fd6b351badc17c477fc932684f1375f6488fd46e163bb55c9d2cd28260cecb6a70984c83a32e7982d04f1d36c1f6cecb24d17460a70fc1daf0daa49c278e146582f0e25faa036ecb65b1799b248b724f264bc2dab822ce06936f2465c0fd74f1a764cb267eb15e0efd786b570e327068383d2d260e833262d63c698264b3676bc76ab571b2479b2897f5af3 (by decide +kernel)) (s 171 (k 5 8 12 0x36f3a7a8d5753a7e8d7af89ae50b8274b4af5c938477e8b5098de9c9290ec812a134a713c502763cc8131d8ab2e321fa2c2c324e862f79e65c8b340f9630c92c5e1663a5863777a82fa3518e218beb99566a43f4398cd3bdfe6c91c684c8b04164fe4dd7c76d96c06a5beda4b5383e6628d9a0db2279773515a6cc07193145f8b8ae1d774dbb09262e1359b3c28d7958a57235a0f33001385bb38d4962b5b971fea02689ae5c72332c7376a3bf23f46a318f51a07b2ef361baa371e704d14a6b80e6559246be9eb35eb0668b77bc73f68a890aed723bbc2c99e93 (by decide +kernel)) (k 5 8 13 0x292679ad0e2aae40f426491ac4774b73ba4a9191570324871a94981e17736923cd970795a66727dc780ac332f32ca6cc564603266b924c1cd9c562b45235d92f58299ef7d96e898aa1c2bdcd4a21f164b11bb38c932c6ab25f1365f2586c4758a46b9d2e68bdae17951504d732093b7c11a5e8a1ccab64ce628476558b85833b57bd6688edff2348eecb1de932d77fb36fbb5e390db9933c1de93 (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p139 : Impossible (0x40000020002000100200000080010000000000000, 0x100401084230242100021004000000000000000) :=
  (s 110 (k 5 7 14 0x14c5e57d293359aa7c3709be34561c5fed148974dc924cc52eb44715e734278e66971bfdff3f107462b52f739cf01cd324bea2fb66679f55e7fccb259b31a3a78771553f076099b938585a8adada9cd85d620d8ad53e23274ae736e7434f460ba79803d95aac6940ccb2a2cea354e258ac5e23ac87722d0b (by decide +kernel)) (s 118 (k 5 7 14 0xf980c7bc9f78083c54fa5f5e220b3a1dc0b30b36cec4e7d58a3273b105324e90736666cef3f7c2e5e646182e9714e5eb24713a1603614cb62d93e5f73c4390a2dc39834a60ba7881c98ceb8cb10e64635d720377385331b2dc72e304b16958d3 (by decide +kernel)) (s 126 (k 5 7 12 0x228745919cd9165c2b1f959aa575a02529a386abfd32ee19a1b658672b054a6197ac69d580d2bc1529de50fc509bd62322e5686e7342e29c4ab0acc98dc982cad96c1659b17c5ea4c839739f3ccc0c1227b2cebbc8dfaa3781335d389659bcd5713763d62b508e7024211928d3af85ce2322e2b (by decide +kernel)) (k 5 8 14 0x52a9f6a734bbc9741f0ed54f853221b86d74f862bf2f1b70b5701be7f8ccbe1b2a9f979d32429b1703cca6786870c8646bad3fa3ac158f33c73c76a92e959962cebfa603492c4458678b9a76ac792704cd2a2ef05e654f63c2b1fdd64cfcc9d76cc725dd29ca4cf02d56329de49a520e0754f546845c7ea816e4289cc6915ca8d38f8ae1b6d1afc4398ad8b0ce2d43f162d2f07739fa43952206bce1949f3ca6ce9f23f26658e514b215c8f548fe2ceb7192d931f07d523d06c983b1e7464d92c47483cb75b4dd0213de79454188f528445b2e9665873 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p140 : Impossible (0x40000020002000100200000080000040000000000, 0x100401084230242100021004010000000000000) :=
  (s 108 (k 5 7 11 0x791afaba9d5618131ae33a7e2e55f924064804fc1e46bcaa736e62b4a829cf834625e641b932f35435cae0c32196e625bd7593ce1d4b7c8538cc16237c8578282e6b9913c298235de92b4260a5e559290ee3faf0ac8b (by decide +kernel)) (s 101 (k 5 6 11 0x1d44e0b75b20fa30cdd44f54c0eea7582f1fcf440f355ac0609d7a580d73d2873f2a5018e6c981d634f15ef1015c971439ca6a9857067c33320e82b6dae70af7b5cea4d5d8ccb (by decide +kernel)) (s 66 (k 5 8 14 0x4252f90ade46d30b6c0cd99677d707221307a4e8c47e582eab9c1619c375b65be36668a37f13a9301c25af91ae734d8fcbc29dd79b3334a0aa4592d59824fbb9d2ac9499cd13f97c5a3659b6c20c76d37aaceb05a15eb6c8c161b80d1b3a355c2f17100b0751ab38510a4e3215f160d32042885261475b0e32058aa391ea07c8f2fd5b6c332cb9e4aeb7e00609d7a5a2a07da15d87d7a2a9070474b75816eb43301c2806ac8b (by decide +kernel)) (s 59 (k 5 8 13 0x3b7c889321c619e56bc9e9792c9e741cc69e64dbc9e4a75b563b73879d20668a85f9197094bd1335d87f953e91adf21a66cc768d7155200d69c3999ad554bdee45fe60cf3297f9689a4927f033715066bcdc9f56593bd4e8972e0c61da8d3b2e99b650ff53a4cad10ed560bf2d55cb8a5ce43b450660ac77389684dd52992fe4877e44b52d06493ee6ca5c1ca494699d61ce060b5e8705be5a5d4d6a21ccb0507293cc9283456a3264582c8d064eeb85f3aea9cf3b5326c3256bc394aa5fe6f7f4ae7915ced5c9a5634f4603692c79bcd7cb32e175329ae96b1d0b22f2b (by decide +kernel)) (k 5 8 14 0x148658e659771552c921ce0bea99f09ebc8b0aef3008f14b0cc63913c6bc24298a4c8c0f9a642bf0418afe60e83c18a99c54572983399a0cc54b98db9fe44719d2f995665b54980ceb0cf1fa419f563c6bc19b44665c29776ee1985bdfb0d1f56208bcac9b66943fc988d6be5f219bb4d8d14b84e03a0e705c26ad7f1e37c29310ceef367c04952d88298ed3e603a3cb8c39a133482a50b98654b31e2a4736cf6ac7f134b10442952f721ce09e3d7c814f160ba7912966a27f6ee0e5723c09e648fe2c39a130ca4d23d6d52013dcaf32e61956e237f9a9663d1b648fd4b1f1e264465d4d52d726787382e49221497752cc61933c8853c5cd32742e2fe3c9864cf0c916bcc736b923d59f0d33fcb42795ef3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p141 : Impossible (0x40000020002000100200000080000000100000000, 0x100401084230242100021004010040000000000) :=
  (s 59 (k 5 7 12 0x113b44668d5ee8dd544f29a631adced592eae9c2b063b990d6a5da8ffc7681c598cd4660a399c30d6b64ed705161316f7189265681562912692ec198bb4ccf728fbaef3751a71d5361e0e36c1e779a9d0b3d1aedcb3f5465a8c8e3093c59822dc66a0c4b29ad5b8ed7fbfcdb56bea9e8ed50b52c53ea2914dd76c97e68aed3964f26a135ad2b (by decide +kernel)) (s 101 (k 5 7 11 0x54c8100f4fb51a60b899f95992d7eb4e66933c69997276bf91199eb98c88e2b4e724c76850cf1db540305039d69e347271934c8f278af30a33d39b8ed6ab9ae20cc07b5d960e49aa602498241ba100053adc765f262fa48d3a481f4b12d16f17a5074bd19a98f8683046c3 (by decide +kernel)) (s 108 (k 5 5 8 0x32a9ff9ebf807382e69624265913f33c58d056f9c0f79a47681e0b11833 (by decide +kernel)) (s 73 (k 5 6 9 0xa514a16c4a79a7c839c175c83b5d86960cc32a79658f53f320cc54c3ea788ed79bab1ea7e6419ab37566663 (by decide +kernel)) (k 5 8 15 0x1af1e469fe7c2817e2c97a84b230cd8f01970adc52e3973ad0654beada88ba51ceab12bf2c38aa5e8f96758656fb54ac299a78f63d2f1fcfd2ca6867cb32e521422f2b26d9e5a94ad58f34ad717dcf8d098730c8654b318a4d6b1fb90e704f7284cd2c786580a8eeff8a598f47aaf923f894b0c92a130e795ef384a5e6cc44a334ce07d6f9eee947c9b36a639f5b1e011e5fa8914d66ea41180e95890b92a4db1a288c19a4d06e63e2c73ea63e4966cba67ea7350703d075a9d10ae94880e3224a78c88f56ad18f8b35a820e0ad675b0d15019f2e32031c9d7a5d260bb2b1e84c2873c7ee4eb1cb5e14cc6458b3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p142 : Impossible (0x40000020002000100200000080000000000000000, 0x100401084230242100021004010040100000000) :=
  (s 22 (s 98 (k 5 6 11 0x2cc9f88d3d783214cf1bc4b8b2b26dde7c3521785d1ae56f35a67912961ccaf79f2d36f2782f96db4ef619664fe79d6972963f5ed4458b314ab7057670dc5275e172a29e2c4a2b (by decide +kernel)) (s 91 (k 5 6 9 0x7e72f19a141a0ad018cd2ae2c5406aa0e2b71b2b023e1239f01accc07e58a14d57c78315a8e7742ee48aeab (by decide +kernel)) (s 126 (k 5 8 15 0x31c3cb7455a4660b71aed5add64e59dda0eec66cdeeddd60784d15034b4c7337a11283382f1776a179ad1af9709239bb542e04e35add52b1ce92ef09318652657dad7012195e0c2cddae2af7560b3da609d173c1fa9d35754c922cebc411f89b2e335099d74943e2b0a74945ae19eef2e781d245295c73b56ac69b245317e7342eea4795e15098dc99a5a8393588d33c334cf0574a81c2b560cf8b (by decide +kernel)) (s 84 (k 5 6 9 0x9234bc971ebc5ed53c08f17b37d52d469916579e4ef2bf26910b38a0af324925dbf7d3ea9dea34da6c3be29eb19b0795170460cdf2492bc5808a6ebb75916593ac8b10663 (by decide +kernel)) (s 70 (k 5 8 15 0x22fcccd4df12a34c736fceac191c20b746599ad0b8338b6492e45f9d97248d608488fab248091d645235d09f162bb1c833af24c8e33c5deec26f1f5476d5332c56dbfcc803fe799010c57d7e55aa17029182d23e2b8b726491cfb27c9b2559b25b9c660b44c2d8ed45adf26aaacd9373b8cc178bb2c9de14c569d4e4cbf1964148b8ae2cf9d2d26f1594fb62f71b55fc1b341b24675723864d9355a73752bf554b28ea902b4db17e7342f6a609809d7f31c92ff780d772013b29ab423b2cd82cc057e2f35242293ac2b426e4c66a24cc19b27af33c14eb42ecb (by decide +kernel)) (k 5 7 11 0x1336b03249d5536552018e43bc9ec9c3ad332a580f935df15a84c387594d0eeaa1df17614074f32f19f34ce1fd4061f14dbc5073c5d827589d3ccbc382d5d5315b55e928cc299240f1a65a03f1a73a499e5343b9d749e4c560c0765ed3 (by decide +kernel))))))) (s 108 (k 5 7 12 0x12a95d98a7caa9e1db0e31df233439c96994af0c1a239dd0ba2e4fc60351a2dca3f8196bde14c9b72a952a4b853d5b2f16a5ded3ce842eaf807314b1685e94abdcc771aea346b0ad124853266e3 (by decide +kernel)) (s 101 (k 5 7 11 0x3ac9c95125badc332513adf54c066a67f255aceb638cd9382f1fcb2cc31d5cf2554fc00dd40e75e9603406873f2a5019ad5cc937164c0eb1a77b6729cecb6bc2757eb404d8b33e599abe4dd5499f351b67109cf106e8565b8ed729f367c3394e55534c871a9b0ccb (by decide +kernel)) (s 73 (k 5 7 11 0x2f69ae9064cbaa65ded6a364c14a62941a962976f80e839c173553c556b350e655ea74f24c1eabdab0deb2c924eb1183345ac50b1ed58b45b6ac588ed799ad22d0caa6670b1c3234cd48b56663 (by decide +kernel)) (s 66 (k 5 8 14 0x4297c836424d99b66a99e6d81fd70f774a6a92773758dd86cda9fa89ca3e1445bc30723cbd5814b27a9b2711daf3f5a54a7aae37591b33019283735a0dec6192a12eb3883311fa8666b31f16ca17fa98f920d974cff3247350703d075a9cb3b67d252b904dd0ae1ce3cd68084f1709d70321db6d06e15ec02a59a6b9c64d68171941a284e0667b0503b6d3ac72638b5ad863b40a468ed718128e332335daeeb2762fcb25862354fc00c7275e976a65e68147f62aa7850ac9dc31684e138b33852ceb16acc2929a2828052c2972634192f1e87c01cc8b (by decide +kernel)) (s 59 (k 5 7 11 0x356439e163a9799ebd0e8ae792c39a281eab9252f71a2c107305c31d6bb6e81f76e7315e2727e4a5d338492a17af963fb75aae25ead5a134cad253d573a289ed4a5a0c76b9d0eeb830e7034cd2917ec2538da2bd58960d2692707237552e159b5688bcce655980e18469f16e3d19249b42437392d97c970667ad70f5257061cf2b (by decide +kernel)) (k 5 8 15 0x7cd1afb1eb7c656a33059278be8220aea9e2c7ae41999e3942e3941916e31552e7de46a0dcf99866f1a11799848be2c2983e414c1fe63364fc9f325d9cd56e148f96fcd578b3ae162e3d8fa44b242b8332c3285d950645e564dbc7f2a586439c17a9baa743bf7180d2282e49e2629bfff13c393c50bf252ff30435aa785389f80e68a479a5aac6c5a13c4bbe287b12966387152cd54f0e31c93c4d3e9245b1704ea682bdce6ab3718aa8b3e91a916a58a49599f90734278977c526fb32968eec46ff352cc7a334b28ef50bb8cb99a92a130e795ef3 (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p143 : Impossible (0x10000000020002000100200000080010000000000000, 0x40100401084230242100021004000000000000000) :=
  (s 106 (k 5 7 11 0x1db4af4034290e609a1a23f5e603599f960f0fd1a19aaef43587214560e65fcf68db52bc1a96f90ef8056bf7c27bd54460cc2980d5cf1322a60720b82f97e5eb09a459569b554460ce0b153cb28d019c0c531ce15ab2ca6d1a68b23d2c2b (by decide +kernel)) (s 99 (k 5 6 10 0x19983be4d50f618e7e9367c6479be5876cf56f1cd21ce49ce46f62ccb39bc965fa6c71532cb9a64af3087b175723645842e2322d153cd54f0487342d8f2a24c5fe50837a12032e2b (by decide +kernel)) (s 120 (k 5 6 8 0x2adb795a61bf5f3d50561943d5481af46a9e14c932dc57af65be300a5fac862d2b6da870540a582a57c3 (by decide +kernel)) (s 85 (k 5 6 8 0x10f1f4b4b74e6355ce392158be2d86791563cc6658ae07f38044ca8c2fb2ecb32f6dbd5eab12e2b (by decide +kernel)) (k 5 8 13 0x636a688c578babcc6fe6072331aca259cde2ea6e0ea698d15e2eabcad916e17855266477cc33f96a31096cb233e68b5883323a9b6de482355c587c5a0d18bf4124c80b5f2acd867cd92c206497ca9597e938bfa4853e23e66525fd7ebb3586537c9941b80f4b46bbe598cbb2d554f05874e84032ad9215ea4b3ac40389866463a5c0a414648564cfb9826d3ed4c705ba581c32c7e2ff265ce59633c5a0e2b4a64315a1dd336792d54c7aa991cdf97c50efa4c92bcc07ea31ab9f5c026c9743b57aa07d2e1444a479a59960a1c17649715b334da87a21df86aa634ca4de209d4f4ae16c603ee68c245f6504570f1c8f8a4e78c9743a8c1d2d299b3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p144 : Impossible (0x20002000100200000080010000000000000, 0x10040100401084230242100021004000000000000000) :=
  (s 182 (s 116 (k 5 6 9 0x651a6e54687b59c997f4eabae54fe3dadf395a74ca0de4bb120ea9c0cd287813246b4cf0c39b264b (by decide +kernel)) (s 98 (k 5 7 13 0x666668d722f8bafccc1f4bc799838331576eb915e2cea06b904b573ac1239b44ab38480d1d0569cd9235ce969e06c54d83444b1f8b1daa7cc98cb6bd60ba59d7b93ca812e32f5c562fb553eeaa6cdd6d37158ad69e73cc8e73225c822c76b5e75fd3cc9cd2db03caccb (by decide +kernel)) (s 125 (k 5 7 14 0x6a1445126d9280d2f5db832ace6c2dce0190a58fbdc6772601d61c87629c2e09de4d82116ae2cc53959a46915a1304b8eef4a0728ce12b5c8d62b6584f51bb4f0655a2db6c64cd4b64dd7c284b050dd368d5532ac924cc39aaf25bbaa9d714f590f54e23066b933ef245c6447e3b5999d663 (by decide +kernel)) (s 89 (k 5 6 10 0x1ea67dd774f01d9e0c5e836523c5e94f73aa94f1406968b7ce14088e2b367eb65546475c28e567514f5a29de8a797aa676b035c93371825c716b52be18d3 (by decide +kernel)) (s 161 (k 5 8 15 0x2953d86652f92f32d41ac075c8d11bdcd55498562a77f2600d331e66dbb53289f4b2676b70f3bdc5ac8b5b5b1d873b982a9359b1cc2bccc9fabb4352e603cc9d663cce2033a358ac99966f32f40bede031b819a7fb9261de8de347a1cdda8a5386cd99beddef4c2a83ab3b6799e3e97993acca1eb9a51ab14c51b791a34de926e4d0aceb09dae4c6a8a4d77e031b81ae4eb4bcca1c7275b5623b1dbc9538b75ce458d37a49aaa159d643bb5a5ff56235825a96a1ccb2f5a8fb9a13 (by decide +kernel)) (k 5 7 11 0x2d6570f3a0e7c951ac34bc93295e7c9a6785e270352edc3e09c25715957ab178579960b9b023eb266aa39a58bfa98d60903f1fa409166cc56911262b7ad94dbd37538367c0cebf9b2aa7dab8fb9c73d7542b5c8736ae2cc57ea99e679265933a1bea3b78b566b9361f38af39a13 (by decide +kernel))))))) (s 192 (s 106 (k 5 7 13 0xc8772cbd62b65e48474982e5445e2499291a40f0762971b4c92b2df411d8a749fdf64bce93814f850a62982d498a8a8d20679228e6d4ca1982e296a723d2c2b01ad5d6bb2c91383cfaecbcb (by decide +kernel)) (k 5 8 15 0x854beeb3e619a2d5363e901c3267e2d1f3c5698ccd8addaf2952ff2558b6ccb552bc549989e2b6503ec4e4732f31481c548b8b6cc56acc93e5eab1e15fe7eb99f1597a2d32559ae022b41ca40e19e2f162b6190d29d24b3e5c5c2aaa17d562f8b61c29962a2a04d96a8c2fdc8af5315cbc8625c5635ee52ad3ed45ae0f0fac28adc16ef65558e54f8c99e14c92d5c332350bc5636c332ccc969aaa9ff5d0dcaf8641b80b2dd9695c962ac79941c92c3eb91eaf52ab0d1cd74cfab1703d492d7360c4b4d0634e73a7b10646883e4b5705b2c3288338cbedbef9b769d8ef4b077a4e5395391cdca58ff5a4d79d24330d7381f9665ce6b30481e93925dfa979de6922363b8d1a6acc8b8ccd763e529dfe8cb2db0cd746cb566c38adeb (by decide +kernel))) (s 106 (k 5 7 13 0x6cca42b049b7aec6aedd2980d0e6534523b4463b7077197bc8979e9306cf62666097bc47978fbc2fb2c3ef36125ab8b7474639266fce46d9e94c5508ce2b8384fa4c1667e585d9315a35f934dd4fa59a41b98d14380c11c962b4dda964495a6398efa4c71a4d31542e9494d33022081c8f3267d522f8b (by decide +kernel)) (s 99 (k 5 7 13 0x4674f83a09c8df2056f37391a353aeef5e22cb7cb14663365f26c77a583bd27c99cc1d85e6f93f5e0727ebc01cd86749b535e7c9a4d96ccd3354fae1c46cfda46649c0fcb32e10cd57eae7300cf857e3861973adaa7a17452ac4645fe54fa4ab742f791085b0e323424c5826f3027cbb232e2b (by decide +kernel)) (s 120 (k 5 7 11 0x1587868bd7e893b177dc5783258b32aa62b4293214d32c495c96599201acd80a341b930862b6cf194ad56a86b64e9315b67c5066ccf0772360e0b55448c889a99b304db9264bfad79d66940759067161913c8a2b5671922b5bc5c5056e3 (by decide +kernel)) (s 85 (k 5 6 8 0x35756abf2e3e1596b1716c33c864c665b6d9cce409a80af7239739f720ea17aafa9aa9b312e2b (by decide +kernel)) (k 5 8 14 0x246e1cb207e3817f94386581171723598acf23e763820553e90565b7cb9327d96801367f9e0906f6799007a580d3ef67ca50665fe41b2c1283a4a13142a5f759f30cd16a980f89862b7f8c5e4034bfc89caf261832fb98650e0a070cf16c38c81f4bc5b9799694c864992f5b1888cc9e2b439816aa6304a0325eec956603f518d5cd222fa07870c1f48726422dabeca1c529cc1287fd609b29206fe5a59969993c13eed79952c0d39927eb1de96d81a8e2b666882d4045d642a2bbca111e2b44f091715a73449245b2808afeb45b6fea0d97820659428e6a324ea407a5f7394c3c76a22d962b061e191f6b78e3952e2b4e6c964dbec77e613327c0d469993f81e76bb289603d2d299b3 (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p145 : Impossible (0x10000000020002000100200000080000000000000000, 0x40100401084230242100021004010000000000000) :=
  (s 42 (s 108 (k 5 6 8 0x3535bc7119a916a78cdf5119121e340a6b92ee1c82f4a558ed0389c19c1799d51afd5b245b56e25a4debfc6648760ce2c2b (by decide +kernel)) (s 101 (k 5 6 9 0x31c487348ad607753ad15a039d0ac9c0497a5a65043e5808c85794ad6758d37c85794bde15c19f0053a0afd42bb558ccb (by decide +kernel)) (s 66 (k 5 7 12 0x51ab4dc869be8ae697bacdf3cc143b568a77cde821283cb449d6209d66ce4b81a247c9a03f523a2d9af8b59a4df9210db56bc075b0c76c9fc8ead5563305dd6c07a5832076c29a4eba66990af03056a6ccdb20dd8bb8034d99a66b853ad49851adf26839e5997335a806a8aad7cb66bac89deb04af3ad59bac9c015ea4a4c288b (by decide +kernel)) (s 59 (k 5 7 13 0xf56aa4b0fd54f1a74931a4db51a4306e2942fc8cb81b379264e03406a5e15b01d2c2474ac699b3067bad365be4a78287326afab7dae5c18c7b2e99badaa5e1c9ae929360fc1833a4a5e6a43fee29685a2e92e469a2997e5c0c12a760b4590e6595ae5b703f014b154180c55dbb50a509fe77bd335bf72a7616301a45059d7a394dd7d4f41a5f932c92eb6575f75aa60322f2b (by decide +kernel)) (k 5 8 12 0x33379a409868052c7f92978ac5e581d4eb0e705c9233f33fba85395a6942fc94b050aec5e6701d073426699ee5dfd50b3cb1663b59ee82d78f55b6d13f8fe5d4d2c8c630c6996009e675b0c5516d44f794f4b04a1c0711d0d31ce65d83cccab70a3aed56949e06d339cf0116034894b721ce0bbae9113014a9629020e684f322a445ceb6e0fe29663de7a3d51a2ee2952c921ce0b8a7afe3857a96398c46f1fa45365894c065baa570cd90535ce0c8b26d9247bb14ab530c52a5c24cf0e705c522952cc6caa4c53dda8532ac77af2608718852a5af31cd8a559bad33fcb427bcf2b (by decide +kernel)))))) (s 32 (s 59 (k 5 7 10 0x5ad0a51ba7a9a6190b1ad4f95cbe4980e7d6b4ca2a7df3754c946dd713660d379ad3234ef9c96998654d5272307fbcad25dbcc1beeb4d36f245be8de99fe6bbe8441037516fdf2ab8d346a33ad2b24b65ef1ac937922cc76ac73291baa5124a3eeb05bcd9954c0783 (by decide +kernel)) (s 101 (k 5 7 12 0xb5b5aadd6468c56895bc3be20cc2892a5a65684ec31cd83883724a963ccd54f61ff3c506fe775a63a4830cf4c91e326ce2b1196418f5c9301a078a0ee2583fdf4628385be1b28d7038ac945765b01a991a675ed3 (by decide +kernel)) (s 108 (k 5 6 9 0x2953cd2caa5e6413e58738276b7afe0078518909a65b2259648728d52f8b0a057b966eca94fc051abd6d911833 (by decide +kernel)) (k 5 8 13 0x1adb38a5094b1534b17e4195bd098731534a16c46b58f52cc6592cf168a75f962af7522275b0ed4336a27bca7a5c2f1f0a758d36da9347729e63bc85645ee43bc17dca1375e23ac789f23bbfe29663de7a3078fd9b7de733c6ba483c312d948fe2c54132f0659e3d8fa419f3ccb349164db7534c17f9a9431a96190789bf0d284c39ef3caed54f2ca9fb903d6a0839c133503d698909c3c02b0c857c129d232366d913fae9735b3701a94d145a65633acd267b64eb7ac19ca63203892b5398d0af5c33fc05a61a652f32c728aa5916631676a47a9feba780d1a7994da59b36e1422c39c17b513a6d3bdeb65d2c19e28300e756a4702716c7651a6b9c3a9e4598f0b (by decide +kernel))))) (s 98 (k 5 6 10 0xd699eca25f17cde3ca98e195936ff2b7a175285d1ee72bde7b9e39a48f31c674f22918b351bd7b51708f82e0c755db55c6b31e16db5ef1bc53c5ca8f7aa12e2b (by decide +kernel)) (s 91 (k 5 6 9 0xa4857148579657aa534292b0a7865d4a0c698f309aa58a14fc60d940f2a1485f445639e2eab (by decide +kernel)) (k 5 8 15 0xdb4c3e59c094e4edb707093c5464285b85326d9374a3e2dce81b857666690e6ea14d5e2cb9fe56fc5fae46f056bf014997836c88ea9924c053fc99f15e3a499fc0699ad57651a6ea6b439f1614618e6ed60e493aaa63341b857c1259aa900c5304c9f1e1d3234e1a65abe48d7b2f1414c7984d19a334eb0a6c3fe7ebeb8316ec91a0052ecbf1913c9e1df17fe176877f56af8b0a1f329b17877648cd63e2ed337b59205c100ea9853c60d6994d6a35f1c42cf565982c9fa594d6a019d7b4d320a27000e2ed92ea2385d44645aa9dfa5d5301b27b97f2f1aedb5d2dead48b1a6558295eca2ce282b19a77e674bc49df14f59a41a6ea20b11833846b991163ea29baefbad93412ced6a90af86334ce011710b35198d2b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p146 : Impossible (0x20002000100200000080000000000000000, 0x10040100401084230242100021004010000000000000) :=
  (s 42 (s 182 (s 108 (k 5 6 10 0x6646b8a560b813c4aa776e64b54a312e56a1cb80c0cb8aadeb6cca4d24dfb9b652990d3287b1fee4189ccd2a33664af588c14eea10e6dc68135bbc2237ac8b (by decide +kernel)) (s 101 (k 5 6 9 0x1295a4c8179491d382301ba9d69b7160bbf1b9e2b1f808f4b5c98d65ce2130678d36b734b1a6b35ef0ae0df178799907415d2d93c2ba2d5d8ccb (by decide +kernel)) (s 136 (k 5 6 9 0x48d84062378b0583f9fa5a2c1d693782b16882a73f2ccb5c82c1e7903493665358af1742d888b (by decide +kernel)) (s 66 (k 5 7 12 0x39b67cd71553bb74e1df3cfd52f3a84a9f4b22366034cfb3d019092734380cd86d4f55f6a1df6c9695ea9d66dfd6cb53fa9ac8ddbad052c4ebc5f56c351b27a9d6889f5367d5e974ce133c8a480b5dccf227ac769df6a8305f2d46b342bacd0af94c1b924178b1182f56c3448f1584917c5e16e184ebf284e987099769b05d286161f170b0d23ae5265946ed40703 (by decide +kernel)) (k 5 8 13 0x25788d922c06f9ea5fe439c1705c0f828cfccf78e00a633d33f8514b050aec588d94f1615f0073426194af20bb8654b31eac234e4fcc9d7aac3a48374240c0cb71b099e7034152f45054bceb17d8337da8334bc936a3366496ef999e6b4c9227b2be650bf9297b943993568971824fc44a2392fab81b6aa7ddb9cd098adaa8c19f95974ce520e960b48bb5a481f4b05b81d9ac8b4ad320388e987295e0a586997ac69c2747c464665c0cab (by decide +kernel)))))) (s 108 (k 5 6 10 0x34937138a806553a1d80021a5311a99ee7d7b5366b214a360258d6e350f246344b848b1a75b66be655bad70e65b5784b5de96997a4c946959b0deb (by decide +kernel)) (s 101 (k 5 6 8 0x10a3a4e1227526071c9d709f5e1e5ba89d4b80ceb4b01be400c68abd40ceb1a7ea15d66bde15c19e2f0f3324907415ae42bc2468d5d8ccb (by decide +kernel)) (s 66 (k 5 7 14 0x5acd4278ff5a668b3b5f0a5675c278fc6a80083ad860b11dfa58aad4d5644ef582579d645ab3acade88a78b9ad1487f04579674f658b0cc8199d6a4ca6ba831c7ab6bdced54998c2b29a97b502d97d587350703348148d2cd6f9341c32fcb (by decide +kernel)) (s 59 (k 5 8 13 0x636bbf4961ca692b4c69b8d3bdaba483742b3d002b0ccb71b3c24a5edde78b4c9227b2bfe54b24b579992fab2daa7dda85c15c98318765d335c829d22a9deb077a4d14ef9bd002b0c46b1de869ab344ef21fb977593acd21d82c1735a277833526cb66baff00c0ae1aefa525e5c0c1691ff981a80c8bcf79824ca105a0b49b6bcc8baa6034cf59a45c175366fadad441a5e8a871a68b3dcef9bdc6a0dab51bad579eebddd48f951a00c14eb527aa77856c3d1c0dd3a129e800f09e2f4813f9c5d0cc1354fc196f97bf566b22f2b (by decide +kernel)) (k 5 8 13 0xa490e5c90ebc88e27e109a64c76b37a90720be6432a598ed58e34d5a1452d891439a135662963cc293a4c1709a0354b427e5dacd18f353dcb275a48a808b05bbcd5aa9d070069ab3b582425a8333497148186352779449de0cc2b453513f8709d2ef234d132fcb45aa5abc4d3d5446455354bdc873826091aeadd481956ffc52cc6cae41aeade13e5e655bf92964a6913db77e20e684f79e8f5468bb90f54b2487382e0ab7de66b1a0ad7205dd48b6398e140e2378b6583f9fa59ad95c9dfe699f8d8e70739a37bd2d332c194ad734f445936ff3c5ccf2209ab9aa6a592439c17148a54b31ae78bf85e0a559927cb427bcf2b (by decide +kernel))))))) (s 108 (k 5 6 12 0xae1c53958a506736abf594a0df2072bcd24cc4fdce726a4df820d2990df20565d40033665913c6b4ca506992492a4c33498db272b958a8961cdeb (by decide +kernel)) (s 101 (k 5 6 9 0x291dd44e03049d6c74db4beb04df8dcd33340c039d08f4b8cf9f92ddf4b1a7eb3992b1a26cf6123fc91cd2e078c26b118acf7fc89ecb3accb (by decide +kernel)) (s 136 (k 5 6 8 0x958489c068a7702716c7d2e4ae7af6dbf5cf391b099e643447b82e970332dd4c4de2bc5d0bd562c8b (by decide +kernel)) (k 5 8 15 0x6ae07cc8158f82ea5fe476f17dcf8d098730ca9e639543d4f85ce4dad5142d4b4ac93834c8a981cfb85add4cf064f1da4d8848ceb4acc699eb340ec3c1d334ca1e12a5e0b07d7c3234cad71694819576ac79ee8941ab25e92a9166cdb685793febd503852110bc8d6bd124eb06765fa857fcf734a11f574a4f366497ac55db9b195399d6d4e133dccf45ea438667bd71022b54966cec946b9c3fd723bad0265b0fd402d0c69b3abd2cd269b2ca730024bfae99c0d841b85781a7799253bedc337a2a1deb1480367d5fe515076ac334e07ec88be2e062cd123c64ce591180d1e2d72ca95d008ceb6382fc8481ce9b9fad51d08f4b8ce9ef4dde56ade631a7494da558656fc06322f0b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p147 : Impossible (0x420002000100200000000000000000000000, 0x1084230242100021080000000000000000) :=
  (s 111 (s 99 (k 5 8 12 0x42e1ed5eb3850334c564913b9f13c334c3286e1663b51ae4913b8f13c3b5318e6fc9a2d45b77f81d17a52af96327463c2e2b183c52249f9661783be54c9270b6a6d933ed4ab85c2e99c65544703258afc9e93bcd4d33954930bb0ca25d0d86e67c3d94bb89623ba5a581d29567b5fbf518c2c962b1cdf28edaaf992e674f12ef5dfab066935e733685771e629b60b81d17752ae3222bb84d1e664c2e92c515b33 (by decide +kernel)) (k 5 8 14 0xab3785abc560ec95ab83d96e6eca6715e4d93a00ea4f33643cbaf32b44a5dd2b8514c40d01b13c1c235f562989dd6c963d0e2e320b6cb047982d619d6bccaf75ad911a8db0859a8ad9ec941ee69bc7069a280c19a8dc4d8d0bc4e24d998e19a4dd386d32f95c519ef127c4cd871c36a35cc9d966aab670608d2b258a4732a5cebd1a264d865590d133dd76b97d38d3b5000cb3cc98e80f3648d7327cbca5cd768336181345c5f9c3b7cd23364f0c55960be168983e2bac826b05f87859a6f385c5799b667abdc73b2786197eee266e1f15c31cda2e2fcc3317b8d93c3d262b0114ab3582fc7c2d944ed94a01c56ccfc9b2638d5a932624abb990d46b525305a6cf1335af3d59bd9283bac4b (by decide +kernel))) (s 114 (s 103 (k 5 7 11 0x42ddf175b60998aa283249d88668b61d4199564354827cf43d1fc1998addaeb58176fd20b5f9b1ffaf708703f1bed1e2a607158954c1f5dcb68f38a1cdf93c4f1f1209b1ded60ef178793d260954daf0da9aa62b666c90af07f3a0f2deb (by decide +kernel)) (s 79 (k 5 7 13 0x3dbd96ee742e7a93a21e059ad1ee0395e4b13aefc9a3ec30df39affc1e9732e3eaffb9735a37e0edb990c79cacac140e4bf192d7e9c950168d7b8ad5ef4b4ab02d3f266b15872590df204dd6b17aef25e331d6408db50f02dd57b9b368e98257bb17f18ed9cc0c76d33eb01d0d4698ebff303b533e17d92efe0cfe9982e14e8b759a1b0784cdeb (by decide +kernel)) (k 5 8 13 0x958a9583c96794a0104d8679c4feddc15eedc23957ea75d28bde8f8004c6b4cad1d66354d92141ef9a235b0581e14c15ee6940e5db9934096fbf184db7cc46efe731bad3a2280c15ee04c162377f1956d99cccdc2c2981635d0cf3cb8594d02e8f064cda1197e7850588d83ef30b85e268bc4e2429e260b11daf385b3459a70fc4ef7faa2da99a58a075df97ce3cd99f90d7293632b31fbc324dbb8f33adeb (by decide +kernel)))) (s 120 (k 5 7 11 0x74b258fc5a67b2a7f0019d0ad15d18aa9e80e9799edb3d810f72bdd96bbb8cf691ecb6005a8ec62a942b4ebdd652d96ce3403c525dd5e5334c54abe2d16a9eb457ead35a39f5bcab21aedbec04ceb31badc3e9b8a9333be29eb (by decide +kernel)) (s 126 (k 5 8 15 0x750aea43af2a245ce978f8962e978e05e2b109ff4c3274eb9a4da5a05d2dc5b7dfd3a5a74f474bb7be78bbb1eb119276eb29ec567a24ce200a8907c5a3e5729c2d3345853549f76a96ea58b1695c978a385e51ed10196ada9bedc26af0626a65cf940f02026c76f36895249b51b44d4765cad1783e551257c5ba95f04ec95e47024b35067ec8ad326f5ea4ce5791de84675ae796cf5da05b13c5ea94e011a0d8a2b (by decide +kernel)) (k 5 8 13 0xfcb8d23b178213fe4e9ebdae93e79919b8edc513c29dd20d126c13f1223eef8a53fb609e94f87cbdde0f13d66a1c49eb62d76f0fad1008913a0d944e64f6b8ac12278a2da2b44fe1f27085dcd9c596d3ae6bdcee52b44d15d71e75c395b8a14e2b4194d4abde9b76af55e6fd63b5afa536e95f5d332af57ce15e17ce95e2edec4cc4a513054f4befbb5157031daeb65bfbd4fd5d581ad1f3a2e2a4bb9b07ba74ad5252b99aa942794c4619a3ade196acd9f295e04196bc4bd1a67efa615f45caea55bab33456af59566eaadeeb6eb65b52d8a0725c2c515f96a3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p148 : Impossible (0x100020002000100200000000000000000000000, 0x401084230242100021080000000000000000) :=
  (s 126 (s 61 (k 5 8 15 0x7eda5d88334f40c68d9345525b406459ad77b5d1a833c2c435dcd8f6ba1c2a7316a0de19c67a9916bcd56808b2655ea7120dd36cb0934599efd6bbe85eea3b22c92c3dca94ed15f9956631be834b81daf49ee4e946232da6ac48344ef2bf464590cd39791f47a295f0360130476a4580eb323736a9614c24513f9514ed52fcec78c160ed0a66b06663d2e4690fcafe3e2bd74ba495f49266235494fcc6eb4b989eabdf6bb3d0c0b (by decide +kernel)) (s 160 (k 5 7 11 0x254c04d11d2d2ef64e96f7fab03a9f0db1df4dae69e669691c68d4d46b1597259a80db2cd52b01d2da3ecbe642b9f14fcca0d8a69ca64be2d768578da8c96c4d8a2b91a31bd6ce49b16ea369985930eb (by decide +kernel)) (s 50 (k 5 6 10 0x6e509ab9f745d4926f372cc9347de48f0e75cc9347a517304d17e5c2d8b41e65abaa6019f65f2d7780c409626fb5ab9f30a64b71f328ae4bcc9779209b07b566962ceb (by decide +kernel)) (s 171 (k 5 8 14 0xd4932decf0049eaf44de6a9e64e3c195ae4d2e30773e5bd5931072a0ce233bd624ce008b3af32f54b97c9030dc4907ea27dd6cca0ccaef6e301b9786669a1077992c1719786669a10669eee040c92f137cb34d08792bbdd8ef3671a43c93b3254c92e5724c4f950783c48375c8d7eab346f19e69de747633ac47608373b62ea7e1e532dd937589589a96c44ba78d19795b260ec52b0732d92c4e4bc5a2ff219973ddec268de29e2fa9aa7082b8d3b395eaf430683f5857ab278b65ba8339168ceb1cdd26950f2449bbdb8cd285d7253f318670b2622b10531360e9e4577bb1fabb315b67f506675e93 (by decide +kernel)) (k 5 8 13 0x6a6b2b44f2b8cc303e53195d1715ebcb44cacb6a091a8781f2e5745c508efd406d17cad54fba032a2e2ae76b36bb9253bd93b5d2f0b5cc664b88c8ea1d40fd2c99e208f3cbcd234b976649a3f9669d8c11e683c68f95418d24b058ba0c1824dceb35dcfd79659f44032b6499510d24b751ae00eb2480aef6aec0cefd35521d93b51e68e5e4c4ef25a0c737e4fd4d283f5766694a75c2d5499d8d7235c01d708d112879281f2b9c799580d239338ac1d8397e64d2fdcc11ef5a0f3325ba9373afc9e93 (by decide +kernel)))))) (s 130 (k 5 8 12 0xbe7cae9eb9c5ae7cf167b99a00335bb828cc113e8473627b981a56d9eefd913eef9ae92f5ae438fb7bb91e6aeb1663b5e866db1477b543130cbdf034ac8b3cbed062adab53ecb73f1d8cd2e5dbb8f18b89d69d6630c9d3d68abdcaf8563cd9a0868ac4f591634e92e1133495bcda1fe5cbb814e81095ae68703e592628b679b7a1da916bce554f052b148736263368f0e3d69ce92e4718a5634ccb (by decide +kernel)) (s 134 (k 5 7 11 0xed448ba9e66efb1e0cc92709924ea799b1c99f2f3ac5ccb56d6799b0a6c8dc98ed539a74b3e6e30491f65f16e7ce49d63cc130df2f900a1c0532c8b24e090034afb3ab75ba78b924574b33163173e00c4b (by decide +kernel)) (k 5 8 13 0x7cbcd32d2fd7d599f66480296b9857af1e9316658b4d2e465ae34a626275b7abcd336634dc68f73bd928794dd50a722d4ce3cc4b4b92c06c9e75e596d2da85dac8d2dcf40cbfadd2c455fbe699ded91e0120e4b6731f5da8d3a4c57258258a48b6bde75f976a0992ed57be1e1b64f45c08a42fd6323368b91e96658ed3e40cc8f375938cd62f4abcf0bc5b2781e9603b2e17f2dcdd409c1e4fd3c124586d7c80ee715bcd8159027833d8f476ef35aa18d729ea29006f9380c5e47cb47c1f14a5c46bb6bbe49d6272a29b2c07e578c421c930da7de9bc176332f2b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p149 : Impossible (0x40000020002000100200000000000000000000000, 0x100401084230242100021080000000000000000) :=
  (s 79 (s 101 (k 5 6 9 0x21ebc479ea705b0dc0e134eb6192b04a1a62b39e27244db245cfdeb9b668c02c29ad1a5f887ebcf83b72b4accb (by decide +kernel)) (s 94 (k 5 6 9 0xd38b3cfaff2878386da502feb1660de74fe5f0ff259a0f4ced7b59e7f5e28b3a50075c3d2c1fa041afdd9e41f6a70c8b5db67b10d3 (by decide +kernel)) (s 73 (k 5 6 9 0xb9a8729a2771dada2230c74a03151cd47b586f6b6799fe3da6b583833c99ef906493702912e870d46ad4676b3cd0d8b (by decide +kernel)) (k 5 8 14 0x21b50549b0c16b03bf4b2da65c8d93f978bd24545da704bb5952b69c12f394971499adf2ccb8caf773f022f2b24ea9c69c74cb0c558b153626d4a20ccb654a01ccd2562ccf1543e06230d9242ba3329eead13b8d10a695fe6cffca0f87036543e91ad43996c1f69b74034f47237af5ee67e292446a78a990538c88867b5b2927d94c8c3694c6b2ba27f368bee52834d76d132fd9ae1299964943a2d7075a33dc9ad92a1dad9e95cb96cd6b044f73a566b60f12d222dc8dec3c1957f99a456a7cd4a81f2fd7c99ae4bf54a3c833868391a043380bc99c02f3452b8f0aeccd164f0489ecb66a05d7d7356779dc9d10c086700a4d870a740113bf6bf502f4bbcbf2f3f97e675bd60a9735666458b3 (by decide +kernel))))) (s 75 (s 151 (k 5 6 9 0x34d77422572491b3553ef35aa994af1d9499c93c5b190a7234d86787371d041b24c9924b6b5e3364eb59738532aec7ceac140f5b4c9c5cd6c3 (by decide +kernel)) (s 160 (k 5 7 16 0x56928dedbb45daf366eb2392f06f28adbfdf509769c10a775d2c68ea37872198273283a4c9744e534149f970b890c719ac793d660b05066e9e1e962a34c074a3b78e8392a5b07acdd7e5a9d134d94824da276f515ccd25c6ad8634e2e126e2788459b9b346c7e27d0e54e6c1298d1ea2b (by decide +kernel)) (s 169 (k 5 8 13 0x32d26f492bc1267e4e97ebea5b9af395dee554a4cd9980dd5667b96609f358d1546bbac4fb278ad4ae490a6b5fe748981cd720cf46dd0d70cc1fa0247693301b4de1267e4e72378962d91af3e38e6e9456873e06915b25b56cce53ca83bad976bfa8961361e1d0fcba2623556387cd12a3165b646910e6c346086a7bd0d49ee46f65a2e4c12d1fa8bca91688266893733f9315f9355727dfa1bb805e639bf9a1dc769a62a4b6ad99ca8ad0e62b78a2b86a4e52d781f33c5c55d6e3 (by decide +kernel)) (k 5 8 15 0xe90a2642835d666b48981ce16cfe1b243b9a61b8d49ed580d6eea1fbae649de60e238cc374a3d6936487734c371a6ad99e0ec132453e4d31ae4468b542e44639b8ca515469bd693648778cc371a6ad99f93956487305e28ae1a9381a0bc5e662bbad93cba5c68f485cd26382eb335a489a4cbf5464564cc3982ea42bc832c1407ebd7cd35fc58338492469bd70eb325c26f0a18d789b719254f24837f512c29ca5819e15ff325ce58f4246b5c6609f99ac93a5f6d4015ccf8a2661cc542bf262fbae92cacccd9fe585268e658d6c905a48510665bd744c16924f9ca926d983b4ecbc4ade887361bacf7a1a93059bcd2618d917b3315e532c6b05f2e0abcccf8a7adc765b (by decide +kernel))))) (s 81 (s 91 (k 5 6 12 0x1d237ba407ab74145672af4cbd4d9324ace89eadd5cbe7315937f0a1bafbbff3a3ce7d6898a6ebcdaf4fcea8ad09b8f95cf0941c3e5c3c0783 (by decide +kernel)) (k 5 8 15 0x1963245b25ebf5fef4714bd0a649a1374b9c4e0cee68b25214c2cc75ced4cfa0799ee2344da81322f9406ab2cf59b4322dba616cb647d9ec50d0d4988d23ecf623aefb6089c06a1706151179ccd287321cd43e91a4ce03446acef28776645b44d26ce142bb5744d111ba45445e2428635275cc9375944aac98a4872be319b14f58a48fe24bba54b8383149d765be4afb23d127c74349a74c5df6c92790189d134bf322f39e6dbbc5b970d453a57592768925e171933bd0849aec1045853ae704ed4cf197ef84f5ae6d40e6149d670b5c80dbadf9916035e8474cd168a453758a4eb7e76a5791e036cb9de63527ab59f1d1c12f58d603617f9a6d7ac46a3 (by decide +kernel))) (s 73 (k 5 7 12 0x19120af335723bddadf9ae6d768234a3ed7efb5b0c561b99de98b49aeca1ad79932dcc130cab76beb9a2d45a7595e0496667a049eaaaf0a5cf97c6f58d6799251c468371ceb82af5649917337aff025b25ce0374bf170c461cd168a6bb98c948f92424798e1516d9385766f5d3345b1992ef5c73c9a1ff23f2ff31480d827d589783 (by decide +kernel)) (k 5 8 14 0x2922a95d6bac91f734582a67fe2dc68b73ac06c9e746701a65c5231188dd201a6733d91614d69498378cc37d5d566e800625d0d19cfc3e3244b29eab786ec9ee72588ee6c9006bf8bdcb9d9207966e44e01c78352f57d4c846f91387345ce2a7798f06b946edb498e312c29c9365b5e123058a01dedbda57916f4b59e64be8256bc028d2681e4e6b24c16a6e7812e874bc4e775bd457d2d8e422bc072322d2b8e7a9749a7cbacf16a305578b61eaddc99657b9554a68046e8f2b799ad34c97e2e89a2d45ad7a8ca3b6bf5a968ab5956637543dd64f75f2d474b4c173ebe6d2e3575374e036192a941c94f365b9218caccba184d739e54b34977aeeab442a367e79e63b997037ac6b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p150 : Impossible (0x10000000020002000100200000000000000000000000, 0x40100401084230242100021080000000000000000) :=
  (s 91 (k 5 8 15 0x272646562ada7cd870d2407130ebbba27903ea2bdc9a9171505e92d9bef6059a8d15c2d170ac6832ad52078bc99f73475407c4c70cc5694c87c364fc64f0183a5c20722c32822b86192c66992480fa5fac56ccd46e902da9a0322fb3822bee78923daa29299b3871d293f880bc5a26ac40af1e2b15f258350840c525b33352eed46a23ee6e360fa08b158fc5c3c78ad29ed62b78fe78edfa01aa4ab8b6534f16c3bdbc705cae0392d2d16e4dea6e986e07b1a6d2bd087991735c3c9ea62ab392f57cb53d2d66fa703f16ae2b56d743618d78a0911b1e1e3e97962bd9418289f13c71cdf93c7af11a4c55b9d4bcc8b15628adeb (by decide +kernel)) (s 80 (k 5 8 15 0x17209867d5d58cb6343ba5000d1a79e4bbeed97ec75e8a4dbedd97ec78ccb74a059b60cbb6765d648f83d133ff0e285314f5dcd0399591133d12bcc11683448a2bfe799e087a5a4780e16eef7b644688e7fcbe2bcc8b32ed98f335afde190bd64505c140f4264940679d529b27ced5e5957aa37c833cc7eab7bd114ac1f2f5cc1d388332e28737abdc03ed6a99ccf1ae10ae67bd7fccd3074e19e87b6743f553fd45bfaa9765be48b3d5ab3e7eae4048f31af14830da052dc1c1b66ebe19a65997d268bfe7ce14e0ff9b24e683c61b8d2f729b2abccd251b1cdcae133392ccb926134193e399e4cea7a1c928753cce49a1c9635924cf440656639c8d16cb75204db188d2b (by decide +kernel)) (s 135 (k 5 8 11 0xf27de0f193e224fbc0feb93c69ab0703d974b6fd634b2e8edb2ca5d0df39f381c9765e670bfc73a81a7cecba2df846dfbf1746e4cf924cd4282dcd27cd76f0d2b9ad96cbf870459c246eba475d6d3e6037a8fbee64fc381e2ede9b95efb5dbe501b80166083195d9c0ecb19a756b3cc6935b0f116e2b78714e9aee2df1787a9349b3c572634e2a49bedd0b9aee9cd5b9f0d31cb6e9f36b367ea1447cb0e40d2bbbec1dab86d1a67341377f11e5159b0f5237bd1b28683 (by decide +kernel)) (s 69 (k 5 7 11 0x15a97fd19f67d48367f5f6b78e05c17b9bc742763d2f93857370adf6678de0c5e6cd940f6e628ded5ed743955be55b9a664980d87c196134ebb1c381d6c8e86f5e26b7485ba469d6528570723c6d7499ad828cea57c8d49e37580c8b (by decide +kernel)) (s 58 (k 5 8 13 0xd755eb019c29ba8d7d3ee58fc95a32f2b85cbd8f0b97997437a1ac18693499f4309af58de886d13914930e759a3ae53685761d01cda6dda6b5e17c97a34d6d3ee09965b6d9c8d866b7a9b4c734b5197477a1ae527dd00736480d01c47cd01a4cb0660bb5c38eca4d1344c293e18168a67e65d4cbfae16d6cf4034fa6037880699ceb22eadd40fc523ce74b3188dd7000d876b548079676fb86549e17c37533c9bbd763 (by decide +kernel)) (s 157 (k 5 8 14 0x53dee3d0730057ac94fe8e693a1cdae608fcda6b962d6f651a073155becb29eb9e18a615ebe23af0785ae4431c93434ced3dcc9f878adfa5a33c29f2dd61ccd6bb17294a27db44ea4f86059e57bd7757b900391f6bb5d2b4bfacd22703c5247b9ba580d86881ff919b94f3344f4be1b6db533f733526f85bd7630da00880b339932fc78e9788d009ebccf9dd6d8d2f32f5a13b50391ea5fb22961c930ba5b9c20fda8d30391f632acd26b7bb9ad01d8fd4cf11ea95e135ebd23acc70586dfafa06be2ec32c54cf2bc46eb6054ef8562f0b457ef6abcd15c9242195645da8d704d2fdb865f8f142bb2b1c8b6cbae0c2cebccc56f5833 (by decide +kernel)) (s 47 (s 168 (k 5 8 12 0x1db6f81df0465d21cd66cad1de8c513e1816b933d7267d13d049a398c2f3287e57a32c0f24d1de86b0e782145984b902c1985335da311242bc802d7255a2170b1acd714298335af722dc2bfaad7818e19e21a70c568ad32debb18ab1f0983867467cd93f98199e6cc26b2d1364b1ec9bcc0ccb0a683c10901a7e648bbad1c4817816926d13970bba8a0a63b59bad1a7b98b392e0b (by decide +kernel)) (s 179 (k 5 6 10 0xc5d6e865b6f6bc369b158f4b24c540d33ec743c7133f13ada98b7c68b9338a7acd2c76524b57e2e3d8c0681e0b4e623ac82474282d14ee47c4a160cc8b (by decide +kernel)) (k 5 8 12 0xb91be14586b24e17286b0a70b978316b75a1dc1815c689215defb2fd1385567caecc0be5ece2bb31143d74b61e28668be97c3d9ad5c98f5d8c55933dcd98ae30af3de317d5d92e48a148949a672ae86be5e542ec6e974816c926d29218537e7f5f2912f71490e578b99f15e3ccd911fa832dcf4b81c16f976e678248ff5b8d33dabc016f6ad5e061689caf6b14d8d582f9277ad629d49de0069caae6c665a963cc1410f0ff3952aa78720ff9f037e5655c2cbfccd324f0b462b32e864901bc2c649ca248b324e166319b14f5a2d86e6788fa4f445b177db (by decide +kernel)))) (k 5 7 14 0x36f7e495e609faf93b58f25728cf228aa1a2d65b1b172aeb7469ec9a18802c56a2d012dba49837b19a4c61e2ddfc3b1e738cf2dde1cf33c38524b5e220f148873c124c930dc930dd280cc0b248151cc6a8151cc513d035853440f1a5af66837b5ac731c2034cf73bd9bb46399d79c0f40b714dd64cb1d73 (by decide +kernel)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p151 : Impossible (0x4000000000020002000100200000000000000000000000, 0x10040100401084230242100021080000000000000000) :=
  (s 130 (s 126 (k 5 7 12 0x2e62fb2f24edc36c5e9ceb689dabbed06e21abbed566ecd39d534c53237e9804ce12662b11e2d5c967eb9ed3b3c5aadd19a69cd13f449b47d3269f5765c65abd9fc355ba73eacad940fea5c9cd7a22c19aa86d4212d935cc4703 (by decide +kernel)) (s 120 (k 5 6 8 0x18b8d319122907bd72ddc8b64ab1d6d33f1c0d136de38a7f386d0cdd7ebba8c199b31db5ddc8b91da45a56b962fab (by decide +kernel)) (k 5 8 15 0xe5f3df6ddfc5a9fb3941c9cdd6458ed39be7ab744df790070a070d9d730da3b7c7c7c0d4eaa6dc36a25466decab9c26926dd47496236ecde0b8cd2446f5c0c8b4ac36f1e74470602f9f8b55cb9c5d7305f3ff30a430648e2e06a794927c66a57291dad5d134cf6b515ce668b75c89c399b70516e64e0645f0e7259f4ae4746e37e4b366cc32640afe4f5bed56e0913f73455ba53238a6c3eec14f0db678bfcb2c67bae7c36066ccd2c7bd69cd732345f58fdd690d94b80cc479b66bdd691b03458c853ae645ed688379276e9c39b34c942bf940d14295dff303366a38ae46f572c55772dbddcf235de483eb368fde6f5b53ca81ce5f2edef223f9a765a7344f967e546d6e2cdb2f3411b53daccb (by decide +kernel)))) (s 126 (k 5 8 14 0xc1a19e2c1315ee6525183980848b364a28f611b67a701fae59dd6d4b8534c0d8b3491634d96e46833ce5999795b240f97ba81ef215e2b94c62cecb70340f5fb881afdc5f4c1b2ed9fc5ab3e1e0dc6b502ba652bfbf1691d6f16ee371592604775b52d123b5036e9336a939a665d96198ca73aacbc5b2c6545e5725a245c439d5bc079b786e290d6b4489eb1678ab903c46458a2722e2f878933de48b62fb2f7cade5c9de7b9cd39ee59dbcf73b2ef3f5d97f92a5c793df9303caf94d2d49a597259972305c4d9714c8d1b2f2139e34c16f844ceae79a207a6e57ae67bb50534cc59a28494476b6af85d960b3c9aceb (by decide +kernel)) (s 134 (k 5 6 11 0x4e6efc5b259add0083e2fd765b16e037effae0a03895982df6fa557e2367c3ecc1e4bf3079199649738f0eb14a1eaaab75b8676a14e7beac302847c0d8600d578b819f3 (by decide +kernel)) (k 5 8 15 0x6d9ef97a64cb9267acd6a6c956765e54960b6585be2a97f7e9e3494e9f3922c5365b16f8bd5beeb49e45f7b5296291a70c079936f037686bd9675fd3e4b2757b99b3c5d28adaecb0b7051a45297eb94c580d0af1522f3a443f33a580d2cff7247659961992e1aa792d543ccbb2efbb3dc068d332675cd3baeb577bc06ed6a1d4a33519ee901cf3b3c937ba533df68cf2480e0bcae069df6b3dc8b3274b79a2c66dd6a7baed0d1edb5e1b459a2ad7a5c9fd9949a5cf6391a58280d0a725997eba7e4d22cc807f59f38ce1f152993f9799952db65e50d3cbbaf57848e28a32e3b48f8a1a6c5fe4f24db92e730dd966b406ed7d91af2b5cd1d73e7d2b2c69952332ecba7c2da6cbcd8281e3c2dba5833b3dd3c7326344c91f140a2228cbcac0703 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p152 : Impossible (0x1000000000000020002000100200000000000000000000000, 0x4010040100401084230242100021080000000000000000) :=
  (s 116 (k 5 7 14 0xd7a3292a5d3e4bd5dbd96cb65d32f2b248d381a23c12f5aeeb95ca56258a2ff25d8f13c5de0b347b974ba45f77fbdce8f2378bfcf69b934260354597c5b991d1566b7120431bc525da20524c99cd729aeed7753f0f544a8aedc56b3469ab344d770ca243986646d4d58a71a59744f79904d8c357332e0683 (by decide +kernel)) (s 94 (k 5 7 10 0x6c89e532782cf26ba4ab059c106a384fded41b6cf3264d9ac0675a592d901e6901293aec634e739367bcd6d9e08394c379ae04b5b3e976a558d322c33831419a2ade6907966d1326870da3492e2b (by decide +kernel)) (s 61 (s 111 (k 5 7 11 0x2a575a81a09f33af5231f065a9ae176a0ce19c27e966e8fa9af32bf56ca4468d15d199ec19c64cf18dd6dbb8b3f5209934add54adba52d506c32ac87caa92be858e16bbe649374505ea4efc4fd67afdcbf3427a94a7140cc09ca4fb8a8d3abca7da2b3cef2d9d1e26f3379f4a6a59576ed9b64af6c9f7066d931a53cced61b6bbe4afdedfbd5c177906684f4b (by decide +kernel)) (s 103 (k 5 7 11 0x5563c0d32f72aa05b1e1265c24cfd9a9403d2e07db4af23b1e46a1ccf6e68a8764b0d47a3c5d283d14af23e33405ce6727cc181e96c38adac1389acd2ff480712532182697190274b5ace9b365c1aef90c560b4bdaecb (by decide +kernel)) (k 5 8 14 0x14b4cfa5ac71bfa99276b29eee796e937e7b92ac996b5dba8f1a6d33c2baa5d78723d2e56cbf2bfce564e67809e74302e54058f4d6ad675c202876bc92a82f18d30cddfc55c99513336c1f6b444ae1f8c1a199608ac657982432afd65345f00a0179993fc6a33481f44cb97aa64b32fd406ca75e9763f5459af960f235bba5eacd06a7cda47b202fd79a7c7edfd9e29af5446c9699018d78c1356c0dd181259a83ad862a8b0de6b03ecdb3c131cebd2f196f2216281fd008787172960a7b8d0a7f79d634cd68d2ce2a874592d76e5635d4d19b47fd72ac391eacaa967599663 (by decide +kernel)))) (s 160 (k 5 8 17 0x32d8acc17aa358666bed765d05fa6040971ad4c46f5b1f3308d7466037ef0dac3b2fc6d96df34344ac66fde190ced6c38cedf35a58d2472582ed4ab2a5481bc57f5fb19b2786779b9cd77ecb440935b1c16c836b0e6b4b1a00c1297a1d164b539cd1be535dec88d8fd7934c8729b26a82d8febb08c17e9cd392dae7259f9135b0f165318d3e2d945b9314e0b1f4bb3faa9f48682b466932098ad9662b546c331e242bf5ed951b85cd7066c71a3d70c8d96f8793186233ad732ccab28ca8c688cd3008794b122c534eeb4364f7d96d870ede3492e2b (by decide +kernel)) (s 171 (s 39 (k 5 7 10 0x5cbfd505775dbb53b2e86d962bdfb7ca5460b756cb61bb3c543e8e69c2573349a91822b34e68ebbcd8fcefd2b522fe9cf30563e664f00a5c27b2c791f0cd335e4f8cf0919975901b85d978ced6678da677adb285e521cc8b15b633afeb (by decide +kernel)) (k 5 8 14 0x172f1543c2d4ecbb563fd316b53fac11bf04a6471b50875daa248f0003493e678eb61fd3c9b6b54e6b9e64914bb7b9ba341dabb79cfd7b9e3b1d88169d7f4c16e666b6e65cf73f5f3287326e6058a45385e24efb1aaf160ce12673bdab9a60b97fa8aa0e1aecd4ecb01ac7fa62d6a7f5d9768bea479c8d43991d9ce7efb5fa60b729b99735593e472c9f23ebccc9fe9fa997de49d1bb1b98178b6b0de1609e178a94b1aaf160ce1488efd4e56d5cd365c3ae646b9b2f7942675bed5ad263fd3c564833638a9de65cd3c5b0cb5aa735cf311dce7d455070d766a765ce58ff4aeedafd36a7f5eed02b50afd5da8330523f56b1cebfa76b55e6b9e639b (by decide +kernel))) (s 39 (k 5 8 13 0x2922ab5cd02bd799d3a28d781fd72406c334a6df95c365ba27ca4981e2a2dc2c4687e57503c47259258e95c1720ce46ecd17af6523f16879245dbf2b35aeb65b2a0e4b0bf533d14064cec78b7ef92ee36cb59bb7a8c5b1b6cb73cd86c4759252f3492816b376f248ce8e0d3c5eba271993891570384d1392c36f9a71c252f5a1e795e67d6cf21944665a28b6301a8d34ad58ceb266699ae87928ad94182b0c76e74b5e65ce749b6cb767c507381b642a27b9a87e1b1353b1e1783b (by decide +kernel)) (k 5 8 16 0x2f31dfd6c669a58e6352b44f2b3cd9f8b7eff5b2da99e74a48440e8b463915e640ff5b192c9702a2657e34f2e4ecff5fbe13e596d4e15133c2b894949359a05facade499e14cf9d8e07459a40a2b11d86d1ac48f7aef3e84a358b1592e05798e6298ee0912e89e570913c97bcc732da8c9763249264b02e8baeec5773b45b0bd7f4995ca0cca068b493f5e5709bddea65f58264f51e650e47d24cb7ae8b862b2af930d96036d4c9d96c36fd7639f7b5faff5c27cb2da980d4120cfc5a5dfaa6688c8b14f17032533e06fd7656e645e570c5785e65f6c6df3d86d72d4df6cd6658acf7fa3aecbb15933 (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p153 : Impossible (0x20002100100200000000000000000000000, 0x1004010040100401084230242100021080000000000000000) :=
  (k 5 8 15 0x52e65ebd49276a151d0f9746987d478faa9e86f453b948942a7a1bf35db9485c1301a2567e2854ef582c1ccfda8547434260584d90cbb5c13a712c0bd3ed6ce19027ac69fd3ace4d03cab15298909d8f4fc5d28a12d54afa503c9980db3a8826f5f56b364bb28d012e5ccbaffc267bb3b1ba5469b7808304c96a364f1e07892abd6cb2a94c93b5c480ba56241d8e09b2e9e343224f13b5bc8d38e76735b089721eb04a1e4a2b8b4268b5d809438264b51fac1f48069968b70f1a7632af16dfe678dfeb146cc9367824c906f5d0fc6e99251fd4b6dd605e2e9f1425b565b60ec993c14cb3ab2d5320cfcac1267ed289ac66a9d29729cda32d54b322c1ccb8ad0623 (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p154 : Impossible (0x20002000100600000000000000000000000, 0x1004010040100401084330242100021080000000000000000) :=
  (k 5 7 12 0x16b4a337eacb93e06cd749560b3820d4739a5fadab11047476bb3e400ceb4b71afb5c764079a40064ebb18d32dba7ed1d6532fd7678f95cd633728e6e225f0d07b99af0dc09a50ca4eb2ac699170991b2272243ed729f04434e2b (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p155 : Impossible (0x20002000100200000002000000000000000, 0x1004010040100401084330242500021080000000000000000) :=
  (s 111 (k 5 8 12 0xb520fd7e6a62e15ea68ae7dac76dafdf4ce15d9acde5667a3bca9f0ad419c3305e2ea6bccafd5bb93a10caa9de7a0cf60cc541b99e31a8d6cd963b4132695a656adbda9974a79941b0cab2183ca193561833e2e1493e0c3af957bff76da67b15a3cabb1813349f7b5eac93c0c6562b3dcd22bd5c805caf1360a5e579806576ed98a95e190671931a53afe834cc846787b5a66bbf5ff2bc134df43f7c6dffd5c177906684f4b (by decide +kernel)) (s 103 (k 5 7 11 0x3c8ae96ea55f294fe4ec7a215a4accd68399add2fc5c302d14d207ee4c6c301be7039d7170ec78a67b7733e970508ca6780d0ddf10c7637533c0bc50e0b55758a2bec99a515d74bbaa8d865590c1327a9fc7c360e7dd972fdbe46edf659962b407a5833 (by decide +kernel)) (s 95 (k 5 7 12 0x364dbc1d166b04835cd2f41eaea9b7b2818cda18a53bfae4b53ead8db8b669f1fb582f14d7ab3992d32031af5304d4cb35075b0e12d91e7de0dec9c240b4a2ac1e69164ec394c9603e4b1f93259d7a5b8dbaf8aa0d88043c38b9553dc68531ee2b5877354f62ceb1a7194562fa4582d81adcbee6a0f8763b2ee5e81b85dfd68f71aed4bc63fb4a58d6991bc192394b03accb (by decide +kernel)) (k 5 8 10 0x61ba9f6836e17054b7698feb075ee09a5b4bb367b4658d7db4a7fb9e5ba4df9a6d21ff1e559309492ecd46b9f73a4d47e3eda67857f5a275e1c8f4b95b2f9a4cfb2f8dffcf86fd25265cf3a18172a028f6ad90075e31a619848d0ab2666d83fb3c3f1834332d140e2dff6f1752cafe593eb3c58002e184d98ed838d24bf1a8eb34434cc830db9ad5ae3e562a8b458d24b32c76d92500c3275e9763 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p156 : Impossible (0x20002000100200000000000000000000000, 0x1004010040100401084330242500021082000000000000000) :=
  (s 160 (k 5 8 13 0x79bcfca6bbe2d42629a7b786669f4020488deb61d2b28df5fb9cd970b289f834ae732dcfbc8d8ed9e065d14b6c8d87a58d006ca7906f0343a9e73392cdd2d3705b79b0a71b4c989f54de6d2b5523ed597ca1931e288e46c3c594c634f8b0cdf7d574bab3cf17678469892630cc779a631c5b84d2bf325ca6f2c31a6d5ac00cf0b15266f5c0d15ac3119d6095ca81a2334c16857ca818041ee7a9b78d2113c4fd4f5b0e2b (by decide +kernel)) (s 50 (s 171 (k 5 6 12 0xb5d39927b82dc3c90cdbcff7ecd2eccf0a61c6aec90e4919341c0c06a804122d2f0da658a62b41a248f3278b600d304c966ce13c78593ceb01ad5e4f9a32feb (by decide +kernel)) (k 5 8 13 0x4a596f35c6839b324e27d9371b36ff55db14b97c4c3527fbc1343713609bcdd96cb7efccf0cd9fd3bc85730dd9a5da1fd7d547c01234928acd992716c97f5fa9260682cb6a649b59ae79e64dbd77c1e4c97f4cd35dfbcc6464a9da9b24dbed59683456512e6bcdb95dabc8d0af25a1f16e1f87ca15d143979abb9a5a9a0cd32599703ccde2d44fd206d93b0dc247fad1765b25b0056a65cca48599279325a0c2e133e8b6a7ab2780553ee0059ae5060b4d80e0f872941247caefea619a999703cce3f7bd39f11e694659aa5f2392fb6cba8cd980fb275933f5149b7b241c5783b (by decide +kernel))) (s 171 (s 39 (k 5 8 12 0x7299e07c6647193ac9207c64cf82f96cbe07c8db275bf304e5fca6787106eb472531c97d9067091bacb7339e418f5d248b3af0bb5ebe46cf0cf22cac136fd786dcad321b72b92e89c2ad43c3cca1d8bc2ed46b9869a02145a4a32c99d8f1400676f7ab2d44eb349c2e18adb2b9a3816d402ef6b9020165b71a281ec6b901a6cc1e3fd63cc4b0476a5e4a1cd060990e71db63e1ce58bc4ce2348b3af8b (by decide +kernel)) (s 28 (k 5 7 13 0x9c82de633fafb50676b5db11a77fd363dae9e6b9e62b49aee7953e482bfcda5c1cda9a0f72876480c1ee647c39592cccf791de772b32e06493262d8034c930792ec7a5ce007da826cb7d5f2a9fc64901a0e9606b930479cd66cef2c902e4fc5b8b6eb60353cd46a6f05afff165ec3e18ed0aed5e0f0366b32c54cef565d3257fad9c99a13da3afeb (by decide +kernel)) (k 5 8 13 0x13935a125c979cf2c96a906597e4605866080dc36d0ccf0d1c8bb8f58a6872ff3c571957495ced233070b424b5c99ceb927858edb59e6191a6491a5f6f320736e2936e834c9d7d5c0d35aea59bccc2e3efaa89970d9e16ea699accf048bcad5235d18a92cd99a266cf32650ba5853052b92ec765df3924e80e57a8548d704fae5665f8ec793708f30cb2f24c0bd8d573829582d474c32acc63b50f231275bd63b54f27c8d83c9e7983a0ccbd500c3a18d6b98a2eec902c32d5f64834afdf5fb0553d043301897934ce99a395637aa64f0dc94ab33e160ac733caf1e8605f264f34a530eb26069d641845d8f8b (by decide +kernel)))) (s 39 (k 5 8 14 0x8c8896e2549c2ca6e1e4902c29c3f58b76fcac935def36672bb5381a2d0ae8715e1c2c5cd386e7e697e60ac70532debb2dd13dce1f8943d240f92c472360e67a1f940f1125853766e350fea8a870a70387468bb7e565354f5a35a87e1e170f121727c9b1dd2e33d14064cec6abf525d964be1f659a4d365ba230cf2f587b16759252f557381e490af1cccb289f73b65de605ae4a7a8411dca54eca25dceec744e56c9c48ab81aeddee992ae93b7d96a27b3680f3caf33193cd8edb96790ca2332d15144b11d99180d168f181d64ce132523c877120a725e38b902e2b6534833b55aecbba7c8d6e6fb6cbeec81e2ed61cd72875a04a1f86cad5d8bb1e1783b (by decide +kernel)) (s 101 (k 5 6 12 0x4ce9e3481a09ae7c9b0dc0d9aedfe0913c8d83f8ec768e96099a6e665e6694d9d2c97b095e2c8c062b3dfe8eb8596c0e2b (by decide +kernel)) (k 5 8 15 0x22c7751a53fb1f2e0a26570361367099ed4d1011c6532b1e6411e60c9635c0f947bb2e0f2ba2cd3198e715d2573c303d322bc3b1f6701adb2c07d13cae17d492d4c9215c4b964b81ca99f9b48bcae49ce6cb5175cc3043b302cd649a8ca699232e0763a2d1452b520a0145623b7ca80780966b8b44f2b29ea2a41465349965ce49c7386b289f44dd805c24db9264becc91f3b1d160a2959aa9688538e32d2fd605c5773b1db99bdfc9324bd7ebf5d2a5ff49e42641ce0629fbf2b39a47e66f769932faf927de1b2dd2606a3454391e0a65bd74592656e520e2b2ac06e2db26491da83c5a9decf0e7293650ecb70d774cb6a62a87dcccd3045f0d535c32e070b1e4e1b6cb51387f689fc3c1e573904acd366838af0b (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p157 : Impossible (0x400002008100200020000000000000000000, 0x21084230242100000000000000000000000) :=
  (s 106 (k 5 8 14 0x2538dc7b9f744a3016a923742f9265c0799c48e65c074ccab99b1982f1ca26fb4ab43df20381a2513a4c16a1e0b469ab355a9b7080b50b05a34d59a3355baa0c566146361a6702e2a5b538659011bdb7199935e689654ee63719e1343bad1ae64c1385d0e6442d5988dd67bcc46924c98dd79fedd67aa670ae89aade9a9dd19aad39a8cd0bd54ae8a84fc466331a655e8e18a6d21e5350fe0add3999ff928bac41be549199570a088e5e7a97e14dc5fb9217a4df30e734c9976e7a75678cf0b (by decide +kernel)) (s 103 (k 5 7 12 0x36c5ec9c27a34562b3e60e570e1ee79c80d36f77358bc0ee5ff34e6c9c2e0cb764b97f638cf9e6d43f0bd4bf352a37535ee685af35da87e2877cb8efb787e26c60c26c9739f3cdb8703e56432af3373fdee9b6b2a372789c5d9dd784a34567a39cea739baaf342f19be40f4924fcd6a3546a4cba0dcf0b48f8701f7304a32e6e9716fb8c9214d3267b5634c4b (by decide +kernel)) (s 91 (k 5 8 11 0x189ca43d1bbadaae1a66986bf7e566b1de2b01b280870b2893735b27558f3243a335509bcb55ea4cbb568371a6dc4a6d2e6dcf5265d0f82abe1b2616b9176fb721e0ee6977c2e1a250ee76ac07dcd92d905ac90a6837e7ab85d0f4ce175ee140384a0d1983c5f6b0faa87b24079cc3699106e34a6cb4169568943fa6a9f44c16a9f08732ae07cb6df4574c90d0fc2d96f1e2b44a278e5cca6a9f0ca6a98733a66342aab4cbe54f32dabd18d3 (by decide +kernel)) (k 5 8 13 0xa4a3771a9c6e1dc69982e6661586391ae399a21d1bd530e70a5c62ce9a67b6a7008141ceab848d12f6aed2fdd36ff773d398655bbf7720264933d8330cc2480d1b9a651b9d324c2e7c234f87635cf43b160cc16a9f997678941f1eabc4e250f32d4f44a1f0a51c6c5b560b51b91c9294df234ee6a56397c8d3a2e3946fac28c0c96699aaf870a50686b468a5b5603b1d644ff77f04c557ed938cd6b56e9c92072ac920706062ba3c277cd1223b4fec2495e85f77a4a1cca105adceaa1680f86e5b2a1e616bc2c36d640f5ffc2b043eef8906c6476503ab74e6e59256bcac93878dfc0b94d8cb8cabc51b84d31e334a783 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p158 : Impossible (0x400002800100200020000000000000000000, 0x21084238242100000000000000000000000) :=
  (s 108 (k 5 7 12 0x56b8f049a9e4f660fac82c87f91ee6cfb983740dd186f160fc0c34a60a8dae635d3c332de69ddd397b2996f3da016537155be0d57cb12d94040d2659e01d3c302d89d8d53bb157eb46e8c16aa3c45540655e0c860ad7248f3121b372d948680dfb8af0cda57c01e00c87db48e57857afdecb55f0625a8f6b (by decide +kernel)) (s 114 (k 5 7 12 0x14b81496ab38704a081bc312df32421bc5e7863c39ad43f0e259d3aa6394aee5677c81733d832e64bc1cf1db7bfa2fe50cc26a575a31daa49895cd783962581609fa1eea956e85ce61bedfd34d894d1713c7d26caacdcbc1aa47bb0d1ee810b12c07a95491db274e4b6b418ba36986a95ef142395e9b68690c4b1e623 (by decide +kernel)) (k 5 8 14 0xa694d02cd31c2a125497374816dcc13f474e49d207ba4b827ba40b6e674f2f4687036dd7addd2b5e6dbcfdd117d6b8755825286cb1bb4d975bb966b57be0e1b4a33fbee6d170c4b6ca035e1dd60335aeb53b84d12dd205b96ca27ca6eb03cc9ba99cebc978ae7ed61ee80624cd446855d7ab74e4744a8c4bd5b87b4f1c4b4cdd7f4d9436897735d4b9dd7390da2586da2e992e775fd302c36ddf29c398555a68941d281f8e17c231a9714dd75bbe6ebeaeabadd56eb51a95d697990f4729a2e99aae14e4b3a70b9eb35cacb3a12b9f4b9cb3c0b4ca5712b3d4714dd3d5dcf749f16bd1d56ea82b22485b9d46ed1aad605e298c46c3 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p159 : Impossible (0x400002000100200020000000000000000000, 0x21084a38242100000000000000000000000) :=
  (s 103 (s 108 (k 5 7 11 0x52a1d525791c154992f20321c33dae146f08aa0239b2cb84c9b8c1682ddac368f365b634869ccf6e721d26475180fb98a9258f678164a67d161b6b699e3ccc8035dae9c2efcc952aeb0b25c3dd0968372fd4043758d3 (by decide +kernel)) (s 114 (k 5 7 10 0xa5ac5daa6f84a0dac5695e35fcf1e60e5e83937c9495735c25001f6b61b67cadc57bc50ab9adc6ede1b506031e643fcd1e0011e77bdb3d96f968386cf61a73158a4e6c11c56cde3cce7d99a68179b8d9bdc6c10f340accc6e29339bc796a1df1bc8441f97a3 (by decide +kernel)) (k 5 8 12 0x39be7a24c98aedd0b3ad53495becb44edfdc54ad68594de4cb7a2e6ba4f70dbed7acd6a99eeb5cd40f52c56ed033d679a67eb966b5f97ea97c29675ba5433dad166b18ea33efa4eb34aee60351bad26d2d4eca8992980a70a95be5b2136bbbd5e0c0bd48102d2198ceb6182d05bb58250be1b67b1fb68ad96ebce6bc4a9e64dd9c26894765d5bd522b579c34793702d5225dd7e5a2dd5b7b1b752cdb22791c7bdad7c90db2eccc9d2955ad13eeb3db1c266a352c07d9d1aecf42f78505abddd9e2456e2ed2f9ccd24c5e7a3c66d902c56bac1f68f98f7d4a0cd27cb282fda15c1999305b6ff85af5e7c94104fcdb20582d31b0c86758d3 (by decide +kernel)))) (s 95 (k 5 8 13 0xced42503291f180cf36a94258b6af468af96ac09e247c64e52805e9ed209be65dc0809e0ccfd5804c65cac56e249934c69b0d02196235f6af3b6ec25799ad026a04988d32f060325ca84e032c794b6f2158574ce0d862bdf10ac69bb3548e607891afaa65af324c53ccad7320930260906ed40a374ab1baa9f8351c9789dbd32071ae3ce96e37f516ca40589705b8942d8708ad326241a6ecf570bf579a2b7c6e6b40b05a87af7d60530f120cb4486456fe58ccf6b5057eb54f35b8cc0b1a773509966b45a0c41d6dc6e0424ccbd1be6bba6d3e3e586af3799a6898d3d1ac108cbd182d81b7db4ae09924b127eac194cb26604ceb (by decide +kernel)) (s 91 (s 135 (k 5 7 11 0x469a509ab29a5ddd235c63e9925d817491af6dfd6dbeb781e2c73f546754c339952dabf2ed385dd31df36af70a467f582436e56e99aeab86a91dedbed46e1329b1c72735c56a9e1b787f58d371b6dcfbe654b40d580cf6f53a588b9e65cb8166943e0cca13cce33d1eacd7b2ed38a6cc69e5b2aa55384fd855f26ab71e4a067474ad3659af6580e2b (by decide +kernel)) (k 5 8 13 0x2726798fd932455a2498dcc16a16a95e4931f954130dbd5f1305ae4248295e2b21b737e75b55355c0bcb33f1412076ee4305bb93305addf89c56e5820b250192bf60b5b990ed35f90bfcc5fc4e133e18afc6b0f39b2b25c986d6bc019e85a13b19a438a9bad33099a2b754e05262f2fab44b97e5f99a9d386133456708d7f2fabaa6cae7ab75db47e0f2c0b84d8426a12034ff69d14959857935665de4bbc2d5c29c8739c110cd90b1e6932c5be0b4c378ac5c1690d8694e16ee6addff99d3589b5bb8cfc8e87bae1f2dcb2cb05da1cc95585973857c3fc9a4c883bac69c57a3c5c5ab44cdef93a7a94a1aab772c0ba5a6b54f56614d5996cb85ecea782dc50bfac6ba247b8ed42ccb01813 (by decide +kernel))) (s 83 (k 5 8 13 0x92c94664924a331a6c91aee309ad4679ad63e2bb192812571a45f75fad1ac8b50192eb03f854d83d8f63fbcb8daeeec09b04dab5e70990d6ad5d605f01a7081fc0cb3af86ea44f799ca7a91afa932cc9555fb15d4c5391b036bb9b756fb2196d76ed9d3b1eef3ac0b0262b7cf0cb88ad943317c2789aa4c92603ca7f98a4cea930f980e09c26f3ec9da799c67f9fafabb1c3a12b8d729eed2de05fed72f7354f1ae74db3149ac070e2f9715dd6a3 (by decide +kernel)) (k 5 8 15 0x6a9d31c1691e336390b038aacd42ceb1a6f91a42509ab7c80ccb4cb2f2782f30198d56ee7c57498af2df2b4263e56f8a6eba32c9a9739ce6709cd335b6dc68d5bde530dc8714c06a35cf44c771a715dd759dbc1b865ab4cb5e8c99a0c4cb56bcf185368939f962b61bce719813336ddbbc06accdb76ef01a873708ad86609a2f8cc09a4fc9e6528815235ce9cd5cf6dba527365cd6d335b1cace549752dab45266bce19a1a437de8f867fb5530cd3994d3ae84a3c9804c9456a9655eb3bce53f2eb0182e79ad6eed46cf68568d30dad793179c66c680dcf1a58d03c33070e5590c3303c8ac23b9eca141a78ce33aa438cc1da8d9a738aec6a3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p160 : Impossible (0x8000002000500200020000000000000000000, 0x421084230242100000000000000000000000) :=
  (s 111 (k 5 7 12 0x7c99e09c4824737e4d580404b64737e5d33a7d66878f3aac1414472f30516e49c2d5985010f6a1e3cd865b40f229857f66bbc70b6b2c8da9d3059a3f4e36abb3dd6a1e3cf0b01a5b5162f8db0e659e3c8aedb0d1993ecdb7473e7b4a6906d59d9e3c24af3c2d96d7f6c10e99c005a7b4c6a5ed48a5e41f04db346659c3f8784d59a24a6eafdf44d322cff9e6d2ad12fdf4bd66890af4683 (by decide +kernel)) (k 5 8 14 0xb28796586640b77f03c7ff8b74fccc7e89022aec31e66e2db2499d743bcdc53a6c332f14c8c7320261586d12e04ea03ea6817de397efd342b199676b3dadc75ab4c2b57588cdc053d1a27affbf52d599341966174d5f8424f4723408410377d4ea50755f5193d4b9fa902c4bf97c3ecbf721bf7a1c16dde04dc9e2b9e4cf9225e4f25e9930b9b1064301e960b50fa704dd11c9887d2e36ab74aa4937b2c56f968732ef30df18ab4476acc536ff3865d767b9e5289d063b8e0160985d4e999059d6db1a3cc06a0c9980d8623 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p161 : Impossible (0x8000002000100200060000000000000000000, 0x421084230642100000000000000000000000) :=
  (s 103 (k 5 7 11 0xadbe5a7d87616cb779a45bb26adf0196442b726812d3bbfcfe5a99b221c968931f83073e99b3d79eb006a3fc8299659018f315b634b375567a894c9e6405d6d33c8a96e1e872315bd9cade70b49baad11daf3948ad1e729cad59eb006c3 (by decide +kernel)) (k 5 8 15 0x2a687af9fa903e0be2dd7eb239bcbab3cb17024702badc3372f4ba9b55a3473797c9abcc07f972c16e5f595efe463b02e86f97c964737e4df38c5e67b454c819a250806acc8bc184d3503daacb63b0db3cd546c7aad53b34e805d9f2590da3826dbe2e13d9a6364b09f5365f5e1a33f427640c0b626a3650486d12605e97e5dd62b456bb75a777c979e0046ccd7675f55e780518562a6408375b20d96407e40b2c8035f202f1765900437cf02eeb70ced227f5519d2dc4698ec0b8a743152ef89e3d5689429ca9d09f375b20dbe6bf7ab44fef9bbdc530191723 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p162 : Impossible (0x8000002000100200020800000000000000000, 0x421084230642100040000000000000000000) :=
  (s 116 (k 5 7 11 0xc6de50f75244cdd2fdc0a862b4dbf5f09d3aaa990d42260160addce94385b271e4e68e4c4188ccbec98dd1e2c9629964ce7224a18ad4388e2b74d1fd7abfafadd6fd6b9b134660b198cf1c6368cb1be49825ea6afb25328703e4b17bbc56c8ff6c32c7a942260974239a8dd225c56d162b740f2168918dbac49f0f4b (by decide +kernel)) (s 94 (k 5 7 11 0x4307653209344d433f638cf70016ed6c35dab5c8f4780dfbe8bc81678a25f4b59aa68e037ab1163586d9e59bb1ad43523ed59744e4016c392cb3cb07e081c382399ae4dd6fc28624f92cb7598cdabf860b416eb394d5fc36a7eae376acb327ae8d12e647e7c9439904643aa7a580c36db10e27ca5abc520fc596fc307432502a9a51f866dfe361bc1f8105b30188e2b (by decide +kernel)) (s 72 (k 5 6 9 0x3e4b2fdc188ccb247c55e64bf516257001d8c77a0368faa605142594da3f2b0cd20bf322e460b40ea903917eb08f701c560ad99380d8623 (by decide +kernel)) (s 160 (s 108 (k 5 7 12 0x8cc1ece09644ba3721b8ce6992519f5967536cc33ecd078a07c1896ca8cb3e4d03c9249c5db522803c1d0e738703e8956c10775da3c61ac3c180c1b6f7352b85ae3068311864555680ec6c340f830477580652576e1c07fcf46bf31988c8b (by decide +kernel)) (k 5 8 13 0x21c389735aa0b1cf8a270e659e1b0ee6da7d8e037ab0502e93a42392c574a800deaf96e7b65fd3ca68f0e1d315b6ffe22175625d53e5902b61d1d92109605b2d9f0033f51e26d860151d062b6cf35a1b0c4665a2965861dd158316f906e6586416f1d881998de3d576309a4a0cf06cb57b297391d977b8870ef0e9c56cb32c4645be6724323d18efcbb588d4639a3b5e2ed4689f436688eeb6c76545c388766ca8bb3bade96cb05d08d44f44e1e862b4478bb85a6b44eeb68e1ebf665c336524e0fd44b45ecfde6596dda9af49f278461d1345c06bc3f66496074da9c3a465734cf0e7c05264941c11d539c99e65c3d0111cd8f59bbed8c4570cf1168a1c86e560ccb8a603 (by decide +kernel))) (k 5 8 14 0x18b4744d9229af0dabd5007a5f2f50841ff40a56590707238645e2b973da046a80064365c381c86c974331a07402361a07c3822322e2b04c833c158bed02b032219161b68fe11598d2632c83632ed7c4d18bc889769ece1c2fda624ed306eb4c8765b2c864b933265915b1e99e878664711acd35b0ce40acf72608c0ba19267363b23f8d21b5f2daeecac4d17d9926bf6a9c06bc37674b8b75fafc230e70cd1556873aa6898bd9327a0ae78bb0cf6db486d8e23e0ccb8a60b35cf86c01a49e18312b660370526cb321ad0e899af0f66aa2a433672ed674da980fd4d50e034bcb387d111e59c380f864a8718d07848e846a1fb3518ded66a4799ed940eecc6e0c16cb834489076ce2b1cdf93 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p163 : Impossible (0x8000002000100200020010000000000000000, 0x421084230642100040800000000000000000) :=
  (s 141 (k 5 8 14 0x1482880db1dfe44fd4c06fe61825a423b9d832c324569d7edf982278a88fabe270c5fa40a090a3220e9247c50e4cbb9d80d33c725cb0878aebf6fcc0699e05e8e06c1fe5f9b9d92412e605d0e5225d9387d2cac66faeb38a3264a04a905018315c178d01183074b61aa7a6d1f17ab39c91e9b4bbd88af46c9f6e03c62f6ee64c971b9ed77c49a5ab3c165a0c875b58e004f64ccd92e05abacb1b0e866a09d621f01576344b22d0b (by decide +kernel)) (s 148 (k 5 7 12 0x6473e5ea02d9fe639fa89351b5c0a22de6e970314c0460e24d292c8691317acf968b8a58b42f571810cdd2229ca1c4b01b570b9f154b4cc9314e578acc380ed9ce64f2562c668900dab8aef287e280cac1a3d288c732f734d2d963c56749a3f967b42b41c34792ccb (by decide +kernel)) (s 155 (k 5 8 14 0x647865f94c80b5ea305aa93eed4cbbc8039a89e222b1e6c379a7432d5320a62a47a9c798a9c8f006474cc984c92649198d53a2b5c79c2d03c67462db14ddf5466344f1e77fba5b3933574ea3044f103cd599280b6f7946664e2b418281c4b834cea3278f54903a7b57d351ad44aa79972374b566c3bc9911267531489fc930c6a0104d9383f118385e491cddea6d77a5d6499ab364e0f9588883223b5ee2a0368156c54a45ab30a2520ca4c9467acec683b2f540e634c854caeb783749901f442b15d7689e20799900784c9215f5264c26a35abd4cbb2c32496175a304993928ad063960678e48bd2f2b (by decide +kernel)) (s 162 (k 5 8 15 0xf9c526027e9d369bd86d9355b566293a789d774c57e5829274898831260a47c5193d19a82b1fe98264fca16035a806996c35662a07aac0680d22c1d2618a5ab3daadcd36332c93896ae2b41d960b58f27eab1f4807a35f845ca652c332c0980db3c56f5326ef32b2c0badac9049ed3da0bb3e7d3c61968cc26926cbd513e2b71b2dd005a0f2b045681eeb60d73d6e8dfd7d6eb629d67d3456cd30629e8e9a0c53d187bd4855d187f5975b61c737481c33f919fe33d433769bf583d057374986ed982b88e60fac9fcb0433e5db38e6b3748643219fb4dba4c362cfd759be685970669e8b66ab6db8a4c37acb1b34f447361a327c325e5fa80d19c0dd325ea8ddd205f96452901b56a3 (by decide +kernel)) (k 5 8 15 0xa52214c57cbe34462972e2b430260f171e6a915a03c45bf17b70520b3dc1d66c3062b81db3855bc1c8f049bc568cd56f644b32ee770c5e2722afdef39cc800d963a315995975913fd1c5447ca04c7987b24d843a21bf159e62b63b2ff3a9b3a0f2bfc8f3b9db278bc317e8ebf6fcc92c28f67b644e87e50274b95973442bf22593302fd5172eb4c182e1789717d58bedfe636b9f8db26e4ecb2dab4060b8159743d545abcb2cb53022e1f283825ab8af46a3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p164 : Impossible (0x8000002000100200020000000000000000000, 0x421084230642100040810000000000000000) :=
  (s 57 (s 141 (k 5 7 12 0x290a439934f426680d0388c068542fc13c4457a3afd82d13c42363beacd748798b5e222fd3ce4066b9ddd35dbb2d060b5f0d8de0acc8b8a3265b4142f32d1019a89e222b460fa1b0c87f92cd9ec7747c473eacd1156bf4db17a1cc963b22d0b (by decide +kernel)) (s 148 (k 5 8 13 0x214bf80288019d8385d098231b069509d2c1695c2d9c0e192f3e94071cf17b0dfb2d4c66ab713d5303e97390382fc85a7421a1d09598532a323f2ccb0cea997a189d6faa65e838f968b0e7c112fddaf62d070ab70a32f547265d6dc3f1daa7265b53848e2788aa74b50f94a246a1714c0645a66487cfbc0e4747abcbff21918dfe6d9c1d4689cbea8798e4123d9d4097aa0722c111a0e2b (by decide +kernel)) (s 155 (k 5 8 13 0xd3723e2994006417337aac4e0b4546ab722f0779a201a5b0ecf7481c140e0db722d9384e0b47a69d78a22f068995328f0b40f15fd629a3f4bcac101b97d6d63d76c38659ae1713c563cd33676bd86b0d8662325cbdafa3f2907c146762392d101ca726850801e97cb001cae53ca8b40763b4205a38ad118e6fc9a37992fa1b943cc274b958aacb56669d3856659ed8aec368b468a3b8385dab5e60d33d5256bef3615d1a2f84f46089fe0822cb15d39911b5fd8ed2f86c53cac8bd4929064635e02c627fadb0234cce58b6bc944729ca0191715a0c12c08f8a29bd5f391788ec6fad9c4aebbbfbe6cf04e1f6fd5f26e73c9bbdcc7f0588c06a3 (by decide +kernel)) (k 5 8 14 0x4459e8701a47c51939cf5006f9393d08d9e8701a64f0f6fce73082d450715e8c06ea50667c2278ac99d7ee7339b5db26ce22cff2727d5c2c344ff04b2c8f42e1bcf0d96af018d0da18cefd509fe509f9427e50819bb4d82d73fca566a6a33b42420866ed360a0094476bdc2ae8c36c307876ce070fb70e4979f636942b01a33f546fc1d32523f3f934a1523018ac9dc680c8b8e6a3 (by decide +kernel))))) (s 141 (k 5 8 14 0xc6e9eca15a7e27a8a6c177e55354b5625a291e4e2332cb2c5293211d0ae6b10d2c5acf4683851aedb1233c332c8b74ff7aff80d01a0344773b01b5fb7e68f57c5c06c774419c67d845b01b44d5b80d8cb1e726588c79828a6ef70d76f064314a1603ecbf7b0474db090f4627e3a7438011b29aa01cdf97869406acc288b8aff20b518edc1bbe0bf2b9de267f2a219af1d8ed405826a0b34d8685d0c068289d13206e7e278afd6e7e27fe75fb4406d8efa8037b2b5c4773b8cc64475fb7e6089e2a23eaf8982dde17e7ab639499f67d2c92a98ad531de12dba58330188c869b6c09e8582d63f902338e9390387ff1aefb1c677832192416f0c0bf5328a3593c131de69b0d0ba1c33 (by decide +kernel)) (k 5 8 12 0x7b412d7a1f424ba56be4fe54281f968a5981faf53e44b6af54737eb2994db381b56a8e6d799ed0ac06ab4793f97cb127f9448cd11b28908f2e39b048908ecb5305a27aa6acc07a580d7ca9e82868d0e9bf43ce5a274180e18687080c736bce53248946cb1e20d59f28578ce78fa5e2d0e19388fcb32e66855e6cf0306ced5aa8adf6fe5c2d9c9d355b2c0625eace4cb3501d0e193e132c12091cddb7249299e39b5e6ac0188e2b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p165 : Impossible (0x2000100200021000000000000000000, 0x8421084230242100000000000000000000000) :=
  (s 108 (k 5 6 9 0x1ea4b45b5b648e4b07a15968951d2edf07f90f3ee6d9f5f2dcb2513d9090b691c487998dfcc73fced60a33518d3 (by decide +kernel)) (s 106 (k 5 7 10 0x42c96a412038501359640e3cfb3f7c28f79af93d780f56bbb10e5c180a7a341e97a9d3ebfee4abc1d3c06dcd82c568566301a231e7c91cdb771b5ff0afa5e8f53e5a0c698e4fba1001ee35f1335d64142b849a747c9303cf4b419178a271ae8913a1659d3c0659d3f6f14e8c799285e958c930c853d3a0cd2ecd233914d6c3 (by decide +kernel)) (s 110 (k 5 7 12 0x1e6a57f51a6db5c517f5466035c0d7aae8b4a254c90c96cf4a734d5d9db367d54a6aac6a76cd9f54a71250eeb79b3dc368b320eba619c526be4a0c6688ddae6aab91afdd4e17c38bf6a42629a6d0bc7998e809384f25062367bd5645c8cb36429204b55a58f3bcb17bc8f087a7ca48b418a91c069369ae2a434a6595acb6b0aadacb37434d4623 (by decide +kernel)) (k 5 8 12 0xd20993a974b60e47bae5697049a1d1295dcb4e24848f65c284d4191d470ba93ee43fa5adad874a25f141834c0b86d448f312f2961d0e52c7cca0c47c943acd126696196d1af5406206165e678bead9dd9cd7a5c9799a5120d039a1c86e949799a5d3a0e974fa424e950f1991a8d8bf2c1478c786579879664517359ad1a00d7ee8cecd50966b4461cf5235cd2d5b16830cbf7a5a2cc30c8b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p166 : Impossible (0x2000100200020004000000000000000, 0x8421084230242100001000000000000000000) :=
  (s 110 (s 94 (k 5 4 6 0x199ccb53b2a2f20d6abf978d22b (by decide +kernel)) (s 160 (k 5 6 12 0x5286da1a2fb29d61f0db7cec82b7ff7104ecc86e7724fcb00998ed493f6449aae6ac3a2695a588dcadaa1a2a2c8d61e97d91a739ebc06ed665ca47be545623 (by decide +kernel)) (s 171 (k 5 8 14 0xc5ac463a9e8a8335a38a6cbe33c2918a4eb51ba5141b686442580d8ef0a82af338cfaf84b2587b5d2bb2cb11b64524246293aeb32ca2c2cd6dcd464551694534cf14dcaf076335a3914268f29bc5f2b076312d56810df47702ef32ac476ad4761b7b2e530f89e49a2ea6e0ed5aba278e04add5d68e24c94cb919ad1c92238ae1988ed669d2de0365ba086c34f328cba2e56c2719c9d2bb5c1ca436dd7c9384f2be4a0d4b1cdeac9e2b4f980d26e97a0e73216928cb15c39d788ae7324ff2897ccb0e9994f44f878e60aab4462b6c6a33586fb792529896a5e93 (by decide +kernel)) (k 5 8 12 0x491231899f1543446b90d32e7315b7335339a91e2fa1ce62f2388e4990d5bd1a2c0bb562557a53572ec7d64360bd2e12346a36eead5659ad13c9345e0b56ae89d0dc3a56b356f9c99e80934522cca4755d96ec7c3ead1c44971586dcbccf8a53c14cf8aa2f05a9b7c4d966b235ae1bee958e6fc9a2b0c3a1d14cb3a9ce73124db270f1cc06df30f394023519252b896a5b2446c57d28ace60349bc557364c102a575ad289362b42724c3a11c739c99f20368ed4a6a5c38312f07739261f735a600d26697a0d14cb15ab7e03ad939cc529f8adf382a67ab70f1ce56c109d461b755298976a958dec7cd3609649b52fc9e93 (by decide +kernel))))) (s 101 (k 5 7 10 0x10d5ef0ab38510873ae2952edccf0e96340533e662847ebc4665924eb9af5204cbc16d283440aab62ab798d89fa9965fc94573c499920f52c321fa9b3a1dafde3dfd4498299f95ba5286b9920fcb (by decide +kernel)) (s 119 (k 5 7 12 0x392a7c291f68d6c2e1752d6b536ddd4879b76b11daf3873691f694bd26690db63f9490edbb8f14c296acd870dd70b0340b6a12f8d9f45fb685361a287f773543dcb8ae4bc9a25e4e07ca44baa5866b50b6ae1c61587b588ccb (by decide +kernel)) (s 74 (k 5 7 12 0x356f7ec7c35fb64b9c0886e77506361a2e2c665a8411674498ad79b246bab3baa546e69f5c198eabd2816298a3a6afd5012519b258ebdf6992c79e6ecc570b11d96295531d57a502c9274d5c29dfeb1588d0ba52488d1bd28164913c8fcb (by decide +kernel)) (s 38 (k 5 8 13 0xccb9ec6648b3a8a8559dd0a6ab8a5ab114b58bba469e66f7f00885f62962e291a7d4ce6c962e343a2adc9da928eec97b9b171a6d12559dd68ecbd5bc9964474aa4912d133c8a8bbca2659d1167381a4913c8e06a32305d8a4eacb2adc98a74b26df71609c88ab148a789d160ce6bcc91e75150ab3ba15dbc5234c54eb42da9a39963a1c8b3a24c56acbac553a4a9e5abcc8baa60340b14e9357ea494676a81d9c38588ecbc74fcc88d86f5fb42732c8917381483ae6ba5cc8a9d7142305447360ba4d1751cde90af125e645a1643 (by decide +kernel)) (k 5 7 12 0x19964b8d548f3a158ad798246bab3baccaa89d15003554460bbcc8298ed66e1773ba5d2a5d205d8bef1227fe77fb01a536408cab7274b546a55a2423ccc805ddae664616f3322ff7fcf47e5e648f24c5688aa1c8b3a24c56bcc9397a0567740344691f54c06ead1cd47f975e1160cc52d5b0deaeaa7cc4765e3a7c2bdc6b88e53478771399789160a75cd643 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p167 : Impossible (0x2000100200020000010000000000000, 0x8421084230242100001004000000000000000) :=
  (s 106 (k 5 8 13 0x446b984245d3c078a39d398cd44619aa33e9c8b14d9714af714d9352d0bb2d3355c281835eaf0260bd4dbc368d702639d3b1c574f14da0bc1834cc6eb73be171af8dc368d72188ff3ea396af27fd639dbd8603d2d32958217c9f2dea19c2b22c79e2c5734c50698e74e2ba71a7f9d399663d9b87fc8d33211aadaae978d2f24a15f2debf4b853d1f247b80f4b55ba9d2e147bf93c4857d3e6db2d799a64764061591683 (by decide +kernel)) (s 120 (k 5 7 14 0x392b37efdad3e942f0206013126c01215d85969902e85badadba313c4ba1196134cec70562cc88b2dae753d3375c912895d31715d4d82ea4c79906592a5852ebf2c9235d96e85dcf7598d71e4248a8e6966bceea8b4aa5abcb227d2926ec37f364ac3f7cd56af61a9603 (by decide +kernel)) (s 71 (k 5 8 16 0xe5fa4ae4c3f780f4ba489e2b248a91714ecf532c2d123d1e499180d1490cc63bb64933b2f544cba19a9a8a6f932ddc5166ac5cd81b4d4ab47298330e6035db178e6fc992d2569d25074a1dccb648efdce495afea3bb31b17192cd27b9c10e66a073141060e9e1dccb8533e28132791ecb62f077491541821de9243a4ed665c2c862fc9e93f5a48b34af50c9166a03619aa1f4e0435b29094c4dd6a2022990e136619c19796dbbc437ab23b0f6b32c554e49a3a173914f8730e038ad5983f425c5b9a84daa62c464b61ccd09b4303cd40715dd71b449a4c5f685b8cdfacd4cb7cba40b8afcb (by decide +kernel)) (s 64 (k 5 7 13 0xde449a640fa58648f54008b29be780125274b2262e090fd40f55b58b3c553c137580d238676bb3e4b22548726be001b0c1cbcb6b130c06b9eceab75fe43b88d06d5c2810969e7204f1d3a1c26d27cbcad10ef65b13d4a1fd754b9da7e36d1cd40784f2b47a9eaacc153e8ac76590e730a1453bcb7106974a24cd9d2d57fcc933523c1739921272961f4da3b1d0bdaccb (by decide +kernel)) (s 57 (k 5 8 13 0x6f5e85294231a7cac0699e45a741eaa119e4404c162bf90a91659400351b247b994923d7e805f824a3551e6c32499c922340f8304c775bc40f04c903e0d54cf0518f099274bcaf96e571e69e0b5188f9d8f58f6dd1489ab32926135a88f0a68321c3a7b5f1539850a29e91966cdf2c964d9fe4c582ead1f2087d4034c665c2b266980f2b64b1e5901a8d936dd6b83a2857eff3a7a0a301b2790c79d6d33db2a515be686e724d164931aa89e59c02301b0f6b (by decide +kernel)) (k 5 8 13 0x14389349af451b2d0e0c57c1da5fd68005e749f2f2b32c9347ecc5711badc2f97d501d471594d05fa62a51f464b399a2dc17e9b8df2967fcc920b0ef9d2a9e07462beae158f6319a6733c88d407a5d654f8273a267c8c17398e1447f331b254a0363b5234b4332ef98a89dd90a04c140ea3eac93ea64c34cc56e724d164916e63b1aa456cb44b1e722456f65997e54bea2301e970cf6b (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p168 : Impossible (0x2000100200020000000040000000000, 0x8421084230242100001004010000000000000) :=
  (s 116 (k 5 6 10 0x24d1c320b0cc170667c5656034683cdd3a735d3c1ccb4186dcc89e4931e8cd73225e974b0df001e4931d0c49be56fc5daeef7485f001569b1799bbd06a3 (by decide +kernel)) (s 94 (k 5 6 11 0x436a6c52cf2cf9a85361c2fdc098f5590d59a15d0f026188d1a725aa46bd5f20079934b0c098ac7846988ceb35eee6ae5b1dcff37953223c180d3234e2b (by decide +kernel)) (s 83 (k 5 7 11 0xb374fa19926e6393c8b33159a60b9ad33c28945ccd6a500c18500a5b135763cca66c7991e68df26857aaeab4b9b8f328dca68736a018964b094ae075ad2869934112e0897ce6e332e460943e2b0d140fa7910ae8cab94b16ab14d66745018b3851ae65091e6964cceb (by decide +kernel)) (s 160 (k 5 8 14 0x4a9e99126a99cd8fcc690dc66b408c296c321aec33e64462b4329b65ab35e97259add56a38d1b9674d990dca03c1923055db37b0dbe1980d40c1c62329a95e881899bee9429ae36ad15c8a6b9dab11d8c06e8a081854d46f25e0ccb09b9911e660e83a5a3d496986699bf32c30e783484de33f91a3ccd3a91e625c854d8d8b05108d8c5706659175942a26a4a45c1e6493f5425aa6af4a11a2d09ccd1968a45c8c07ab54fb3e0a383670706459274e0d0c4b24e23dc06097386d70036188e2b11b0c3bcf464b0cd6966b755c62335874f2cd284595709238efd102904db9499e441394a575bd29a8062cceb (by decide +kernel)) (s 171 (s 39 (k 5 7 13 0x1a60e87b534bf74a38db689c0b618a54f25a1c241fe529d80f568e004f73a658ac709911f6b1589e0c9b79592c2897280918fee95ceeb8326d8934cc8f583e811b9c9528b40ae786783149d655c25544eeccd6d8fd54f4007c18a9d64ceb24773eded9c04722ee7ea34e2b (by decide +kernel)) (s 28 (k 5 7 11 0x2bba5b4066dc6b96d038909285d97cb27f4da3a5732c36dd7f0803cac93cb0394c964901a0e36e70cea942d36a8557260cd3d574f06413ca6a9b3c9428d9eaa236bd2c9b6434c888ea0990f328b9ec196744ce9642d25434580e6b (by decide +kernel)) (k 5 8 12 0x2299f37a38dc69f288ea70b8dc67f0c4586f2328e98cc8cee13b559b2e1988dd9acdebf4806c9e0a03ee70c81511a53a51ffc22788c69b8e10391e52c70532d298ab17058197b5e0c66930ce0cde80460b678108b3ad1648b30afca2dc4bc9a9413a325e1b8537663fd11ad780a189f4b40926391e4d752ac568e0588dc609c219e07cbe4a06d1f9449e5f296219496c324ce648434ae6c41e0c116e4c3391024c9bcd506233aed62855af11659ad738aa962287995380d6bef265a0d92c301f8dd5a6716f445349b6434499fab9d1bb5e94039aec623b (by decide +kernel)))) (s 39 (k 5 8 14 0x1489e08a44b1164c5204e9614487f624ed24bf864f7a39116702a9ad0dc625faa9e64990e5244b818a7478b8706c955e56233a2ae95170607751270a01876a34cc899864d45b77df464b55a8a9664e38af958689c6bbe4cb819ac9ccf1515d2c36e1ccb26de2e1ccf2af2b8501b358ae1ccb014aeafcc26816628624d169251915dd6b01efa58ced36a2d4a64729de647bf732679b468278af07629a05973d2a1ea580e128bb7f6638075190c520cd16874cc1c38a4ebec91e848e07caa7b2e490264a4902c9365e464dbe573811289720153c4655e560b03225a38964a67c8c49d24cbb3653475bad0cd6fed52c064cc97e6b9c0715f93 (by decide +kernel)) (s 182 (s 28 (k 5 7 12 0x1e512e09172315b0340fa5aa46ff37aa4064588cead66fb583a0d2b84869a589a8d2c46c5750631a7092d1624049986d93c0656d5da82dee927794384db2d2d8990d23810cfca25f39822442c277941c5301a62865f6b67a0e0b32c939992d76b2d7180e2b (by decide +kernel)) (k 5 8 17 0xdb47ead0529d96696e8ae795629bf5a6789b633453e490e128a6cabc572f29aa81eaa5df4b21aa59ccc6c9ec9d6ab63d20ce5e53266aa6c25aa1a7d93adc9aed1619fd322786f60ab15464bbed8aa014e5763bf563bb32180d26e035afc44609f532b2649626a590ecb01ae7ff112190d3190d2e76996e47d170d9ccfc48b3ac1a4b44035cb7276a5dd520cd522321ad31dd80d5af9dc196ab34148364982d06692efa590c9b79901b63f32ce899cd6335c1a936c8e0a47c5296859ad10b7b1c36b5e1b4472588d62e23487b465d0d934789f332c456a1676395b4764cb795aa5c9324ec54b772f07f354f16096436aa432d8adc78b631b556ccd93ad5649b21a65234a603 (by decide +kernel))) (k 5 7 11 0x19932cc99124062592736e32c45324c16ec21bc362b8d37ca2d9accb026637593c0097a59c90f11e6078ae135caccba1b0d26e35f1768cbecc5623b586f6ae5928979a866f32ce856b9f7bdad5301b13b5b221a0382f4b (by decide +kernel)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p169 : Impossible (0x2000100200020000000000100000000, 0x8421084230242100001004010040000000000) :=
  (s 116 (k 5 8 16 0x16a0ae4c06b9f6beb5df2998eab7990e60a2721a436ab6eac598e3689d0bccc801b5dc4817e1dc06b17a3cce9eab8df48460ced4d507e5c927555b7562cc794fd63689d0b351cfaaff3748e7cd7f9e8ed44e858d6dd227a9a39f55ae794fd4d6bbe5331c6d13a1755ba5cc80d02c17799a502ff9e9d1e222036bbe53aad8330e6d4e09a38ba788eca8ce68f137586752e768ff37278902b22295f7be16966385aaee902fd5684629b35d3ccf55dd32dc156b118eec15d2278855d2d556f05bac5366bfcf46ab95ed74fe2695d6f24e0cc704d69c30a3dea849e9c16ef857591b16a38516fa58576ba7f6555062384c8e86b6493a24e9d420e6992542a8f324893cca0d6993315a07c8bbd9325be4d44999743 (by decide +kernel)) (s 94 (k 5 6 11 0x10d15b9b6abe59bb3c28c3aaccd9e149125ea8e6aa9003c563810b3a35c4675e2f2f77018d22b (by decide +kernel)) (s 83 (k 5 7 11 0x594ae8746ee0d698fd592c599128d7d2ba53500ec70fa87069a37a9ae3254614d29a35b4a79946eaa35f26e94c39b500c4bf52503ccb2546e945bd28072334a1ef7a9b52b9298ef39b0e1d51afa1007a79126d754ae05e8cab15338a99ecbd5018b345d3c260698a997a943e964cceb (by decide +kernel)) (s 160 (k 5 8 13 0x4264886a1d8ba57ca25d14efd2fb334074b9bed52f41d5117032c99e5499fcd20df4b166b469a234d2d1781b18dda6b55be8acf3506080a669aac93669b5aae07c1a56c3443689dd9e9524154b22d14068b85d0e758d3ccb0920db8701aed0a0b3040918a5aa44f62e2b84c324e5352baeda2ec6740b8364aa708040cb8f009659d3aea9ce6849ce8940ba573572e18258166b29549ac139ac8e6322066a94a1235b23058ac180e15d690dd6ed61b66b048ad25d8334e8361bd7a276b6188ccb (by decide +kernel)) (s 171 (s 39 (k 5 7 14 0x3335598f9942c36d0e4f0dae372f1a28c48c036b8dcbc68a305126c06b79b7f98ae521603348d6738225f1da071ad87335a6b4866c1a296831534b5f359145316236456446e725b1ba987d56d53054a78332e16b38791755c14cf94a12d694ceb (by decide +kernel)) (s 28 (k 5 7 11 0xc612edd89c9f399a9cd56c06f9aaee5f55d92c06a5bcd0380d1a49fc9d3c0783b35927aa14d070a478523b573791453168f5735a05e400d40237194d6bdcf37d8c156f059ad060ccb45256ad15062942ceb (by decide +kernel)) (k 5 8 13 0x4c85216968623a9829ad0a68aad0a633b94c9f8dc4f20290cdd9a285ab4393c14cb851bc801b8c976fbafb118e2a836481d022c530c19accbc188d4ce8cd22cdf385930ce8a49d5bd2bd96c719b35a2d4188f12674501c822ceb24cdf4006e16c903873848d10b850a48acaded5a4236db8dc4e33b850a48f55552d000d96623866ece11dfb1f3227d5a1c962a2732f5518499180dc6035284761a6cd47a927d49b643262280e6b34b5e8a6788f56f37dd2b01a0ec6f358ec99294e54e6ab326ab656d6c46180d4b01a83757521c26cf972f61b5a251519180e6b32f078b893382936c874933c998a40689248b074b41a2e031f9a89c88abac89c8819b0c1aee29966859d623b (by decide +kernel)))) (s 39 (k 5 8 13 0x22e1ca6b5ec4e3f9a4ac901a3385c39df54d4b15038a996993211f2d42026246b8f33ad6b64d5e2794dabc473903a06499783e488c4916758732515aa59a99e49018979b4cf64d02f1c2120d77da4356999604cc74b55e66a062b2e1629af166b0e2b44b32f9334759adb55aca687385abe1e2471acdc6f87ec81183ac4aa980f4b449541f0be6a976a57a316b24e5f6a837ccd61cc46ea82b231b5463713ee39ccb15a07924486321a4dcce35b4252e8783b0db87355ac32fddc661f7553d56996195212e124c6230c498d36e1e459d754d321c0fdb7c706b82997eb50988c85508eb5ad29f93 (by decide +kernel)) (s 182 (s 28 (k 5 5 8 0x92998acc3f49c0279d553b5b536649cbceacb5db235afe6d512b4cdf72530dd51ab (by decide +kernel)) (k 5 8 14 0x14c29d755d9205f2492492195f9cdb9eba79958c46036982453f126709908d3aed3a2b3dfe9b240f11a6324c8ec9924e989a9643b2c9409cfc4b9ffcea691f45e22721a2058a21c9a24331a2149163d32c88eaa6bad24d8c46b4c7764921a4345345ad3ce61b44e6791624eb21936d1c6c7e658a9d64ce6bc5c4c8e9592232226d91dd68d73aa570048c8cabb570052086ab005b88dc2f28c6a5a163b54f756186d13c96c34d72f12e8443da32e86c9cbe481397ce6ab6b1a7a8d7b2d88ddbc6999cce7331d064b01a4910eab79964d56c4d4b1584e96d483f9b5432c66947c54597cdb2673522ea99d66b542a658724d926461b62b96603 (by decide +kernel))) (k 5 7 13 0x248225f6486986ea0d745b0df1865c5382765a8d745b3789108cb026638593c00978a3512faa859974305d4eb1ae1b4cba4c562375aa086cd96bb7ef9af1b2d67f266b32e19a3ac94c3e8c8555afc62754e06d949e75f5824490580f4b (by decide +kernel)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p170 : Impossible (0x2000100200020000000000000400000, 0x8421084230242100001004010040100000000) :=
  (s 98 (k 5 8 15 0x748d05323e2e0ad9f2eacbaa2c860a1431b26a98a8570675589d45173c4723dc8b15048310675ba46bc57a301ad780d01ba305066ab8dd7baad93d231c135dbf3419c2896c068aaf7563918f09a0219ad71eb674a31d2c8d4b25a9b336cf34c53f5354b16e6399b230aecbd51cb5e05f48cb0505766391e6a9b19162ba43916e6790459d73580d755aee9c6056fcc6bba90d2e63374fca6ab8dcd3a5ad3b516e1598dd540918d0a31c8fcb (by decide +kernel)) (s 120 (k 5 7 11 0x7584b01c98d5ae96d161c92d101a39d5e745870072cea6892940ba17278e6af4a253a5ab01a960b37ba7cba4916835db25d44559c37f1ba7bf7d50ad1c664621c7a943c250bb199639d396756f1ccb3c489dc68565ba6af0262a04d20bd76967d6fc6e5c31aedc2f593e623c4f970a22c798ad565d2add2220ac9419e9d56e734fe5a0ceb (by decide +kernel)) (s 76 (k 5 6 9 0x64877158a92e5bc2ede4515750b228a4b1660b27a963963b9f12c76a5dad9aa62ccc720eb (by decide +kernel)) (s 153 (k 5 8 13 0x4a2b27e0f42806b5aa58e67a3955ff2b5dd6092ca58f25966480755bf56262b25ea39bf2e15e4b4e59faba489b315b1eab60bcb4c6e99a7e4c4c56482aebc9698b331b77f2c54963b576e1d6baace36af6260352e15808a4a1e45e0daacc5d464a278118a38247a0c3c1deaf9e0026d1c49d27540645da6c522dcb31dd86396ad2b8ada38972251ac372c533592ed0709e5b55e583933e8cb3ab7cb711b0f13200116759a9aa1629a2ed681118ed5f2f912e8e44ab446e174463c1d5326eb9d4acea9a5ae312ce9abf1a2b67d666b21ce6d497e83d1a266f61b588f1848900990d42a1be70e45c291c576b1180ccb (by decide +kernel)) (s 54 (k 5 7 11 0x5a7f3a78f731f668a873349b81dd61943c9b4733f9260b02eb3895bf1981c8bd5a4929c49be785d13a897606b46bea407d2c9998f07ca4429f2ec933d798e6d324a8c32f49f961e11cfc3a4dce3b6690e3cdab12d9267a9639aad1d6b35a078b3a56bd0775928109408d5a807a58adece165c5bf1383c4b5663c499f120322ceb (by decide +kernel)) (s 43 (k 5 8 14 0x54803532cb3a61b0e942b46766a0cc56c522c8f14b3eacd142b8e66a49f56eebe5b972cd14cf217689d15e6aca2c59aa4a3364cf8a2cdaed5da53b5da59b30db8c14beb37dc15bcea59e0d4b549a997fb408676adc383335b3e422acf142b8e6c90e1ac772cdd12b764e1fcb72e59d2e2bcd5947a28d77cb31a2946918b35da519928e1ccf3a5acb36bb57694ed932dcb3661b719262a5b927f0e0a565194bc5db24c3770a9cf2b54b2513a569fa35021197f973c93b5c572cd1493327bb8295651b7596e5461b1675fb (by decide +kernel)) (k 5 7 11 0x4e50224cfb522dd6133d688674bcf79aed33e72b7916eba58249bb535b87408465916f36270b5e0b96b4e92c80f6b51d29a90dcf8ad3207f553c580350ed5f4d46f87d4a0d08cb4a649c3f912601ac5f0e67ef33533e0bcbd6bb4e830cf22439d62bb (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p171 : Impossible (0x2000100200020000000000000000000, 0x8421084230242100001004010040100400000) :=
  (s 106 (k 5 8 12 0x10a84031473a73196752b88c885365c5365d4b42ecb1cb1e2dcd49999df289dada98e0edfa5b0d32c463348b9ac3686d638ad238d331e671b88d5685116eb4ce5901e963ccd3aa35cca29d2dd399fda812a7e9c69ea4cb31b0d6bf5469a6d0669ccb118adaae2b47bcd7892600c56ab3968562b55c9b1285181ed87029e8f4b04e115bef7d3829ad018b355ba9d2f0b22d0609d3c8856996299be49d234c79c2a17a9ba1af55813 (by decide +kernel)) (s 114 (k 5 8 11 0x1334495e123350b918819b7de40cd9388ea659da24afca25d0a4e2cd59c3301b42d2c794d0ee0580d30fb5769d3f56860312db3f4635b207830b360c1f7ccc7230db99d3a0cd6ab1862371864026507257de528753d2984d867709bf594a2372e5f34cb5e2326a51af62d261461b71d8ca6a5729a675ade695e8ccbd014d4ae2bbafdcad4aeb782c538e19ce4ceb7870d6a9e5cd126b50fa315dac4759edabc4660a94c0714e182e044cea749c3a7827a59ad11b85df733c630db4a94e156ba1ce476a0c8baa783 (by decide +kernel)) (s 98 (k 5 6 9 0x42e955019496035ecb051ae0342bb5735e644f46f898c26e9c6bc2a8e47e582c2643b3851bd109eaa5c918f3b045e66c9ced9a2e2b (by decide +kernel)) (s 130 (k 5 7 11 0x2335abbc8a747cbe579fbc06a304eab0cd3a52596dd3c0699b3e022c87aa6cfb98a5568ec5fd4862cc191a43d3d863b5d224d849117cdb3c06d5a53348b7d3c76b5689163352916eb43714c536ac073580d76ff780d9add3e58ae9c733439abc4b0e6458d3 (by decide +kernel)) (k 5 8 13 0x4545d278729a6ba4f07e14e3f52e12fc4e036ab01ea6c9799aa49e6b99aada12a6c9603d2783b042bf25af944badeab24c38abad10eee376f56f0bb78566956e608b8a61c2666a1fab43f26262b09d2cf9c244ea95674a15baf96b4e4b64c884d96e158556c1589ce64e0a0aecca6c54871cad6bec623b5e66b755285368a4db6ce9516accd6b509e1580d9251fc20136f5a83fcaeb1668c574ae07ba98e148b258ad8e59f9be5c55d6036a82055298aad72911a858d392cb69ab1361a3cea6e1d6f126eb5464b26ab6c48a78761d29af7301a61f63a53c4c8c488d6baac86c96ab4423296f9c9166fbba9f3924a7f36af8a71fcdbac6980d4b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p172 : Impossible (0x8400002000100200001000000000000000000, 0x21084230242100020000000000000000000) :=
  (s 126 (k 5 7 12 0x22ca35d48487a9d4a13f3848e94719646b8e64a55a76ce164b07dd6b5917c4ca65d54890b3ad12382d81c264dad123494b3c3264dab8ae150cb46f87a9e8e2b1693dc23b920c36a5f89e2bbdc355f0c4743 (by decide +kernel)) (s 108 (k 5 7 12 0x8852f68506b6c8d7d9b9f1c60b5695596df2cc6d5f7598d1e62b175487169f8f956824e4b05b54cc62f7b416d57247cfa6d5e4344f25ad301d67ce64d48570ae56abda41814e3265dabbad135cc2eb5c5377b5603419a4f2470a6add28de8969c642bb521cc9ea51887f2d8b (by decide +kernel)) (s 111 (k 5 7 12 0x69dca56754a979576a85f0bf29b3c5b65e8f5284475a50c2c16bfeb0bd95d6878cfd01c10699956f34d6b177daeac4e0bce60c13280b552e0909e13d57db6bf75bc7e5ad5e134276a254cd07a37cb5e23146e0cf0b326e9c286886cd382d06f85dd573e3c21dee9ab74a9e79d670b13474ca84135e2885dd6c4eab (by decide +kernel)) (k 5 8 12 0xa51108ad3accb82d92fc8120b64bf23adadeb470bf16acd723e16df690f1d777ce77e173c9e4eba06cc76dd79feb41daf46f4db75de5cfbbd8b80e86e728953430623d5c126cf47c5d563b6cad4ab65a42c876d95137cb9085915703e4a374ab23651725864eb532459b2df885da87293a3926a02f1d512e8b94fac0dabea934b8f2d4a5a5304d170a7548cfcb51a2cb02c8c9c23785fa7c5b2506df8fe3abf8b91a4cebccb9d6e358b8873c46f8a035ca506cb7475e7b5ebc4664c16b17f3856e4475580de6a5f3cb59e1b1c9835dc17260cd33276921fd9610a7b97559a743454ed94be78035a725893 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p173 : Impossible (0x400002000100200001080000000000000000, 0x8021084230242100020000000000000000000) :=
  (s 108 (k 5 7 12 0x1eae78655ab018ad96f5e27a912fd59336690d46745c171e2c70168d7c2d853667aa378e46f251a7aed982d06fba30cbc0c151e299761b333e74a35c00e46bb6e5368be6429b335a61ce926946e83d53238d8b (by decide +kernel)) (s 111 (k 5 7 13 0x5555c985fb931aab902f4542cc12b902f314ccab251a0ee5929a25f132d0ee35856db50b1c8ce451adb6f738b31b2d5e2ab4cc802f315c67a34edbb7385466d5bcf542fd532754a35a90f54a394c57c3dc0f69edc3df55730cc7361fad6e2323834e89baaf7d5e2c1aeeb4d475e65ce1df8f153ad0982de3e173b9d6cb44ba6655e8ca695e87ba8d18f0b (by decide +kernel)) (s 120 (k 5 8 13 0x28d26fdb19ba51a6cbeb5d6bd9b8a0c666b5c39a2cb3c5138d2968ba75a1cb8d418570e7e582db295a7c1e76dd2946d17d3f0ece2341294631aee6dcd53d2bb9b6b6e6db36e6bb639f0c46038cc289313d2813852a94893518e4b21dd14c7088dc9c278e0b52b800cf98e63bd976904d5f6ff0ac4bd1f160b5d6a8c1c50e724e06e9d4e643e7a9655a31bd3ac108c7982dc811c4ad5508eba64c80b50b11b0ceb (by decide +kernel)) (s 126 (k 5 6 8 0x3e5db89e32d404df364a3253381744c1ccea38502e64f8b04a1d66c1e79827a6f5704af76a6833a75b4c9e2e274cce8b7b7862342ceb (by decide +kernel)) (s 129 (k 5 7 12 0x132a97f5719aaf3de3335bcd9eeb34d9f8d4729b7fa100839f1ecd25b6e95b518c6f1003848365a9cced921ed132a94f56cb6c86b950bc4b8576a1e1aadc9ead96637511e8e94a8452d96d4f0438c4f5357f0fc7c5d2780ad0ef49e1c9372f2af42079a3e74aceb (by decide +kernel)) (k 5 8 12 0xf9f245a4dcebb54592fce534c7972962ff403443bbcd1003fcc66cf01b17e2d146fe78295ecd1007e231c0d039d74ccab048e2419c509b978d3327dae9761a63bf5b1f9685daf9e00c6fb476f9eab3ac5f386482921725ca64f01ca44a17abc14650b62fcba261971e7b542e4f2ca664b01866c8dbbe64bf2cab81fad5bef6caa963b5061cf129a25b166b50556acd79b446038ccad49a2bb9218e1695cf3173b450e01d09ef3a4b57aee8765a55e7536536755c2b1fe5d13750709bed438081ba8ae31957c5c0dd52afa6956ac03a7d9a2efcece130cf166cd067963c79443cb1e3c2afcb3af46a3 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p174 : Impossible (0x2000400002000100200001000200000000000000, 0x8021084230242100020080000000000000000) :=
  (k 5 8 14 0x13b5fde9772ede1b479f8218a76ff063ec91dd74741d3c5558894df2ebe470a0184d2db67c1d6a0bf1a8fb3b901a9c8f290db97b20a784eb801e743cca8238ad9c2b1ccb72eed425e8c9712bc936a7d9b732e29fc653bc4ed8ffefa51afa3e594c1caf21da44be57ac1345e88b94b05856a3acfe4d9cd7b72e5260b53f8f298a4cf8d05e66914ad7b1856d946f79fc769ad29fc629f0f5a1344b1f4e895e47e512f95eb05f85c0ad46aaf4e7aad15de0af939cc720d0f498f3fc986705c53f8dc98aa25e8284946aaab7ced54bccf963cfc133 (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p175 : Impossible (0x2000400002000100200001000000800000000000, 0x8021084230242100020080200000000000000) :=
  (s 59 (k 5 7 15 0x1120f9e83a60674a394893cf400b49a29c2cc7cb8f9d4e3446e1952c8778509412447478a135bc5c0cebc6a7d4d130d54c0d3c49883c38144588eee76291c9dea7a4917a31c893c7cb7b3672198ff2c2ce1ca194ec86c2c3464b61a09239ad83f8d4624e2c5588ebca6e929a1dc478b37151541b1253e2c19c2f9133 (by decide +kernel)) (s 103 (k 5 5 8 0xb9e86d32ee78331531419265d80338663b6cf53da7738bb127e3cc896abe7a1ea0cdeb (by decide +kernel)) (s 81 (k 5 6 10 0xb95024f3e24c78b970b8b9773b5c865478bc7893f398ca70be70ae79b1dd2138563ec5d033 (by decide +kernel)) (k 5 8 16 0x18ac90af8ff50ca53c5c2ceb5cc28562a871a073857bc0819853dcb9f4703c86b9f9340bf1dd7a364b9e5cbfcd1f85c225f47802c4bc4482fc7181fe4eb53aac37e3c49f8d1690f46f71e059678e00a77b9c68b2cf0f29ba509d0ff229e2c19f28e546c90bf6b24e9d29e19e7d093b561d2d9f940b6e66b54ec9f1d24dbd0e071965a1ed643ba573c26e570671e05e2a5729da11496cc720774d171ced78e345af2b661b14a8551e70dcd6b90372da6344890b30761d0c0bb592a2e4c0aea923a9ec6158a44b15b6048e9ebea719748308f0db87d118e843394fb73a94a9cc7690efc28605da857b553d8c2be52212d9262c42d12c569d6f5cd3 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p176 : Impossible (0x2000400002000100200001000000002000000000, 0x8021084230242100020080200800000000000) :=
  (k 5 8 14 0x3ad13c643b916891ee7f644e0de33c435c88c60d0e19fe580aee54634c4e2a95c932300e64595643d4c6606d10ed4c6e9158a0e709338b874321b04c932e1b5861cc5686d63d0f862302d9319a2e54479ad8adc7f93ac538a6136b3771d13265ad66ee78ac29857cb4b9b8c5dd5cf04c9badd4466b5c72b8ba81baa577063e2c73c0eb51dadac15a98f39e25564b7670a20d6b97c5893f1c2dc5f155ca7983c5e1598ca64dd0a0679993c998535593c47595a290542856530ca574279926675bd68b54eaa6c66ee5f2681f9cf171715999b329dd0f1294790e655f2c04a854f0893a3e84cf17533db34c0b54a9c4855e31511fdcfc86db711fe53ccb9311b969b5985cb4c1d4fe36a0aff24cc4b (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p177 : Impossible (0x2000400002000100200001000000000000000000, 0x8021084230242100020080200802000000000) :=
  (s 27 (s 96 (k 5 6 10 0x2154e249be105ae78262c133ed6aa249ae1986408c137c285367c2a48ac0694c53442963cc6b58e40f6da2df3a18ceb (by decide +kernel)) (s 78 (k 5 6 10 0x2a5cf30290670a4782d3393282f3cc9b7b2ec8d7f2c86558adb3f2b0c882bf5f2f1fe669eb (by decide +kernel)) (s 141 (k 5 6 9 0xe73919f2f37a9c16917c4db3eb42b30290a14851811ddcee14a7613429e4a98ac1990eb263f5224d11fdcec129d8e473c342743 (by decide +kernel)) (s 69 (k 5 6 9 0xa57aa5557ac3f74aaaf58d6d721ddfbae68b054e245c8d3e1cd3749560fde398bd07cac94ae15f16e3c4c69678745d648eaa24f18925623 (by decide +kernel)) (k 5 8 12 0x3948af3c7f9e173dea8624c16b2a536572ce9868b9eedf144ae3a41bc5f673ca58a7a31a66964a1ef9a13d794020fd98275a9e18bd57ef41c4c4f0fbbde1f61d28ea9893e56252b122f72ce9860b7962b9176aec2c98fd6d683007c5daa5fc22906a371a82176624eb2c4e5bbf850939674c3b675cf958eb976e34cb6a02562e2bb546fb69348b6ececbd6a3c432248a366cdd12554a24d80662b72ff224607596482a93349b437ac636b340ea7fcf1092bbb5515f8f7207fe509c4a3a190efd7ceedd14489286c38576e34d72edcb3e38aed79404a48775be3fd7ceeccb34741c2f96a3b6703 (by decide +kernel)))))) (s 17 (s 103 (k 5 7 12 0x36daa5da14ec64d52ea7b6d82ed50b98c7368b5930cfc3d5f3acef31509f57f9fdaa4cf2cddab4bc93c2f944bc646b993c561acd12fe392e140f21be354e6689d562cc963131596ee0565be27c73771b33559f3522af8bac90ff0ad369ca7bcc4b (by decide +kernel)) (s 81 (k 5 7 11 0x35a43b0b1711278c14af608762903e1655e2675278ef70ac51a59cc70b8923d12a3d19ad03f8cabb9d9e6bfae585653c48763bcdcfc77855ba52924a4c199e4fbc942c373cdf0fba52c62bb153ee9492afda13 (by decide +kernel)) (s 70 (k 5 7 11 0x14aa7a51274a64dd2a7aae16182d06f6712ccdd645bedb6f378d08b16c5d6030ca379aeec3cd2856838af9656bd6b9a014c4a4b6dba5d57cf67851accbb4c0b85c2e19bcd4ae199ee8cc5484d0d2cb8cead8cfbeaa0eab2af8b (by decide +kernel)) (k 5 8 14 0x1e712e5f14a7684a1ee419d2857cbcbc700a31cba419ed6e953aa6d40624ed58769e502db9ba4a751c0f0a1281c6594050f6b21dfad13f16ebb66b95af2b6ab6391bd9f9552638662b6d52bc914ee2862d21df850c0b857231c15db6a57ea53d8c2bb4ee54e4ca005b5096b346bdaa9ed54e24b675ce33b5c2ad6c964d8c48ea170b466f5cd3e5cca884bb31ffc6619e298c2f8b8502a4a53a4e1675da81c73f6a01299e61bb91dfd5daef74243556ccb9c5aa587a93bd14c634fb3d5840722ec7b9a3c49e754b5625c66338ef301e3e0494f4a34d19daf287306017ca0755e2e8bbacab (by decide +kernel))))) (s 152 (k 5 7 14 0x726ef005953b0fc83726f91ff24cc00d385f2ecfd72ccf9aa70f310b6ce17d5d9f94b35a7d9007993c4b155a0469dd72b5722bd91a7c4e89a8d548e77d9a510ee5988d4b848a5cb4cf1e34de907aa8ce55af57adc62bc7c549517f931b168bbc03c243bc976005c2c798ceb (by decide +kernel)) (s 62 (k 5 7 13 0x7e4111b809b75a2de7c551265f6b7a6a6b96af15b6d1382d15138d37a71e28d7bac269d789b1cdfa9d6e52ff293ff3879d621b651aef4ca35eebdcc9639bb8dc2fd7acf74676b3dcb9f28976165ee5ce8c9695ee65880958b8ad59a6433878644b9660b48a29c64b2c526292f722b70b3acd98a41bc374680176912f96124cdeb454e24f1853 (by decide +kernel)) (s 167 (k 5 7 11 0x16921fe11e6802e5dad7ee2a63ba582c2b49aa70c89331e53e5c6af6a0ac73414e24f1a13a5aa087a59126c3f399e2e79926fe87942eb9f013b6dafc0bc8778565f295f885663b7261b56bf013fe7af070be2fa62926eade15bd18ed576bf9deb10aecb067f9614af434d7315933 (by decide +kernel)) (s 182 (k 5 7 11 0xe6efb8bf5393364bb7b50be6f51e535cbb71c98f3d46e4c3686d41b0f59bf86a4d5adc6b5795fcb048e7e3344c06a34554c63cc8619acc326b855ad92f5a275a9eb2eb7237c7aabb3127e31ca1734fa893228a1ca17dae1986d63c501e44e5aa902bc2bc2d6192bff2e4fd499bd743 (by decide +kernel)) (k 5 8 13 0x42af78a657dc81ee4ddbc2dab979acd2e5d1bd105e63cb51ae40fdced4a54755ca44602865b54f67bbd9953897a38ce1e87cc99314b0f402dafffad76c1bed7abf911ca4074b25ed6853dc833ca6a3bbea9e33b58f321ae7f3b5c86aa2619cd7197af14af1075ee6496b51d7f64f76f0bc5893f18e658cb24ecfabaa02c7aa0a9ec76bb7e64a4b558a6eb1596ee0468aadcebeae140ff1b5f1f2018b934c675956b9ba1145e1669962e569aa54ba962704eb92d1334b43429eda9578592e24ebb19e6cfa4c5775f1639c2d529de8d4da17887ee5856a94ef29a8d1ae27267690a29c43d29c17b5ccd69321e94ee2dc989641b (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p178 : Impossible (0x400002000100200001000200000000000000, 0x2008021084230242100020080000000000000000) :=
  (s 167 (k 5 8 14 0x2d40b9adba1dee538ba501a7e3cea6b74a9e61d203e9b67a1e712e2eab95948384e0bbcf9f8b04d1725ca74e4c62e2b6d7473ce53671a93d4f34a11862c569d703f2d468f1f0bb0d3ae220b44c62360f07c96234ce7588d3219d120461a75ea94743e2d86236942f310abce0517b923a15d6a35694e4cdb6ee6cebcdd57bb70ce04ed42b12d18d3a505a98ac63912d1ee4af9531e1699d115d0fe55e7ca3bf4221895d6458345c2865d80777480156272ccb2203b8066ff915e2e599f36cf9021cba466b4e52e7a262e2b (by decide +kernel)) (s 177 (k 5 8 12 0x79443bf03262b64bf211b0be33ac16882da67027b5ea8173be97c92cdcdd68943a104ddace988d846fd1d56f97c91f6b11d0d87d91386d32e2721d2472031c9d7a31c9803f142e9ee8eb02634d12c5f6f614a235580d2899568e54ce0d1f17e3bb8572785d648f0882a23811cfd1c8d4391d0b0696aba1dd6458265d80777480156272cd10ee019b8acb33e6e93c80d69b152e9cd3ede16d77d8bf1a0e2b (by decide +kernel)) (s 187 (k 5 8 16 0x3d618e6245507e5c2e8b6826b1f3df8f0c9d7a9ea0f1d3f780d1361f0e3574ae2cf275a0e552bc225806513f8baacf28a6ca2e4bacc0d48d61931864aa0fcb07d1a33451bc4a8bf2d47891255d39d30db0e8eab0da239553e0a4b0db47e2c5685ea354099d6c345cb827c9eff543c4643c4e8e569d6298dec722563d1be7d42b35a637a026eb672bc4a96d2e8e8bd4a15d6ea4cd4634c944b56c63975b4712cab46f9825aa1e55ca98f0bc51bd25c657ea680132cd1c4bbac8b04cbb00ee08ab13967cbb7821cba466b4e16a8f3d674f75ea769400d063943b8a262e2b (by decide +kernel)) (s 197 (s 141 (k 5 7 9 0x7cc24c2128c12c7558adab9d286f9649811a85a8e9774a23fc4ab1489e15ee4c608ad7fc15e63bba5aadd8f94e86e9fee894e8243371a55a1643e5e5a2c46e575e1d781f291eb285dd7cafb54715c53 (by decide +kernel)) (s 135 (k 5 8 16 0x1ed5eee5f73b5c79a37491ff3a34469a2773a38add3b5c1bbc86c4dd3c3ccd17a495799faa2df342eba4dde88f08abb715dd6f92636dfe7b579b9364b2739c53848a506ca47d57a3ae68ccb2cb7c7cb444a617c0fa93a6c9f190d96fd68b9722cf3a7dcd57c2f81ce9e086cb48bc3dca40ecb6971d364daffc7ca47facb3a722eeb7b93cb93eb65ba722eb9c731c93774932cb6e91c9335e78351b3af3c487f93af2b55857f9f1e8d6b95ba1263f91a68fcac375f2ce992fe47765c72fe394b2d8ae791bf4779b74d1d4fda70be5c4b5d56e9aab592c0703 (by decide +kernel)) (k 5 7 11 0x54d711bbeda281c73540b9df096409a285d0d87899c733df181a335a8401d453d3ca8f6d4b1385badea487e5946703855ac098d311bca8585be6eb2cb979ef099ef5c1cad6f930d5c53855bd87a322c523921a1f722799329a04f548e83c879a26ce8744d77d0ec5f8e2b (by decide +kernel)))) (s 108 (k 5 7 13 0x372c1120b416e93627d9badc30e9362f5cc123d6dadb75b86b9d76d463965aa7bad8d3467a98629f914a0ebb6a36089538dfc5629c35db1a70af27955e2ba2432e5fcbe286a9a8ea6b37b4cb31a787becd2e9c8b062b83e4e4c8775b61a29aa28d85738e6091c2f043381f2bf1f28e87b5ba48b0ad9667962dab (by decide +kernel)) (k 5 8 14 0x2933b9714be609d244e8795799caee4823c8d6792c956b598d79ae6bbe0f0ece8a35badaeef046625a9f95874b75f5385e606986d2cd1d86f902e34d79d168f9ff38378b12c46c1eb78e4eb6183899094b1cc72845ac69e669713166b96fbaca139e74b1cc950857ad6591c894536ac8bd1e304c71c0da1fa1f34179f2e24590cab4db855780a381314d1c4bbad4682e5d148739edcd69103f947351bac90e4eb61daa9d096869933 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p179 : Impossible (0x800000400002000100200001000000000000000000, 0x2008021084230242100020080200000000000000) :=
  (s 47 (s 99 (k 5 5 9 0xb5538d294ab83d1133f215eaa498a2bf5a3893 (by decide +kernel)) (k 5 8 16 0x1d3edc1a22618f5275a9ecf24d93bc77a1b419930546b8afcd6a8cc6ab43bc8e7f084763e57cbe6862392d79dcf418848b44645f966e3543dcd051b2411b248b95a3c977285064bd0ee77cabcc54cf85dbef1342e7abc11c2d0b9faf1476395b14705a2392e19e2683648bdc88c54cf417bb73f3477ee0915fb5e94ff307a2338343e2d476345934392cab2190db7d6ba5f39de6ce43486cd31ad79fe5929b469853eda23fb5b0cdf835dad31f95ea7867cbb7ec0d1a6133a9a76351e66b32b24dd98e74afb3a8cc63fd7669e562b22c2bdcc377cc17aed3b5ee9fdbc0b2d958bb1cac33d695f630af0691e86a7dc987e0a542b114049f8f964fe263a234cf3278d0d22b7cc97c222c4b (by decide +kernel))) (s 37 (k 5 8 16 0xb5cc88c6fa8422c1683089cfd1ba35a9c2edea372e7ef3c21bda2d8cb96f9de785b9a1d911dceedf62a2792e198a43baa439c78dec544f2595643cccaf164360f1a3afd584550c09ea6299265e9264a0c37183a726353ca8b9d72354eec824dad9718d3b5d3d172618c29a2dd0a7d4cd7b901179931ac2b4706856d91a0aa1933b317da499998af1f6596a538ed44698f3b2daa86de3d86d4ff28b9e15c5876f13639e3c6f7cb2a99d3d5621cb51b57b50576fbd51125896aaf99a3a629b3f66a57d58ad3bd49be6682b83365aadf265c46f5865d215418bbd57fdf373fde150556686f50cd93f9bcdbcf7219f2f69867cf21896a381b84b4e1782fd7a9101bb39582958286654238b127e3 (by decide +kernel)) (s 27 (s 109 (k 5 7 16 0x4adde0257ce85f16bdce60ab4573dd3264bf675346f30e590d03cd077666c993eea59b13252cad72a1cf94055f240cd6c1d2e722e29d2b434ed9929662f0ef036dae78e6b4cccb3378d7d5c5c3bfd5ebc47f73b4228d84b33e7c351688e9217a1374cdec1d234f69830a49bb3d2bd9f0f9486f8e1419c6689d4af31b56c5cab9e14098ceb (by decide +kernel)) (k 5 8 14 0x8af7025a8576af5a8d3cbd3979363b98e92057791a6640f159337cb1e49d245aa468168e58634e2b95478675a137672b4919fba493603d4c50d94b17d2ef944b1274836ece96eb6ccd9327b9c54398a56b15bbc8f158aed98add7c57096deb9b2606295ad999f31514b9c396deb98347dac56cbfa16b5a6c964d97eb458a50b62f32294bc063475c178e384dfba2b79f363914a880190d18fca897326393499311a85b0d94699d663b5b21ab5666878670895fa8c744a7b51a6198afcb (by decide +kernel))) (s 59 (k 5 7 13 0x35b07ee61ba225ef31caaf1e0ccc760b76f8585e2d8785daf525389099ade23a9bc1aaed7cb45578b3a61c2f52500eab47f16eba7ba3ac698a94d86f85da70acba4312bac8b05cf748d30c8086619bade715d8f18279b57f16a9f2d4e39e3c49f8ff25b48f67e2ce94e889785ab671253b0a51034e8bdc9d093058ba2478c0f9e243bad38ae4b (by decide +kernel)) (k 5 8 15 0x2b74beafed42c4297e5cae3f68310b8c8d322466abe77a5ca3e786705cad21d57b55bfc9487f04bcc8894964b25e2f54b219bfae2b56b4a7a4d9355c5304d5c330ad09f2df792f582d7223fef675c9e41b88e19a93fda297a0670b4c62931de30c52785e4d0a1bc4bd6ab88d0663bf21b61932590ec530dc0843d12f7994dda3121311a197ad49cd39595466948502f2a25e1bf8f799e426d7ed09c16d921c0ed7f66f3422e54988dcbe5fced72be7db385a10df13a67e586604e5593ab94c1894e482b05a5c06553d62b44b9a6399a0e57284fd50bfb119bb330e365014a5cc46b562b729f811b0dece0cd0b05b27c37f024db54bc9eb11c93 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p180 : Impossible (0x400002000100200001000000800000000000, 0x802008021084230242100020080200000000000000) :=
  (s 177 (k 5 8 13 0x764ef3c908a50c16b1e2016b1e21d9d6416d0debdad1daf5a3b73868e7962dd9d29911019d68c49ea4ef8540ca64c4e47a5a87d39654f82dafb6d76f884ba1b0fb2f96389c87296021d9d2401d68c69ded1bc16f866f9932f34c405331b558ad1c6f1a5d6634c308f61ed5ae1ce4b3cbde8762eefb47b488c0715d2bd0e71225bd626c195aefa0f8aefdcc650715a262fdadf2fdc6a0f30b5820cdfa5b85851edc53da6ac6f70b87c37956117857ca25bd5bed7284c8b (by decide +kernel)) (s 187 (k 5 8 15 0x2ae576485fa3ddaedf478c174a365b52fd67bb67ca2b5a68836c920df1952e23c2f7cd288391b0424ea6d372280953ba46990ceb1e68923e2b540faca1c2b3be2b470b0a37b2389d66888ad19119395656a78a5cc2877a16c371a23f427c88c8f0877ccf170b9f77c57a321be37c916259ed5a75211e7cb56b8937c8f2dfedc1da3c615b46a8f8a92e92c992fcb5190ebfb7384be51d9aa952ad9d2be10160b58f089312f474964ad3c4afa295126a596787b5d0eb283cbd7c95448296add307854568351a85a3315e3e2a4a8b15e3f860943f95a893b5619118d8b (by decide +kernel)) (s 141 (k 5 7 11 0x18c281788578c644517154bb8a29fb20c0cd8d5ce94b629d0ff261a0955ef42f96ce55c1cd234aeffe44356296a7030b91be545ff2bdda92cd153a37f292e8b5593d8804564355a2e58ac5385c2e334bcd9334e592c8655c67142d16b031d002f1c4c64415bb3 (by decide +kernel)) (s 143 (k 5 7 13 0x18d9e3c8e5d7e00a50b0686294da9b412d5c590db3edcb69d79cd4f632adb2856723dad6490e0f4302e570bb0d76e64f54ebb9a9b429e66bfe6951d8fb2db46b68b52b986fb334c6b5e67b42bdbf46b046bc52f72da1451d8c8615c0d1ae2943db715abd7bdbeec573ccc1fc5030cb5625d6db5eaf353ee578ec127e3 (by decide +kernel)) (s 151 (k 5 7 13 0x572bba57bf5374a1e4c15e98c87b6711a9c8a14efb5fac546867b1a325af3472beaf535ef8a118eaea314fb7538a50b552231d2ec8655ba50f267aa1e4c5e67b64bd960d81b510c5454ef5e7ab798866321b4302c54e95415c5632c5d8c6886f1eaa7cf06de6e2863220ae16cbf744ca5f89086c57e3 (by decide +kernel)) (k 5 8 14 0x17229c40b0cbd7e3db8adfe18f399e477f6ff5cf8c278a5b7c6c9b3d89ebf675fb51ae90af0b5c2d9e540b84d9c682b2dbe36ad79ea807594b5703298edaeec97eb672ae0e3b60ed434228b71b75f53f58ab3e3274bafc735adcc9113574bb048aaf34401d1463cebbb17d661209a1eab1794d1a5da8fc7aaaad545aab5ed4f336fffca8e07abaad4d18292e6aad414eeb42c878af95e747ccc5027a6dd68590f06bdf0b6b40b64d9c2b64dd7e14eab9bd79cdd2c9c2e9492b18854c51adbac47789564351c53 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p181 : Impossible (0x200000000400002000100200001000000002000000000, 0x802008021084230242100020080200800000000000) :=
  (s 152 (k 5 7 13 0x3f2044cdd316e58625f2c1fe4f58ad13e685d64cdc89381a2347b89069ee44f61876f136f915a2b44644b931bb3154389347b9b51df80318132cb1f7375b132407431bda20df94401615091074f5ba6af9a02684fc5e60097e561da5ef1034c159b6dc39ad78ae4b75a3de5b9f715f512c86cb711dd2960f120f322b5eb3afeb (by decide +kernel)) (s 62 (k 5 7 14 0x448ad2272214f2a1dd264c470ce93db50e2722d4b1cc637bfa2ac8799a4c550c86d01181709e3f33a7121d7435377c28f3cc9936045813bc9df40cb82a5c525de467f1c62e248afc6798bd92cdcd9a347dafd58453962943e80d625fe7ef13c86930eba5923a64cb31190d15a858ad9ad33c9a1a0f0b66932f49f2c8a28f23dceb1adb24f23dd88ebfa7ea7554deb (by decide +kernel)) (s 182 (k 5 7 11 0x29489e9d6a1eb2610ec36b04a1d0b218aa244644c9cae094390deb7670b0976e0c05a63ca7999a1c99372642150b0270ab7da78f7607312fe395da65b548911b0cf207d77447b4247add6dde45820b4f9ca569b145743 (by decide +kernel)) (s 32 (k 5 8 15 0x18985fee04d9295f882bb489da84b0db1c7ad96be48639104378b7675933b901321a439bbb24491cc86f1f6ba190dd1a35c876ddf731ccc682d21ed76ad5876f136c946e77bc23e854c50568da48b066293a42d7399439923214c32198c546fd38136aaf5cd2b96604743b7df28803e56eff17da997d3d061856591074f5aa4cf6bb485b5dbf3b5b5bedc2daed29b24b2006bbac276a65e871604d098641b552ed4c7c465d7355893f1de4009711b41862b5ef4488c69d6da3d6bcb78ae4b04cbf9e8097e561c22723bb07699702634d3327f9764eb7afeb (by decide +kernel)) (s 197 (k 5 7 13 0x105a276af010b21bc782d3af0fe2a47119102dcaf1910437add9acd0bf0fe39038e4eb1ae391222f39a2f34cb91450dfc0643d1dab1f5234e2b722582de3d968b951d663852084f5acde2d498c8b026235cf8bc133b97f5afe80dd9893f1ba46ff7b74990fed8c78a21af7c5016437c68b74e37b1e284fa45d56c973d13b5e259723e25baecf588cf24459828ac0743 (by decide +kernel)) (k 5 8 14 0x79653262b64bf215a75c2817e544c0debdaef2236178ff1b93b5aa01e7bc27507c6df2cf016c0f867903b9705b43626dcf53d480f24b400b01bb3127b9c4c3745cbb7dcac9eb3446993a1c5ea4ce20ebd268c90e4ce75c9361acdace8e96d5eb72f72746305be4e932e43157678a84d188c69d2865eb3c9e44b7a72cf35409ba9202fd40743cc872e926b9e340188e2bdcda6ef65b15ee43b789be5c3dcad2877ca333124edf759d3dd72c5684c8b (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p182 : Impossible (0x200000000400002000100200001000000000000000000, 0x802008021084230242100020080200802000000000) :=
  (s 152 (k 5 7 10 0x7b3b7b064edec199f676f612ccf990d21a84dd6936ccd69533382c131f92d33cf1e291dfee6cbe4db0e62994f177580418afa8978a718af1f15458a6c225afe2cc6c5a2ed30151e0d3acd64cf85ea46aeb22ceb (by decide +kernel)) (s 62 (k 5 7 11 0x5af2c735afcc0e17f3f981bd7b5f24cbc2f8e2e13ae54bba500f950bbb7e5faf8a4b1274a2711a2525da4932571689d6c305a2705a4dc5688c54c6ecf171447a36c82637a02634c55468d7004a1dd998acb36260a0d8a2b45a5469bac94045799bbf962bdad6816ac8b (by decide +kernel)) (s 182 (k 5 7 13 0x5e61adac7a1d86d62942c87885e434998ad119126d7adbc8ad4498a6cb74bad586637668914c1fc40cd0b7209d66302609e3ed5cb81dd98e514afab12fe32da24435ef8a02d9224f18abb7daaac36d2b0d53b4247ad531588fd48a280743 (by decide +kernel)) (s 32 (k 5 7 13 0x2d7f31cd6a05a817e544c0debdae5614400c32ec36f35e7e2d1b62900875ae5cbfabb7d165be9b6c30dd0c49c34a2354c1f2588d3250e2d13ad870fde2704b2f5aed3393046eccb2270382d3af47b9453ac098d36cad70ee636d283bad176e85e09000d8a2b45a192af958e34bae5732038af962fdaeb387dd2d60832ae38a60ed76b0ed63db6ac8b (by decide +kernel)) (s 197 (k 5 8 12 0x1cb1dd669375afd7ca06b36d4ce04d13077af6b85f3ed02d33813e54398d182d72fa1042590cdd2769b2dfac06ecc49d2c2d574a236cc9623614c9d0e2cb6cf0ce134ce64e150b3ad86f9c50a2cbd70a4c11bb3440e89d7a3c5a00efe202634c132e7dc15a60b3762a4ed376e84e337c4220c33e588d3c892558631ba4df374b14f3b1c582d63db76a44bb774d8d1c0f976b82e2b05a2735a0311ad9d1d57b9bbc18af6bace1e236eb5acb259d2da208f6e29acd648f6f6b6ac8b (by decide +kernel)) (k 5 8 15 0x166acd03fef5cc57b9626db526af3857ae1c3dda779d531265902e37be74e75b0ef34400b2c98a6459e5d8b37cfd5a4db7fa4d72f4624c95290ae59646b44eb61a244844714987670be4c5d144ee4cd33de18a74ac4e69e8e33c78131a76cd12ca57b7ddac936396d407434e9349a4806667cd03145693572e7d4a9711893dc8de74c344b9d9ba0628ac636b3511272abdd87b962e6c8af732789705b15b00ed94f68ba2a4f12e74596dccef76239d07c2ab1221db2d2cb9776729e3ce98659121a60966ebee3ec8264cf9a0628aed9c0ebfa478a88c8f0aecc548e8404c46cf72cf0e87b5a3ca55f28568e81a693769ebace1f7445ad68933817ac99c40932c9674b70a08f6e29ed11679da4a0d4564a65d0b430dab (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p183 : Impossible (0x400002000100200001000000000000000000, 0x200802008021084230242100020080200800000000000) :=
  (s 152 (k 5 7 13 0x199bbf56ab80dd6e8173faad6d90e76cdb21dc03338c9a64f554268c766098fca59ad3dc8ad92dd3c7b8d1ae03bad90dec933ea4869d96e06c9fe4b4d4b75a27d9604a9775e54b7791723512a5d293746bf5ce681cca6b52ebe2d17ef01a0e1738af1f25458a612e38b31b162b855953c0d137d9094e2a3422f461342975c28f71ae4cceb (by decide +kernel)) (s 62 (k 5 7 14 0x55138245da6d2a9318df6d369de76fb64c97c4238664bf9e21bddafd78913c965590db6a5286662f73cc2a9564581395710ac5d04449da44f15f8f1289124315d53c6e92e62943dabc49b369c84625dadac52a8132bbb721dc2a93f1832951bd16278623f529a75d537af52e45cb8cd265d0986f926096436dbb719303dee2a1b5b80146430491dd8dc01f5d0c0b (by decide +kernel)) (s 182 (k 5 8 14 0x7480cc90fdbbed12ad64356f6c873b66db6930598666e9c2ec972cd69f24851fcbd7c60a38ff267f9fa23f881dd6c18024fa1a596d522793fc969a972a3912f578b75a27aa44f11caf968f9fc5a97cb55d851e24fc9e78b81873a523e92d42e7171575cad8bc26a57d6034190d322244ec3d1b55ba48b21a99bac400f966b8be192980aeaa5c6a12e1a2bad94c38e2d8b3ca9e0ed945a3599c498247f06942eeb15fcb771a64cceb (by decide +kernel)) (s 32 (k 5 8 14 0x7ed02e1b4882b0da276a12d93b7c71ebd563b2b0a2d96d1c49da7540b2660c576b2dd46a5331fa67f275d535db1ddf2cb43dacc361dbc4dbe454c62196f3fbca18a5cf020268b50f4514158e50956afd3b728625c2a1507ae16829704ed3700b64dd0678b066096aedc1190edf68a0c023499e32691aeeb09a2d33c30a9298af1604c5287958bcc9dae9e830c2bb57ad09a2e29540e132dd948fb561b538185fe65bb8a2f94499a6ebfae18bdf6c2d1e341441eed7655619f2d476acb4176664c18beab127e321be7323279449b9364cd36492ad63c5a68832968625f39acd55a189724dc51928476ea5e44ce4b (by decide +kernel)) (s 197 (s 151 (k 5 7 11 0x2d71586b9151504dcb3526275dacdf328cc298e6681350bc16843586486c522dc26358ab11d694e930a35b2d17065982dbed98de184c4759c531930ebc2eb34729a8b5c6bb40b0a643688a453c86a9f7b429826d52a5d16e1645b118ad3ae4b448172f8ed22b2ce4949dcd8ccd1571494e322b3ce698bf029b14c5b8e161beed0af940b1af8b (by decide +kernel)) (k 5 8 12 0x5cb9f991218e15cb916f9e5b95d08c52eff24de29a8d561629c9f8cf2e5e86c983b1c68fb67b8ac1ef37b913f69ad28eb267854211602c49d2c307126aa458dff144ba13ea62a34dce289e7be134024e97e8608b7262a45a95462a1c0bd0b8d74a85c53d1a3e19325aa8f7b2fe8badb27ebd2e8a51febe04b79aa3818a50e8782a355f1c73e5c2f3c46eae77cb15e280fa40f6b446b8f714b166961ad643 (by decide +kernel))) (s 53 (k 5 6 11 0x2d6d7f2b84e178b95c2f0bc5866cf2c91bc2bda68aa9540c13621c6f1145dd0267a024feb5c8a856b5b0d0bf4f7439d12b438ac8b (by decide +kernel)) (k 5 8 18 0xd699d53e5c975cd2e647bc2cd78251db36e6892629e08440c548f436b72f570b15d56145b2d33d0127aae48b5bbdb76a02c9983aac5c57b9b6ff921c8b7b2e5db36e6394265a1ed6193a6ac3b789bc9baa8931b2d1ad5788a1c93a56efd45ddd20cde6e5772557a9ba24dd2d28138bfa77368a96eba4c5734e0a33c50dde84846e5ae40985d2d053a2789f275b0d96f1e7434ed377c5605dbee06f1e756a64d0b150f1ae299afa6ba73bd133260384f96ca1b4460052dce87f5de6975bf57263fa5dc568b6f3033147c15a46b51a2d45a64ea849f8c720c2bf1549acd24de74687f926724f328d132a468b262ed8adcb5cd1d93e79578b4710a4c334726493c2e4b (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p184 : Impossible (0x400002001100200000000000000000000000, 0x21084230242100021000000000000000000) :=
  (s 101 (k 5 6 10 0x6a4964bbc81fa9419968ed7bc81eb91a614c39e207c18e476a506807b7351a07de42bd189ea346b81e23e192f70d294dab (by decide +kernel)) (s 89 (k 5 7 11 0x3322a4335a059a59b9a529b6d20ca6cc146ee58d2c6a35543b1e8b6fba5762b18678b0ae9307363374a01f3973d126c4a65936fc5f0fc6536182f4c81c1e69366cdcb37de59c739afde974a53b90c06e5dad31a834bf8e34c474955caf835199920cc68771a66902deb (by decide +kernel)) (s 131 (k 5 8 12 0x50d42e271cd9e9695e23eac73ece38e78e03024a6cab499ad5d68ca03de6736cbf9404bb010276fba5db96cb95dbb89e6934970390311e2fb74a64a00ab25bdbc363fc82b0cd264b24a0edfb074e28a5bee8371e27069ab1312c9204c16a57e4e5763e19278b992b28dd284f101cd969278b90eef6c0c46bad13d45e6eab1578324a57cab3f0c06e590d1371aa84f9285b7dd683953d57c3a4a77faf521da48f6946c794e98a301b2a1038059b3 (by decide +kernel)) (s 83 (k 5 8 11 0x2ca9d18c7a1ef68d3846b991c7694bc14ae5971f0d8ac64949ac594d73873948972c92bb33272b5060992a809e674fd7d528ed20b5c9f0dd1917c31aca68de340ee43786fb602710e09326c59ed026cb7af95d1917c5a25cb739799389a25cf2cf13027aa6de968d6c356bd9797136572fc8d6090fd46f5634dc9eab2dfeee40321a8e52a7a5a35d4ee4c8b0c9a439e2d35a5dfab9c80db295cb955f0ed28b54d94b98071e8c4b (by decide +kernel)) (s 143 (k 5 8 12 0x667540fc06f21e99e03f8e34cb992e6429b28161cf55891224489c695dcf48f82e57546f63f36a9006a3cc88ec655d6d23a4d4a0d659e2050325dd59a93c94749fda043a5570c97395450e603566137cb12e927350b9b1f987badbc75af3916f9d15ba91155bbf301dcee529dd15bb956adfc88623b9eb9338cb46f0272a95f8999b2b12d775a20c9d2673c39ce0d36dcfc460356773d4229322dcb (by decide +kernel)) (k 5 7 11 0x2dacb4a07b9dbcca6ff2978e2901ef3a5d8234ccbd6a3b7e811409e59e3f6406458d6b4f7689d1848b04a304b01d962914b137a448868f54bb04082783c722c6b326eb4c80765f24e74981d46ca5ddbb82d0ee0306dfedc3230027493aff92e609bda1cc06a312d143949aae74cb8f5ded32eca65c9707041a7335a5a27643cc4643 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p185 : Impossible (0x400002008100200000000000000000000000, 0x21084231242100021000000000000000000) :=
  (s 95 (k 5 7 11 0x16fadcaabe88158677bae58fa2695926f38554d73dcd724dfcbf096bb9a0ab75268f292b255a6ac6bd4baa535cd17a5af97acabead325c6383b4dd58fb472c2985f6752c305ac75e6f595e0de6a919213c5d956b461592e9dd72b4ae16035f1639550be9b956f981ba977a9adcc04aef395cccd02ba26ea17957a3d55bdd46b152ee5340783c2ceb (by decide +kernel)) (s 125 (k 5 8 14 0xd455efec9d695da477e63babda53bd8db305cb29dd4396f5a265f1e2ffcd736b7061482826ab79deef7a7372e89d2db74c914d73d5f12d57bbb32c804e6cb44ec7aa519570359a95faad4afce6b34553265a0e9387e5a75f57ad12e16af2a03a26eaeb8782cabccdb3371a35ce8b2a32ca0de6a5715a2e359ed1075b532c8244664fb6c110945d14ab53eb30580d7982dcc99701ab3d1d2e77d2eca7b5d9af74e62fdd47770fdf55e4867deef3863b358e6eb65541ddd706cde923bf5ee9c3bdf9a265c02332aeb2e5e160b586f565932ec37abe27d98a28c11bf0bcd17be8f2b (by decide +kernel)) (s 143 (s 83 (k 5 6 11 0xdc8df0c7713db2e7e2faf86af2c808ee259d28d46da8d3255acb3994661cc6b26de6773d5d26afbc98ff8f85e68258275a8d46a8d1a61cdcf0da86ba264b99e2ce69d28cab (by decide +kernel)) (k 5 8 12 0xdca9f2a6400695276a37a972ad432005ee09975661cc9b623416f163788db5f825ab8b1cc6accc16b7702328de1ce2d59a963bd6ee040a7bcf3265c2bb2a50577307e18d68a5f5b548358d33a52e89a28d76da07b54bd4f3503c1773bde7995bd29d60b8f04ebc3da281ee76fce1e3e46805e709450e0d312fab456b9adae17409580dd46ba280d4b519563bdbc94746b7277bd6e0f3c488fee7f9cc086bbdc0f8953fc680c47773f154e213154e21e5409c5b936660b5cbb9c116d5dc16b934aef2c5f64076447773f42673b9a54076dadcd3982d1bc09ab3ac88fdd688ff39dcfd08a4dcb (by decide +kernel))) (k 5 7 10 0x5af47865f9223fee23705b03a27082d719cd514ce01576dd1eeddd132e9ce55ab813c2c5414ee65e060d3201289674a72ad56f2ab8bb1dd82db9dde46b7344e1a13cad56532a64e064b34ebc944f3a51956e4c2b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p186 : Impossible (0x400002040100200000000000000000000000, 0x21084239242100021000000000000000000) :=
  (s 131 (s 118 (k 5 7 11 0x265cf108b8012ddcc6f9bddc939cd9d08c62e17ac8de22976994bcc7bce52671154e16d45690f09c935e78a8415f55ce9598d1bc8698d2f5670b6facb5e729cf339b95b13c5b48d6b35a90742e0b (by decide +kernel)) (k 5 8 16 0x4e784a98d5b9adc3d9697e632b9e78a9fbdcd6da5a92b8d6148274c75b4bff212e07bb696a73b4ad4d59709d2790968921bd5fad2a120ded96d203b6eca84f89e5311ca804bc1a6657e0d34d9da980d5ebdabb1735a75d137cd2e4579acd62e9ccab81d4d73d790b5a8b4e39801fce14b8e5bcd944f3531b288d99acd3bc1b9802f0b75b379738351a5ceb593359bd7800275b73fc5e8eeef2c5d098d7537af5ee6ac4cc624eb9c2f1df361f5aec7adc33fe5bba72cf8132adf3ba0c5f2c4b4a7f9cafbdfc6f568461cb2da672da24ead1b2d096b626fb55bad2955963db2e79ca449cd6737f27cff27344965a5321b6f80f9498f0b3af4739020de85bb78708372389e07a983dadee927a90a10bce32473ae1a73fa8c931b98f3 (by decide +kernel))) (s 103 (k 5 8 12 0x8a87ecc0f2b339901cb7af12ee34ae13d7e501f073982b5b67a5745f0b860cc572f23c26135cc49e266903ed6024dd998cd33789775b7c752ad322bf1aff9aefdb3403cc872943891d9fe568437897bf34c0ecb4e64ced61629a72d3295aeebfe595f2daee97bed62ed4ddf66c5312d86d9735e66969669f95b31e6eb55be771dabcf339dc5477ebcfab3da0585e274568dec4b1268ac056cbebc578e994af0b1bea2a1312d07a3 (by decide +kernel)) (k 5 8 14 0x59a8796d7cbe4ab724a7a305089982557b4a34026647b3a28d381d7a9049989009856f903f1715adcc737b54fc1bad1ef6fd1275982eb383ce66921b34991a623b15a25d59dbf42b9a7991db876666b24b4ff3353a6694a52d598ad238568335ebcd382a9b52640bf2f462b78f379d1f3a926605b51ad1ee840302625c3eb95ce46b15c1e26d57ba17eb844c9acd68ae162b5146b15c1f56837dac049bb361aa40a451ded96c2eb7e597de6cf1cb1735a0050f4b449b0c1e29f1832d9675e8c3295f08996b6789394b0f06af72eecbf4dae05a1604cc609cac5c398dc3c298333543e0d06756043184d3db65f962c355c19e6409bb89614e156be04ce1446f1383e25dc0bf17b53193342deb (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p187 : Impossible (0x400003000100200000000000000000000000, 0x21084279242100021000000000000000000) :=
  (s 106 (k 5 8 14 0x46655ab43eaea80cc9d652be9c574e15813a5acb5fb833050b4cb922d6d52357d5e9855d8dd688095615e9c48a3ec9b7156a0ab5b55c6b52c72f9aae89f660cc299a7f36ce56a9e5df66e8daa614cebb518ed6bb9a2b3c362d05173e198df3c7ec9376e7437d48f03a49333a7eb456db34a21a4c0e749e18337aeb214f255566ea57e9d94cb8933493365074e244aef9d4d15becedb8375a052be0fcf09baa532805eef921e9f79a28f7800af7754a21e8cab751ee642667cd15f3c376f77da5a25c6f76b51659ad2ab74cd1e16f91210d51c9623 (by decide +kernel)) (s 109 (k 5 7 11 0x120c65b9dd6b9912f3389313ba95e670268933c2956c350be77955ae2624d465b5cfaa4b7b84f254be946b726a5a0eb3d7ca6abbcd57a9a17d5625873454f441990d6ef5534455af7354b1198ee6857c3d59be96e20c30c46e664ef6d2982dbd4f12a06756bce96f529351a2f0450e68a3798d144624c07a3 (by decide +kernel)) (k 5 8 12 0x129854bc4e55a2edccb82d448685c0d72897608dd4c785a2140c65aa7a2b1d6b31c2ad70a9ae15dbf8d02664c49f66944b88df23c21bad9e136dc3bbd7091202db188dd9933551ef2a25a522a355b96eb45ad72391ac72a1e84b0e7e5a27aab385cb3d4767a702699d59af44d15af2af4ea35da7dd282b54fe134d14ab31d9d9438d4994afa7d58015813ecd5753d28c635d6416c1673ec9ad32784e68f9a5a87e17d1825cfc2c09d6692cceb215e17ac85f34f4ea312ee6db74c98d71a650baa95f021449db392d2b551e22893c659d570c4603 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p188 : Impossible (0x400002000100200000000000000000000000, 0x21085279242100021000000000000000000) :=
  (s 126 (k 5 8 13 0x4514fab734b335512e15e46a56e391a04238ad15ab4d55980921de4c70a4cd4b627aecb94810d62bb7d502663326aa4c3a2e7ab45067c951a64dd9395188d0b55c26af4c851270a05d4317551ad5557282304e54530cead1a0a0498d4b92c87659299c0b993e2fa6bb20f0a1360e2341f4d7641dd5473cf96df7e1479e2dc2ed7a3d4d15eed4d0674c5681e391ad15f98427e19a536f1753752af13242331d962b75235a2d4b2e190d26757752ad6688cc664d941bd2dd3d851e257b88f696b33d196d42ff402060133dba146635585b23a513552ae0f0a4cdeb3dbd94199246c07665b618a616bdf465b57be9d462342ceb (by decide +kernel)) (s 129 (s 106 (k 5 7 13 0x15b5fbf2dc5f833f500a745452afd5398d7f34168ad92d39817e329bc24bb973caf1d5af5676594de0cdc7998d5456fd345a940cdebd4b30280b653fcd59a2a2f1e6b454513fea4c762db9620f54c9ea52f43992f9ea5997b516d6a575375d398ec5b68a9cfe6acdf9e13c59be53c76a3270ba9c7dbb10785c29e52f01c9623 (by decide +kernel)) (k 5 8 14 0xed9cb1325b2fa9e79ae50bad072dbb6d96f54e33fce2fd4c4c739ddcea74cdb753ab39e695acd79b2c5da97ad351cd66359815dceb7da58ba65cfe5a39766a371a678b890d72b46fc195691bf88cc695aab57e34585566f35154b81c8d4e2575664f528b25a9c0bcef355ba5ee7a2cd663c3ca4789b4c393f54bdc7ebc941a5fc26b11eaea8134ca5e0b787ea85c0bd50afc74b409e15ba5ed4631ac0769b488f4ecb5780c3fb66e76fde9516b9d97570d516689f1c6bd3856f346fd555d0238755d2e9f8f35a289c0a128ae30251baa376cd5756ee7a5635c97ea644bd8bb9f358a143580fc679326ada56bc9e95d7331a8a87aad181076ab2022ea8d603f1b9345e16598f8b (by decide +kernel))) (s 135 (s 136 (k 5 6 11 0xd4d17e3b13ad4bd1b2d32dc5bc135d8136fb79addfa6c0f29a56eb65bb1357e34cb53e90b92d15d7ef966a4535cba718ba5f2aa7c0ca687752fae4b04b17e5b2f4d23c941d29b2b9603 (by decide +kernel)) (s 143 (k 5 8 11 0x4dd29a95b5077a53c85309a958246f6ad8b459553c39f8daa1bc13bdc29b16b592a5fc2153e69ab65c1a8d92e85ca9988b44d57ee5585625c252fe02301a2da517b9d5cc74ae798b9d8250e9782d5a13de67378ed569520095a1e869b71ae3b5557e544ff2199ad6f2da51b08eb03127531886acabe2ca6c04bf822b56fb7040d31a8deb9e13e00a2956d5cd68a5353b94d2ee57a5784d178b7db85e08d79d31c987e22df71cbf3c270bc59b3418669243e1b67e8d29a5598ec26f862d6bc5f9c48df11ad2bf2ceb (by decide +kernel)) (s 150 (k 5 8 13 0x306f9fea0323e2dcfc3394ff3c4b392a72d7fc5a1345c0dec93dbbfe78bd9f636cdcfd09c5b97e3054f4503b97278656f4a44a33f2d0becca729b901b3fa99e64f42ed568466339b436b9b2f9eab35bc4759a494c2576ad5f9cd28dd14ad0b92d143bf4d1ee75d55adb74ca134bf049603f563d86b1e1cd1bb579744ca6d50646f3ae0691ce9176ee3451afcf88903114484685c9769c1d34ef4adaaa9f277a6509a5fc93bf072580df21de97898b8ae195be15ab3676a97e09552e4bf2cab (by decide +kernel)) (k 5 7 13 0x29a0216bbf9e4f0095b64db9e6ab3a01c3dca50e9ab4c90fdbbfe5b8a7c73f5c3a33ddbe773d912d57b6f2be36e75358919cac7328ea32cb49e3cf2c76cf2d2c4d4a4f79a8301a570bf9e3d8ba535dbe5278d6d5a8d46065c067cf3bcc6b58666ff0ea67f2e1aef6dc0689464f019d69594df59bce9c42d1ccd603f1832d5f6f177da63bbbdfade2ee45e78a55a98ed484331b574ccab (by decide +kernel))))) (k 5 5 5 0x264cbc2ce44685be64af335f962b64865fc8eb (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p189 : Impossible (0x2100100200000000000000000000000, 0x421084230242100020000000000000000000) :=
  (k 5 8 12 0xa5d3e948bf4b7cd463b7cef3647a9e2c49d5fd912f275a7c70505b2d8b05aefe1726eedc798a24d73e7c5b271260b35cd8a3fad941323f3e9f6b476a96fb64e542c0ae0ea36da07c1f4fd3ea594d9f8c49d5675f2c1e6b9e486a7ecad3051daa4bce8f44d331e5e5a94e6340f91893fad32c567f3a65880ace85d9725aa6021ef7ecdc56af54dbad354dbaf3a2df6b5224d9d33d59afa38dae4449b0194cd1d3f531dbe4b5ae617d5689b4ed91c99e78fa674381a8ed6b9a783b514d90a70ac4ad48ef59ed0bf849e8624d16c1ee7a4773c47a9b3f168854a7c6897a42e4b45aafec7ee69466c5c5683 (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p190 : Impossible (0x2400100200000000000000000000000, 0x421084330242100020000000000000000000) :=
  (s 101 (k 5 6 8 0x22754098f18f2982e23ce8d9ec3d2f56ce878171e02b5ecbc71582bab904e03c505cb02608f301aadd7207bb3eaf1893 (by decide +kernel)) (s 119 (k 5 7 10 0xa1aec062b84e863582145765bcd43e2f0266350e02e6b8055990f548ec375a8c03e928711bd7f5e36407ea8d665d12b4c96ac1446c30cbd1972dad4c342f6b94817aeee3569b921c0cc6b0da61b2cb41e36ca1f0b931dac486598ef4a771f79bdcf9321d0d4a10d1ae69b560bd5e8929e3dc7c979a04d058c06a3 (by decide +kernel)) (s 125 (k 5 6 10 0xc564b5689b4f802a0222512d580b1a8e52878bfc6d92bf5547d9239d76a618977fd11bc4d441cb6d94aa9e838adeb (by decide +kernel)) (k 5 8 15 0x253a7bd02db3c472953e910d1180c13a4f45368fec8d7a4f475ea9caaa88fee76ab85e01d14ec0b109974fdef514838748ebf50288d8765a2f464d53bc8e2378a59dd2871222d53d2c400c87aaaa64019ed81b4464038274f1763bb25e82db25043b05af7f5ed400477d905cb94d163bbb9deaa13d5e4d929f4806e4fa6c0d285ebf1afde55cbaa75fdb9caa53b02cf6f521c069d7ea61d96b93270f661bc13b4c8ce886e9603218568a870496d219b381b55dd86caefd964bc5f17eade9907daf55bd3309cad766b5c49e2dc6bb9b71e20c130a37c26958b9e079e6a94074d69824d99cb2f4b31b2954ca717f29c5f94ee8f94b93aedb2d6e68321ca796a0deb94a1cd9c57e3 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p191 : Impossible (0x12000100200000000000000000000000, 0x421084730242100020000000000000000000) :=
  (s 108 (k 5 7 10 0x15368b85317e837c0de6cd7456be2d5c0d4f418261d188d514361c2c473c976ba573f4e84f902e0798dc2efcf0a8635dd65b76bcb1284b45a65c0731bc36d1e1c11d2418c473e93b5c3847efd435dd603 (by decide +kernel)) (s 106 (k 5 8 14 0x2a90d5a64340b9933db00af05a2cd55c985629bbc1681e493de540f53c0e5646e1006c352c06c1c398367a4bf74da1c02e1b1e974922cab21b60c6c1f6825cc9a5ba81f6973d1e6435698623aca9d0116e5b6de5ac701bc331df10a81faa41fafca32ac94a887b63e216615e8f5307d481cfbe16d96f930485e74f53b9366b356989304acd73cf6b173658fab21b7bf25e1c1f47691e7a5f8e46bdf034fbe9eebc6b9fb4c54b11a07b2db180e06a3c4b28f76a6ab5bb98e752af460a1eeb22d0b (by decide +kernel)) (s 109 (k 5 6 9 0x76c8d36fe7d0a3950bf4f4a6dfc624c13e14f95d3ea52be96441582aa9174341b2d0da0cd532a84ecf1dec051d0d87c35892be02f1267b6cf7551d1d87c358919d1b5e9603 (by decide +kernel)) (k 5 8 12 0x1330577ea6886fba35a07e3fe0fbcc66c8d06a71ca9c69556f73ecbbac53b2ec1da90fa3ea7ab07a93640982cd7058a6a3627b4c374ea4cbf0d6bf2dde635c56d32fa90db65d730e729baf863b66baedd2d1ba4d80b50fdaecb6ad07a975a1c66cf6cd9eb7d0d89b0c8b1cc1f278c89711de43b85fcac31ac06bf20ebb786d963b9ebb473f04a922d6b91f2830544b80d61658f1cbe55ac462a4435f53e9b75e7100b6911d9e0461c8db3853ad9f8813066cb4f9d7dd4a447e3d2c6699765ac3b3f9409916e36298b9f75c642a462146c4f9488537580d1df80da10301a04e4603745011ed603 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p192 : Impossible (0x2000100200000000000000000000000, 0x421094730242100020000000000000000000) :=
  (s 126 (s 108 (k 5 8 14 0x690652434a70c259fea641cb2dbd5080c6b5570193e053408ca81775ba429dddd2e5c3f5ec86b18dcac2e78d75315a27b138486abd5d8884de690a66091c3294c172dd235d8c8760838dc18c4e121a57548072c6ad9c0f10205f790bc4ba04b080c47b58388938e174ab7b3c79dcc86ab07e55668a1ecb4a70bf7a2710b337c96d0a5d50fb9f2ab786cb4a7b59ed3ef470a1adab (by decide +kernel)) (s 106 (k 5 7 10 0x120913cf387eb5573e28e46bc2e833a6888deacc9aade63bad11685c8d138f75047049548dd3c888e2cc2b55451ee74cc84ccf6a2c8fac8696d3273cc36e908d5da2180de240da9e8d575245a1603 (by decide +kernel)) (k 5 8 13 0x725e6ed4d3758a64bc36c687d19a504367dd70dd5dec73a9b18d3ae9eeb3a6d5c3a774f1e46d6997572eef84e9d9623748d467a9de6cf4390dd285d493235c67a9ba54f294182d721ac3df2d9f2a0c10a3badb13d4a1c871cc17b2a3a9a66ef74e8c3daae26cbbadb135583c86b584d100a8087790af9247b3c199ed43e8f4b22e46caf2de49988e56797b52b3e6e3d5b24ad5fbf1a9b4322b2f4e35ca74e1b44988d062920d67ea436fd3aacb79a80837a5d97792b4c26e920ef992e9c2f7522d1446eb2de3967e978cc95d55477784d116f0326eded30da5705c8c067b406b97eac332348e94d13b5e9e0cf123e9f888d3c1980d56690c5394b8dbbdb8d86299d36ae54f6b926982a250714c06db6cf11d0f8b (by decide +kernel)))) (s 128 (k 5 8 12 0x172cb85eef5ae24ef6b5fcabcc2e32d7d334418e74632231b61cf468731a2c4afc2ce0dc76a1dab62c8b91a208af688223eee33ce9c469f19a6ea368bfde35f26abe9c4645a0d112e6b41225f23db73cd9f69b960941b5e977580d19515bc3412350fdadeb31a05797ac111893d4e37eebef71ad5a1d146eea5ccf26cf862b40bcd7a1b85f6ae04d4b53c67cd000f4b7cba97371a87b576911be69857c8d166c36ebb85f6a67dd068c06459d6190af2b5c01cf9c2d0a31a378852c1360944b62f57c116a91e358801a0e5436cacaed3063b34260821cc694b95c218d5660e10083c3e705da44fb4c10304683bae2b (by decide +kernel)) (s 130 (s 108 (k 5 8 14 0x7c9e78f2ac2ac3b77d9a685d973f4e0c5a7758e508f95ddf3a140cd28de8969b166b709b36c368748efe699f395e9ae788e5ba50ef5c975ad301f64b689140f08e1419000cd698a50b5cb7704d77d47cb5eb56c3ae7dafdb990c79f8f55082b5756bbf77b9aee3602d3bae8691ea95a7aa15b16e931a1b7f82cc46034523dbb98d818e76b1c91fbbe294dab52f46acf73679aea792f8c32475242cd9a2edf8d8e53d1ba276b1adb8d06e9d36ceb983b58b3a55a75b4d9d4123cdea092331921f50483bbb7dc67e8a4142901b93c26aecb (by decide +kernel)) (s 106 (k 5 7 15 0xe3569aaa5e173c82470719e9ef348bd3be76b3ca8f099733ce1783b505306bbe17f4e0e9c495dc26b140d69a56a3752d5e77b0efd3abe9f4b0406e9d898e5ab22ce9ea825cb04a96096bc2be5b61daedbadd2fc6846cd1214890a01eada44e24c17095a5bed96237074b956ac8bd1ba5f681f4f75a5bd78feb (by decide +kernel)) (s 109 (k 5 7 11 0x11211a744d77d099206cfc78950ee3da47fab394ef9284e86a74da47046bd385e24d106e034682fcc3367c419e2d81f5194a61590f460a5253671043a49b3f1e97aa0c520a4ca27afaae15d648e4a15833b2dd275dd2e942f84dc8d5d0c8b (by decide +kernel)) (s 110 (k 5 7 9 0x7b51e1a8893d2e16e77aec45d96137e691c86b133a76495a2466b974a629120d6134e8fb4534269d9775b56e9aefa99020f3a7ba6ca4117dcc860b8df96eab64e61f9657374cad820a9197372f57535ca184da3eea3bea70b9776ac8b1afeb (by decide +kernel)) (k 5 8 14 0x4a887304a27e81247367e344fd3560965a47bace9a8f56bbe8873e4ab7748277840d9fd72559d1335b8a35b8f472a239227b4deaff774d96ce9d96e9a2ee0ebf25ab51893e491c2973f7833a5448beade66d1372c18e9eae3443ef5a6db4e98b6abc53eb52e669d7956ac1815e8dc6c5178eb6d7eaddfb8968c8faa74ecfd6a5a17c9722a2e69dd274e932b75a39513fb9751b5743478e0aacb075d89a25cbe1356e906ee973cc683311ba51377e23bbc271923b93c26aebb639d26ad5aef9d2cbbd590df6c777afebc70bb5f43b2c8b (by decide +kernel)))))) (k 5 6 10 0xf3628c689f8849da692a504e7e136491dcf1af1e2db9a3565b6cd1e33b788d59893badd566e133a7881b02322719bd4a23aab3826d4626b412723 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 112 (s 111 (s 124 p0 (s 89 p1 (s 145 p2 (s 68 p3 p4)))) (s 114 (s 89 p5 (s 75 p6 p7)) (s 99 (s 126 p8 (s 106 p9 p10)) (s 123 (s 95 p11 (s 83 p12 (s 71 p13 p14))) (s 126 (s 95 p15 p16) (s 129 p17 (s 132 p18 (s 119 p19 (s 95 p20 (s 91 p21 (s 83 p22 p23))))))))))) (s 97 (s 108 (s 103 p24 (s 99 p25 p26)) (s 106 (s 103 p27 p28) (s 110 (s 114 p29 (s 120 p30 (s 126 p31 p32))) (s 114 p33 (s 116 p34 (s 118 p35 p36)))))) (s 122 (s 92 (s 108 p37 (s 106 p38 p39)) (s 77 (s 106 p40 (s 78 p41 (s 71 p42 p43))) (s 72 (s 108 p44 (s 111 p45 (s 126 p46 (s 129 p47 p48)))) (s 67 (s 108 p49 (s 111 p50 (s 114 p51 p52))) (s 62 (s 137 p53 (s 147 (s 116 p54 (s 94 p55 (s 160 p56 p57))) (s 157 (s 57 p58 p59) (s 57 (s 167 p60 p61) (s 167 p62 (s 47 p63 (s 177 p64 p65))))))) (s 57 (s 137 p66 (s 147 p67 (s 157 p68 (s 167 p69 (s 177 p70 (s 197 p71 p72)))))) (s 52 (s 137 p73 (s 147 (s 106 p74 p75) (s 157 p76 (s 167 p77 (s 47 p78 p79))))) (s 137 p80 (s 147 (s 101 p81 p82) (s 157 p83 (s 167 p84 p85))))))))))) (s 92 (s 108 p86 (s 106 (s 101 p87 (s 129 p88 (s 143 p89 p90))) (s 109 p91 (s 110 (s 103 p92 p93) (s 111 p94 (s 114 p95 (s 118 p96 p97))))))) (s 132 (s 77 (s 108 p98 (s 106 p99 p100)) (s 72 (s 108 p101 (s 106 p102 p103)) (s 67 (s 108 p104 (s 106 p105 p106)) (s 62 (s 116 p107 (s 94 p108 (s 61 p109 (s 50 p110 (s 39 p111 p112))))) (s 108 p113 (s 106 p114 (s 109 p115 (s 111 p116 p117)))))))) (s 137 (s 77 (s 120 p118 (s 106 p119 (s 78 p120 (s 64 p121 (s 57 p122 p123))))) (s 72 (s 108 p124 (s 111 p125 (s 120 p126 (s 123 p127 p128)))) (s 67 (s 142 p129 (s 152 (s 62 p130 (s 52 p131 (s 42 p132 (s 32 p133 p134)))) (s 62 (s 162 p135 (s 172 p136 (s 182 p137 p138))) (s 162 (s 52 p139 (s 42 p140 (s 32 p141 p142))) (s 52 (s 172 p143 p144) (s 172 p145 p146)))))) (s 142 p147 (s 152 p148 (s 162 p149 (s 172 p150 (s 182 p151 (s 192 p152 (s 116 p153 (s 94 p154 (s 61 p155 p156)))))))))))) (s 77 (s 142 (s 111 p157 (s 119 p158 p159)) (s 147 (s 106 p160 (s 78 p161 (s 71 p162 (s 64 p163 p164)))) (s 72 p165 (s 62 p166 (s 52 p167 (s 42 p168 (s 32 p169 (s 22 p170 p171)))))))) (s 142 (s 72 (s 147 p172 (s 67 p173 (s 157 (s 57 p174 (s 47 p175 (s 37 p176 p177))) (s 57 p178 (s 167 p179 (s 47 p180 (s 177 (s 37 p181 p182) p183))))))) (s 108 p184 (s 111 p185 (s 114 p186 (s 120 p187 p188))))) (s 116 p189 (s 118 p190 (s 124 p191 p192)))))))))))

end OMA.W315R2H2R2H2R9H2R9H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H2_R9.H3 :=
  OMA.W315R2H2R2H2R9H2R9H3.closed_to_case OMA.W315R2H2R2H2R9H2R9H3.closed_root

