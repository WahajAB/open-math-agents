import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H2_R9
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Conv

/-! # Finite colouring obstruction for `Green14.W_3_15.R2.H2.R2.H2.R9.H2.R9.H2`

The saturation, probe and compact decision-tree checker below are adapted from
the merged sibling proof for `Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H4`
(open-math-agents blob 3d4147ccf35c390d1d0d1b56dff9e84995ba0cd6). The explicit
decision tree and its code tables were recomputed for this branch.
-/

namespace OMA.W315R2H2R2H2R9H2R9H2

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



def initR : Nat := 0x800100200000000000000000000000
def initB : Nat := 0x82220240000000000000000000000000

def palCh0 : Nat := 0x1b31b3b1b78199bb27ac3aa42938a7a0352e9ca1a945a2afa62d2336346d339a2b9e3f3c2f6595394092a5a39d429f8041544d497d3e93ab373d44518c9098858f62976c4894464c96534a4f3b8e8b8d4e72585c566f5f5a9b6778476b577064876055834b6350887a745e767c8a847e7b825b6e
def palNc0 : Nat := 0xa038ac199cb3b92534451b6d36359a423fa63365543c2db1a1a2922e9e297dbb492b2362a7afa98c408090519f9546398f6c41a337a5ab444d4e4c723e932f4f98945a3d85534a9d563b968e5f586f977460638d48877857676b5e8b5c9b4b648a83504788767e7a557b7c7082845b6e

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
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H2_R9.H2 := by
  intro c h102 h113 h104 h117 h105 h93 h127 h121 h119 noRed noBlue
  apply hclosed c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 93 ∨ i.val = 104 ∨ i.val = 119 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl | rfl
    · exact h93
    · exact h104
    · exact h119
  · intro x hx hbx
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 105 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 121 ∨ i.val = 127 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h105
    · exact h113
    · exact h117
    · exact h121
    · exact h127


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p0 : Impossible (0x1802102200000000000000000000000, 0x82220240000000000000000000000000) :=
  (s 110 (k 5 6 10 0x1d9d3dc88f99939166ba713aab96b354f2389dcac4ff8f43c166760ed6cb396f9ee7bd312f538533b4f8765a8591729c60cdc6e75b9669c46a592da4960bbae76cadd6232572f6b (by decide +kernel)) (s 94 (k 5 7 11 0xb4ddf6933bd61b5820dc4c8c8b7589dc377bd273e2e55941668620293ce6235d4cbc8deb8bfaea3a75ae6b052f8dd7059ed16f23f1badf581a8dc8bf57c829d6051a684c8bd18ed5e6edc6e6119a9384154a69c670bbaf06bb6a8f3497b54c18b342dcb (by decide +kernel)) (k 5 8 13 0x1899516f8922fa711c4f6af1522fd1346e5d4dbcde78bfaf135c11aa58dcc6f372e470fdf13d448b4e467ebe2c46cb7f1b9dd482322703467cafc4224bf735d18cdadc098a685c8e27b71a2b9979e2de5bc8818d32499ccfd3a0d39a8df009c8f89c63f589ea93031a73e2eabb273afca627f2ce27b3de5913d529198d4655d9a667018fd54f2372c72395db65d567b5d98193392675465f649374af138b9996fcf56d1feb25e27685f8eeb (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p1 : Impossible (0x802102200000000000000000000000, 0x83220240000000000000000000000000) :=
  (s 123 (s 100 (k 5 5 6 0x2d2c9ae70d9379b1c381da46bd9e7227e970dc9aed351a723 (by decide +kernel)) (s 130 (k 5 7 12 0x1f9f5f5267ea232a7ca7b74627c2c96584b7780d027c341bedf1589b9629e253ecee44de927ddcfda52749e1a1312cc6ddfcbb500cb7498ae84d36dd3a996d7284cd9f2f09ee8f1f0b9ca727225ed77915daf160665b44dba13d1f96936cee549cbe78a5f862dd6e554ed3c7fcb968cc6b (by decide +kernel)) (k 5 7 11 0xd993af70a22953dab4af72afc015cb4666ac4eeeab637cf121f15ca9d270b11a8711a34c6b6b5cd1fcf39a5dccb3663b62b817855ef35c468cd4b5542e34e5a1a0b38cd01b9df8bebd4d1ecf0b85ed70f164e03686a3aad16430d05e3d79953da6260aa7d4b9773d36153a9a04d4991b3c2df3b5a97a3 (by decide +kernel)))) (s 126 (s 78 (k 5 7 10 0x10a57af05324da3d7325bc146934ab0f8a57e1d198aead51d27e52a7baf0e85a352eb7b61fe3fada5c827ab77694dae5c8f61b66453b485269a8c0b19a55f32ab639f83671952c94dbe170f154f97813c5a6f9b4d9e6d25bc359ad586c1334f4b8cf329bb2d9a11ea5a1603 (by decide +kernel)) (s 71 (k 5 7 11 0xc34cf2afcaac24c4ccce052b794003e4e159a0376654f9566aad8e7e0066cc8b65a0fd30252e55b2d4c9bc3698c3e8c3664354b0ba1b993669b54b4a7c385a65c52c5c46b92ee65aa88e532d4b6661b4cbc132de5ad4e55cf007b573e4d09f70122eb9fe4ed8ecca9916cb6eb02f4c094bcc9b73dad427f9314b0b949b0c29253e1cd3 (by decide +kernel)) (k 5 7 11 0x13b667e6c32fc315a992c2db1cf2656f5cf52614dd6c288d3188c8b2a6291c8a439e6405e6c8b6294db15cd98fbe5b79ba6604a58e6924dcb9ca9b3a4b2d2a7492e66c0a66a0726e7b429c4ec96bd7f4f2dc7fd3311992967b63357b53048f2a60952c1baa9a2305cb6e68ce74e0149834c0689dd68484d728cd13354bf4a9c0bee69354fe9bafcab47261651b3ac04e69af3 (by decide +kernel)))) (s 132 (s 110 (s 78 (k 5 6 11 0x1d536e47d5984c1395d87c3334f154f8a05a0f2f17174b42c1de2a4d0afebc3026bb51805a5a15a6cd54b92786e465b (by decide +kernel)) (k 5 8 12 0x7289f872a3a3d2ac9f7baf692ad0293e5d08e972b47a852734d79da556a172a2752d1dce8e72a4d26cb7b0234bdaf84ad2e0cd13a96ccd568ed527a7d6447ca45a9709a783b5b0d8e66af799b05a5a1186ca3ba7a1427dca3ea4f09924c3f97bed13f1eea274a7ab702f34bc27a311a61f9cc2edfa5a16132afd4ebe65dc3fe4ebe44f56a4d5e7958138db8a0dfc884d56db156e2eabe4d56d35aef07a355526e5f978b0b96bb6192ebcc26a4c46f0d2c6b (by decide +kernel))) (k 5 8 14 0x1f3e453c6df3f970e237869634cab0cfd4cde1b93b5a820fa2fce0c93a5248de5245fc3e8e69b1395d4d56e78e6598e6c68352bf0d1fbc8bc2a8c93a713f0dc9a96936c703535b1fae9f4a5361f1a693688668d3f2f86e4c0bccb9ef37088fb1bd4a614abf2ea3b8472ccd8debd7a988d2bc93759d3c404d2ae4588dcbf6bba6cbd5cfbe9e64cce5397f2a3314c02ae69ca47255f9783cc9cdcaf32e58d663 (by decide +kernel))) (s 135 (s 131 (k 5 7 11 0x7286df6755a749a279b7bae5235e4bbc952d74db431fd2b2be5bb76a6aa35cf6dd67b746f4d29de5cb2f3503dc9de4c8f972f2c06537cfa1b579264dba04fef40e684d26877c1a53f4ef2afd0fb769c4ec09e4d94de7e69c2d102c4c4b4545d180f2d17e987de4cf47d3c2f37b5d85897b34ab27705cbf2d144fc2e8ba39a694d26e8f3e27623 (by decide +kernel)) (s 136 (k 5 7 12 0x49a23679d0f49018357f843e1de982d0388cc832793e0533cb9e658a44f45a2736653488944f11e0cf315dcf76e359538cf2ff72a3e60d0c26d7292e5f9785db750e14f3b0df2dc6dae66091263cf9c39e0c96912e4cb1ad2998d56be4dba53b6c8755b34d728a35d577c9b31ee8d06919b96b4e54cfc3c58a3 (by decide +kernel)) (k 5 7 13 0x29315c2b8805be7da32df9feb49379e27ed2b306393ef841acceb94615e8d0d5556a52699e493f87c2cc8c6b4ff357dd19f53a7a1a8f9572838caab96b4f979429ca996bb7056dfa6d7962351f733dbe743c64681912c97cb01de4e6de6bbfd601099e6d3a65b73fcb3cab78db57fb772f0663556e4d154cb73d69cb3 (by decide +kernel)))) (s 110 (k 5 8 12 0x1f3611689fa4a4c42aa9772d1b145b26276f9b48d2cf8349b51f961274f2359558d49a0d56d214ed22156a9aaad7459edd3c425364b26a99e56bdaec6c4ef86936dbf9fa943c45250f2af3c69cb9e64b5058dc68d392294da5264b74b24dd7c331ea53825691bd0e7cdf249d2cab917676c954b7b4884ee8957453989763dadb204110a94f6ad2fb707ed413ddb9b1f39c526d7832662376fd2109cf8703 (by decide +kernel)) (k 5 8 14 0x32951ad0c92fcdce0926898d32d09c2dde55a4de524d9d6104de86a735ccf7dae14e273276ba1927503deb7ea6b9b93c5e6ed425b39addb2a532a749bcdefeeb5cd0c4689dc9e2f378ca972afb514e3255e6756ed176e8c53148334a684c4b01aabb7926ee8cc55564d344eb217bbd8691102177dd5c97088fca8da9312f07cadb778a4eb92b756a13baef359bab1d0c6baa789c3e9fe9f3eb9a227b0df2d86d160eeb36663 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p2 : Impossible (0x20800103200000000000000000000000, 0x82222240000000000000000000000000) :=
  (s 118 (k 5 7 14 0x6293449a4d3cb9cc703bbcea58735ee6c8319ad32e81312713b89ecd763e1724c8ecb0cc76309a24dac26db71027ed1e6db884a6e36d7f674a4d3c656ceac30434533cd86f425a5196c3e25b5fd755db5fff7325af7fb8962911a64a4dd54f7d1b54f5f9614d97ef46ab3da134cb3dfa363f961489df8d55e955c4f2488e96d9d58c305557a5aefc8920432614d4b (by decide +kernel)) (s 130 (s 91 (k 5 5 8 0xf9cf38ede65bf2c174e31fc4bb3b2f91156dbe02783 (by decide +kernel)) (k 5 8 11 0x924ff91a65bd5a47e1e472a15deb01a4b6cb6878a8572ae79cedf38ae66cf0a6e3fc8d719fbc86d5779fcb0c4884fa6c81489371f4d1afd9c9321a07d491cd699775ab71583d28c4d968225f8c46f96e5c72b4fb8d72aecb2fea913c1daef536bb6973a2072b35cc0e25a55b13b5e85791b877165b03e7eccb9aa924d9b88c80d545695f7db24df4d2beb203606559d52af277aa57d644f01df6c199e4f2796664484fa6917d58258325b3c58279138f4763 (by decide +kernel))) (s 124 (k 5 6 12 0x3b67962939790d289394a489c59abcf839b5dc6dbeea40cfdd7951a7b464ec5d64b63bdafcbb925494b6e9bcd89d3ccc9b2db1957e3 (by decide +kernel)) (s 133 (k 5 6 10 0x1e48f97aa90d5ee57a56f5e30da8ab7f08ad3c5a640dd39fcc5990f50fd9a87b7389de58938c88d5ee8c2aea423f3cf247cbf57c76325204b676da64c0995603 (by decide +kernel)) (k 5 7 13 0xb2cbe339ac4fc89301591a49f668d0934703e3429f6625ff98b34512c95713a33d9a342ceab3e0972c80fcbbcc9c1649de71f3c84ac019325b35d8bde64e95805e6559172b97ad3b26b554868a33d195c8d548f039f2cdde6aa90e0709755d5521f979580d5696992d3a5aa7fdf5b529c8f46a97563cdfaf46a972180fc763 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p3 : Impossible (0x20900102200000000000000000000000, 0x82222241000000000000000000000000) :=
  (s 103 (k 5 7 12 0x16d109f0ad5d2e5e6791ead6bf0e47bc98d3afd1649c5a94cf9632489fa7dae769976a51f8cf313d6ac9227ee4f3836ac8663fcd298e47759248be8c6eb9ae47914b68fd3a5655e6d26e7342ff3cca6e0df689eb96ad29c4ef3c8b1b2b3dec705499efe7c4ed8743 (by decide +kernel)) (s 124 (k 5 5 7 0x1189eb3725be5de4f9139abbadc6e124b5395a4d5abae8759d5aa74b709b93 (by decide +kernel)) (s 138 (s 118 (k 5 7 12 0x73453ab71f1e573920e6c34cf84c93ab55b8d7e6f5ef345ea74ee10bcafa69063cc4e89ee2ef73a7badbd371b45c3a742eeb46ef5cc9682ad4ac4f09d65afae7e34534592d31c8ca365370ba4dae69364bbc89fa9c6ff7309ce5ce4de8fae7232b0664dd4439e12b94b8492c9227caf96d595e73 (by decide +kernel)) (s 130 (k 5 7 13 0x14baa2a23af23db21b299a6f4c47b0a3db6da8790dc1dbd3b2c4b3cf95afc29de6ced5ee70e27f90ab5623cadc6ef2069cd119d6e4b569cdd18828ddef5dbc2b5f24d099ceebe9b55fa4c03509f91e5c6e4c8689ed4b993ed7e5cd73258cdf8d965b9c6afb5459011893 (by decide +kernel)) (k 5 7 11 0x25a87cab8d5a5e7252a51bc493713fe4eb79ceeb451166e4ff28427d172ca1257bc9f3bcc4ec99850499cdc2146a5b459cca3b9c4a1f047a945286ce735ddc6e4ec659bac5347b7ab55bbd394ab752146f525926f45c4ece74924f9cd0242d42c19ea446e4d26e2fccf351a27a4dc1984d11a1624f6b (by decide +kernel)))) (k 5 7 12 0x1d245fdbd5b9cd81fd2b0ec60344b98d15b224ef365f81ffe4cf2309b8e13d591d0c12a36277a9049f331893cac069972c8965582964ab14e5e5525436c893ce7f5b0d71ab03ba4db2a9841efd6e9ae472afa6a55250ec32cdd3aca92cf4e6e4e9486dd3a5fac537421fa50f154e7b5ca44f61b802998c49913 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p4 : Impossible (0x60800102200000000000000000000000, 0x82322241000000000000000000000000) :=
  (s 110 (k 5 6 9 0xd1ac9c6e8cd93dde4b7c84d266f9a4dc7709a7cc0b64c4e34c4e2adfe48b069d669aade137cc708f95b248f34fd7e3b1e8ddee293efa096a17bac8751dc392dc39f7d1c9016e9f02a758d663 (by decide +kernel)) (s 103 (k 5 7 12 0x4562e3981d45d8a8ed5766c19335b3971b567cd46b73b24dd856ecf6e38bb83df2f9ba7832a6c9c6e7b66864bcd4690dadc54c67e4fa9eac23460c9a2ec2fb6abd4f19e305926d92f982df3e5eab32fd6586dd7246cdc546f1375fc777c4e3394b377c95361059d6c8b05a65ef36cd54f6b845abc3b751b05a49bc693e75b9e70513b (by decide +kernel)) (s 138 (s 54 (k 5 6 9 0x1564896ab305b13b5509b45917abf7913e7ef52c2684db4d947c52e7aad88d925668d29d8d5716bc59d2d7331d4761b66491a695f46cd70a743 (by decide +kernel)) (k 5 8 13 0x1934addcc9a739ba73e7aaa5d8c5295c2873696d774acccf998c72dc55a35cc98519313bd50eea5d0e132fb6696966fbb966b9e8c92e322e1684d89c34d0a522ded6bf044965445e3f79152daada0cb8d7fbd4b09b7df09ba34a763854ae14d5ac9a276cd0a32146198fc6db71c8d34afa366b853a1946c26a573e1cd89dd6da56e664c557efa2d1b83e78a976314c2d4226695e96b6e57dec33e663baedb709a4dd569931a60b6276cb54ba1833 (by decide +kernel))) (k 5 6 10 0x436e90392bfa8d73274a7cd968b0ab2ac78c1e9464dd732fb1cf998c36d89a0d42aad302462694f189dd0f568a5486595892668d32fb1d29f742ec0c7a377bf72146ba1e73 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p5 : Impossible (0x20800102200000000000000000000000, 0xc2322241000000000000000000000000) :=
  (s 136 (s 123 (k 5 7 11 0xa509b044dca8cb11a47ce65f2a2389bff30ba384ce743fad9254bb468e4c89cacadd6b92395649decc4e067a2ea867580df4a97ba12d54f9daf59827b25a8f99118f16d5e7c5a649d85a0cf45d09e8b779a79ea582ddae87e3 (by decide +kernel)) (s 129 (k 5 7 13 0x1a60f1211addd2b89356644a5508b33cdae825260b4936bf4aee3c64970759e5f2a4c250ce8077db24dd2a97a552ee30214f67068aa4c0629a51e6095a2016679b5d04a4f2777966f04279e5ab32bed8336ce1c92497a62582d5992978986dbc15d64a27a50952be46c96f764a07ee7d912039134183bdb8751ae3b3c940e65dab51a65a93d18ad11b54d027a53c623 (by decide +kernel)) (s 132 (k 5 7 13 0x173eb8311ba006a8ed988dd4a97d1925476598dc1c0f930679ccd02e0dc53a3b67637ce556592d6493ea455e0dd69575215b4dcab817b660df6acb9c1983e704abd1d96a4c469d7ae801dd625be40f29cbc0ea4e1ee69cef9501a8badab11b97b8d53f0e55eaa9772759aa6114f293aeeb32cd7539780d7b838351b54d0a403e5ee340f75b5623 (by decide +kernel)) (s 135 (k 5 7 10 0x7cc91512bb779a2aaad5637709b34d72a473d17e3a1a299ff48345cbf094a34d96b779a3cda2fc6a37c88dfa09a83c26f9d9a898fdbbfd473aad16ee44acf2b11a3dd09af4eebd488df34aa4c43cdc27f58ad13cafa2fc603 (by decide +kernel)) (s 138 (s 133 (k 5 5 7 0x3994b2dbad2595159436cf92b1e6ea46be8d13ea9953fadc6d1603 (by decide +kernel)) (s 139 (k 5 5 7 0xb41badc9eac81aab69d01fd6cb4cb3184db0f84d9a6881feb2666a880c5375bdd68a269953 (by decide +kernel)) (k 5 8 13 0x1c695ff7a2d82f6b8cbe1addde6d16b4dc6d64c77d893fa936e4cb6033d4d7346d936386cdf6eb2624b4783d4ab7bae94474311a55fcf34ab35592bafb670e21554995364e1731fd6e368b01daf69686aa0311a22ebf25d2c172a68e9d16c17b5de780d59f8d0469fd6d9358e6ac26f45b8db5c9c1264a8f55c6dd7e4b561e4c74332d299cd662d0f257b6586a239b2a6898c3b9e538fcc07f590d93c18e7459f3 (by decide +kernel)))) (k 5 4 5 0x36d4a51cef8627b84c6803 (by decide +kernel))))))) (s 91 (s 151 (k 5 5 6 0xe6c9097c68e24ce659baee5c89c377c909715dbcc0972a603 (by decide +kernel)) (s 156 (k 5 7 10 0x2b6f93529fcf2375213706d96afc7a953d47432ca9dc98a4f9a913c49fe67339abb6a990ec8bc48979356d73b64fa1f9c49fe6844e24a1ed5c9599ea432ccc4f6a37cf4043b52fd68faca8c864be7e4d53ff2d9a2fc093c1a511603 (by decide +kernel)) (s 161 (k 5 7 10 0x6cb64c625c5225c7225f6b09b8731b8dae7950c932972256737ca86e371f2e522cc49e73f18657894e5c89d654a8e036af95c1bf2eb2cb935198d52f1952c3a17978a43384428c9ed52d0fb6de0c06931f9dd64a852588da553d4be538c965a84f63b627ee352fdae099b33da7b7296db25eca5e9a9fb5f5e0f4603 (by decide +kernel)) (k 5 7 12 0x2947f5084f2d5ccf25893acd014e5fd364b1279ccb2e5c89b644b9adceee44bf5265bde8849917297225e5932def89a2c8093dae4689f87c4b56635cc9617126f7aa50fc729bbdc9545ce069a61321e94ad474aadc4b9e49f10dd377a5603 (by decide +kernel))))) (s 86 (s 151 (k 5 6 9 0xb2634c68b546ca49287a3cc9d9703b9cb0cebd515c1ba48b11a3ce9a59ba70893c19d5b3d54adc946b611126cb275b94c0e4ad1d9603 (by decide +kernel)) (s 156 (k 5 8 12 0x6a55e449b7ca607e8543e9bd34eb62952e8ec912651b6cd47f6f12f9cfc7b9218df2a84a48e94e4c7235dc46599d976a8cff2e54cba4dd4af370a4c574f25b57e3518a80d5a56694a9a792ff313b51f8fa6d0ceb94d0fca052eb34790e074e49bca4840e12eb28ca3d4506ada992d1e27a2e5e6b13b6ad998aa9e812ead81fd97d35f99877474599331a5931a3ffb61379e5f342ccfac978313d9d11603 (by decide +kernel)) (s 110 (k 5 6 10 0x2168909bbf71553d56c35f3a0eb7ab5f9a172951579edd1b56636a3fa3cff39d6e9b2fd579f2912057e6f54432ca8cb3e79e428d50967f4e27b2192d25a27b23a528edb6035fb8d783 (by decide +kernel)) (k 5 7 14 0x1a4348b2b712e63d498d4bf53433ada2a968ba3b2eb51144f76b4bc48735fb98f39f8c86c113867a5755b5fca8d732614ec3f13d66765daaf2c46e8b0fc4f599f9d4b11a8711be73155ea4ab86ff152ebb45558e70e558d6c8713d1ca57f2f3b9149a56a331ab47cf919e43599e445ed6a6276a309a95e2750fcf799c91f139f9b0ceb (by decide +kernel))))) (s 81 (s 151 (k 5 7 12 0x855bbad94f9384ab2cb20461a2e1732d16d7b13da1b67a6e4ec19b67a68d751b1279cfeb81afccbcb259ba70a73727abab394e7d5f39499639b26fd36dbc66af32ccb6394a624c89f4d95152af0eaa140276cf5529b25449b550675932fab03b4ad1d9603 (by decide +kernel)) (k 5 7 12 0xd5a08f65627f5bb51b47dd6d47d3739f7b2d49aa588f7efa2dafc7eaa3a19648bf87cc90583952df2434a51b9301aadfea535bdaded1e4cccb69422775d2e3801b454006c9f40b8e2fb649b4545dac19c671f2e6349379cc8979dbc1980da39736db67b8ea37e3127396afca87e12a77a1d2e3ec7f62a872e64b4099e7a6d1dab6a6e993e9691d47eb4349a8332603 (by decide +kernel))) (k 5 4 7 0x10c0d4ac496dcca17ee3cb6e678ad3a026c3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p6 : Impossible (0x200800102202000000000000000000000, 0xa2222240000000000000000000000000) :=
  (s 137 (k 5 8 13 0x169c3c127dd1516dfe51b1dba7d475abf6785bada5f6694c7f6136472f2de6f06fd61b74edb43986dae664f0bb3d3682d12ec5d4b0f4a146eb6a774a6164eaaf4be2f96b23fb39b1cf2c2cc814b3e12541cd2455fa5ae4bbdf17365b5705821cecc8da2ca664cadd6d93374a0537ce50372e566cb6ad49fa99716f8a64b6af532f3902e064a03a3f5363b9b59e2d09b6f1e75828def361817fbc96032bb2e87c3 (by decide +kernel)) (s 149 (s 83 (k 5 7 13 0x168930f8b95c7762946d598ef4c78ae57b49225c837ca55bce7cbc0ab553072bad7897221ef2e53c1896c76b9f8ae595f94b9e0c7760f1ee41259d17868b8772ca37ecfd387bcd317fb45bb50aade4e64f068aace1d56f351559c12d3 (by decide +kernel)) (k 5 8 12 0x6d759192bd78751bc4a5d0b66b96de25eeb865d6a1556b4f1e0d16b2f8f0ef4c4b34e1ef4bda744cc26997caf0973c1e90fcd3b4be6ecdd361ace77bd3c18ed32f8775b81d9a930a6cb6719b25d94cb6d95a7438542c5698775bf17d9da60dd16a92b0675f0df28a1dc8995837bda3f9485cdf69714682d7a827ccc2c50dd93754be5e23b066f9224a5f209fd613e7a645daef8aa4c19e5794f8bbdbc57cdab (by decide +kernel))) (s 53 (s 157 (k 5 7 12 0x52f280d2de6d668f0b6fb28d86d74c7312fd668e51bf6739ae64cf76d64c9d9e43426b93d146c16d1ccbd56b4d2d66e5f55f04e5ff5a28d791bd357c58cd720a59fb36a969a5b2b57058a4a3feb6ab75a45f565ff7a8f4c29f6d28fc2fb3bc8649f6297a664e76dffc29d972378fdc80e4bd66ce1347fe5543ee6834bc182bdc0a0f5da0525d1e836c67343967b0ea97edc66e092dea87c3 (by decide +kernel)) (s 181 (k 5 7 13 0xb63ef45f2c93c3524959b75d49e2edb80b6ff19365e1d96caca51b94dbef143251bf3fd9e969cc120056fde2b659e2edb9834c9f0b3f32b783674051b0cfb35a697591a49e72a5c06d5c162340f0421c750a07854ef0463bfdf2e05252c17d4cd2dcc56e1f4b8614e954b82d91d1e0a55f722e010ed0a767826df027d9e96235ab319f3 (by decide +kernel)) (k 5 7 11 0xa5c5b67a53185ef974fc5dda7b361f0a7d9f6e19d2f17783c5a9dcf993a7243dd2e147f6cad7f1705e4d0afd43e60ff2d7a9311a3fa0812673e7f98582c183cf983d2e727c52ed5e2ed99d2f2e960db387d2e182416cb3176dcc5a64e141a5ca5abe1ff5bf0e1872f91e2f1f39526036ae0b15a13739ad72e978721ff0453ac49a3e8ceb0a77bb (by decide +kernel)))) (s 185 (s 29 (k 5 7 12 0x14a3f89bae56f6a82c56cea5cf23db4849dcd7206fa0078a8cecbfc852b83ff45aefc342c53af69c8d455ac4fb5e99c29bd711af413d72a5f860cf66e1ee526617db4d8389ba71e989e7992f540a62b5e968830aff7243bd2cb9ca406d4d8e72c82ed3a7cc46ba63905e676b04f999301b69ffda27bada9cc4b11a0713f88d4e614db207a3c1b1d0e1d9783 (by decide +kernel)) (s 17 (s 71 (k 5 7 14 0x96d1c26850c9ce60f126c9dec992fdc400312dfb311a9dc485406d1614326ea24c40db2580d019973c81ec60d0f0b603426850c9dbec96830580d12fd9946d96727cc3698693c97cb64eb25f86030e6fb76f6a3cd92e037bba05e7620b659ce91f38552eab74d88438db97a900664eab (by decide +kernel)) (k 5 6 8 0x253abefb4a53a7da27b55f3da033048ffe0f3e6e4668b3be7a584de3ba5c95cff214daed9e2c26c970d19b2b2dd63ff3c9574137b5d16827eb9f16bb60f6dbe11407c5a93caecb (by decide +kernel))) (k 5 8 14 0x24f0b2bcf1fa5d2f17c56ae2ecf24a0d96e3ffe2f4b82c97ba5934c90b83b0da0e17fd9c35597321fe8d3bef203e2783e014c46d1e09319f36cde7400ed2439ce920c9509cbc2c24340f58a5cb8330cd968b79e3d99c2993c1896eb6cb481e2ecdc1aa8e310c9e0c29ca6b68118cf9e6eed3c115ab9269788a4d99896493cd9fcfc5ecb41a43fd2e0b048fff052a93b4b54167cf177d9bcbed12f4b077912c390ef6b (by decide +kernel)))) (k 5 8 13 0x236fb90f44fc1d0d5daa5e9be5edb6f9ce70705deec1f6e1c83e15e011f375b834be16bbc531c69be673413e3ffe167ed306a97c09beddc6d8e52837a9d0f141990ecf3c2cfda783c2db39cc382ccc0a4c92497af4be18a8b0b17e52ef24f583b523337dad4265eedaf0625ee5cf59bec26f83d3da81da00d4660987e404dfae5825c30765c176b68876937d2da857b07da70744e52243567e93333e63bb (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p7 : Impossible (0x8200800102200000000000000000000000, 0xa2222240002000000000000000000000) :=
  (s 131 (k 5 6 9 0x8d874cb8d7d18126dedac9b0d993f1035dab7c0753276b7c603049280ec7298187a9b6911c5d280c1fb3474a276a370ea4e9596e1e334abc1c9743 (by decide +kernel)) (s 96 (k 5 7 10 0x4daf344fc395607555632d070688f3cac76e9e2149ed76932f6e5dc45af493eccbb9651b88e59caf9f6322ed324663751da002992dee649d3c2037ae49d384d0199325b2c66fe45cf4b24e9ed6e1c0685ea656d340ee60c4743 (by decide +kernel)) (s 110 (k 5 6 9 0x33a7866a9aba3c9476e16ca3f5547dd659b4b56d66259a4d5549bec5269b4aa39d5759a531c28356709504d3083f1d8e94cf23 (by decide +kernel)) (k 5 7 10 0x723b78f32badd68f24d1f8b2208e1224355a29799e8573966734922374b10a34bbe9e238ba1a4df61841d8d46baed659a3dc823e5bb7a504db5fde6676d6639670a1ec6a346bba997e2ec3ba34ab179a6e6391fd68b642287da09b439620d55a1a2ab0c20ec754e27a87d4d55728f2cc16e2da1c283b1dadb140c48f47e3 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p8 : Impossible (0x800000200800102200000000000000000000000, 0x80a2222240002000000000000000000000) :=
  (s 112 (k 5 7 10 0x3d2234abb2c1c9f8e06a5eff4e2f5e3b1b2f9ecfb5d0f4ee96afe725a105ca967d1834d5636cf9e8ee4f4e0da9eb31a21b6c3adb24e7c5b29ad11a2fdf39a35bfe2feb6574d8c89816a37cf07dd08da5bafd2e7352f2a59bf19298ec603 (by decide +kernel)) (s 118 (k 5 7 12 0x18bf0cbebc91a51f2ae5e2e17bbc576e4a5cc94afc8db2deee49e0c9249e1ccc771278792b768592997ca3b836532f8cde183bddbb7d5b87926236591b07fd7e7954da13649e0dd6a306b256aec7b46319ad97e7c702f66f72d6e1db335fc7b57592e04272db3e7e1d2c1f4bc387eff3966d18494272ec603 (by decide +kernel)) (s 130 (s 123 (k 5 4 7 0x1ca4df960b32ea9342ecfdfe1ab05b61c8cb (by decide +kernel)) (s 68 (k 5 6 11 0x65f6e0423452d4e0bc08ddac47735ab97057d92dfd2f5bf36c977951e79d283bdc2b2e0bb19adceeb36075bdd3a139311e0e73078d6cbb7ab12b (by decide +kernel)) (s 46 (k 5 6 11 0x5e5cf01e06688d2cc65e3ccc001e0f946b4a2cfe6c277e2e174e67f8cb2e5e46c551f1c28d6943b74ea5c8e076aef77b9bbd73836a39bc7b923305a05ba4069565b (by decide +kernel)) (k 5 8 12 0xcb0599b1f2ba78bc7dca45b11813ad441bbf3f26397db637db97e648b64afcc16b929311d3311a336bb87311ba32e7e96565d1f8c46fb7b19911b9739e608de60eecc698d2e3575268c1331a43ba1afde972fbaacc9623e2e29a22432fb579c0253bddbb3a5e513ede95c8dfbc0be5be0d3500dd29cfae3dc92a46816e901ba54bd70b98c6cb22485cee3bf8546a3fc5c53fadd3e300b9f60ed66f63ac88dcb76765b (by decide +kernel))))) (k 5 7 12 0x2e7cf2af3ea46b5d72a7af4e04aaa5e76e569b449b27065557e3988d24957e3019244bfa79659ced8261e36cf704ee4634472fb39670365be77af47cac1e98895baba913fa02db2a5e16eb5552e2b75df3858528d9d66cc577a08d23c0b6655e0c96ced580f6b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p9 : Impossible (0x200800102200000000000000000000000, 0x8000080a2222240002000000000000000000000) :=
  (s 55 (s 175 (k 5 8 14 0xcb900d89ec9e8b3afb320160747ed226961d0d9692b0fbba305a2bd68394ed12a0d89e8d9446c032db2d1dea7319b079f0468ffd39d964df66b2d4e55643669f908e16a6d267e495ccbc1e8d8e79ee6e1ceb4aed598d14e71e4402d66a50ef327651599cd0c987b2fb377bf2f6c1f0e57d3a53526d580f947295c7313b225d73a24dde034539d178897f3e8b6bd4da74992cd16b9616891789e89d39b94174ab932d2998d2b (by decide +kernel)) (s 185 (s 110 (k 5 7 12 0x169224d094c62ebc8f3a984d32e1435bd4d7355b8e64b659ce45446c0d3be961b6f3ff40a6ccdc6c9f4089a360fbbd0734f072b6dcea16eaabc2a93d2c69da516c293b5b87bac0bb3c496125499261527a5e8dab (by decide +kernel)) (k 5 7 13 0x4a6529cdc9f3479d669c7d4dc56dd322ea34ce69fe60fdaecdd7666ca879a78301b048accd169d4d31a6cbe923c07a3e7f966f13bf2c32ecf39d35729bbdf6d11572189e8e56b07532d90d4ae4b406c176cfb3b555fe6ebc06664b6cbeaba7227d941cd3b2eb65e889f97832511a15ceb6acc6cb5b5aad2cc4e7c5fa44ef444c0b (by decide +kernel))) (s 195 (k 5 8 13 0x8d8211b1ded7ecb60b22dc033c2c1f5bd52e470a60301b04052ba780eaf1a61b7bb9101b1834305a0c168a3dc16dd7fa56ec29e0c140aaf625a6c608155f431a6ccdd24a1de27ec4d1f6442245d39c075c198dd35dd782702fcbec99c16c1e94626d60c1e0c1f75ba60f1182d3a91d1695e6d94baf9665e2770a0d9fa914c4683e7d2f29928089dc170d9e1b3daef6846b736515be598dd23adb2a0cc992a50118d01c1694dab (by decide +kernel)) (k 5 7 13 0x1d347b9529d68b46b82a9759b8069637cd0d99fad89ff9713d6ae9589e8df2e97bfcb6a02db24df0fbc8d374cb7c3be6c649bc8d3a1b3311b47660576ac060b6b49bc4e4e61362761747b2a7745d511263cf0bdad2b (by decide +kernel))))) (s 45 (s 175 (k 5 7 11 0xa5aeeb95ac1395ee52f6a31a095c502fcf4ac527fdb0f915dab6da59aada2d99d68b134f2a6389ed1e8b6ef31a5665bf3c6d8bb528464ad5c2d10658f35ccb7b6e211a1395e6340501a7cdab05a3f6989e8d9269349f36acc6391133fa5a5b6e75c1695a93 (by decide +kernel)) (s 185 (s 77 (k 5 6 9 0xb2674ef8bbf35bb453b8511a3cc1f36670b4ba37aa5d3d2bd72ce13e6b415ad7d6db2c87e0cbddc1609b6e21173e5407059f36b (by decide +kernel)) (k 5 7 11 0xfcd9eb54a67fca724f02f2b9c9f7adff9e95a3f9b07cac1e8ccb22345b5bab7a9dd1adc7cd99b2b541759aef339ebf65f2d47ce29d66cfaefcb4f817badddaef8bd2d16ccfdf355f3bc299a53b85199e6d6bc3b82e8e0b15ba783e4b944765e286f47308edf3556f5174f89db33e2d498cdadbb58ff064f04c7f7f97a82e951b99c0873ec92e0495d7334a3733a500baf1325df3 (by decide +kernel))) (k 5 7 11 0xc94599ed1a68e211b3c3385fcb5e63919b07e9634c160f3e357cb44e74c4f472b00d307d8d5a8cc6b349a519867efd1f64f9b5663ecdb078d786decbf35e79f8ad588c6689c66d5310698cd82e3ffc582c6b4583dabd2c0b11b67c29d0d30cc1ea5f56f29d7cc70a83d2ce86b31b7bf11b6cc46d970ba5c1f6983cf9b5603 (by decide +kernel)))) (s 175 (s 35 (k 5 7 15 0x1d3a166a5752efdd2b9dac4d38179e83057ee205752c4f4713d4a257f35009c0b59a2089f8a520c4d3d2bf702f874afdc36e8c152b3aff377d2cb3a5e180e8b2cdd5281c0a59925cb2cbd7b5c4f40fe5b8a34e523588d6ac07439db2dcd2c4f285913c4ee67f3b44e39f2c729598d5238dcbdfb88e2dab4a649051adc6a3702f07401ab3e663 (by decide +kernel)) (s 81 (k 5 6 9 0x1a94a6dad5cac511b9d70cce25f619d7821299960b5e594ae65cab5e640ce577bcaaf365ac5effebb68596cd3234676cf060990e419a2d24dafe0badd9b6551bda7f7be0c1894ed9bf3 (by decide +kernel)) (k 5 8 13 0x232b6dceb95b6e77e5395b6e65f2d09ad5ab74f84c198a6469d76f3751bcdc7775b9b2817b8e6d46f371dfd6e3addd76cc14328a3331c241a92b7cf65afbac0714df2cb4cbdb745e192f43324d78d5e8f29c3542097c2de00385a69e1c2d32f47b4f0799d16dd145e98eec538a9ceb7f8a94e5483f2bbcd2bdb3c18308ad16fb2f1315b54d189580b66294619e120d495a8db6ed403c1c531501234c32edb4d9d68c19bf3 (by decide +kernel)))) (k 5 7 13 0x217800d72c168f3ac6680dc581996ff3f9f2ccbed33307bb6d9c788de3d198d334e1dabd4ea70fc4ccb8805b1b13d1b2d665a489b2a0c6bf274d5a245da91c38d396748cc66996e53ac1b568cc6cb4887547b2d3186d73ceb6b4ae96d71f789c9474bde5911913e5bc7f0c0b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p10 : Impossible (0x2000840102200000000000000000000000, 0x2a2222240000000000000000000000000) :=
  (s 110 (k 5 8 12 0xe346b84df125d673355f2869c8d3ced373e5e091a61364bc1d8c5518633234c67a606b92cc92c972cc92d79260612765849962331a64b25d8d4992754bf9fa956e41198a91fa463c5b25e64c0c6b2fb70948e3524e0bccc94b309a2af4ce166ed2add56bedce166e59ed279da48f83153e763baf52ade92a413d76a97d2f2d76d9ea5dabcaeb28de95788ccbec7a930fa372398eeb31abcf3c26defddbc93072588e36d6526af3f2ff28cd36c6df6fe5da5c763fc98dcb (by decide +kernel)) (s 103 (k 5 7 13 0x136a73c63b3539f8f2eef11b8de06af359be5acd6ad19d2fb24bea70ee5a97acb9b65cb1998d76b2dd38dcaa4bd785d97d90eebb779d66efb2eabe5abf97db973bce3381ae5eac6b5613426c1556c432ca6d94a607634ab90d82eab6565b2dca649ab2b26e54f19094df7c93e9cc4bb1b8ef273602937abcc072d2b (by decide +kernel)) (s 96 (k 5 6 9 0x31360520df66a730efe5c2c2873cb4669b44fbca17b7f2d26c6dabcf954c6b31de588eacaf4c4b7524a1645bae96e329be794ddef55c0dbee85e0df3c0d2b (by decide +kernel)) (s 138 (k 5 7 13 0x47c81b94d4279490d24dbad26bf346d5096b91aea9ae5f88589420a70625b2f966ccc67b4b3071c813679d9e087367bae524decf8942deb7575da62914953b4faadaaf0b432b304cf39baa576c9b39c937da77cc52acf070a54226a91b97c3e91ed913b2d49b8e46fa5739c9e623c4907ef059cda493789d907ef3349b837ae4375b910b7ad2b (by decide +kernel)) (k 5 7 12 0x32c6dc2550926ceeb927db7df06f8567bbdc70a56d913bd0167b6ef925cb8d722c7a7d12b31b89b1e2446f405916d7357a5f2902d79b2aad206046e0abc7b77916fb4dc62b07a97f4bd695c294ca0584d5232d03ec7aba799c529594db4d1605bd63dbacd1ef781ff4d39913 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p11 : Impossible (0x2001800102200000000000000000000000, 0x2a2262240000000000000000000000000) :=
  (s 98 (k 5 7 12 0x1ab8d2bfcf05e2dc2c70a2755700f2135c7cb4ce24e319e0c94b3ed5c93a712c924ddc6a4f8709677db99f862bc0cea3558a385582f878eeb35844fe1f2d23c96abf23cf1c7b771bcccf752fa579bac46bf2061ec96af5cf9771b8a72a2935d1cf33cf0f79e4dabe33842b55d96fc5c99c470f6d1c162345a09566aa095678cc16aafdfe513b3190da4fbf74233f8deb (by decide +kernel)) (s 122 (k 5 6 9 0x206d11dfa92ce8b38dae05b98f53237cf25de62cd8799926a9de458ce66a51abf6d12df9a93e182d05a736e9913a5abf86004669149d4931a1805a65c574e47e332adcb (by decide +kernel)) (s 130 (k 5 7 12 0x8d9516ea4e1caecd15b24eeb8b2b988e06c6daac47bb4d1b9629460b0533956ee7e3b97b3927b36cfe57af99da7a32e7991ed71f24d9f14c560b11a315ef9138879f1ba59fe18ed213df828df9dd72bbddcf6525027f5b290f1b9aae7cf0582d14c4ef86f4fccab (by decide +kernel)) (s 138 (k 5 7 12 0xa45bf1c16e872c557bb2b2af3a2de6a1e135ea8b14e889d8b3bc91e7ba8eeb1553d27ea274aca8d6f564b9977e116d49aedaafc4e2175c17d99cb0fe8c6ddf13be18a92f5d6c933265346bea5fef218cf17efb1a435e6e5957a9a224e95cdba82f81274f74e595603 (by decide +kernel)) (k 5 7 11 0x18fd512313f55aaf55b039d6f96b17c241acac45a616ca4372dc6817dc8f7f96893def4f467586dd3e17d71d06b2e16f962ff5e6469a086e5be40be8eda4cc3e813d499d665bc5cf948accef4ef59d6ee6f2d537c98d2a32da9301e33 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p12 : Impossible (0x2008800102200000000000000000000000, 0x2a3262240000000000000000000000000) :=
  (s 100 (k 5 5 9 0x18a235222924de96b9d2c4eeafe1c0d17aa1e246bb93 (by decide +kernel)) (s 130 (k 5 8 14 0x2348f2dc16dc6326268bf790f1de7cec4155cfb7a15cd16e3193972cd09acd80537733dc39759b3c5c2c512dd558aab5cf3d1d4db1a64fce03a9b31572bc89ff98aed3466635eb8ee259232bbdfba6d11f33255cad6a49e7a332dc0d357e79b44703443973dd735c4da55c83972cc26a375ccf73668f8684fcb34c15de935cb453ae177bab9754d72e48cc6b34c1e9b6afceea0ea5986d56233470dab (by decide +kernel)) (k 5 8 12 0x22ae7cb55bcd0d1988d423285b4a93bab0fe6d5209634f17a84d3ed2658d68ad5ea516f9194571a66cfd367fa4695c9f591372466a5c4f5ef62ea5e7c5818ab1292a59563b7c8e94b98dbaf7281898ff548a58d3f552e2be753dd7a9408a97036af94a9c869baf12a4b388de1f9e4a2dd48aae5cb38190db3f8f742972e878b48151cd72a1bd6237efc4bd52a93f1ae446c0ceb41897a3 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p13 : Impossible (0x3000800102200000000000000000000000, 0x2ab262240000000000000000000000000) :=
  (s 155 (s 110 (k 5 7 10 0x2ad5cd26f5b2de677f996f55d3e58e39c155361b05499ef04235da57b9641d7a5158f2b0cc12adb1e8d2a41e4a55ecf8fb11d8662ba5032eb693654d736457a099d8654bbadca5032db1fd352665d0ce1c4688f52e5cf382f5f5a8d953960f33b96663 (by decide +kernel)) (k 5 7 12 0x65d83b92170e23d85c5d6d49a4d33bd655b2ea8f7cab844f0bd7f465da69cd5796a91918c46bd38e1b1877a1edfa769fd644f968374667f04f4f9c7c23fe5ab43dbda153d1aad83f9683772527deb318e70f5f108abd2a7371f8e1757cf75c024e9f2fd5beea4f565bbd6559ed46ec36eb2eeab71b2dea452c6799ca1198dcb55b07c29c5a5cb8be72b77b5783c9b77b5ea4ceb (by decide +kernel))) (s 148 (k 5 7 11 0xe5cbd487c55b75ec6dffcca67713baca91c70a579ab9352cd44e8ae4ab996e598d55ad42382cd513272d569d72ccc6054b4a2327d13f15a3df83d173e5998f96ae6799ed82cc3f3b70989d172cf6d8f2b75b4b65b2d99cd7fd352603 (by decide +kernel)) (s 99 (k 5 7 12 0x3a9f01a24ad8699dead463f1d9b53068b97352f5b1bac307cac683b504b2b234b180d49c20dfd4c28c96ffae3b5b27b1339b2dcc675c2c2dee7664b2c30a0c3b54b1cacb730ed8f2372b2df54eac77bb926f37dbcb725b1a1301dd7d90799d375c9738503a9623 (by decide +kernel)) (s 92 (k 5 5 7 0x426e9e07c1c6576e96a4cd3abe3b4c15801dd6ea47ea80d2cc9cb (by decide +kernel)) (s 85 (k 5 6 9 0x72da5cf7a82d46912b014e3175ad66d852f06737d7bbc1116a4c733ded691fea65e0edf60e1eca72bdeef5dae5917caf53df86b28f7fe89ce0b75b5903926ee983d2f7360d375bd19761b (by decide +kernel)) (k 5 7 11 0x1999ca43572ea588dec99f2cde9d69a56bea663445de5449bb4eda559a92e998c097397badaaeab549db395a5cb2ccbf2d11c54827222d269568d82eef7245b0409aaa49bba193b1c2daa967a5aad24fa4d85d3c936aced2a588c0649e5565b3b5a45fa996637974b31a659ab9752c0ab2236d9810897355e172b5269603b0d8d3 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p14 : Impossible (0x2000800102200000000000000000000000, 0x12ab262240000000000000000000000000) :=
  (s 135 (s 136 (k 5 8 12 0x95c88692d86f4b10d5ca6434d57df252531dd86c96283926ee7f8c18812e39fa7ce87d4a4d4180d59a3471a571f30772e938773c93a5f2e1c464ad5953049bd763572ee60fb7248c603e17f555b8d8380f1c7345af4dbe581d59e56a34b9877cc1d18e35cf018130cd87ccb8287f22e7a5882ae84daa60dbfeabcc8ff519831e0d36ad49927ce4b8711a3b5f522cc1b564a4b75b32e4b (by decide +kernel)) (s 146 (k 5 7 12 0x567db88cee7922757ab0cef9b4fe1d490f6df6e2149e73bc88d1a75c227036c951e5bbaad81d0e578baad47ea949a0fc77924e5775edd57ebd9adc5a6db71860aa07b9d3a108d6e70c0e86e5c6516c3e34f66813110097cbe588dabfc06559b5603 (by decide +kernel)) (s 156 (k 5 6 11 0x19f06a57e1d55d99172aea8cd034fc86b4b0cc1cd60f436ad57ce4b27ecd8e6a451dd74aa483d0d4a8c46aaa7352a8184d5250dcb (by decide +kernel)) (s 161 (k 5 7 12 0xd1b47f392a8c9746c235ab3018ad00adc86f8c46f9c56c1f3699d09d7312c46b56235da4788c382d92eedc68e0d6af3e22ab32e60b568bc703b5dbc5076812998d77cd1b7fbad86f0bebc41a25c57c1e4ecd48fb4e927cc68b61f1a6494214d86c8fb0ee96e34dba79903a7df3870903063592a0dcadd54992fdeb43189627bbee8de0b6c37a79e4469cdcb (by decide +kernel)) (k 5 6 11 0xcb4cf79f9b95b2656485cf1975de6868a03f66234437324d00392774324cb31e1761d8ee2557b254e94ec3aa73e703 (by decide +kernel)))))) (s 138 (s 110 (k 5 7 13 0x156c040191a6192a59c4be5da126c36e7948969354be9dab3cc4e59b6781cad841da6c89cabae0db3cb6f90a9cdd4a84cea9ba91312daa937d9bccddfe84f05ad5b13c56cc8d81c3c1de4a6a77b3da81ba1ec7abc3527636167bd1713aeb45b0e58d7595260dd38ad5ef2588d92137851713aeb8612a5e6568b6a949e1385c5b38f6de8b9da634c46c3f5a313b72fcb (by decide +kernel)) (s 85 (s 159 (k 5 6 11 0x65a3d061c4fe0f5eb3c2b39b7f9a93ba6509b3c09a49f8a7b4c1d6549d53acd1dc8f7d73b2c36947c86cf335aaf4bacd9ea5ee9ab (by decide +kernel)) (k 5 8 12 0x65a6452e8b02156413d32d820da64f07091ea4efb6f34cbc15518b0dd1389ecf759b0359a27fe13de86235061911b61a39a2a522770555b2997a3df7fc989a298fd2cb80cb65a1deb8f788d41b73f4bde2350bd9d070af7d0e8b858ef0312c99be54bfa54bb958d89ca5dcaabec98efb7d9967650f5598b0dfa5790e33b1e5fa6dbf871c93711ad5c531cdb7fb3e5f5cf3cdaeb6dfb0758336625953 (by decide +kernel))) (s 130 (k 5 7 12 0xc6c4e31b4b24f529426e636884b42665f28ded543bc89f79f2dc9d0dbc99f44fa2a779fbe8b36cf3ef1db45a130cde54ba7799df5e0dd1a9ce675178312cc6d551c6baa7d9e65d24a3b9d0670f294084b2ce84b55b2f9964259e75e59b36524fc91374e02d2a7637efa20cd9ea44268b66768da3c99e0c4b1cd1e43667eb932dc4efcb99b07ca62770e27b75b57a3 (by decide +kernel)) (k 5 7 11 0xcad97a41c4f5e90796437cb46d0d054deee2364bcb85a22abd0e164948832a6f955a151b43c16db52bb77a285f9a759b9c2d1739a8fd841d0deb0c89e6983e568b07403ddfe0f3527a9129621e0ba552e8789dd56d96eff48adddeb454190d89ff2db2fee499b77443737789dbd683cb6a627a3 (by decide +kernel))))) (k 5 6 10 0x3b251f6aee314eb65bc7c53af2b65a85e89698b44b43aeeb59b4345724dcb9f37c5c5766b34b9b538693f7999d9535cfd2172220c27ab7507ae659f05ac56a01a603 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p15 : Impossible (0x2000080010a200000000000000000000000, 0x22a2222240000000000000000000000000) :=
  (s 103 (k 5 7 11 0x5c88d81b8dc59102ab71b2dde59d1af748c712385a8c6389362799c7d4dcf6defee9c97bbc8e4b4a92311a6b71f53365ba777d664b12663d5c271df32385a5c1aebb7cff38edc5b4f8d321e8d49fe6192f99aaee647d1dd603 (by decide +kernel)) (s 112 (k 5 6 8 0xdb04e14b98c4498ae9c694b8a88c060c0d95967638698d96581fdb335267349446d7392c26004703 (by decide +kernel)) (s 124 (k 5 7 10 0x9503f6bca8130e002d326149d8bbaf0fce891a9634e10ae599660ac5c94f6c8d4b59ba74ae06e3ea6f7431b33d4a9e9464c7fb3ddf6ed7e1e1775eadeee23445a74c5d643d5a7cd3ca9f2eb846b91acdd3a5603 (by decide +kernel)) (s 130 (s 46 (k 5 5 7 0xcb740212e8b3276947ea3af7e7382fc60a945999df67c7c379b2b2cc8e03 (by decide +kernel)) (k 5 8 12 0x11baf03140bc7cab6ebf9116fd44f8590d2512fccc86a70979997321a51f21a45fce64a51fce733367058ed36677fbd720331be36662340ecb496a979db004654c16cea44a14d9982e5e27c2ef76ecd182efb59bae405b782d36e6ed12a66cc12a58305670271acd4eeab5384d9e929e2e8b00414d16db31fa8b5cef4c9982a4d9991744f85ba6f7e636ffe0893e664a009799973c504e7301a373b80e666cc139dc038e0b18daad2500ccc3689f0b76765b (by decide +kernel))) (k 5 6 9 0x783a7d739f77f5f1f0918324a5cb3e7992a6e5ea7e16238186dd5ce656f9ce093fbed355000f12e44f826d1241dd74fbb52969bacd564355b856b5c60b5cf1cdd5ce4dcf9c8c0763 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p16 : Impossible (0x20001800102200000000000000000000000, 0x22a2222248000000000000000000000000) :=
  (s 124 (k 5 7 11 0x10d2a472674b714f8e4f634c6997337532dcc7edf1dd311b2dfc19e34f4775f2da3e4f2b34ec6f8f96de622f98da66632ae4691705b271a6f97c99fc5c9d48234655df6439365990eeb7272b77c85532d34e56ef96603 (by decide +kernel)) (s 130 (k 5 8 13 0x52596eacbdc9134b5c9976946eaa59f166ab6675efdd982de165bc502733536dd3fbd56d5751fbcd9f7932e399ad23ef99973c09ccee498cd11a047afacb9fb31cf06ae396af4cc54d99ed6a79fb3e7d4f0ef378ad5e998e4bb8f398cb5a9dd32666b45bf664bacd8e7892f74eeb4e67b6f80421a3cc84cedf987f7b23bbe5bcc45f0fedd399de2c1fcb3da7b463596e5667f24eebdd77995bcd917c16dd380e4c468adf5c72eca24c0b (by decide +kernel)) (k 5 7 13 0x57285956adfa64d975b9759578e4623496468b4008e060d50ab97d572f2cd5566f9603e1aaf1c072dc50194d4934c132f2ccc681fc772723e565bc3044fa9c3d9b7bda334b3e01d9d31a984d92197027193347d22722601c8a9da4db8357c8dca67703c4957c49b3fa91b75dc827227a996ee5b0c8b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p17 : Impossible (0x20000800102200000000000000000000000, 0x22a3222248000000000000000000000000) :=
  (s 92 (s 110 (k 5 7 12 0x1caa47044e55238addf2a91c473d524ea97715bbd56e5e6c39f2f2936c7bb835527f5ae5c1aa933e7cbcb14f283ddc7e6eb3532f67aed22e3c0a6a4ef9fa9669ee47c57db95fe9c8cd488b449d520e62b469a93ccd88546e63a0e58135c91c66d9e148e637cc24351c8ceb (by decide +kernel)) (k 5 8 12 0x1eb486e168b8bfda727c5a3a075e5e5de55702868119a9619bbec68d11b49f92785e4649d5c9d6e9b82d73f8296b921ae517d94dd88e5893aa78ba36ce4355bb5d4b96f3116f954fa664dd92ba72346663354531c05ce37ccd8cce4334ae4cb78de05272ba5a55c28c4eb69508b1a6b24372a6799caba66391a2c06272e1f678adc3e9bd5663126eb4cbe8ac4f79578cdbbcc8f9da606a5b8c164f0516013c5ccf05123d2c0b (by decide +kernel))) (s 85 (s 114 (k 5 7 15 0x1736703b2e159e3b53693732222a69b4c939853948876997bcf94124ddebb2eabc4bd21609a1193aec66334e37abcc4e488070fd5875cb8dac4b231636384580c99a2c5726fc587d9e234c4e68755da6fba45d8ca9dcd0239e14e47cb8deaf01ca4781c99c640a32032a703 (by decide +kernel)) (s 126 (s 79 (k 5 7 11 0x15953bedb2cbc07f91673992eaba7e5372f16c9eb11a3fd9cc53267199eea4be654c469ab9623446c133a666234d395d48e5cd30a68a14d25db61fa1b34f69c352dd6d94e679da69ba1566cb8a7395276fb (by decide +kernel)) (s 156 (k 5 6 9 0x26d66766ab62137c552ed255c86f0e72758240645fa7e9d406eb48fd22a61434d5eea03b7dd8c53fdd36a97f9e2ba26e54fcdde14c06a3 (by decide +kernel)) (s 178 (s 46 (k 5 5 9 0x2099ca9a95e4574f42e19d00b7d82134124ccf695352e2d48f561b55be0e80333 (by decide +kernel)) (s 35 (k 5 6 9 0xd5369df55a28118df2f996716a401be54e6a03faff9c1b2cc1abf0b1ca53e2db22cc99de6f361b9a3e499c678fb8cca65cf31ca932a7a3458eb549853 (by decide +kernel)) (k 5 7 13 0x18a69aaec698e549f71e475003b1b279abd6f906abc1b2cf17629be6d296e2edd6b334a64cec6b3249d6c92919be6ed2814d17832d6aecc51a9769a9a3426799be694f35215385ccd9719d22a78aa5e64668349b29a931b824c6b59a6af4216789c6fc7824d98d3b7d9ed5ced339a8cc73c7e5148f4b5d86dd6cf77ae15dd691764f936eb4a7453accb66631b (by decide +kernel)))) (k 5 7 11 0x8cb9e9b4ebabc1247b379e6118c12038535e3f0f954a743148164cf33a43349bd1ccb8522ca9c6486f2a9286ccc29d66cf4658e524fc9586eb33942cc999c32accc29824cf414b072fb3fd48a8564c7c5c2479215019b3b7dc299fd360a9a958d5533b96534c1d602df70926ae3d0205d86e72e7ba983ac0333c8dc93 (by decide +kernel))))) (s 132 (k 5 7 11 0x1919ba08babec69942f1e4598e178f23cd285c301a8d8522c737fbe3e86f29173ce123cc9499539cf0de1b57f0d9e7c58660bd2f8765971bd841b13b374319969cf17d2ccc1f2d4b820e46c36f73050775c369f5bd58eb549b9614d66ae4a9466b77a0d4b (by decide +kernel)) (k 5 7 11 0x1a3e76e5f67ce40ba934e70df3c29d0d96e89dfb3c029e37b0ed27cb82e4b599d0cc68a4dca3433cd468b548a03b495381aae9fca85e2f2b33e514f0f0b31ee4bb99f77f77b5ba7b976942e1a8e933dd5bb9e8bc7b9fa5ccdcce501553da4ae334b42e1c0d4b (by decide +kernel))))) (s 78 (s 110 (k 5 6 9 0xae3607ebc72278af47e657b9a6f8aa5c8db6fc79b351a447b786fcd2681342db342004d25aa4ee976da7cdbe9f86438531b60f8a391c2c88024ceb (by decide +kernel)) (s 100 (k 5 6 8 0x1d3c2461715a2cf1127a787238f05167a5ba6cf8b93867b781ede3f092adde6bb135251c8d0b (by decide +kernel)) (s 135 (k 5 7 11 0x1cd86f12ba7a170f1606b9eefc317d93c05f6e85991b3b1bcbc7eb35a42d9b63719997a351baf2f53cae9b66be172a9e623446af136d1665f8bd1e9f2a0b746cd0b94e9d4f2732e8639baeee83 (by decide +kernel)) (k 5 7 13 0x324790192205ea6c33dabdd0b8cc2d36fc323c6517a9a2873619d61990196199733715ac6699eaa75c8d557bbf24e2423c16d8c16e265c9d4734d1448c7f2c14b8678f03facc05bc3d2d1982c2c86198d23ec49c97133e46a39a74b65ba8de3d0d031fcbd1b13 (by decide +kernel))))) (s 148 (s 64 (k 5 6 9 0x15518a423446f0d400c36a972faf0d400c8b6d94672a3752d26e8e165786a0074cf162f5920ea1f09b90900774fd69374e44701fd374b1c0b (by decide +kernel)) (k 5 8 12 0xea1b4c064c10cd21dd88c3e6ecb6199d90c50eec461b53c5bcd4dd58a5e8c5686b0f16aea5f5a2b1c66a97c302e725cd391f9bbacce20246a7cbc14b01a365393a99dc2a029824c2e4070a3a7ba01cceef37bfe6039bb0a64334877456268a05b0e10da4b4c79bb756531b53126b3654470d4b36609d6a3a835d3dd344040f26c205a970c25580e5aa0eb8619bacd2648719b9643cca962e460ef07d1a2816c304b1e01812665b (by decide +kernel))) (k 5 8 13 0x88d03d8c468101c1bae76956830516cf0a5339562e02e9fa80fa74903817235cc7775b2cc0e47f481f2b25c8e0391f2cf7ee02646a5a8d150537c4c9e66de65ad1933746c4c32a5a32b2753bd605b0c173379a9bb0cd5eff5adce164fdcd722461dadaaf5a65231211fca24b1a3385a0a59b465e6a6e0b74f46c4c15cba9f46ead51d0d4b1505519a86fdb99a913354746e404c06d9c2ee45380f48280c47e953c9d83d605cd3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p18 : Impossible (0x20000000840102200000000000000000000000, 0x222a2222240000000000000000000000000) :=
  (s 126 (k 5 6 10 0x199852aee3a5e6e5c338168a35d1bb25aba1731d2924cbce52bb78592684ee716e3faff229c18d19e176e4922f49c6e582649b3b4114a7cec6c999fb2556b567ccc603 (by decide +kernel)) (s 128 (k 5 6 12 0x2531a77a3329b4b6173e214eb72de63b5f9d5355b978703377f2cd7418bb25b67bcde0c933ccd9a28ccc6793bea89692936fd287f3ef3b192d2242e76e1dc827d540dc7d975526479298d2b (by decide +kernel)) (s 130 (s 136 (k 5 7 13 0x17dd52e22859744f47093ba13f2c1264d9c210d7e67b4efc2097e43924d8644f1da65833bed8a64b698649be773cc12b311e0df688dcbccbd4e1deb91566b369b3bccbdee857db45b430b7da690a665b4dc6637049fb3481a5e80df0b79dd60bb7361eda3947fd9a2d56fccadab (by decide +kernel)) (k 5 7 12 0x2338439bafb4d16ab75ce09a6247b5fbb56b994e0d86ab702f2e7988d155bd5e7cdee3b46fc268a16891ff7a55e559dd3fcef764e13450b9e6e5f2da5a873bccf9ea70f048d35596d92d524f9489ae70e34d483c26db6e8b95665cb2ee1c4e6cdf9c160b4e914eff485d1f2934dd6c4c46977c2f4acc820a1649b99ed4d4df9a26ddc217e35cf960a539a45baa68b50167cdeb (by decide +kernel))) (k 5 6 10 0x34ab711b5dfc627d2c9fdc02d11a35e235aff213db648b6ab7b9d574cbf91f159b67c60314c2c0cd347a062719a24ae5367fa02f5345536944797d2a906984d2cc4b3ccf975d8c0643 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p19 : Impossible (0x20000001800102200000000000000000000000, 0x222a2262240000000000000000000000000) :=
  (s 124 (k 5 6 9 0x1ca6923fd3a732f95488473aa7e9f6550b8fde5235d7699f75fa7d9aedbbdc867953d1f2f9df2e4cab526634335d73dafdc8b64b7988bf8a4544cab552591e9c56eb72663 (by decide +kernel)) (s 130 (k 5 7 12 0x1eb2b0106b97b375f6173e5aab9b33ff2d1c0c66b3644cffc816b9828d6fcd1992dcdf397342c525bddbb719a9b4860ccb17c646d97ce67deee49cad6ae5c6512d09bf3baf669e5f9caccfd68458ed34bf33ce33d3f8f17db82e9e5cf18a59564a2ba7bac1992e49466bf302766b9bee8524ef77ea0956fc58a78639663f7f1a136528c4254eb40d28c1cf8604d66a9704bae33c3f0de889b93 (by decide +kernel)) (k 5 7 12 0x7552e136f7be3e1ad046c1032cc94a9ebeccb16982dc4a971af1c8e8b55bbc9568e5eac9c9b8a95e54c174eab71b927b8bccabca6836a9c16c351be1fd74bd3c0e576e254971f2af14b2af5754f2e3c9d46c9227b8e3e8dd54bf66a35d7964f071660a4b73606e59578cc174e54bcca9c2d12d10b49302997ea3769f2f6df4655c16a4c8b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p20 : Impossible (0x20000040800102200000000000000000000000, 0x222a3262240000000000000000000000000) :=
  (s 118 (k 5 7 9 0x4494a3ed5a31b28c52f1676e1c68c4db235d4bd1fa84d623d60fd51b8d64b8bf46cd18d598c86bd28b96d77e917eab32b26d84dc5027a4737cecaa332f46236494ef455b8c96a932e9e8be3b2a8c0b (by decide +kernel)) (s 124 (k 5 8 13 0x37395cb45f51744abdd302d1825c04a970b4142770466cc1394e4aca17ac81301cd35e645d33810e48bec35ef528c917cc66ce0699c3368db24772016cce143e48dbaad0cda36cb900b9a783b491c0ffc80e922903c73cae86971883952ca80149fad2d30fc772381609b75242e4b1a77350985df205aad520243a580c6bc9b871df8e6c01146c920413f82609c298ff28c697c20699ccb9e6393ef55b0dbec4ae4b181116e3 (by decide +kernel)) (s 130 (k 5 7 12 0x221b6eba2b92e66c22d817331cb37eda4c138111654c8ba04a5b2f29b1ef22dab008c69d7cc3ae5a3257222d8133325253662a8cc8be0534f06337840d02aa8c8bfc0ac6851cd72e7f6d01924a6e0023b322d72e7e96647cf121cae54db5f97365c66736c7e371c2ed012a5aad5299dc67974be532cf9eaee407e31afd50bfde2bf40305b597e11c067ce76ab36bf8dab (by decide +kernel)) (s 136 (k 5 7 11 0x369372a4ae31f395c0d552ce61b6ebfae3329c834e0717f59cdd38d79593d0bf1da54fcca9e23469a366634eae372ecbb5902e135488cc08698264bac91cd6b3781c654f7503f0b9e6c9fae39badaafe176ce5775d20fd2b9f39a140cf9b248f64b8fc603 (by decide +kernel)) (k 5 7 11 0x3dbc781abce3b8eaf21a236b3d91afc5d56feb626d95aeeb27bd70c0bfc81e07cc8d3335412664a00a9e5382f06aed2ae554f73c063381b1cc368082f2bf5e52aec452d1f288fcf98775a7c026e35264bc053ddd880392c8b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p21 : Impossible (0x20001000800102200000000000000000000000, 0x222e3262240000000000000000000000000) :=
  (s 130 (s 116 (k 5 6 10 0x29476b3711aa658e70ee1aaf3645ba5d517d925c19fab5ab22dd1331b47f9f95e69d60ccced19d78fda5b29bddbb34272d927e3bae570126fba9239cce2ad16917a9a23c6e4c4b (by decide +kernel)) (k 5 8 11 0x1dab4a70045f562e4c7f33986f96d9a2c188c738de32271a26dc0d116cd19532ed76e598d1eeb372536e4b45cd31ccf3a26093ee0e8c971b95654cc6f9ccfb2ef9eacc0939c174b4a679a526c97838e60a704f5c9de01ab99da2dd3b930916c0c0bcb9662972117f4a33d4c65c6936eb5261aef7649d92c3da5c769b34ae4f203f2d73aa033e6acc14e1e794c77b3ae7968d6d32cf9a96491cb8c6a93e4915ae3726a4df6ded139b3cbf332575b5763 (by decide +kernel))) (s 110 (s 80 (k 5 7 11 0x21794a9959289f6750b368f51e34c7f63f67a36ce54d49be4c7197f2b3ab305b4be755b3cc88936ab4c7705c6717e1350bf97cab7a91c609a3d035631b8585852a7959289f8a63ff67a34a9d9f14ef51a93fc9267cf918eeceacc3345e16953f3c1769b (by decide +kernel)) (s 143 (k 5 6 8 0x2d285d02e446e54be7f2917dcf54a905d2f96a9514863759f041d4281da6d26a9f4f6abe763 (by decide +kernel)) (s 152 (k 5 4 6 0x1ca236abef902cac468d3c7eb1de0763 (by decide +kernel)) (k 5 8 16 0x3e55be64d9a584d525d68fb75259e17cff6eace1e56eb6756f8b6752659bacc0c2297b4b952d9f2b11eaa1ea4d4d9d59f0f29eae5e4a4a49b7c98eeeb8af197c88d31da920d8d7376a45332c5cc83b3394b71a5d2c770cab3f5516bfa8d8ad5e8bcae5369cbcaf51a8dfae14b1a93766f3432acc33f363bf8b1d5355b0a740a4cb3719c510a345067b5c08d6aa517dfa98efd4636ab7ce39c64abf96f9da08f1d8f29cf3 (by decide +kernel))))) (s 100 (k 5 4 6 0x564f6f04668fd6e60959c37cc7751b93 (by decide +kernel)) (s 135 (k 5 6 8 0x1a9408b6bbbf58a4f9d9f66e5f57f2d8e034d470305ab37cb3e59e160ea34055e2d4767bc7751b93 (by decide +kernel)) (s 140 (k 5 4 6 0x6943acdeccb0eba2eef349112a0cab (by decide +kernel)) (s 85 (k 5 7 10 0x3ac9fb36ef7221629717855d17e956ed5e9a3e59e34a903f66eae4ae76315be1cb9295683ec95722d56163bd533cbd70aacc7319322a69c7ca9c29a930cb56eacb95c46d13854e655c2b9317dc2ab71ca97a27692a6aaa5c2998eeab (by decide +kernel)) (k 5 7 11 0xd981a45be5abcf0216851abcf55d81da6e32696af19d8cd32c8552e234abf1a0f528c3bf53e3bbf72a42af154bc1628c6566e4e8b8c92d6671912d4bb5464fbc295752fe317db2ab3946bad75bd5db75fadc54cf214d4998ee524455d8065e5bf051cceeab (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p22 : Impossible (0x20000000800102200000000000000000000000, 0x232e3262240000000000000000000000000) :=
  (s 135 (s 122 (s 136 (k 5 7 12 0x5ef5c3cd41a49c5a3a93f66548e0d379b5cfb9a28d26d22357c116d7f4b47c2c06acc721df54a845d6dee6ac1c9f379a6a54ed377169bcd2a273554bf73d55674372cf36588fbaec9e735cf4a835676bb21b49fee68d92eebed9825b6bafd27eebbdcca9dad2bc18277ddb6dc73667e3 (by decide +kernel)) (k 5 7 11 0x157f2b431fcd519274f114311b51f2535c2f51f9a78304e6a0dab45f265b973ceb6bcd72cc8440da5cbeb82345cba1c0d1083ee68bca008bd573c018e59f2a6d03d595c725a70354925339f2b4d47934695ca1b8dd4992c97cbfdf956998e87c3 (by decide +kernel))) (s 124 (k 5 7 13 0x1cb67e5e1a6da3b9004d17be2ae458e5b8c6a96d8f3d9774ee1cbbcd916f5696c77abf0988de3e2d1cafee6b588da3b97f4ed219000e8ed2558a6ebee75952396d90256d42c102e8445bcdd2ec60a9206d1d0a4be18d3bcf1e9688c0b (by decide +kernel)) (s 128 (k 5 6 9 0x81a5447aad6c95029a0b1c298f668a66b8a6d7e14cf2b55cabf0b31de6ce5543e1aaaad8e17790a8595da4fbdd6792acc779d0ae20f267e1d0dcb (by decide +kernel)) (k 5 7 12 0x95565659de6c6b35abfb75264a2215ab92e872b85fcee567a542e1a2cd7e3d27ec12db392d570d936772ef3645be596e8b6af25be3b1a288fedff4b4296bb45aa8f85f0c4be5aec794e5aefdb8385d9c96dafebbb85d9cf9daf6ce8b53f1acd59a45bd4a6db3916f8b724ef0be3d1be403a1ab359b795658f5354ace181663 (by decide +kernel))))) (s 138 (s 130 (s 144 (k 5 7 11 0x45b6725b74d1aed42ebe2cd7f2e0990d4e12dd3d2a770a17385c3b51b3e670a25f2977a079d1e941d8dc76bb11a277295a3f86d4cf34b499a345dc8a9ea75245b4e70ae31da35dcd40b50b6b9a776ae0b (by decide +kernel)) (s 155 (k 5 7 12 0x1d97ef49988b4e1b035c6e0e1dbe4f1963b5ded7dcddec439aa5eafbcde7c59e32c7a30a6e35fbdd39296bf711c77aa4daade7f039169aab2bf311e5d161b526d8d95c98041a377ced62ecb871ab1d5311ad54aecc96bf72e6318d3e53b6831332df2e33d1c2d51138ccb (by decide +kernel)) (k 5 8 13 0x156aad3674ba370ca841b5cbe524fc95b771b857666ca84e534f07cb35f966b9535573c29b8eebae4358a5ca96ab350af4455d2d0a50dc6e1e06b8dc9de6c8b71985661132996e31db85d725ddf98d7aa9340e358bee33a37986de06926e4896b3355a134f063971a2801ac8b744e14d8e02b9a98d5a745ca6c52d7bd46658c769493784956beb988d0ae64e59cda3c36ad269866eeb25ac5d26a1f54cbb1d0e46b32abc0d22fd57ae38dc9dd3 (by decide +kernel)))) (s 110 (k 5 6 8 0x3564b95494a76b8df1cf86f9f4a436abe25daed16993567a99e221cf46a39cef845953aae89ee2cf0a77c29df75b92e09d438e73c9d767567c3 (by decide +kernel)) (k 5 7 12 0x56649e94e292af75ed3e8b54bc9796aa2c2a2b3b9b6652ace852d1f493a0af437ae52d479a1bdf55f0e8692d6a173d1bdc2a68af5a2eb1f2a4d96ab657e6c4d47a3a4b309bd6d26ef4cc84695722dc6a97ae643681cda3debe1d2b8dbcdc64abde6c1da75c9ad375a3a8da3debe3c2ad37c9519f7df8ce933351d575b568a7626e3 (by decide +kernel)))) (k 5 7 13 0xd564e1745d5418d301dcda3f536383f0d14f6b8b7dd864513d9165cd1d09b251ba0f33bdd3bd87c1342ab3dbab68646c7365b926b9a3a2d4d103e1684d159324ea90784cc69a6599a786b5d2d26f33aa86934d53a265351be8b6e8a85eaba2c41d53348eed39d57e53bf0b9a80eb22dd7331bab9c0973c73a31ad3 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p23 : Impossible (0x200000000800102200000000000000000000000, 0x200222a2222240000000000000000000000000) :=
  (s 131 (s 135 (k 5 7 10 0x14b563e1ffee64965d92696ead5bd395421192dc2e1b1b65f05a8595053623646b66aa81eafc5da93326c925a6351ab4426a92f0b5182fb714c076e4b64998e192f3207f6fb369223176a4e48c99241f3dab29d574d9980db25e1743 (by decide +kernel)) (s 65 (k 5 7 10 0x352cdd4918cd4168664cf32791db24355b98c66050322c36a9c168665c957b9824e9c9255c8a1c16a3494130309a29cac0643a5b23bce1fef2accc25645deecc6d97e06bf1d9b6489bac9791998256e9582d31a14fc6630da35d28828dd696cb6cb65f767089f24e450ed774b48fd9b24a38c8d186ad036f339a72339b7444677a4af0b (by decide +kernel)) (k 5 7 12 0x164b38de48968eee796bfc23186d4bcb32dc86a3b5e9934ef9d38148e870e9d568f49bad4b96143180ec6deebdb95a908f218205fb234c6a466b40b2630da1b52b218586d938de94679cc8a1c17cce9998d3212e2feabbf734bf70afa701e734b52576bb319a7092467b5f9934ed901d0d1d00077b2ae4b3ef387f272aa4eb773b40804f321d6f55baa98d2b22c4b (by decide +kernel)))) (s 135 (s 126 (k 5 7 11 0x365488d3731bcd91a14ed68d714b3314cd3d1be52bf1cad9223341ad526592cde6cc68d0dcb81a0786d92f7209c1fe46b3180eb695308dbda44016091ae34030dacdd143e69be5f254f479370ebb46980f2b99beb74f1a695434c7e03526592c9659203bcd916d11a4aa672a0764e1302cc6aa47e1e338742c4496a3 (by decide +kernel)) (s 146 (k 5 6 9 0xea95f4aaa5c8e940325af5c4689e042305b97b5ed4c1255df66e40766663bcad70548e503a1c3f5e1d40683 (by decide +kernel)) (s 156 (k 5 7 14 0xb2a72c80cd4960775b2ca9ea3755c9406cdfcd16ab7db41b75fb4dee74f6a32bafe8d2a06d001a8c69fa5574694a7b9a645380c86391ae8a51b25ce623419a2f16a76da57e30d4afca9264b68603bae554f75fac8c60390cd50b8ce3fe9b8129dcb9a80c4f64bdac91d469407e2c4659f05901baa8c46d0dcb (by decide +kernel)) (k 5 7 13 0x28dce64fe53c5924a8234c9e8d22f27e7b5af7c9b12b4be2d46234cbd2da4f91793f35c652a9f73bce337cf2a49d648ea74a5e7438b01964cf6ab5cd5d39caa97a3c46f8d86b525150b36b93992ddf4a03e2da9b6653c5993bfed27f4e0c710b22c46fb443515473e76a6234c9a8e1f3d0c93335e86cd769879b4dd4663bc9fda4d9804f6aba7aad55bdd88eed34cd0b8b22dcb (by decide +kernel))))) (s 139 (s 126 (s 65 (k 5 7 10 0x226779b6b589dad9a6bceb3253df66ef7028e6070499e93ed903c7304b9003a626ccdb2d9767590498d09ecd03f739a783acb91d124cb391d4d362e0409caf95b36d6a16752580c69d8d07299a46954acf967b98d2b (by decide +kernel)) (s 165 (k 5 7 13 0x49e3d1b2fbad31c0fb7e2e49ce776e974371f55e7cc1a13add967c025466bedd2b0e03ca76b74547e172d2fd9b8795d2c07f9cae0702e79bad52eaa1420234c4d34260942e07d2d06a5e65d6fc12a761ba7b27d8958301e5391b7cc38f3f265975a75c7e0c36a207ea67cca608324cb38ce79bb311b9426ecf313ebadee0107982404d35e74904e9634cd20b12abd9b34b6ea5cc39695d33 (by decide +kernel)) (k 5 6 9 0xf700934a4a10d3c9ef10cdbdd82953cd179b65b2cc93470e0b175a5b3424265992e893fd0909d33addb53 (by decide +kernel)))) (s 132 (s 96 (k 5 6 8 0x10352f2bd59034afd3dadf6e642bc07958cd2bf4eea6b5d6d6ecab4ad49c0d2c88cb324c6089e70463 (by decide +kernel)) (k 5 8 11 0x25624a4af4ac568adb6f5bfa66d5c922b7c6539e07fca9c16237cf4b4f8634ae3e156527e544ff6e7cc060aad0679a6d367c586d0075f73bcdefe4bf73c1ed2a1d773432bccf6d93f301c17759e6869501ee70594c9456db7d2c1baffd3b986d03c166ce128ca72252dbafa37d3dd00e7992dd7c7b62ff0fe6ded6e2fc4b2503e66540ebceb2e492e8cc1dd6c56c1e3db2a627bbda59c9bdce16c166cc93f912cce2b74f7403c9b49f4ae79f1623 (by decide +kernel))) (k 5 7 12 0x6e46852c982df99cd524f713c466771a0b6abba05b2a27badfb9372bafcb51d722a78c9e704f92223e3757592eab65e3310e5ad30daab549d8d31a8d2b6488dfbc46fde25a503f7c97c602d9a08dcbba649d2c88ff2e5cf364a5417993ee67754ad69893 (by decide +kernel)))) (s 143 (s 112 (k 5 5 7 0x14a04275a097a553e9c078cd30c968e101c30896b95e6d42355d3bd643 (by decide +kernel)) (k 5 8 13 0x14a07bda0daef09d9b577c8d7370da04d4e99b2a911975cabd6f1765adf996da9b2b3312d692a05234db4b4432df692ed5d292e47f2bb5f6bbc2766d4d1c26ae4b7b3d9e66096a7a58d74ced2d54ac92274bece4983e108d788d92d40595374b6dc1b509e7375e4bd2bf33ac926b6b708fa82ba7c8fc972252d6ed49b5365adf8f19989663adba759acde97418e86fa44605d0d9efdca596603218ae01a1246868e402eb6da568ce3580e46a3 (by decide +kernel))) (s 103 (k 5 6 9 0x352dcd39ed359a6c5e46235fbae506c5dc6ecdb615ea4c06434545f18adb76a46e4c7e6fb49b89e1b799f9d66d9621e8d66bd11e415663 (by decide +kernel)) (k 5 7 13 0x23408cbf2c1655cf6e1e4ea785cbc2c926de11ee25829036e64c96f3792b0ceab6581e674cf969797cfe6663e5019b304afa3e545925deb98d6825daec948506523a0e9655099981353876ad3c16632a66370f4c058b9248654e96b1793acd53e1c866cf0b13dd6da4c2d7a78408eef3e0be670f9e54c9325cce04660975bb (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p24 : Impossible (0x800800102200000000000000000000000, 0x2200222a2222240000000000000000000000000) :=
  (s 120 (k 5 4 7 0x6d2251a9aee9deab549b91688129663 (by decide +kernel)) (s 123 (k 5 7 10 0x8a79a3d57a9bcb566396f4b69690d944f49b4736755d29e709ad296afae6c3469cb31de603900bb1fa696922598e96a8cd6d3f630887d4d19b5cef6e96d5d288e874b742404547b5afbcf87714987eb3634519d56cc3bb34dbd8d0f0488f4743f2d4b (by decide +kernel)) (s 126 (k 5 7 11 0x36c2459a47b49f45c2a586d2273c324a5d0d0dae099c2a5df6c6bbc8045f67eae2a3f40c769d04e1c7bf45ea916ea210a8f52e4ba1a8a6cdc51ef5d86ccba628f35a2627cdc36ca58b93eda9ca546ad189b575db0bd196f18e3266d9b2fd6ee6f5bd71853d9b279852e69e3767255ba3c96df652f5319ed93d48c233acd4db2dc6736af6c8d302e868a8c25b57a2b1371803adab (by decide +kernel)) (k 5 8 14 0x141aa30da4b7b98d7d4d73a5e2a5119e5686983aae8679048ada8f853a2ae74b6a3a259248bf79f81b8712c29b97a9d3b905ffa9d3b90c77437e687099cf321a8b63b1b51dc1d90dc3f935a6259877ebaacc7b365347b2dcd707d9dcc36809a2afb3b9a16eb476ac6ba2f9a39b76aeb9c974a8b68f6ae1b42bb8f29a0daa7bb5387b56b6a220546a3695146e542fb31de5d9c1abe6ba8fd9a2d64ad6d4454be7d8e0bcac36baa96b360ed5c96aac5ec3d643 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p25 : Impossible (0x8000800102200000000000000000000000, 0x220022aa2222240000000000000000000000000) :=
  (s 96 (s 136 (k 5 6 10 0x1a92bd8e55fc6e0e1329a4de3bb0d5a184d607cf179aacc8b81be656062936e8c7ce8cabb9b55f910007959ed63a0d13f03e4980be0d7399b49132adc641dacbd3160d663 (by decide +kernel)) (k 5 7 13 0x75c44fef5e0e03199e4cbad0869538e65ec0abbcc1e3bea5584b492acf0b6004b1c83779ac2a9fd6134b98e17f112f199644793f2c8bfc76950024d8ad73a518ec4f68c0d3e77fd267de45b2559f173cff2454de466381b79f9ef77d8dcbeaf81de4dbde679f70abc6b34ceb3f4f11a72351e3dcf3ef3a24670a6f3717a25be6388ce3d0a79baf7356743 (by decide +kernel))) (s 126 (k 5 7 13 0xa36eb6359720d31cb9e8a0763a5cee63c496672194f0dbd65c7aa61d8e1f0c74b2590d61d33c9e9278ba4e5f24e34afa74b58be25c69429d0b971e576370e7ca1a792fe6910e78fd1b0c69da700d7723e5af19a7dd8784c0b51b663961d93cf8c915def95c9473b186d1ae49fae4b71b8d3cac668d743e4b51fe7f34ce969f702cc603 (by decide +kernel)) (s 136 (k 5 7 12 0x1f961e91a1f781824fb99ff2c37c88ff9bbe62994d7cd86eab6533ef03e2f5349f15315b6b6f33819f322643486b0ccf4bdde06abc7d876bb11321fd68b97e28b55e1394ca5d6d3755db27c61a302ee68b558d379b4500afc5c990d47f9b1a2543acc77abd468ae372fa5aaf43bada29f139ab781dc7573bcdf355d94cf3fa05b876a18dc73aae89ff5e5925a863e29b4d9f3cac8603 (by decide +kernel)) (k 5 7 11 0x31abf1bcf8d09393fd5bcf8d04f635b55e2c86952a6de283b44ff83154223e52d5f174b72ab264cd6686b95c73a183b09a13638459a9a89ef4b356ac9f60345e3d57eb8d31fcd33f48d31ad8514759aca8d2807dcea69cde2e9489c1e3259226e4ea3b87810e9f8f24e96434a01ca60e8c45e2c89f569809403ee623 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p26 : Impossible (0x800102200000000000000000000000, 0x22002aaa2222240000000000000000000000000) :=
  (s 139 (s 85 (k 5 8 13 0xa5aacbcdfeca999befe9aa2b3c1aad5074c34fb93fc29a79d00eeb85ccd9cf999dcb81b60ced962e4cc56a8a9ce7b92549cbe4bd9d66c604a361b2456f393ef74546372e15d65955dad022f7b0c4ceb7ce50a64bb1a09b0fcd2d364b6c3f8ce398a4a8bb70f6fb3e6d935aac6840eb01c8d06aadca49e0b5c9a4048d59f2f2e330231a5683413acbc52071a72341b67bcd9d06dd322759939d62cd0694d5aed9919d66901dd70ab5e41674c6e5893 (by decide +kernel)) (s 65 (s 155 (k 5 5 6 0x34d1755bae54e76d575afcb67ad0c6959a68b8a4a9893 (by decide +kernel)) (s 165 (k 5 7 10 0x3113b664ec2cf05d24cf8fb4c17888e69af35ccd7d1becde6cd72ac1d3c2681eebd12b74ccef20c6df665443729a723c1cad0db65f427d01664d029c8c163b81f4b8542c6986da8f99166b0eababdc88e474b4d2b (by decide +kernel)) (k 5 7 12 0x163bd5e59e2c26c7709b2ce4e958395a0c9d2b07adc193ff7fa216230668bdc128365bb339a60c690a56591264cf73791a761f6672d2d8ee0713d9d48df224c298246bce50a5688d2b61ba64f61084da26cc59a69a2609266d904f53047f3d329b3391e0d46c9d66c9eabc40814cbc700761bb48363c44fe1402d998d304ea4e8812d0c6b35668f6f7889329be71cb61a579bb (by decide +kernel)))) (s 155 (k 5 6 8 0x10bdb4137ce89f2836743e29e8d1e654d56d575af4b6cfa8ff2ad331a562910eb509d6c162911d1344a9893 (by decide +kernel)) (k 5 7 11 0x5a78f99a04d282e56da487f7c767178324a30ce835f34cf2fe95925d28cd28b22402c8982f930e07a8f128dccf0b04adcb0db0372f557e39828299613dbec15999f301c5305822ce0ed221d9ba65b8cd023e644c86be69349c1327f27835182e8054aceb74e8daad1df769f39180f29bad1ffc1f2b9de692775a95badce4d24e95acccb068c8d9a634ec884ae998f3 (by decide +kernel))))) (s 143 (s 132 (s 110 (k 5 7 12 0x14a51f7e22d2a4d3f2445251f2a7ab6ff1219d0696c9d3e46b924c2dd7a5b570acd12ddf6f6fe34f214e79bf16b18da3a79522dbac41fedad4d0a96e9e5425bf66134c510335b6b76965414e799e6889c7e769b8476fb7eccf37e5d74a145123f1bedcbbb9665b (by decide +kernel)) (k 5 7 13 0x4a601a7b6852cb6a719a5031365939522292a6c0523dfda3a559c04e78fd7c5ee4bbbf31e3ec7e9c388d566bbd644d66dde63646a3d52bf5558c026a73bfd8ea7d9977d4a37b188bad906c76886a684e598eb2670ca1153054261aad31671da234e70fd7c798db1e991a8c0b (by decide +kernel))) (k 5 8 12 0x375f20fa2de3fc680cc7ca04b4d48d0cd6ad5bd2c1f51f64b52b3ae6798afc4210bf646b72cc6c319a0b5ab09a0781b281fe78a5a8895309a25f2a30079684d723b718e58d68b78f6511f5806acc62b696a171a63b96675a624eb69570a29f95568b3464b72f71e3e9518174a55ebbbec25b3cf4b01d8e86a24f9a94cca6d47dc74a390134c72b7ab3a274ac304c8d72c0737b1ae56901b8c29ba5422e5ba40f01a314ca21325a04e958654cc723 (by decide +kernel))) (s 147 (s 132 (k 5 7 11 0x3d3aba346bb0df9529539707197f956b71fa41707196f9642d6f514ed76cab9d51afdde6351bad3dba920dfb32ef60cee5829ed3da41bea21e3fd6aeeb7201cf3e53a95665a68a39e580e0b653382cb0cea3d499d4396ab54e18875d26c3fe561d91b569e540986d3675634936c45ac0783 (by decide +kernel)) (k 5 7 11 0x9277b0dc3b0db2d5b8eb66649a49ed3271ce5275a9e69f64ef12ec5d69ea8297373c04f7459ee25dcf12f1966ca25e8b7481d8998f54269931da67a1cf751ac4d6927cda69abcf6a1069cf31814f3840a0b61820896c4e5a19a755cb5a639739dea34072361a04c312763 (by decide +kernel))) (k 5 5 8 0x2e6d717773f32274adaa10cad15990d14d2346aaaf12e782d6acc68b5d3f581763 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p27 : Impossible (0x20000800900202200000000000000000000, 0x82220242000000000000000000000000) :=
  (s 91 (k 5 7 11 0x154ad395771ff5bbf965f24e8beba113cacf6cedd1d73769514bbbc2913cae47eb2781a8cf2a865b6cfbdcd2bcf9245e176e45d099a5db9b34670993d9f2bead86b0d36787dd6e55d267091d39bb3e4917cca13e227dfe516b3355a4c4e193cdb0c82c19b93 (by decide +kernel)) (s 75 (k 5 6 9 0x1aa77853b9f3c3ededc1a45fb3e2989ece999c2c29d647910a7451b53f1bc4c6ebc9c8bfe8bf8da67631eed17f1b9bb4a19fd2a38a6636eba8410ce0b (by decide +kernel)) (s 59 (k 5 7 11 0x15ad91a822212efcc5656474cb0e90cfdd722d6379af32b1593aed938d361b19ee797dd6a351b65f4265efc7ce5586df39454e3327e3c159ba8f19be6cbafce4ba18cd36e35cb68972265b44b9977e683 (by decide +kernel)) (k 5 7 15 0x10a1cf6c17db74e74c6f60d53894a1b2a77855094d072af9d3e1fe292a27b8264b54e2b4c68bebae34fae15e9478fb9542f2a35f0f663629c131fda28ad50836a6ccc164a53bddd325dd3748e7c5924f7916c174e74a198ddef24458cf0c41993bdb0baccb698d86ee5c89a8cb6f1429b341c161b5d2630db6715dee6319b45439198dbbd4675833 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p28 : Impossible (0x20000800100202200000000000000000000, 0x82220a42000000000000000000000000) :=
  (s 112 (s 99 (k 5 7 15 0x7504899ed2af81d1834d1ba980e64b41bc6d5e3f1d48bee4c6e0dc284f704e46b1f25c8ba101bd90fedd48be34c6e14759cd39a03151638dd1b9311b3305d2e90cddd76522d98fd303b3264a07048f2a24cc6099dc903b25d3a8e0b7cf9c84ab907bec43024f6b (by decide +kernel)) (s 91 (k 5 6 9 0x4a95ea784e0d6aecc2adc0e1307553db65036666452d120722ee3e11f9a916bad9564309b57b143834c4a5abc0cb9d0faa56d7ab8055a2466a70b365b4865c72703b (by decide +kernel)) (s 75 (k 5 6 10 0x2e73367bcf9f04e1303b50335cbd5ec7d881b53555e3f2874d5db65ccd7e627b59b67bcf941385f281da86a7390af336afb0630262b6e8eb6660af20b8508eab8cd66d8e0b (by decide +kernel)) (k 5 7 11 0x6a6d3f0cb4ea73e9b44459e6c5da7717e4b8bf4e7d358b667b36c416e3411a76b6fbf6193bc3e3127b5ba4c6e73fbe86d73c62b5b60760315038234c899937551a0d6fd8f82ef3b7dc08ccc875b4568373ae0760e9c8f03a54d37cc084744b1f7de076ccc1d39de4781c64dd9c0ddee4aa32513dc1795c7d87dadc0b1704c7f6041581c64df25791e0741765853 (by decide +kernel))))) (s 122 (s 133 (k 5 6 10 0x1d274abf948fbc88ec3feb7c5a4fb11b5513749d2afbcb909f06a52afa1f8c99df767bcb7f3fed1390c13ee95e2c0dc5102ccebc52225e63a155953 (by decide +kernel)) (s 139 (k 5 6 10 0x32d3bcc255e6f2dc2cdffe79de7d6b739e66ee59f29d5e69db3b439b934a744ff3579525e4cc14efabcc05325a679a85a26945546e3e537fbad5133ae4689525759ea3bce9a266849953 (by decide +kernel)) (s 169 (k 5 7 14 0x21682654f60d395f474d0e7431fee24b9a2813e4a9f93439af92fca075bb3853398d5198de5b8da950ecb0a68bd368ed4fd6a2ea528c7d107f40e6a6dcc3deb325abc051c999ad1d4b11828c53c38c92f2a5ccd74e233adab (by decide +kernel)) (k 5 7 12 0x159ea1f295568cd1af79bc5bd4f87a3451ba357d16a0c6f3b1bdcabff863a6d0c578e23cb0e68a8b8ce1b1bc7aafcbfcd17b1b03ba2d6b45f5c6f614f39ea62439b9287b9ca24e8733ac2b55a4753ea68f92e4dfcf390a52cc6854d40ee8761dbcfeb706f03996837b7d9d7c3c1aaa03f52e0eef6fea2b95d1bf258f2044d09ad4f35191768f0519faa8e87f92af038eb11b53 (by decide +kernel))))) (s 92 (k 5 7 12 0x74c6784e78f0acbf798b24afbf6a6452cc7092167d893b0dbaccba1799764e04c8855db3f2bead122a179f791a500d47cab59c03a642a1780b6f938cf2bbae9b14bc82fcdb303b31a1dba8dba607126eb6d5f0394b0e743 (by decide +kernel)) (s 72 (s 103 (k 5 6 9 0xd6560765e6347f395ca540d39186d1afa72530db5f923052ef03b0e7c916ff2719e574319afce3b0d6ac1bc6d06ed79b3bac668ad0926b95e665dc6e614ff9b581dcb346603 (by decide +kernel)) (k 5 7 11 0x206b9f274a2c89f6b2bf1555cba485e6342f82cb245e3ea67d90bc432d27cd8434c889192f1725aa6cbc5c8695d13a5a490d2b6b31ae42facdd6f35cbf3a55cef11945bd68c968b4e272ae06b5eb991955280ce9a8e335976f65b5581cd5c89b9b8d7a05e3e5e5581305b0c59a45fd195eaa55d54b9aae330e7735db8338fcac4743 (by decide +kernel))) (s 62 (s 103 (k 5 8 13 0x3a6f4d91c6d75bc2840ef1683f3b53e6f21a103b4593a24c6fcc3b751bec81e07e2a0c0fe0991626fb81386d57db0607fd4d12677ef89e3df7450ae07751b24dc2edea3e8a2df79db428fcdd36385068703be1fe6181db560ce1ccf560b6276c9e840ec9b7bc7e08ff3c42a6ce6ab22c39badc4716ab6af1501d2b73c5b94cd992d7e60ccc691cc698e16be0765cc8ba0bb3f1a25c8bbdb2b60b833e9a45fba7b5c3be7a3 (by decide +kernel)) (s 118 (k 5 7 14 0x5b4768090159cd63ce6917e8b4608f33290679942ec352bd1e0ce6b7c917f1b80a3e4acb81addc2b7c9565ef6795013e1ba6cbadc0bf1357977118ed0a703ba485f6ad5d4846d916f5c0a72366655d1ae0e5739d385322ee5f89be6aaa78130da1bb4f35f0c8ba3372b162304664f959b8b7ae1cd9389322d96f29dc4eccf17b6d9624f6b (by decide +kernel)) (s 130 (s 133 (k 5 5 7 0xabb8accaa74a54bafcd10cc6f1eaf2095ca8223bbad791ed893 (by decide +kernel)) (s 139 (k 5 5 7 0x7a48bfa42b31a1df9dba311235ccd70eee8aac82572be3486d33a8d893 (by decide +kernel)) (k 5 8 13 0x3282853e1b497bc19ccddeef7d46d482b1db6af5b56ca21abef05d3853048e59d06f14aae4b48619bba6091c488ba78602f364b689966ab92d21dd322d993adb3cb5ca703f250a40e15f380b9a44ca703fbcd916d577849f120ef5d36315ba3ca70a178132cdf7c195182f6a05118bec118ffed0124cb244ed409916e89dcdb9b95d9f1b6a3ec4ebc2ba667346355f494bea99ed0aea372903b3da9544c8774e0b (by decide +kernel)))) (k 5 6 8 0x1283fb7f2c78572307ce0d9c87b588ef295a9abc011ec7a911c55d56dd6c8f59b3d2bdacab (by decide +kernel))))) (k 5 6 14 0x173e90a6d465f948b9c9977c7248bf045db05c8be3fb2e5f3f4b56ccf68148b5198dcc913ebc149339311f29a99029f29570a11799957e6232ad13091715aede6bfad13747cde8eb (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p29 : Impossible (0x20000800100202002000000000000000000, 0x82220242000200000000000000000000) :=
  (s 116 (s 129 (k 5 5 8 0x5aad2119f0685f6accf09f6ad68a174344888acdc2b87c683 (by decide +kernel)) (s 141 (k 5 6 12 0x2da81f20ddf2edc577e475a0c166537c9c4b2bacd4a6946e809f4c375466f047514c2b45c3c36df73ac36a6dc6e695ae464349f0f7281ab (by decide +kernel)) (s 171 (k 5 7 12 0x2a6d2f1c2869c9fd355c6895d2d28b00b126e343bf89fe0677cd0e7267d27e344d5297698d16b29af5c2f01ad976e64f865906e7dc4685a299fce83b5abd2f0eee27e878ccee922e156b43b516fd87df25cf49c8c369893a8ccb (by decide +kernel)) (k 5 7 10 0x52c17fab3df6e91a815a874c83ae7b9a4b264c29a83b96429a96b6cbb3690be19a7d3f4e9695d9990b32cb5733cd264c5766932fb514e7bc27424051cf8c3b65923c83228dc16db50f4a2cf8cb3e70efe26c06a828d82ab3c5b4311d13 (by decide +kernel))))) (s 91 (s 129 (k 5 6 12 0x2d43bbb77af23646af3149874a3fc30f72361991314967c856d8663bb29a40a685f87bb5867c4f5693fd083760ce46bedaa68b769d4d8184da3faf41d97392cad032cb0f64350a199b3 (by decide +kernel)) (s 141 (k 5 6 10 0x30e8777ae537402997f79a09f684cd3bb4a6f93dda15c4cd284f0f78a090fd274db98a79bd64477237c9eed0ae270cc199a9a439eedddb79bd39f00f031525ef5ed5a0ecbaca1eb4edde81bd43c199b3 (by decide +kernel)) (s 159 (k 5 6 10 0x295075f93c307a77dd7da31c2a3f1d4d5530f9ac7342ff2a732d2bc9a85ecf9cad1b330e81daf3a0ad0e20eaca377982fb79844ef741e160d17dbd02b3e043 (by decide +kernel)) (k 5 7 12 0x28d06e87a51aa1fe3ddaedf76d974a6ced50b51a0dd0f14a57bb43369fda66a3599885f8c3b789be4edea3ce6a95a8dfef675087c8e72ea45f2baf27df242b65a840e206ac8651b05a5a430a04ed21619adfed0a9d6d5ab3a1b3de3323149d3a1835991966199886c3e7cf38e52baa7c98546e619f8c7323da60b0d3ee0247e9072b4ac13a685933 (by decide +kernel))))) (s 86 (s 107 (k 5 7 10 0x690c856a342bd30bbaed2e30db2c7f6037cf536428cb9537cea2cba1a15c532676a4de10a63bf2ef6a37d4d0ae266af4ecb61b678fee46c902e93b3c76e664b0ae29cf3349a41bd9050c6c94ea4994dfa23308689b96d4e60a51f1a0a7dce0b (by decide +kernel)) (k 5 7 13 0x39df38d75eb831890d6f589c8d93edb78bb8744f3e187704fb8d60a0c141b9076484f7c764830c18cdcd93dcd03643bad71c19826cde9864330c03c9364a092ecbbe6aa41f05ebf499a93ed22d739ea44a8e80d69b4c331f039b224d061589f6fbf1fb3d9a2e45f0b2dd6c1f14b20aceb (by decide +kernel))) (s 76 (k 5 7 12 0x2d3aacaafb9ea1d642cd406adfc7c581dc80e7431496686450720cdb6b6d32f46ea45f40d1d6e06bad2c926e49a2d530e624d86b0d3ae1326adc68d54dd3c0e6b84ff793c24e9e371c9f315bb492d0bcae95eb8ef4b9d57922ce93a53bcd996d93c05bf26a168be7801ce6b1a6f9938921948770adf3c75135c0cb689741f24d42a4665b93 (by decide +kernel)) (s 126 (k 5 7 13 0x1b91ae84cb689a8d0a63994993353e7293e60d22c722bb51b9bf8cd6ee29d132da14d160773ce942b99f843505de4d717e1481cecf56de7fa6cf30e74ae4f87b91a45d2197b5cd4cf1a70a07cad0e196931ca8d0b26669b3a8a0699aca6e93f4e9764d1fd3a4f23724ea6f1d09a6748edcf90c7572644d8b (by decide +kernel)) (k 5 7 12 0x2575b61b46351f6b526b03ce5f6cd7559cd355af72d4c0e99ae7f3e9b87ed2ab354add9a2a2d86d932b66bea3ed9beb77794ab0dc0ed6f9c96f36032cdcf70dac9a581d04abca550a4dbe6268333601d89f53e9a87b0d9addba6dcbe6f6a7a6c9be68af99281a2f53add49b9e609d7d9255e3bcd87389b37a2be6f361ccb2858a4695c4626d25b5bb39a0ddb9e46dc68d2b985b81b93 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p30 : Impossible (0x20000800100202000020000000000000000, 0x82220242000202000000000000000000) :=
  (s 107 (s 116 (k 5 7 12 0x1cd1af24161672f1608c528d9624f1837853b80d4e2977107d6e9f1f16892a7c95166d12540cc967224f3cf301a9c74f8edb7ab4475e55f5936df3f7987c4865b467b9176ab3391744fa4f2b227bb4a96fa14e675a28d753ec6d47fc7ad0e46a3 (by decide +kernel)) (k 5 7 11 0x2112f593a64aaae4519d4a987c76e73952a5ad36a9ea7a034f8b919a4b80ba4c76e92ab05deed7c3bdc49d8cd20caaf09da7a30572ea7ac890eb056286f433a62ce1245ce83be69a1aac1f192a6c403588d48b28d06744f0f7ace0683732f3c51a9474f490ca9b1217e92ef137d2a34ace9592bc5be13729a42e7e32670ba5c8ba894bee998cb33dd469ccd626f85179b35fa713559a9623 (by decide +kernel))) (s 112 (k 5 6 10 0x1b6cd1d05715ba5c2607ea1ab16e690aee9b9b250cecbd2bae94ef92eab54d6f5cb90599cdf4917ea99cdce7736a8b5e8c472a64b3c56f1697d370f6b72612a9d4b11f4d7c837eae36b936adeb (by decide +kernel)) (s 122 (s 98 (k 5 5 9 0xa74f4b2791a23227137c651d9e3310be57d209d472a2c512374e23f516fab50fd1d0dcb (by decide +kernel)) (s 80 (k 5 7 13 0x27245b4879d71e41a957d1be91d0b329a2bf24dab50bc593ff73a157e56d842f39e66144b79962e3956fcbd46cce2956e14eb745a13ada8cacb5e75ad623d5b79af3a94e59c7d24542e1447e5e12bf9275fa1d46c26ff28f03bbc983adcb (by decide +kernel)) (s 161 (k 5 7 14 0x472face73be664682ca56227de521315e9176f9c97ca45fae55f27d9581bc9bac2609da85f688d3a8936b5e4d9cfd249be4eb685e2712241ae84d545772df35559aa3c0da24936b5ee46885966e96a97c81a2defbe244684f33c76a44df7e39d6b5a285e53b9ab78b37233739e562776e093752e52cfd737959c2df2967eb979be3cd6d54a75bd3348b7a526c34cb9c4de3de4eb16f8972ef9873 (by decide +kernel)) (k 5 7 11 0xd24b78fa599e39d62cc539ccc8b742623c48d1cb19a0ab78b0466901b916646c1417237ccc156f16526c4e94e32695bc69c325ad97ae0cf8f8b35ee6471ceb166fb51bd83a34c975bcaba2ce936698e6f37cf99b1c33a4a6237ca668e742cdcbbcd873 (by decide +kernel))))) (s 87 (s 91 (k 5 7 11 0x14ddbddb96d06725cabb1c86037aa657adecbbdceb1178daf78fee36e4ff8127c7f6538daf7d97234d4c362b4cf424983fdf79c8dda1d6dd98249d6e66a44f06af0a338d5aaac7f71b5582bb5d76c2681fcb067959375b6cb30e14771be574759b2b41854db6d57c6641c9b0d39aedc181cf2894d68bc8ce99cc07a3 (by decide +kernel)) (k 5 7 13 0x1ab74ee782cab97acc8f29a0df4ee59b4cbbd6a3514c3f60cb910d722e81e07a065c8b47c580d72f598ff47fbb5a295781dbc8daf7986ec193767c34530fef146c93cbc669977bc698265c8819c7b968ecb (by decide +kernel))) (s 72 (s 108 (k 5 5 8 0x15904cbf954aca2317dd135c95157d94cb7f4f948f5511ed6b36188bd677dde895645b (by decide +kernel)) (s 94 (k 5 6 11 0x172034ce034ab6e5a282e372a72b58b450ee448911eff37be57a4c3deb3050eff2e569359f2e164ccb381fea4f725a387345aad3996d3545bcd916d17e9a9623 (by decide +kernel)) (k 5 7 11 0x1728917053afab3480c172fa53bf48f7dd7135122675d58240755be5978b05ab15af3aeebcce942473adcb01b952097d4c68cf592f95d0c06c0d965cd31916eeb11e8cb6ca4eb6db0789e8b820598c12677c8fec66e8d1c1b2ccc58deafa3c024c791b9260933b2810fec126dd96cd369566dce8703b (by decide +kernel)))) (s 62 (k 5 8 15 0x6ad23c1a2fadde693311c9cd224db6e1e2733a647688e86f906fc7c488cebaccf7323e44800eb7c9df6319ae9b2df518ea69a78e22cb6eb45bb73a1936e0768bedda5f11982d5580389cd28911bd795d975b97dc59ef391b77c4d72c115f987f3884f5c6e0a4345a037a6334c3fcdcab0281f87bd6e0a072660cd756127f389cc19c8d854265cc468e2e705406636adf39cbe36dbbf8ee348e236acebd1cabed42226a995c8d52d188cab (by decide +kernel)) (k 5 6 9 0xd2e7aa8fef5c2c56b959715e79c4de553e96c5826cb6f7466a547c355da00d8a7d2e9937e989a332aedd18849b4623 (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p31 : Impossible (0x20000800100202000000200000000000000, 0x82220242000202020000000000000000) :=
  (s 91 (s 76 (k 5 6 10 0x12b48ba51b3031fbdba3057a0283342e06a1feb030ef430584c0d27f956e0645e46c1f2bc8d32f468ce369d22b8334aeb0573ea69d383a005353a665b93 (by decide +kernel)) (s 72 (k 5 7 11 0xb2a7e49d7779974631572aad46e8b46ab2351be8c9f6f4ecc9bb0795b3dfb855c6debf76e1e5591325e4cf72251dd714fd6b12ef5513eb5269d4d5589ddf55a26b9a2e9cb3ba48195073067c9bbc56ef7eaf4b (by decide +kernel)) (s 70 (k 5 8 13 0x9593aabd3f515a737f9c8ecb01b746269c39d4751b7828ebcea29c4d55ba7a07fbd4e4d5439e5387a8e91374d884ff5cf502d3aedb655dea2aecb218ae9c83fe99da45f464fb34eb727c4c39a0762f498cd0e0abb1c9a422714c14af4ca956eab2ccae773a570637bb4ab6c5d29af567443ca7792045ec69575cd00a592662ad5dd339a1cecb81eedcae35f22e0a75a28d7d468915b27954ac33774c56f5f6782956e37a8a75c9d674c8b7e923f2547f4f9247daccb (by decide +kernel)) (k 5 6 10 0x113626de6ccba75b973982d178374995779bc833ca393fce9735d2e0cecb56e5301c6d33f949ff54ce38da2cabd2f9267ddfc95ef39bae3699e44fab44ead75f2e56b161cc3244eb9ed3 (by decide +kernel))))) (s 61 (s 107 (k 5 7 13 0x8b5f3e9d1e27cbbdf245513e9f2f3f6d9dbe8f2b0e70361363adbb543aac19b2b2e1ec9f311aa51d1f34732f232666acdd4b2e7090530953dc06d564ceb69913982a035666a5e962b46b80da3b901be8d0b (by decide +kernel)) (s 131 (k 5 7 12 0x5375e07aa8d4bc4974cb303c2cb26422d92bb52b126d6c9c3f6873e295e7614629149574e78dd54b9073532f5e09558a6470912785cac9c8b751bc49b5d0fd44feeba582817dac483713da168b41be9d2bbb77a69197dc9974eeedf4b0b9ac0b4c8e7e85f77a02d7a06facceb (by decide +kernel)) (k 5 7 10 0x6da5341ba16eb400a6bddb7dc5314f96288af5e6b4ca568ae793fd09166b3a64cc83a2b49b4e4fbbee8b634eb9addb95322d73bdf42815a4b759595604b91acd6b255fed32faadacb17e1d9e8f12e4e07e97bdf375a0f4b (by decide +kernel)))) (s 131 (s 116 (k 5 6 9 0xd387d8b9b978d0096580dc6f7cc48136ad1966cbf879a779d5f69dd1ad6427682d0e56af1f244c0b84a963e1ff99156a80202785c29424dad0b (by decide +kernel)) (s 96 (k 5 7 12 0x4cd93aed752a69c4ac49a9da51c8db3f26ff7c2c06f8d924dd885b587e73a0a9a646fc672301b57981274351ae99e7db5d484e4848ef995315902482053bcd9ec59d789462664fa75ac68368021e93 (by decide +kernel)) (s 86 (k 5 4 5 0x35af29a758ae9d933cecb9cd27cb33934b (by decide +kernel)) (k 5 8 11 0x29adda4f9b0841cef3f9983ba9d3d76acaf2bbaadf9407873ea70b077501a8d83ca6c3f87a9722874983adf2370bf69caf61bcac0b757591b51d73cdf362f35e6f36321a16669489c4d4dba4addd4d46373c8ddcdde6d7a546785b81b930506e7786d74e1eecef9d8bda05c06b57a38dab5d2769d69174974e103313d80d45a25cc9bb342d46a1f0a05dd3879121714f486bcce9d174e2db2cd61fb4c650b75a759530512633818b3 (by decide +kernel))))) (s 141 (k 5 7 13 0x66ef4572e154e80146ba332a86ccc320b43c2eb26b04f49f2d1e4fcb039cc57165d6e7fbb11cb5182917481d7519d7e973ffbb114f0306c109b9a9d60d538373ac1de0d82744c36d1d99c8f4985359b63459ee67bfd1c975965cb53bad0d16c6b8dcabaf72e5bd28d9982796875b46bfbb13b6f6d266a5a8f0bd2c16d1d0229f24f0c3ad1707e8c4a130d2cce4fa4ccb (by decide +kernel)) (s 161 (s 41 (k 5 8 14 0x91c824351be4eb2ca9ce83244e122e7425cb699e74ec63b68fe33b8a408898e5474bdb689850eb918b3859bba76bf159b3d17232de1dffa3934b6a5180c1b67a37ca3aeeb14a29260e4345d1499993b2cd683a681937da75853e4fdf8789f212cd93a652b26799b3ca9ba532a321ab5433a0a645a2ee578435c8d7a5b9629ca2055de63b68b748648b6abbccc9da70be4a559e4368fd2f6b22e0aa3b4b96393adeb (by decide +kernel)) (k 5 7 10 0x85a004b348f51fa94653913ebbd70c8df1da728f4048089c2a371cb931a28c59da44801928cc15768d37228e193fe64e944cca8a35eb8532acb69972da65cb6917234ca15246b126ebe326c8e322fb24c243a74372cd3671c8e4377b4518e687ea5194f4a2932c899d7d77ae97f3f93267415f298a4568bef72ecccb166c9cca0eb2034e919d9e65dd63fb (by decide +kernel))) (s 171 (s 41 (k 5 7 11 0x89b136e9f268fe314f573e390c9466a03b4b905244ec2299f3bd640b4844d17c7f923d47231665929b55e389ae36df146eb28c12fe64a37ecc894602eb14be40965c4d0a699d2ea6a1f199add463eeb69bb2d93034b91a8d5e1ae934acd74fdccd68474dcb2572227e72f42cb6a9e83b3c33a58641280c9b564aaa44ca3aa332deb (by decide +kernel)) (k 5 7 12 0x553ae407cbe9166b953c9ccf1a7390274bcb65dbeca36b9720a350a54e00d5ebfae8b48b8b37c99ea70175896e726577b90e7a98a5ca4fe94aee9b10a37ecf960200cb562b4cb870fda6be26997d4c32142c9963940d5dd30cb37c21ced6c4eab9ca8dd205373e6b (by decide +kernel))) (k 5 6 8 0x1136eb9d44d01c327fbe950889ba6cf20eb1674ae94ee75ce61803bac529c452ae9cb2f9347adec9f49853a4b2da261422dcb (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p32 : Impossible (0x20000800100202008000000020000000000, 0x82220242000202020200000000000000) :=
  (s 103 (k 5 7 10 0x72cf71045d1cad72ca24c1f3c33817b615a9bd21a4d90ec685136b17230e73963c178b1616deef39eaeeb851bdd39635bab2ab3a886b9126cad5a0d92e9749731663b5d355ecbbac143bddef59aa7762e2ccb (by decide +kernel)) (s 139 (k 5 7 13 0xb1bc7a371bd6955685841f47298734514ac490a74dd395c3bd932d05a3a5099be4e894121531ce89c168655c8b659152a749be2dd9d96d103eb37457aa816b5ce4a3ef444afe2d0b1aee6f943c537493a81481794d925cc5b94d28eaaef342f725cc46e444c132705052677dd9ef272a7c58bf4abf95e481395d2b99a24c59b9013 (by decide +kernel)) (s 151 (k 5 7 11 0x155124790058d1959c730b0a9cc293cd123d17025c8d70a65d568d2dbda4cd38f7913c4bd1370a0132c8e7f7bbdfd5873318ed027e7ab9ef39b03596d28ffa7d9b291332d464ab9860936555b4cb592d66ec5d5be5ef6ac8683 (by decide +kernel)) (s 157 (s 150 (k 5 6 10 0x159a8fe2f963350f322bc140bb1ba9960efeaccfbd2aa36cb52f12027232971ce66c045d805f9663649d156c9ddbd96e862a83 (by decide +kernel)) (s 62 (k 5 5 10 0x460fc2f6c8f16f365953ff9aa828900bb1d97686ea83051481f2716775c348f204663 (by decide +kernel)) (k 5 8 13 0x1cd0c48164de171205d062d16c27a99f032e4cd4bb99619a9af4cabae5f4027e4e926715b27ba7251d026da3d5fb30cf5ee902cb29cff327ea62f46d5328094f410297f963ff88ac7b130c9531c8129e82052f0b70a07fad80251d0b7d8e4af21a7c3a28e82283f6651b81a04b79f732ea42a12f35beed17232666a4df8064f8d4c0e940bfcd8b05a97e0d26f4798c72a34506a5cf3 (by decide +kernel)))) (s 169 (s 91 (k 5 5 6 0x85a06b416b15b1b48be53e242d72892395683 (by decide +kernel)) (s 141 (k 5 5 7 0x29a49f8502cb694d6db55c3009d0e16930cd068bec7da8a35a028d8ed3ee34aa839e6a3 (by decide +kernel)) (k 5 7 13 0x56f52829056a6a4b92ee9cfd529a2d152a72dfd5448ec1f3bfdf8d33a88531271daa30a63b794cf270267cd125dfd44804e15d205cc723a1a5c51953259670d52ccf7933c8de6c9dab825e9967d9a8d29b2d56e4bb9f38664cc868a6df7cbd4e193965469c9c85304824c783b55ea65cc149bc2c9c296fb864fd4c098e7d685387f25dd46a5e6ec93a0933d46e152eb77792ee8549b2e19cf3 (by decide +kernel)))) (k 5 7 12 0xfcc267982a5355b2014ab19a23f323120176359a9dec6ea54b441251bf55e754f3218ad33e4654c149bf02c8ac73f6694c94a3fa9d49f75ac6a79b16a381ac5ca3e55d29ea2474f1c415729a94dd9d96c16b2ff7e6744dc8d326463bd519537526ebb6af650e7c34a604e8709fc88f2f33d7d8d133df7bd91f755a272ad477963c5bfa88e0683 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p33 : Impossible (0x20000800100202000000000020000000000, 0x8222024200020a020200000000000000) :=
  (s 69 (s 109 (k 5 7 14 0xcbcaf53dd2b3a5e7f2a3c4822381981cc900dcde6b72173df728585d86d722df920134e46eb5474c999a8a54e959d01fae0ab313fa44ee5c2bd6434e78a42456fd4690359a48e798534796cf26fc1169f0475bb29b5bacf3226fc0b3f5d5823c2d4bf5b07e0d26e6a9cf077c3686a73651ad3cca0be668b707f8b57bd7d275abc09c13c56a73cc334765d2dd6a3febe5f0c14cbc2d8b (by decide +kernel)) (s 133 (s 159 (k 5 5 7 0xadbe4a0694c7bdd13a6b5ae4b3a5da66b1ad948e83 (by decide +kernel)) (k 5 8 11 0x132eb9b3ccb8be0b974f0d94cb024d2e5ab9e74a94753a351d4e864e79c29d20ba54a09d46f2447765bb4f9cf3253e1d20b8263906744ed3d4d474abc32079c8363126745668d960d819d2c6c1c1fe1d3b0df978c99f244e399eed4f730bf7ab04664f96af12e0ab3a1a8db6ef361bf2f1933a5a1b3cf76ee5d8d5964c988f92137cbc64ce09b299e0cd4690dd2c568716846a35127da24cccbe2dd7cf398095ba893e1953 (by decide +kernel))) (s 151 (k 5 5 8 0x733b6180b6c605d246a36b66cbba70af7ef717d8afde0598f930a359928dd2cbbdec88683 (by decide +kernel)) (s 157 (k 5 7 11 0x156a7276c9e7680818ac8b1817ea894bc480a2fbba7835121faa5703b4fafad162302cc76356f1ad3f53c3056afeaf4ccb51aad623a1ac819a74c669d776765be4d87d88172c8dce50f8161fb2dc93a1c0d53c0044fbdfd6cb2190d12683 (by decide +kernel)) (k 5 7 13 0xe61ba7188a819b3eab1ca9c55067cf6689d4eca8b4a82332a1a163923a2c92666523451276306cbe47900a4c52138a8323b1817cb3dc4224496742ba6891d66f1dc92b8183278516629d6e2302cc7cbe7c9acb6df32db0de3ec66d87f19ba8a64624753a6ececb7c9e4f9d4959c9f3a9646e728796d32ecb761bf55cf8fcb926ea04e86b9064bc1fce2b54b202341993 (by decide +kernel)))))) (s 61 (s 135 (k 5 7 11 0x7e41714099876a845ed204ca37f9c6f3cd46ea83e563d977887b1a35e97fb56f45cac47034a3f3c53996ccf15d6b778be7acd81aa81663652ae31b721de49da453c302743326ebfdfeb80e4afc581e2e5f8a558166304e93e7cb87034cb51b2d87f8ea1978ee42ffac8739274386020f0b (by decide +kernel)) (s 141 (k 5 5 9 0x654fa99ee292afe7199e140c1237e96eaa74ca9fcae6d0f0b649d7c334c972249ccb (by decide +kernel)) (s 159 (k 5 6 10 0xcf0adb0574c4ad6d6634ca8f73b799ec689d4695a8db3f4b822ed677ecdd7b49336ba6663126c9452f519d3cc99e2b6122f4ce69ba559d64e9864c2d643 (by decide +kernel)) (s 165 (s 87 (k 5 5 7 0x1ac6666f0c09a299722e38f7488235aff694dd619722e1990b3 (by decide +kernel)) (s 171 (k 5 7 11 0x3a4bbd90e74f1ffa2b78e45997391a8dd172b18facd12f69bb2f0b63996fa78ffc720416e5cdf365936f139dd6ab3e7800455b5cee405d7e46aa958d34da31f7cda6ecf023274b127acdf307b3f73698477932c9f78b7df5ef411632b7956c1baf8e68f558d3a491fa4e5c8c1472bcd57d9e281695a2e1f691fc5c026d60940d4c8849d33 (by decide +kernel)) (k 5 7 11 0x6e4d67245c9cb274c637b96679467bba244e69e337cf1ecf5a9cf1c6bb7d82c652baded47c69c67810e333df8093c535918d7c6f67f274b05dc90d46f3311e1ef3235a5c7b7deb39cbe4bbd919759c3ec8464fb (by decide +kernel)))) (s 171 (s 133 (k 5 6 12 0x94aa8114dce6b555ab01071f623f1ed89ce7578357836356624c7274ef22dfb0f80bcd860195c9224fb45a673dd1e6416394a7e3 (by decide +kernel)) (k 5 7 13 0x1416c60b430531a3e790a20b352a4bdd3b9b2fc93bc9139191609863940a6b10ab7558e58ba28155634e1b0c01cb6c8042c1794c999bad47cc84599d42560a8bc702d02669be2739d5f20c624cd426d1e0674f0b64a23485a21ccb3844a639da0433d091a8fad1abd76966ca69737264a4a3dbb0e97247b354665a53 (by decide +kernel))) (k 5 7 13 0x52afd9e35e118fbe5284969bae6b59973f0f29b69fad2998764e65f0fc5dae798d60b87ed02d22ec6f0c148809ba7164675ad5a6c6d9635a6d4a5fe876a79997ace726793ef140f870f22027ca53727ee79166519e1ad6c912e2cd0b (by decide +kernel))))))) (s 59 (s 74 (k 5 7 13 0x2db27fcc0ee812aae187f3965f30e81fb9b8d30dd582edf3b904a52b2fc4d03f73d5b2377991342ce6c6d29a55b35f3a179ce0623a526228915deb0c3f548674bea4cd5619db6fc1cd6cb5186ce6b65a8c37f594676f49bafbd1c6946d124cc3d1383b066fb4a3733a4d25e9ff01bdb6d89f0e94eb45456668b85ced13fe93848bcf0c9a2a2997c2f871b6482342deb (by decide +kernel)) (k 5 6 9 0x1a7bbf52059a536eb2c8373a7accb7c81365ba090a6bde5cc72ca1cd7996d558729e91cb148d77ac098674b2272364ee36eb9dae34398af5e5555eb86588dd35c87fb8d6e5a33 (by decide +kernel))) (k 5 8 12 0x869172243c7f09e89a75c34e8599a48bb964b41a613316116aa1de981455a0a45c8b1518b0b42f86ecf72f4e369f780fb6a9adf236a820739dfe9a33f4bde61f65aa61ff1fff2e7214e93cf973955eb364f52027daf3d2e46fde8c1fc60ad475b8d1cccd0e634c08bcdf221f287327ad168e5598d0afdb2ecc4bded0ee34c599131c917451a0b35db0e735067dd6b906eb9ce69b4af22623adb5465bc3a3d6b5973 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p34 : Impossible (0x20000800100202000000000000002000000, 0x82220242000202020200020000000000) :=
  (s 75 (s 61 (k 5 7 12 0x193d9eee2b77bd20ccba6fcbfdce9bddd4737dbf197e73dda4df93df0b3567799376f99cfe9bb391a59f64e77aa136fd39dd93232ad82810e53984d90c5a90e77bd646b14b93ace9785bac8de29727d9d2fd9946df2343942726c9caeab148d324a991649dc9aeddb809ee79ceb35962e2fb18ebb324f8c7739946c144f627599374a957f99377e9bb32adaa986c39e53 (by decide +kernel)) (s 91 (k 5 6 10 0x15eb5791acce02022ecb8b686801599e28281facdb905a2d627563f99a16930e7594155e327dd02a947f7885913f54af072a7555845b654c14064ceb6911f38db97e0da02cd0b0e794df6ed3 (by decide +kernel)) (s 131 (k 5 6 10 0x11207de6c6931a6db4983bd641349839e53eaee481aad85c66845346b450261f135a99140c59c669bc4d7a4131706635759ac11177789a450444d9204dcb (by decide +kernel)) (k 5 7 12 0x1197daf5d4d15af4067a42cd93a7dd76927ff2f25c85f794f946f417cd76df3eb9d6a6f134a3f136efd66dc5ca0cc819b28e49bf2429c0e166e594c2f6ca53459b9327ebe962bb82c569a7e9ead7a6d3328db1b5eb0cbdf03749877bc870898b329b75c4d72c19d24e91387b8daf5ba469d5c99a40fd22ad3e6730580dc0261cc59fac4dea713499c4d22f87bd639794d8b (by decide +kernel))))) (s 69 (k 5 7 11 0x6572358ffd730387fe820bb4a1c462914a88dba7933af7211311996b9d07344e1cc77f4a22b275b1489c39bb3d27a6c9d3d191a27c3db274f26e8771193344cf0e2737664fb8becb570456ada84d174dbc3d264b45235c3326ecd93d9e01928dfb364e4da0ece3d0755e9653539c4e3d2c1735df3 (by decide +kernel)) (s 63 (k 5 7 16 0x11237a0e522bda291a767c384a9cfd1e911355a434a4e2b7863794dd2bad159695633925d020996ceb038cf148b98c6b72d19f6626c9d8b0be9a44ffe5bcabf4117c098cc174f25f0db21de0696d92c49a160b750c9dca868a24c6bfc8fecc9534b8b6214e9fd2690e761d4a0bd953f4828908b7ea04f19b8d0ef25f0e06d98281b07cad26ec5853d274b91ab418b3 (by decide +kernel)) (k 5 7 15 0x764b685322148a49b917c36487e1ffd575ee8a9d19e96d916e87cd0a4a9ccd26ea5bc43e66ab8d7a5a640949daa6e0df29a722ee916685ccd760d769aae8c4c937d3e5769a6ea5acfda45b4858b381f0dc6837ca69231b6d7783e5623e4ccdc3dd5745a6f2aa49451b0e22d5634e14ab237acc2a707f754c32aa55b1a7a5fa911e86ba2d12e2cd0bdda8ddb6912abe562332f8b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p35 : Impossible (0x20000800100202000200000000000020000, 0x82220242000202020200020002000000) :=
  (s 63 (k 5 7 10 0xb1ba7c33dc328de8f55c1325ee9e04ed2d44dd9679a28dfc382f8a04f6b29b7783edc770fef889b80d80672ce8dfa7d0e7990df3ede598199c5325c144965b95a04e87c33274bb7adfca3599e06ae5798d28c66a0e0b (by decide +kernel)) (s 61 (k 5 8 13 0x2aee50df67ae46fd2c72a73541a2ba568123593385ce2d0d273452a7b9befc0fc3b89d299930503dab8e4ebfa53464f7223dcc1f56c0fc0b33f249bb65ba1df6d15a1ceb7b7d8aa7332ec905749bf4c0fc4883c2ee6d27599576cda4499d099e2e908649979ad39ed6ecc068a50353054105dcd24fdd394842e51ce8e76f37a33e40cc9fa80d42c9ba1dc9ba1ddd9cd6f9a3c9729b25d97c3ac947e86c155665833 (by decide +kernel)) (s 59 (k 5 7 12 0x7c99767c629e1837c1a65e0ff9865a9927bc131197238499ef5fd3b9b47e2032d6d63987097b1349f67cc6b35b00107d963ccbbace6a80c9cde18e72fd251946c539792f4fbc3097a4f85f661ab980c4799cce46e4bc4d6e66bdcdcb (by decide +kernel)) (k 5 7 9 0x213bc0bc72235ca80a72d2c52c9d2ed4cb149908ceb7b973c422a0cb758da49b3a05754f95127dfeb8d6834fec85e65af34da7c33c945bdd193658081af1fdf28afd005f93457e65c1639c48fec7fba4c5281a9c4d401799416c5d2812956b74ede85a2d2602f135b8e4fd22cd46b9703e1833 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p36 : Impossible (0x20000800100202000000000000000020000, 0x82220242000202220200020002000000) :=
  (s 61 (s 53 (s 47 (k 4 4 7 0x3720739ba3a4b93e38832 (by decide +kernel)) (s 43 (k 5 6 10 0x28df0b9dccb34ad6dc91a1fd45a75ad7b97becbedccae49fae2feb762d82c36e10e60bb1a8c56e1d70a5782e1e759308bee7b975566a483 (by decide +kernel)) (k 5 8 15 0x93b87f74917596e665d24ff655691661bee789c3c61d0eedcd0617c64b3a17933aca105f6454c09be4ab3261b22e936d5596a940ea4df883ca69341555700b22c55b2ae9574abb431cd8a48b6dcc731943d6b148d391a8df2af9a4f942ecb7b97ca16dce499a59261f22dd6468f930d9a996c936536cea05245936d551bde61a5ac0e3be07a9e9aa575bc4ea42bfe605956fb9fa957c2fd2b56ae230b8229a179d683d66c9429cf1f48098e5063fb (by decide +kernel)))) (s 47 (k 5 7 11 0x315468a7866434ee6cd0d2ea1227baaa4d473e4d1edfeca20caefedbc711adc39c939a3ad6b052ae9972ae997ae60b03b2c93b544da7de3b9d2d62371a51ad3a34b2ff72ab32f2b45b378a45354c532594d724d7c371a51facd56658b3 (by decide +kernel)) (s 45 (k 5 7 13 0x1d340f6afd3499ac93e16534d327725ac8ba4d1ed40b20fbad927c3e520fd1d1b8291656091ae41fca0ac3bb648f0bd0be5ae23705ae65759b1b2792c2be035d9759b59ef9916557bc41ae6aba37160d7a5ba5d6931dbd915323f4815bd15c82cf8735f267259ee200aed6e5e15a5dd72b463597fb86946eb524c54abbbe5723dce5066082b7accb (by decide +kernel)) (s 43 (k 5 6 12 0xdca2d3acabac9ee1132adedcf2b920ae57142be835df391b2346b2bb2dc6a37160dfa5bad1bc151be9d6bdcf724f95a8d26e9ca38167745023ad8b39ac36911de84c56354e9cd48cb (by decide +kernel)) (k 5 7 13 0x2468df67c6d43c8d46e35e97eba485997ce57a485dcd01978b37885bd33b9b7fda73bc8104ce4688dcbd69cf2b4c8b315d99746bd640696739579a47caeb3bcc4eb5eb3dcb245be96c95ae1df3c4967c41677cf84cf73e659df3cf985fe607e7581641fa1b7dfdc88de917a6e70a04f7bb24cb7958e729d235c9615bb3 (by decide +kernel)))))) (s 53 (s 96 (k 5 6 8 0x6246817877b4ad789c5b26e77df73a5c93ccd9f482951f7314b278bda56f7a73cd9305ee74ee4d2e1813 (by decide +kernel)) (s 91 (k 5 6 11 0x1bb6bbbed09f87789aa0e8cb8c927fbb81d0bcadd5c8e35bbb8d24ffd32f167734159dee8ceac39856e374b (by decide +kernel)) (k 5 8 13 0x1b6f9f73c3ac9d68bd42262f1901a2937e78b7e96890be0ee4fb3c0a6e97eac2fc50bc099654ef9eef9cdf6f5057a5c8d1217aad02fea05eb77c76eec4ed619a258f026576a87727d943da997a5bd7f4c8bb07c24eb349a759c11176b58b94d6e77346e4e196d83f840d723738cc24eb1a1cb93ee6e9de4063e12acd061592f42f7a0fe9ef044b5b225ca845f0c09c8d7ca8f32341a40191fdcf3dc8d3a7bbe771fdc172364bc4dee6c5daa375bf87a58b3 (by decide +kernel)))) (s 75 (s 45 (k 5 7 12 0x7e57385b570516f7445e4d13da5d12f794d166536eb6afcae916f744cd7214c8b15dcf375b39ebdeb9c8d69c927f8be3329a35a3693ffe9d8e72a7d2775b26cb49cbdce9e2dc97b67d25d7d37bbb9617b7c853a9e858e42bb82ea3b0b8902fcb4520cb504f58abb1b9d4536af2a5ac145903d27c3 (by decide +kernel)) (k 5 7 13 0x3160aaba3a4c3baa877bac728c93bd666eb15ecf729a47f0d9305b976586592bcec32457e435ebd970c8bec9d77ce938adce0ac6e5a98b77a84c2446e5a4dc68d7513bdc9361cf2b550ef75b242f41ec962f5692773217b82d56e5316e346b8774f32c7f0566b9a48d701cbb2c83b540efa4c983dc6a246b4174f1559dd6698ca8d8b81a60b72ef9f13 (by decide +kernel))) (s 63 (s 45 (k 5 6 10 0x233cbb5995bdcf22f12478aee79da5ab960761f691ac2f62ba0bb9bdc29a35b9e8df52e7c324d780360aabcd6a4a8ea49e3371b24a1ad7cb44c9126a233b543e51246daaceb167c3 (by decide +kernel)) (k 5 7 11 0x2da37a0a48dee5a3764d1f93477ae0cbaf14732f2333de93c3a1b96b5eadf394dce665c8973b43fb6527d93716c37a38aec7f3d39e6c97ae39f5e416534a6bd34c833e18b3b4da4599a47f66a834f6a15d99b3cd429a58fee0bb48660bc4b51d6c5d26864d3ac146be9b87911d2b2440c5b9a6569de64cd4a6c1cebc67897283d0d6be1f13 (by decide +kernel))) (k 5 7 9 0xb9a5587fa699e76fb30ecf7a1f0ecf0c582badc8ea99ccdfaee404cabb5ce5ce7cb54d1aae7349f7c4f9794868de802f705ae46fe1d334670933eef5c88aa7093499e23ae6391cbd58dbac5774cf2b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p37 : Impossible (0x20000800100202000000000000000000000, 0x82220242000202020200020002020000) :=
  (s 61 (k 5 7 12 0x316c2f7340cacadcfb894c2ffdac56a848a2ff15d66dcf0be1eed22e65f929cc5265d39ccdf699710ccf9473a1787329b95a3bcf867f84dcc98350906b32e7d7597af0b45e38862ecb65a87bdb99aa651faa1af4b (by decide +kernel)) (k 5 7 11 0xec880efd9848e235acb6a9f04211b85596a3476c17c05bf66cf42ebbe68b2bb39a451466e344e1dc6b2b0ab2e732b6c98b6ce1f4795a1dee8ebe1df3e268b59b8ad6ac2c7f5a6d37ced2158246f4165c16b93befba2b57820af874cd96172f123485e8b58246b4017b457ab48b37262e140f3ac5ab48543e1e53 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p38 : Impossible (0x20001802100200000000000000000000000, 0x82220242002000000000000000000000) :=
  (s 122 (k 5 7 12 0x10dab163342f51bc7dd3f02b796856008b91ca90f632b46ce79e242f94cb3912a6dc0884c96af5ae56852164ccf69930959b4b34c69cc166e299ef1b7cb4745b1623b4bcd31ea74ff9309cf8b87128ceaba69b44ff91398d3991321a57be4ebe5545f8e2b (by decide +kernel)) (s 132 (k 5 6 8 0x2b399eacce09b75a422ad7681c734414cb32b3194dd3a1156e592d5fd55943cce55bd7ca7dfd4fbcb32b33da7cfcba484632ae2b (by decide +kernel)) (s 124 (k 5 7 10 0xb5c4cf7d2eef4cae57264ecb0ac4cd69723d9b0cf311c28d86e4e880f2f05b15f2a4e34d66fad30f9e8bad0bfcddff933b9635ca89f96e9e47ca9b6479598dd16afc2cd6190b938d3057ca6db6d957ed68b96629b57e75911f8d66ee6cb7b9f3a94939da2742663baccb (by decide +kernel)) (s 126 (k 5 7 11 0xc48126d4db0421f929733add16b9ca94f5645de6f3b5ed6d40990ecb341365bd7973318242aa699feb87c6016b15b7df3afa8d1a76a55fa95f6590d327825b2ec37634c874b3c8be5f174092ad17bee8aac366342e322dd1264f0f9ea5efeb04c877ab44e2b45bf33f46761b5dbe0b9d17e35efcbd86dd72bd598ccb (by decide +kernel)) (s 130 (k 5 7 12 0x4472e5c54abde2973e66db7e8f7ae5287c5761b1cb9e4b47bd73349bd5f51dd1c1364b9e4b47bd71561b21daa7ce3972e56b53251cb96ca2972da9d33a499040a4cb52cf9e56291af532f73add7b8b07231bb2d80d4efc7e243bad78dca49a33b53bf17b913bdf15e37242775f2d960e446095a327ae32b515f56a95af5dc8b7c87586e86a91f342cab (by decide +kernel)) (k 5 6 9 0x1ca3b7c6aa8780ed78a58c5a962f6fab58fae6235c8a4ab7ae2a8b079688af0195ced8bc8b80eac1b9b77adebcc86f9fc93add168dde2cc5255f8f6b (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p39 : Impossible (0x20000802100300000000000000000000000, 0x83220242002000000000000000000000) :=
  (s 135 (k 5 5 8 0x36533b4c081dfeb8f33693d4a4f877bcfd7c331ca58fe0a3 (by decide +kernel)) (s 95 (s 152 (k 5 4 5 0x845b83992398dcb8a (by decide +kernel)) (s 62 (k 5 6 10 0x22f1cc59617d178f64946270d26d26b770391c97a914e691c0714d169368a94f8662f37ca0723a2de7ce092180d16f3e739a4301de6d16937c31531cf3 (by decide +kernel)) (k 5 7 13 0xc572e58aed4fe807158ae3cceaacc5a78f85b49e3997d46db7caecb176c5b4f96930751fcea8c10edd4d2e5f290f16a8e98262b25bc18b8a6336a68b6c1faf9441be3de78e433a3f3767ca8a62c368a40e9c9b0df1e2a068b8b57c0c52d4aa2380e2bc6de3bb77cf1de9bf3fa6f90259708cddaf090ec9b7cb6af303376bc243b26daa517aa29996ec37537895243b453114e39e9659b (by decide +kernel)))) (k 5 7 13 0x2a6754f570c50170d26a6e97d59a6db80c5458934e9639ca26db90027c386920372d1315bb36a78378fd5ca0334f1dc886898ad1274e9303e915f8ea9b0fe978a1cfb36433466df3c9e967cc54cbe67ca40cf499c8134beac09a9d3331ad4ebccf778369c2f6321bac56b9ebce9973 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p40 : Impossible (0x20000802100200000000000000000000000, 0x83220242102000000000000000000000) :=
  (s 78 (s 110 (k 5 7 9 0x49aac5ae3ea78f03f3864d249b0bd96ab30bd8e54121cd6b8733438bdec39643c553c06cc0de3f080587304ad66a534d72ffa7c52598dd5bc5d2dc2605a1723450eeb5c79109e1ab50f91a8d4b (by decide +kernel)) (s 135 (k 5 7 10 0x1cb158df95c9e5ea68e9340bbd61dea6cd22d9e04d6be1ee45b814af1fb9e8dc3feba9a09c2c1275b95a4fbd70a15643c5653ad8e508aba2e53a77be87232519a65a6d722032426ca7c02e3bf9a5ae12f52bab40b91a16a3 (by decide +kernel)) (k 5 7 13 0x7a466e370eee5f09fa62bc6669a662bb3188d307cd30e6cab5b2a9e2bacd9a685c8c57164715a25efe3e2c0fce4bc033038ac330373c7b969d5205956aa8316280b726aaf7f56438cd8816b878cdd192dc49370a056ccd968e51d0bfc6d11d605cd304824a367409166c58733da7781f899ad6b05aaaf5c8b1204c2b42e86aaf73e52bf47d465c8eab (by decide +kernel)))) (s 141 (s 122 (k 5 6 7 0x62f2d91f278fe2d753c3c5a3fc665b254ce1f47f0d09d56d9a244fbd9e55142d46439003 (by decide +kernel)) (s 124 (k 5 6 11 0x13a75cd67a817afa045bbcd9a689da6ebe9da66749c0b5ac132b3595dd49fd686891c16cce9180d0bf52083 (by decide +kernel)) (s 126 (k 5 8 15 0x9c2ee574178375d5823e5be2d43688e87cb7c50ba68dbea3fa9302f111cd199de1651b45b3b1795c6f44a59d6e550b86dfa32cbc82d18ef632562ea5431664b6e97305c29d585f2b66b8633d0bc4675877e49dfea2cf26956690005fa45be3094ab0282f16da9df55e2a9745ca92b135cfd7f4d5ee5a97435afd42b2fe27b4eb33a985097d6cba2de6d8f1681276ab3474342c96c2ed82c28736eba17d3f5556c37a989e4d52ccb (by decide +kernel)) (k 5 7 10 0x2cdc2fa44a3df257a674c6e57b13a4e170bdcbe3752c3307e3f44e4b442ab96cce0bcb79b6301ea41f392bded901f97eaf7d160b906d3a69b436de6c8be1b7e9a97430e62af5e7d102149b6922df22fde6f9347c0d627f4d4ba1ad7c3 (by decide +kernel))))) (s 148 (s 64 (k 5 6 11 0x394ce034ce006b70ade6ae5d96ca675133bdcccde5bcd98e1518535cbdeb7e2e2d33e5bcd8118f96f3fcbf4d46a5fa50fca292adc8638afd274ef229abc52632af95106e830be8c0643 (by decide +kernel)) (s 57 (k 5 7 11 0xcb48681e6778a14d3349c2ef59cd01d4d7bd6b49b5dc12b5f1c95eb3192a8d4b07166bcbd1a8fe8f143b864075cd1a481dcb42c870d4770be9e0688b7848ee551f7ad19568aad46f4f0dd6e4e2bc489d4fc4fa9b74211e8cd3359d3 (by decide +kernel)) (s 50 (k 5 7 12 0x1d50fe50ee071ada6619e70565c30bf39a7501ccec15a99a63d1aa38014c26ed1c9efa4f50074949af5ad6cbc316998118c72e7a8d4b05495556db784d6a00a4a8e9cb21f2c9733c385e072a47722ace699e92f5b2905ae181de484041b938af73c752756204d52c2b4545626a5a314d1dc9359d3 (by decide +kernel)) (k 5 7 11 0x594c70f2877018d6ec93333b5533e6fcdbd8db670664105614d5495c9ebe551be3a4d0c072ab97ad6bc52a22f8a4afa660463e528fdbe9a51a972a57e2db028e4d5658e7d831f2f2ccef942980d5658e782b5c352c870e2bf7cdd9b7953da675ad02973515aa5d5d7466366baac96ad71d89fa44e54a59d3 (by decide +kernel))))) (s 64 (s 162 (k 5 8 14 0x132a9e29daab1588f46aa029241164be501f0e548e2a27a4c57d598d1ba15b25cadad9fa0ab76a61b027230e6882a9cd47f68aa79d6d52a972c083935cb7c119598f953243907581354e1711a58327a2f1575ad76b344b79f027bd4bb2eb30a886c366f8accf0ccd8ad18148e54172ba0a342f96b5742e698e78ee72762fcab97af3215f7a5086aa45e4663472fd04378a99a2bdf79b52ccb (by decide +kernel)) (k 5 8 12 0x152994407e3bc89c539780d6e09fabe4d5e89626a52cfc15689b3817474603218a5cf05a4b7a9ae4eb6f5f2f2bd64dd4b65bffb2cf321fad9fcb51f3e2e50bc614d12879bf4b8acc72a673492c566ddf9937af0ac76a910f7e8334ce0585604c39826cf0e5e72b02f7972bad6b87e97b7d4877ea84f46048592d62ea429eabae6332e46ca674ca1683ce4bddc95c9eb52cabae40942e7699ccb918a5c8ce0086a3 (by decide +kernel))) (s 95 (k 5 6 9 0x5e5e2ccf0eb9a124d93b957742bcdf2f26b9a17d70b78e0a1cf56e575c7278b8ae598d028af15dbc244fdde9f17a3 (by decide +kernel)) (s 135 (k 5 6 10 0x11546f015a2a0233502e3fb14946f0b05c593d1741954675b259395733568a6990a6bbde6c8be2b85eea998148e937988bf592aa662902debbce5f8b49fd1dd45663 (by decide +kernel)) (k 5 7 12 0xa4e999e34eb917c915ae7745cd5289d3ae5d1b331b67e6446335f8a92aef9bae9c669136989f96f9d7331a07a1639666153395da0104e645cd532343ba2d56231c81724475cf964eb7dd66cf99838a6335c2fc739a0439a9ce55d92c99d88e14ce01cb21a8d13d1751b2dccbe4ce540235dd142dd9d3267723f4826470396e9f96f53e5bf598e2b4585a2fd5d5e0ac4ce9b53 (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p41 : Impossible (0x20000800188200000000000000000000000, 0x82222242002000000000000000000000) :=
  (s 81 (k 5 7 12 0x4a609f80accd1f3e899bed23783ba8eddac49e8fb329bbcd6a891e224d998edd3ed6c4d736b2588b581b2dd19e6602092d99cabf355bb598cd599b46ab7856d23375c7330366fb5a31db5cc463b476b3376f147e603 (by decide +kernel)) (s 77 (k 5 7 11 0x85907b57b8b2eb06fb98de67bb6ea4e6ce1655e68c0ae0b6db7c350af86f17356670cd8b5c93e42f89abf0b8244c19f97cded6dc2e660b72afd3bd03306f3ff5a786ef7aecb3679b4fbdcf709eb9b30ae540ff9cbf4653957a3376ee64b2eb69b386623 (by decide +kernel)) (s 75 (k 5 7 11 0x1729de0bae64333fcbd0b82bdc2f06a4d16556fce79ce5fbae487efc66779dbdb05e79e169b667fe14e9cc97afc82e6accc298cf6cb08f9b164bd7e41785c2d36bae1f45980e6635e86dd6b3da7b7af818abaf56034188e96b140e31ac4e4f47a3d798c153824c6b5c27afc2e2c85bac6b6544c68c0ed971b8851a0e0b (by decide +kernel)) (s 73 (k 5 7 10 0x15b6dbb2b1762f16c1396e17c30cf5f5dc470b78626f7ff7c571be0b95a73629f33a6789b602d77feecb22ab05aeffdd66e8aaf0f73cf12edec887b3dcd6c999e1ec77bccd386b9b79985362cb98edc55ac6bc6debd6fb66e6cb13ba5ebd19b3 (by decide +kernel)) (k 5 8 11 0x648b24f64e5e4b1486e2ceebc4c255e166fb50ce49e24b9e6d2ef0cf219993b15ce1459745b71699e504777b70b8b10fe4f468e9e0ecb7fb9699711f4d85bbce0bd3a0e560fd9112bccd0783bf2f89843ba0b663b56fc48d229866d9cf37cc57be436cd690417893583ba8075c406dcd07a311b338da5dd0eb504ebc3050eec406abb0ea034e8311e3339d6c628311f336da19766272a7859b3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p42 : Impossible (0x20000800180300000000000000000000000, 0x8222224a002000000000000000000000) :=
  (s 79 (k 5 7 14 0x14cb0d2cfcdec39ee63439bad75a43e2f8788b3bcb377e2ed2271775eaefb6a36cce72fcf337838cbf293ef03c6ea89613465b4ca17759bdf9ad68be3fa751dbaedacd79582469daf03599d80f8b4c957f2f85f100698b391a6614677986c266cb91a66079596d05b3fef864d634dcb (by decide +kernel)) (s 77 (k 5 6 10 0x130a2c77c8d80b573fa9e53cc8b1cffaf9699219badbdb6b7ce29bf20b1da438b6c530bcb6b0d8b (by decide +kernel)) (s 75 (k 5 8 15 0x667ebe124efdc339993b134502c1407c5a2d476381dfc779818b384c6cf384bf7867a34c7643f26db7d93ff38c4c3b8298ccb8db0d8651893483e4f9f99abf78e659b01cf375a4ff7ef0ce29b8d313c0ee09f3b2c17b35460c4c3263c4bf219997758367e4e3735b1dd759dee7485f64a609f52fbeedc1ee7c5f891c970931a94ecf034a693fe7bbad86715ff24ffb2df9dd6634c698dc1d93eccb78cdbe42eff4e12b7f8c26f97ef75c8fab (by decide +kernel)) (k 5 7 15 0x5bc7cde5b600b393c668eeb20db15e1be562cbaeb23b676a6559993a08ceb98cd4213e49a59bfa16dcaeb314cca16e6c8cb9a6d93b572e5965b64f84dda5c167358d785b1b64d5ddb82da67c306475cdd6d37c9a89c20d32261736c3ec44619639be70ce16a72ffe0a0b0e79d8d8631d8b2e775bf3 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p43 : Impossible (0x20000800180200040000000000000000000, 0x8222224a102000000000000000000000) :=
  (s 110 (k 5 7 13 0x10b0038d97ae1dcd5f9ee67b87009ee478a791fd391aac99af5ed8fc0207729ab5b97e7a3e194db3ee54723e2cd685e3355bd8dd4121cf866b23c27b95da4f91303b45d3c3186835da47c73bec598d85b0dc1314331e7758ed76e15db6c2d7e7b5c315ea10d83b41bc2d367c5b6df3f7365f51bf30cd5f036b61a93 (by decide +kernel)) (s 125 (k 5 7 12 0x1d9ecf963c021ad0260efcbf4db6f2ac7b3f734781dcf38299abdc3bb8d0ee5cc2b0582621e693596cb4115e1284c09b33c4796358e04f6ba48771e5b2720a3b607f458103bc53b64f305dcc0ee0b5cd9f5b586c5bf3 (by decide +kernel)) (s 140 (s 141 (k 5 5 8 0x19a1c1e2aa9d9bc1053359ae1d0dd4a85be06a0d99b0fb3c7a90cb (by decide +kernel)) (k 5 8 12 0x168f705eaff41ced4cb748136fbffdb38c9ae36cb3f8c45a9463ed6a4c069aadefcf875945d1bd2dee9419ed52e25d08e41cd36a70dba6d0accbe2ca6e72d3eb356bbcc8e3327ea359382f576cf8aff66a0a808615e0b19a997e60df133f4f039f96cd540992d950a1168a1dd69865cd49b33653293f29949e57170b12645e28151e25c7963651cc8d9478b36415196c351cd3656599d8514f03a565bd9774ef5ee507e72aadbe7a1b0e15e98e24fcb (by decide +kernel))) (s 150 (k 5 8 14 0xc739d366761936f75a963d1cab665bad1f96a0c338de66f1efca1d6da3a0f27d4c33220546f132780ea2de8785873ccc1310f3c581e739a1dd6a8eea8381de2e114947dcb37a3f9f61eb11af50196868361b2a1fcf00725590f470a1929afcf694988d7e5d7d5ba8b7d4d0d171342073cf123ca3fd66b68fa39ac338b4b5eb5630e8e937a99599c0dea62d36cf749a84e69877c5a1c78b16b49b477bc79c8c0b (by decide +kernel)) (k 5 7 14 0x126fde99c6ef58cd762b1c9c16860b0963d8c16d8f7daf162c1cd8cda27ee335fb85663409bb3ae0930e78aa0ab8f05166b5a4d29a2cece25d063ca4d6dfa48ee9550ba9f6949baa97c275dae6b359ae136872729b35e4f41861901b6dc29268130e63c12605953 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p44 : Impossible (0x220000800180200000000000000000000000, 0x8222224a102040000000000000000000) :=
  (s 64 (k 5 8 13 0x8b371ce170b44bde7ee8c5f466b58681302d8689d8107f800dd68270f13a171e66b6d8cdcd688c1e26630d4997347af6c88deac072ac5c4be67ab0c80c8b7395208ebcd6a971003a260a22ce39da188d1e60e9c46f568395ea32ee9b2997522407f4cc6866298f00b0ae92c7ecdd70bccbe2f39a4f8f31328a6846670b6c84fa96ae0b7c9abcf3dcf9edcd86fce19e287c2f8a1d49e38d8d12c74189329b241952fd580e6b (by decide +kernel)) (s 57 (k 5 7 12 0x217869d7e848c4681e0ba66eba999a8d33478cf5d94311aedcd66b5ac870d1379f3e224d680f32447ef5dcc681c88a4dd9b536dbe5f087b8cd223b752654c33f9919ad51973118264e0912767050549aae133355c674355538243be555e5b4aba1ad60e1e4b5f98f32db4700991260904893005b6eb6a6b90229029a0d878b378608deaccb (by decide +kernel)) (s 50 (k 5 8 13 0x246bf7ba015e4138c00edda998d6af35f1f930364623a2d72fded61b80a260a0b8cfc5d302a1a678e5b447277aa3d33274cf9f169d344827cce82fb4c916e8983f4c0946637156e15e9c19cc337ef75811725dd49d0d6b44db1fb81312cce9a2f9f998dfa60c0fd443209c0d81ca0298568981f88dd28b84d5db8ca0cf78acc968e016b47ab61a0cb6852fba2a6dc6f4159f1720ed110ef143ddf14c2b0dacdca814a4ccb (by decide +kernel)) (s 43 (k 5 7 12 0xedcda5dd33c32da1432ef9a2dade2f2378be9a0594f2643b475b58f15eebbda081fc5e9ee8872d6eb44ba4d1003d3dd20c2b75b94b59390ed33c76114d690013c9a1415f3223052ef7b709a6d466c39c90ec16af87b1e298f3 (by decide +kernel)) (s 107 (k 5 4 5 0x22ddf8e8fb2cc0be19c2a93ab (by decide +kernel)) (s 112 (k 5 6 10 0x1a378697781da80481c8e0f5f03b0ad120723a2c0ec46e9e9a0381bf454e9b3cd66e16d4c126b42c40e9e70c25a3bd6dce92fc31b04fa6b330a6c3 (by decide +kernel)) (k 5 7 12 0x12bc0814160982d5f86099388e8ba4e805ebd120b75bc64130a05609cd9188d13274c817126c3b1dc76140f03b908c336ef8a04c1526cd361d0f17fbc9e8f5c98de3ae58785833ddf87cc104f9c30ab5196d31bfdd86634031f0b04ab1bbea58703bc9a0455d0d6b4ca9c125b6098502b05b38345fb8a328f88d0e6fc1182e9b182a3618f3 (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p45 : Impossible (0x20000800180200000000000000000000000, 0x20008222224a102040000000000000000000) :=
  (s 148 (s 64 (k 5 7 11 0x6586281cf57daf7357de4a9cb99dc2b95185386ef01a67ecc33022ad55561bacc36b92db33f1e62374f7483c260321c25791d72b5c265a081dcaee5ef867e72da04f455ee526ad78dca8619c279c46cb7e04301b0ef28cdbd8bc3326a97a19ad01a5790c0674eb2e42c4c927e581b45980d24d2c72d49b2a30c00bac7325893 (by decide +kernel)) (s 57 (k 5 7 13 0xf68ffccbab99173acae55265cb99dc2caa4f80532db77acd46eb4b980234abbadd6d96f61a988d36654cb6f770489fe8ca59f099dc2f00a6431c82486b97bcc62360624f33c0f6cf7bbe19e28720f3dfe9cab935aaa97ae5d00ce9f2a332a6ba6559e2ad7b9ae76361b96d01dd60935a0311acd46e4b5c72a38926b29aeb3cc2803526c3 (by decide +kernel)) (s 50 (s 107 (k 5 5 12 0x8b61f09af5e9dd303942ae9def61b1301a6309b8c97cab6dd867ee1422172e7bc1433 (by decide +kernel)) (s 112 (k 4 5 10 0x1d3052c7581f92dfeb4cac3dab5cf79630c46b963d1deb (by decide +kernel)) (s 122 (k 5 7 12 0x31dccf39bc02974cb1d333dd4988da4c1de4b4db5798c67bd863004edda9e270823729648cf3be600a99bad19b61f76797ef16854198c2d6ae23ba1b57b07673cc39cd7a3e1dacf7d3d5f03f29bc34e04018623 (by decide +kernel)) (k 5 7 12 0x3a5c8f6db731b9cf87c97afa683f55cd1c3c618f598d6a03752f8e9e18f5e3ee99c305c9e1a224f3b07af6b74816cb8b95b75cff1d0c54431c0774eb30d5e5b437edccb6c936175f279255bc5c7da7a6eacaafa69d1cb4db03996ab61d0d6b (by decide +kernel))))) (s 123 (k 5 6 11 0x33784285e3c7485e3cb4de73bdecf0669176b8ddefb511c0326672b57a203c2e69a6d13b644e07819ad026174620cc959a21781047f490a21da21b78f19a23a1b2b17865d66cd6b (by decide +kernel)) (k 5 7 12 0x8cdffedb8377b9717c0724424d323342b1593e29baab28fb91e5d62b259b33a7d9d3c001a27ecd0eab01a2283970ddfcb24cb6ddee58cc0af3779cd1e2001da95623218e449c642f1e364738cc66dd50c41b33a733bc504e1783c2fe26eaeb9bb36e148a0505b330a6ea2ddd66771cd98660ba8140ad335cdd3259ed0c86609c14ac97530ac4703b (by decide +kernel)))))) (s 64 (s 162 (k 5 8 15 0x13205d55cae949e2b17ecd5657824498023838dc08192e46ab2326893b1d25d391ba4c9d94abe24e79ae5098291c4e8ccc7c9d3dd50c3982e5e0b97e1345ca9a72c0bf8d3da55a6666b33e272d498a99d9699a285c57ab33d0a2775ad75972c6eb9235e54e18d99d90c564f919d20bc44bae415fedbe11e3b42b666a4eb6c2e1739863f3118f3b5b3a815512af592dbbd09d654bb289792c8998cc6ddf0cdd36711bc5d9863eaccb (by decide +kernel)) (s 112 (k 5 6 9 0x85412df3daa9711f5f09d611b51b8549d51ceeb21dad048e620b81ddaf5f3cee12d1deb61e66f83342bd3f5297c74f4dec6e836775893 (by decide +kernel)) (k 5 7 12 0x7b54bced23a264f0291ba5d3f4c7f1b290f6b5cd241351b3ad23051cc234ab6f598f12cba386429305525d7430e76a847e01735a14c4689e26df6bbad325dc1a205699026a4d6b0505a2647c642938caa2d4867b42a4614e0b74eb7be11f6b4bb856a4cf68ff7ce54d3bede0aa3118f31da8a2436614b92a23ae646d9d024cc68fdf050cc1769733b64663eaccb (by decide +kernel)))) (s 86 (k 5 6 11 0x282ff0ebf26cb78de8812ac8b44d8cc6cf701431572938931598458b8fba67cb4872ccfde6d57231251315cc893ba663 (by decide +kernel)) (k 5 7 11 0xb96e640170b698d5cd6e2f93a615385bb99e70ccc6ce607f40a1cf9619cd604d3205e568e7f89592aeb26785b35b97c5d0d9a15a4781d5d0dca2adf9a65fbacd3511f572b582281c4655c334e5b335269993c32f2b4652705a2c088b04e57502449d8c161943653ee8a243bb655ee52335a24ecba27fbd1aaff30cb2fc9dea6764331d73 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p46 : Impossible (0x20000800108280000000000000000000000, 0x822222c2002000000000000000000000) :=
  (s 133 (k 5 6 11 0xa6f2de1a87ef8918ee9f33a727dfe509b4ff2937460cfcb8f3062bce71284dd9a932a78904582a63c3d9660e54d4b97311aa926024de677cb48ec0c9c27cc79c33 (by decide +kernel)) (s 151 (k 5 7 12 0x199caecc52e9b5f86786151ad609ab3744877ca369de9f9db32ce8379bfad39adde51f7aecb1e72aa7bc88dd0637264ba72380d066cf33d799e153ad69b7f69f318ef71eb9b325e9edc2f698f31581d0b9315ea01a0c2b (by decide +kernel)) (s 157 (k 5 7 11 0xf686d160576a0d5e3cd4b6536e51d0ac7baad28dfdc0bf3a701c0ec76a8483e25f6a3347b47e2242b0e6a9fa0a048252be1ad60b4564e030a1e663e9a17de77b8270b91304ef7ebc2b81da8b79485fa37262b5cc606f7eac0683 (by decide +kernel)) (s 163 (k 5 7 12 0x1096d1e7ea85cce81e99ad04c68cc83badc36e9ca366dd4619e5a1b54f7dbfcd86ca3f590ca9efb61965ba761bf663ce1d3c1d06d196ecd8663cf077e4f13b354e89963d20d4fb9bd467cc91d470cc7994dc2e0df285dc76a96a4f89e25d6c6a216d903ace3681db9e9d060947ed967506bbc3ad7b6062a2bd580d063ccd502936666b40e0e9de887e51dd3a731ef6ccd6947d5965bf3 (by decide +kernel)) (k 5 7 10 0x10d86f1dfc814f98f7d481e0767751e1ad8051b2db3dcc68fecd6c028df966b459a8fa6b094a8e540a540b099af5703758dadce2b4f1b458a5d4b31b0b5f815a3eadc9929075a2ae66374e6a15ba8f3eac0683 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p47 : Impossible (0x20001800100280000000000000000000000, 0x822222ca002000000000000000000000) :=
  (s 124 (s 107 (k 5 6 9 0x276e9f53a772f94cf23f1a45d55a7de89c8f2b19afcdda85f26ad70e5076f13799423a68d670946eeb79b07de7c8bf692231a63a26b922f1f4ff6e9d0ae9b93 (by decide +kernel)) (k 5 8 12 0x333d7bf173e348f988d46e55e64afa1b6c250cddd3dad1c327ca8c96d250ede26e33a0e9ace1e1dd60b2a85e578f6598fabfce5fd463679e3a4c1fa9e198e13232ad6bd9b83ff2fb3629cb58f527c4cf695f978257fdfd5f8c4cb36664b05ed7a998d4e6634c6f577a733b55f398d2bfab62e0bc477ecc1da6c426459ed83cce036b1e7e364e0a4780ed6e9e196b6b3f4f68f9dd7893398daae6ccacaba5af370be51f52e54e9fe646e4d0b (by decide +kernel))) (s 130 (s 57 (k 5 8 11 0x2b7a2a45c148bd26e86bf3d1ca9059b75e075ccf6e9dcb1cf14ed8a3232ed7e33dbb7a170eebc531ba3ef1ccb3c1d98dfbc732cde6fd2ed227e0f9da6f96cafd79b4ca59f13ead52b9e2d53d435a42677f580d902bb515f8ed2ec6af992a665d366e595799c1de5e92b7caa97467c4ff2ec7e769f2e39d3e93b3553e173e2f1bab57402fbfc8c6917ee8052ccc9f2e17a9552ae6cc51eddc6ff3078a72a55e54d9b97b5b93 (by decide +kernel)) (s 107 (k 5 6 9 0xed52f4e46c973244e5bb3ecf9ef2e5de7c666af72ef3645b3db2b8388b6d3c9cad6ae6c7e744e46ddf2bd582d72774c6698d9e62976e9cef285c78a769bf30b1da2375be9cd9c162b5caa3e7c22e2b (by decide +kernel)) (s 87 (k 5 6 9 0x4a6932354e1efc0fd82e2efd429e98c76cbfeb24eebd4ee7ebbff987d527b64bcf38e7eb83f32d65956334f6f12cd1adda6ef2b7a9186fd48f83f04da6e39b93 (by decide +kernel)) (k 5 7 12 0x55aa5faaf2e5e72fcc777235e98a8cd81da054abfbd57c7acd940f31b15a77ec9cdc5f8166362bfaf0bcce9d53a72afeff4b8d2afc604c87bebe36ac36eb6afdf6a89966c1379dac66a931763b8a9f0d6b44e1fea7cc76f5e3b51365da6f33593add26a9f130fdaaaa966f53e2ebfd9adde8fb2f5e2406f56547cc777eb9dfef95f1b28edb2ffd79de57c67b5cb927ca04de98f3 (by decide +kernel))))) (s 133 (k 5 7 11 0x4aa43daa4ea2ac0976b97abe8b5389bcf90636f0c2afc6b5ca81d57b30dc079590d8a86f297aca9574f0c01f8e76917f003ab1e65b7ce4ab79d0ab09a09aaf9257f8dc9a17837285b811276e86dfd6ef2eb953c496636f3df430fcbe52ae7cf0fa5df0fba0d9d1703 (by decide +kernel)) (k 5 7 11 0x14b40f8ab5828bea2ff4059a7d0eb76b93599e560f563cc14d6ad7e61975cd39cded3679582b9342d56cedacfd39a7e7c0fd6cf0f88b72b83cad7ef5c1fd87f5629e3eb27b47985655ba84da291fa6e9fd117fcd6e99d27615bd14dd381856a354695399dc322c0b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p48 : Impossible (0x220000800100280000000000000000000000, 0x832222ca002000000000000000000000) :=
  (s 151 (k 5 8 13 0x654e0b411517e99b7667a93e58c17f981749a3c9c16a8d89a250f21400e9219cdc65dc607b982d93c55170ccb686eee012d68123bf90f332b398d2dbddcc6c1331bd4c79a8cd7961982436ad63c8616d85b6982879a8db99ad93813a19293087a5b649fa6a9ad64b33b41bd3450daddc08095acca8f230cc33c4a051996c5456e2689c8c122e5b609d24998f30db0c32ece0947c583dd464a4a0323de61903b41af3 (by decide +kernel)) (s 157 (s 112 (k 5 6 8 0x1047b7ea8996e03de60ccfd89fa607689abf73eaaceb94361fabd2f265b44d5f74fd539a2cad77a3b0c0703 (by decide +kernel)) (k 5 8 13 0x6a60e1b7affcdd70be4ef34db95781817f98380c36807a60c80606c109f4d9db2360bcec78b8a05ba80e53e991fac0db9f2ab70505aacc0b14c001b0c1ca5539686cf38ea5803dae7a9e0323724fd3e953febad61364645d56ea7c0db9e2dc6d3f2f9f71807937cfa1a7b5cbd480d59a96c37a76921fdabf3c59e29e040393c7720191b927c9e5b2380dcee3ba700137c94b9daade4016c332d86dabeb8e5934e984d02918281ea4c38566f450342743 (by decide +kernel))) (s 169 (s 112 (k 5 8 12 0x1034d56b45958003f182a5c860c1eb98ad4761bc0a2ff2c15639d8c46e175adee5b5f9a8fab49be09499e7731b2a0524ea8b58cd21fca81cd9a96f4d1205c56e4d0ad16001321da242fdcc30599b33526677b9b545acd7ab7e665b4488d76655c152fd4152819290c66e9d488b5cddb9ab50949983361e1ed12a40a940fd4867b54bd5eb40f8d87acd12a5078ad09de58ff9f19295e43048fe5d477af86f458afe587576394b9253758051af3 (by decide +kernel)) (s 118 (s 57 (k 5 6 9 0x13b48b014aa4dd38f3425186d22f83f4c102fd4096b4261fa8118d364f76da4c6e79f61468c0703 (by decide +kernel)) (s 50 (k 5 6 10 0xd606c0dea7035a9932a37c9f2dd719e7a8d4cf781b6db1ccb3fe60a8c8dc93e4f9e6b03c6dcc530c8004d96e3013e5ea458b5da9b73da3bf86efcd0b0606c3 (by decide +kernel)) (k 5 7 11 0xabfdf06a53a1b51f1daa44cfcbdca91d5d9cd7f3db9ca8143009c0d55a4dd2ba97970372681796b5d0d267de09f2d0b8581b0c6682a5a1650d6a99ad21ff27974b861b3d4dc67e60e0dc628f23724fd3fde1786f970cf525796dfee3cd0947eaa781b7329a439f90c8004e93e5e164e6ce46c8863f3352daa1cbeb81796b596d7ee85c061bd3 (by decide +kernel)))) (k 5 8 13 0x295f0779ac0b69f3938cd03e067435b85f28fcf3527c0e603a4b71391dc86b73cbf1a850186f4c165a7b7299176d8a4e46094261e25403c4680e0684ff3f917db9517f1a84c73e5d3938a80c14e9af3b182d27e8ba9027eb4a56509d7a707b8285830375ebfcec0a3774dd6d93ce481c7f62a078051bf2d96c9d4a182cfd29407cbfda5b6efc26b798d1e684f4ccb7a4a306df6609210279bf109956a3 (by decide +kernel)))) (s 73 (k 5 7 14 0x396c0e4de6e3f3de0bc97967c7561d8d26ad79e1bd658f0c02ec6aac9ec6b0ff9cce14ed395f39280e19bd306e379f453b7c6e455c6609f3c58b5830dd0b04ea4070332de207c56269c09d406ecd09d0c97cac11c26d1e8b63259ee94b1b45f9703bc1adc2da0f1eecc77a1c5a3673cd8683 (by decide +kernel)) (s 61 (k 5 7 10 0x154f6c1c0f7501e2f4c1425e78aaa375275c71aa422e0cf4909d8c19e3aad1572a07f4af7d3a160c0ca36a30482709c1cd58bf9c948655bae9c09c98ad1efef2cac69c36a1178a4c0683 (by decide +kernel)) (s 37 (k 5 7 11 0x5a41adfd9f0cf131b6020b185623fe9a8735a5dc0f63a48f219f93a4a1c3b85f890ee17db3ddaa7e53e9a870ef7b74696132e6a4c145bf96a70bcb399da423f55fe56ef3eb7b0bcceaba9a874e68a82677e4de98671a3a25b369b41856190c813f277b7990396a5548040e8ea4ccb63b6bbbb2c867a1cd194b20260eed52f321dd12a74044e36a2a33d1bb3fca37160654bca6a4f73d405a5a13 (by decide +kernel)) (k 5 7 12 0x1b6e95a54bb9a85d1bc951d072c05aacaf742d028cd988f508d904fdee4519b3da619427ae192af33809a241be6729e367d3a1684dd6e3a3fb8542caba2a73454133b367e35389428ee650b8ee2bdd4a37ecc143ed9a8f1a4d250b8065b65b491e31335a85a7ae00f337983bb914b4274335bd36d3e61bb0ab33f86683c1df93 (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p49 : Impossible (0x10020000800100280000000000000000000000, 0x2000832222ca002000000000000000000000) :=
  (s 64 (k 5 8 13 0xd8ae536e7b486d62a05e570f1d43296decc5663dcedea3f1dd7cb5796db1f6569490df6bb573c8bf2d23ed7b9238160b657c76972e2b31aa4cef5e24a4341929b7dbd8ba91d32acd7e8041981dc315c3791afda6d980367b99d4433f19d1c9aa66be9d55498ab94af9f6f3a61ceb6e175006b9f0c1fd4c39aa91d543bb97f5f25269d087a30fee2f4fd599c331e6b99da045591d0603 (by decide +kernel)) (s 57 (s 135 (k 5 5 7 0xa966e51ab80932f8b85cced1500ae1f1798c39e6400145313 (by decide +kernel)) (s 165 (k 5 7 11 0xd83b134e0360e03652618e16fffdc59ab47c8063020ca534fcb75f4c97abed30190dd40e936920724dcd32501ba719b5cc068f37a267cb34f3986d025ad87992bd8b92dffee36de536b903019d3 (by decide +kernel)) (k 5 8 13 0x12a75e57140b61e262b7ac431a3958bc56c8d3a3f306749ca7ca8dd96b3392fcf463cc06eb157bb09884b1798f4e8b84c78a02f1aee33466ff322f235488cf92fcf4603766d4c18035f85a9ba81ce98264681f99bad8d02f09a9b0c123ec6a5011ef85b538acb9ce548ea073a603406b510f076fc3d90ee6a900e0f33dbce9cced158ba28176b7381df4ea4a9a5dd195cc06c3ccf90122c130a036665349ba5088940e51f11a073a613c3ded7159b3 (by decide +kernel)))) (s 50 (k 5 7 13 0x6f2f8c0fe9dbdebb1a27b0917f9c1ae663e563e270be8d86ee5f8f948a1bf0dfe30d598150c976f53ddeca4bdc273d598150d5267e57640fe868a04f5b935ac13b7bde33667f85b51798f958f237c65b706b0d598150d0bc6c6f0d3d0cc1cd600592edf59a1b1e28070345abd5985eb7a17a85ae3681e0f5cfd5cbca67bc1e4807e3419ae9c962f31a2aa5070cccb (by decide +kernel)) (s 135 (k 5 6 9 0xc5dcf1eb770cc1b0c3299dd4d0cf9339bc5a532da2b04d81aa536678b995ac794740acdcf1c8680c0b326ca0ad194567b7ebad71dea860a0f0b (by decide +kernel)) (s 125 (k 5 6 8 0x2cba64c5bb5d8d324305f67abed64345e56a66b6b7b6ccc9f2cedeae15c1703badbb464a5a5780e9acde873cd87cb655080edce0a2b (by decide +kernel)) (s 75 (k 5 6 10 0x1d4eb8ae16291ce905ccec130d96c12fdd2bb321c2dd9f719589e9d38168381dfad0ccf331be33b8256b66784c3 (by decide +kernel)) (k 5 7 12 0x275c134b433b4acc06c321b07c578edf034e052b03f512ac701973e9a3374e073a72c0eed994d039d72661b68e1343b84dd180d866cf99b6d1e61735bffbf369a2aa4c7ca034666b4e681335b84f470bad1d0310c68c57efe0058a930c6b0e562b01bb391a6741d3789828dd99f9704adf14cb9e24df924dc163cd39e64360b062a6712d1f05deef1c2eb21df8fb6f1494cd9b53 (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p50 : Impossible (0x20000800100280000000000000000000000, 0x102000832222ca002000000000000000000000) :=
  (s 64 (s 162 (s 124 (k 5 6 11 0x14dee5225867d91ef966a2ff4f27d966639e2cb68e6dbf9385be5df864c53e760ccc94191946ee982c7acfa40b012322c73a742cc91f4e85e4c548be29ba60a05f17d923c87e663 (by decide +kernel)) (s 130 (k 5 8 11 0x143553cc6a12912b35565b28d9b3527db9794636e3c0243305b545b667653596917ff9d243bc9664f9691d1b87782c1a2f278a22fc98a64e0b0d226a5824781a090e07116ef36cb7ff55a64ed6076091736e290205723ba68981f832320058ed528af0b1cd648b72a842b4cb938e50843ba6d923832302d94cfb4a13e5b59b4df2996c898204e2be2d86b0d0666545d86830cae9f8db4f996bddf4dbaf155bb32ed5f8b69b14913ea36661d23ad210562b7a81667e04e19bf3 (by decide +kernel)) (k 5 6 10 0x276c9fb357e0f5b80323f28be2db74e2a4729fe5d206dd70ac369001c9c0b22d56f3d5bcd62f5b6b245dc974eb69178ae19c8deb17af3a763 (by decide +kernel)))) (s 112 (k 5 6 9 0x12c3036f9d862348657c2d5e6aa7f8dc98a80d569468da0401e21780c54775b2579a0755ad5cd9e3218f6cc6854a54bc40bc33adda4d0bc1027f4fab (by decide +kernel)) (k 5 7 12 0x28ada99197c5975e47e96385e024e05917882ab88bedcaf23c01d1305b1dcf82961dd3b5b75c8bfe7eb0115c8d12c7abe19f9bc873e48f30190ec65b54857de557c7d5c0d86e04f592900ee2a3cc060f9012e64ae4ea950e00cd99d3dac1c6f6d8abff4090c5556c8d802d0521946ee9f8d9382b0c8b2590e4166a3 (by decide +kernel)))) (s 139 (k 5 7 9 0x1ad5226dc1d8a5713f90e66f87b3660a4c8a351ef89ff89860f1ecddb92b78f99ddeef18a2e56eda9b2d8386d8e69b656f1733bb4f1e67423e69b49fea34cbee793311ba46ae4cce574b8bb67233503c13a701b0c369af5600e9953 (by decide +kernel)) (s 157 (k 5 6 9 0x4edb4d7314ee5ccd83b4d8d4ff244e01b5cb2a763c504bd7ebc7e27ff375ecb64355b75c102e47434b8a51598e53c79db2309acc29ba49dff9b0c13a743 (by decide +kernel)) (s 163 (k 5 7 10 0x1120a0b74ec302ece0b43686d28ddd311acdca30cd3db2df0762351bad713f66fc2ad46134ebe552ac702e87cb8b8a45ba26ab6e9a97af2de2f65b5043a1bc47e2ad65b5cdcb3219bba6cb4d82aab5cb46645b3502e4663 (by decide +kernel)) (k 5 8 12 0x6a9dc735436f7bb35c1a5ccd6a334ef33bc9a2daef2a41f8a7ae53b20262b56b36973027e6285cddaab629e514b45b7bfc52a6ecd19a93d5ba7dda5dceb113da2d697c4f56e25581f6705a0cf72ad463923c8800a0592cce8acc7c586d2599c4364e7ccc789805a03a1e33df14e68a8b6c60a63bddbb37e61b436a3305a05a279519e2e5ca3774d6681e75b759da07d5ec4619576707128ddd705a9496156a305cc873abceb10d4ae498385582405d3a1b33 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p51 : Impossible (0x20000810100200080000000000000000000, 0x822222c2082000000000000000000000) :=
  (s 92 (k 5 5 7 0x8be0482dc94c68930008d33500bb5f903c7d5a937491744f8e2b (by decide +kernel)) (s 78 (k 5 8 13 0x858a2db845270aa451b476392936cc6996deb0669b47fec5d4f35010cd099a805ac111b677a658a65b6cef55bb048e2482c19b2ad644c962f4481213355af4b3525667b9252dbe592e1317f4f48b6815c6e298241be90ed225ae244c1982729e90f6cb6a9026d619f976ac5c53add8ad86f05b9354c66b76e900c4e822a27c6f792c5641d03a936669355ba9317ae2bcb8531bd48668be78cf4eb58d870016855c68aec4c2ed61bc16c5873 (by decide +kernel)) (k 5 7 12 0xe9c2e4a2a03527e97ae152f3c578e6d963d617f1a2ad39395b5a3d331262cd768334246184ca69539178a4d15c8f5825f8bc22eabe38afcb85ea050c6f578660b74685689b53e655e3c6f6ad5de9ebd1fcb11bd5636192c0dd243449ea09ea785c861582d0a50e9b8dfa449f7a8de6c3c2ed61ba882d8b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p52 : Impossible (0x20000800110200080000000000000000000, 0x822322c2082000000000000000000000) :=
  (s 133 (k 5 6 11 0xab8b93f5b17e34ced2e5cb99539ae3f17be2fbcb912b227a91aa6f34c9126c98aed6b97122ae26ab31de4b3f034af86c963a528d3224e38aa4db01dc79e5ee4698d45603 (by decide +kernel)) (s 139 (k 5 7 11 0x95420084f3e72878d3751bc49b9abfd32cd2b74e13e198d31aa321c591a0ae868dfcb52be1dab6669af77487746750d7e953f0caf3495fd3066baf7a5a95c3ba10d3c2723adedb74db2c8a6c9148d657f276df12ca10d326e9c8e2985783de26125e59127c3166fb40f8b39057e65dc06d4e66c866f849365914eebd47486ccef878db32bccdb2c0654e2b (by decide +kernel)) (s 151 (k 5 7 11 0xf4f093c31f6b1e934a3e2c1a763052afb92694b6670972db15f97e9b27e6272305e55a5663844bd0e13273526fe933a80ad2b04cf15ad709064f14bccd52b1e76b15c5d538bfc2d521ff054cccee2b177c5dedb5a6f273e6a9b1f93b5b2c499e8556a9b1c53c9a0a39ffa716fcc6b (by decide +kernel)) (s 157 (k 5 8 12 0x2ac80581dcf7d78fc5f9131bf52c5f0c16828560f9e0b58b4278c52a467a4db09947c170b8b30e78957c4856858d30640d763bcfde02f7ea905a3df9a8e7e4ccc15e8c9ded6497366e2de2b9664fc58562b74bbcc53a45835fabd4e5690a2b55aa966f7bce578bb13eb9742695f0cc62a95e9dc95f49b7e48c5612474ae1d8d28c35ed50f726292ae47c5e2bde4f8b1634c278a87c9d83d6a3 (by decide +kernel)) (s 163 (k 5 7 14 0xc3458eb9475adc85d4f9ac1df937e5ad56097421374cccec93f8ad769d1490ec5fd97e79aa56ea35a97c5f1c56f0f4913832406630dbc2870f974cbf364b259374ca37e93195716a3918adfae00ba942763912b3182af05695e34d466b2719bc16bd50b61d0deb05aa31402ab1e96fd7c109f96937520df8fda073c7cb95742c699ac9d80d763 (by decide +kernel)) (k 5 7 13 0x75904369b82d9a68963ed4062c7833649f7f4926f163c19dd3bed820e17427e7d2d90c5e8ca373b64e2cf5249dd0c58ad43c6995763b4ba6d3c5fd6ca55a79669b92d9a48ee9aa47ba4ddef8a4afeb226a90ae03655eff94ac682b31c25558e24c7ebe2d9375e4eabe4c7b0c2b0143 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p53 : Impossible (0x20000800100200080000000000000000000, 0x822322d2082000000000000000000000) :=
  (s 118 (s 133 (k 5 5 8 0x5b5eff3c2b0c10599b2ab706c3633599b0c4834f268d2c371df2e592e2d5694618906b (by decide +kernel)) (s 139 (k 5 6 10 0xd67685ee5345e61b42f5a421a76bc0d51996daac6e34cd72b1ac2685ea2ceab5f2843574c2f5123859aee486e13406e5b0c14150b051ac2f64f0d92e5893 (by decide +kernel)) (s 151 (k 5 6 10 0x1a9b55af53578d7891ef34bce917e99e58d18cd68d31751f9db2349a16d16ec5d2d1a16d62d6b2dabdc79c28b7a9a8cca318d7232da6326d96555e0a0b4cfc37e635893 (by decide +kernel)) (s 163 (k 5 7 11 0x7aaf1d53284c52bcfcb14c01a7cb071ac17542bfddb764f0e16f014db7e03bb14db7251ae1a13c1df93c57233952f094afa4d6207964b071af89da4cf34bc754ca13dca12f3f2ca6f9e071a6ab532e5f9f52e4a5c81af8b7cf8d1a031f3c5c9db6f13d7e3950522f95764857bcfc052cc70c759adcbc5cf01b33 (by decide +kernel)) (k 5 8 13 0x266fdecb69bcf3cb35abdd26d37f2deb65d4b93df79bb54a4b3cf73c97cf7ae99a97a9f382d9e05373c49b24ce55d933582da4f92b94f362b2df2b43509ea6c97cad4235a53c4953164cc2b959a84e9e6819f9e12c9526159174cf34e585391a4d43fabbf18f0be1990d06e2dfcf900b8ddf3e5bd7ab788142bb1aaaae332dbe7727af2d6b25a75f2a65f396d91e339516f2ae5caf28e6debf2ed5a90dec685f2f9f606b61e2e7ea7c703 (by decide +kernel)))))) (s 94 (s 120 (k 5 7 13 0x50bc07a7eff0630523d47cb536d1316f732a7a90e2d0570c19a0a54e1924c142f005cf1bae7987dc847c65cfe124cb8630573e08d682c932e116a3f66ab6180a5cd56bb7866d72b54886b5701a54ddbbaa9724cb86311b940b45f52de84a3326092743ba970ae1943772c316a74cd530cf6bc59cdd6e2f92f2315eb3188d51bf3 (by decide +kernel)) (k 5 7 12 0xb6b9e290aeea64f08c623736f1616a354f2d3304b9f2a924302a70c22f1541aade0b96c3e58acd5526750b5b978f73c735a84e5a4d03c5643c504cf1591ee6b9665bdc82e5b1f962b95dbfc63b6a329704abd8d866e5c67cb8351b8ac8684fcb44927d1275b7573d0be8d86e17058d52c3f1f68f782d46c5e66cfd2ca80ebcb036b31a44ca51ad6a9aaf0dc15890cb3856858d3 (by decide +kernel))) (s 124 (s 133 (k 5 5 6 0x16d1af1952e5b5cb218a46b8d30c46c3c3259546e6372d2b (by decide +kernel)) (s 139 (k 5 7 11 0x7299f53cb70a69c0e380f96e9dcac3ac4bae671501af3fc81d690869ded8614073cc7ba673e635c8e558bc9c520361a664e0a0a7df43e5c885af359bc243f3bedf2fa667e7c91fb305a0b2433774c1fa60ab7828d6fc421a664d2b (by decide +kernel)) (s 151 (k 5 6 8 0x4db4dc69e40ac588d7ef39d0085735a560a2be582f5ec5a50f3850391c14aff3e34499d36fde3b4c68567cd2b449801c8c6b (by decide +kernel)) (s 157 (k 5 7 12 0x192c917ddd7813914ce509c5326f7b509c304a3fc58d3f58a7ab1788f2072b2c530563b160b93d70c4b7ece162bc026f8b16c350f84a9f03e1946f13a1c9358336482b0d4f7c8a60393e2c158ec5f2d608dcb234e4f03ab8749b9dbd509819678e03aa65961cdc1e3f081590de3f1f35bf3 (by decide +kernel)) (k 5 7 10 0x64f17162ed14bf24e35b27ef93a56632c8f156e9d0bac88deac4680c6b051e2172a3714c9f2b1ac33774cb28dc52e4cb325ab46b01fd3d4f28d703755e5ff6db8a6060efc9ead64946c0fc58cd11fa106f28fced62e75bc57af2df98d3 (by decide +kernel)))))) (k 5 6 9 0x1755e7960b3326d700fe5877421a6eb37be448031ac564e55f1e0289742dd37c43c7934dd347ba407e58275f050e6e9e3c59958d663 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p54 : Impossible (0x20000800100200002000000000000000000, 0x822222c2082080000000000000000000) :=
  (s 112 (s 133 (k 5 7 11 0x94855771b178935208d60248abae7377f567341bac17a15bf5e22b32dae62ff4e9ccb4260ddebcfcb74d9d4bba6eb257ac94b6dc6cb6c5325f3d89c564ba1ef8a62f0c32c69ae6c0d6cb4596745ae9c3d9779c997854e735a9345bcc21b8571dc3c9ccb988d72e5de6b8adab (by decide +kernel)) (s 139 (k 5 6 10 0x5cbe6b7e1780b1ae60681fbbcb2c0570b35b0ed6be6c6f9b3d6ec2f49ac77ce7763a93fac4986d12ec7fbe2b (by decide +kernel)) (s 157 (k 5 7 12 0x146d9fa6893bccb2ef7a1cfad0bcc849dfef8b74ae7882fb3bd40ed94c9abcab32afb3cd6c32676ae9cefa3ae1cdc2779302cece65d00349cc506b0beebcde9b76a3d73cc1baeaeebe4136868bd4d124ce0768b03f8024c2f057289ba689faeaf5c80c2b6ce17164d6c3e1a9c750ac59e97adab62ef307a54efcce12d4cbba258e2b5ab9ae2b (by decide +kernel)) (k 5 6 9 0x2141bac95a8f6df76a13dae539db37cc35cc568b3b39a80baf187c6f5933c4d9ee9f2d464f5cf385a86a37df01b3dab2e6c91a433054f9950d7cb306c735a93 (by decide +kernel))))) (s 100 (s 133 (k 5 6 9 0x246ee78f3670dd2f5e3677a2c997b9ed33749b3e1a160f1d8e9535ba53385f878a25c59b572a8425f1e2cb244e32c1abeba5655ac36e3fc7fe9922d0be19adf3da8546980e2b (by decide +kernel)) (s 139 (k 5 7 11 0xb6b242bf4cf382165929b35e4f5ee95991ae47f4ca6c975633df1929e48f82178f07ce28fea8f8d7239af09e21df402ff705a2d0b0563be52b9ac59b0d60bb5293299ba7236044df38352be1d6d43d8fe7a67bbb0b66106980e2b (by decide +kernel)) (s 151 (k 5 7 12 0xa5c5b3828afe861b9b982e1e0f9f63ee78a140b65f1e2cd1e28372e0cdb2e4b862b09d5e2a8a0fb469c7e8e95524fbae6937ab5ae724444b5ea32db27956be2b018f37cc9fd417be4178fc249735e4d35c262c6ac6b (by decide +kernel)) (s 157 (k 5 7 15 0x197a6e2ff368afd99973364d10d27ff1f27dda4c7acc9c26136207e8a02464cdf2b40b64359372e6c964d9e848f8f6ce13051ad02ce09857e999da9a3c0ef13d34b24cc37033e29bddb8550de3c2acbc5dba667eedd0f6a0a5d935a13e5aa714d0d8be18a50b8a4698d7f1d3990566634c6aabfcc9c0ea3c4a1f598157893872b237aa1b0db2a3eba64bb8561374d1e2cdab (by decide +kernel)) (k 5 7 10 0x64e7373c7b573670cb6b67e99cd9527dc325f1723dc8f1eb2cf1cce5922ea305a9c2f1d832e2dbed999bf871776ccd9a170a8e3cede05931caf1ea3918cd12e49f0540df23b1cd7d370f0fe64c53b229acb9bf1ef6cf723c2665356a799b385c2e2c9adab (by decide +kernel)))))) (s 118 (s 133 (k 5 6 11 0x12b2b0c16602db3b2de1d5e0b402b306c364accd875b61824c6983c765a99e3d56c30db0c126b9b02366f4c80f8674c6b (by decide +kernel)) (s 139 (k 5 7 11 0x1a9acd1799cdb5d3991ab336270c1a76bc140d61b404b7b5abec77fd2db74c2f5123618cd19aa4fef0521a858d0561b46fe189304141c50dfb735542734d79bac33cb95b270bc01cd42abf86359d3 (by decide +kernel)) (s 151 (k 5 8 14 0x234cbf6ab43c3266e6b7cb1a60be70531c37785e24c6b1c82bdeaa74e69aacd190d31cf01afa6ba61bb33b512f87b6676e3ef19b4d73856a2cdd263bedf24b3b0c81dd86e1e3fa6c302b00ccc6b18dd96e72cb5780651af2374b1f0cc2be02358f0bd6b9c8f3f5b3cb586635c27851e24b3c37665db55bc78c5f4d0bd687834f143bdac331ac636dcd93a925b0cf14077ce72c9e1cd6e9339a9d786665c93 (by decide +kernel)) (k 5 7 14 0x18a75f158f88d3d742c72393678bccca693fea8518a82be3dd42f63c59e8e16550b8735d562963c68eba895a17b0d1ae19948d89dac864dd7126636485ec9abec70d33794a6775ae2c5384f8f2b75b0d33c73a603 (by decide +kernel))))) (s 94 (s 133 (k 5 6 10 0x1cee573f44645f0cecb95956ae2a6cf936ff86765c247be67b50bf2f72d41536767a13179ca14331a689e230d0e196e66a24d9df3c6f3c342d2b (by decide +kernel)) (s 139 (k 5 7 11 0x148e4b98a5a982c33b51593dd395b399c8ff5aa6af2380cb6837cc2ad58bc30c21734d79de48e5b54103a7e58cdd3e2c8f14ca4ea189c3069838946360ed6a60b0cecb35a6def9baa97babefe377fb3055ca92fb78de6c4d13f66b5856ea59f722a43f78b779ed8acc370c42d2b (by decide +kernel)) (k 5 8 10 0x2da5b5798af96345daf9c746c37abaac15898ab12117803c2e55ebb1e2368b85ebcc1b3c79994165925f2c54ac8b789818e5e93362a69af715f2d53f7d8778695e163954e17841522754d325abd36e1087e5ce64bf562ad63c4ae0b31ce509d6c265973051ae946cd72f4650cc72c47ce6fcd996588602b2ca8d99d7fb8b058ec5daade85c3e67859670b81edbe6937d815ce47999416a3 (by decide +kernel)))) (k 5 8 12 0x2583cdfa9d3f9eef35bd5b1354bd1d3cec94e1171cf8c49c335db0a1dd13178f31a6991ac069b5d39dc89f50adf6c3c54930976512f9cc89f54d37515c2ddb80dbdcedecb1cdcc99e24c89996c56af3f2c948e24900b7b9d9ba71f187c16b224c6360aececb69364f5912644c6bb574ed78dd84aa9c2c94cf18fc1765b54e103bf56d598d93e73db7c7bd086a46b9209b7ead4f98df2331ea46883fb5e7866291a64b0c5274c06a3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p55 : Impossible (0x20000800100200000000000000000000000, 0x822222c2082082000000000000000000) :=
  (s 133 (s 61 (s 100 (k 5 6 9 0x1d503666bdca0dc8d7d18265868955ce2b64bd4d02c78af69bae2c50d6f91a7cc5ff5a0f4b54991f6c5fa5aa74f2cb9761fd72a7b668f6cd63ec7f659327c32ca8d0b (by decide +kernel)) (k 5 8 13 0x3a6d3e34cb0c68340f9e3407cf61a2d127a972e2464a738ae19aada34d32358b3418a4cb103fb7e4d90e72bc67c942325e7e5ca8e6eba0536280634dd267c4cd62340635c962362fb4f932af39a6769f388d3a10cd989f4d9cc8c95332fdcde60247da789c90a9a13041f21570699ee5b9c932d9b3bed83cc360305c88a9e335e60d8fcbb4866c634362634ed2edc5324ecbb57d1787214d5a42bedfa4526ccc9af34acab (by decide +kernel))) (s 55 (k 5 7 12 0xe960cbe311ac7120d366e4a35a8dc9b84d58a5daf054bc535f7db54d86cd407976952422353bcd76984cb83774e735278bb6add3359ddd244c6f85abb0d8b341c647b83014b8a91e3bd618f75e7e59ad86e6b406a91eea4666cba7f3b17258664a03f2c69aa6283de72a4c6bcdaa94390eda70a4d8ae35c37526d5c970a59fac5be28a9424d2debf4fdfb91ae036481f69de40e478f38ac0b (by decide +kernel)) (k 5 7 14 0x2da4dcf6cf314c371a6e91ac1ba8aa506e992dbb4e9479e7316683a1b69366298678b667fcce5b0ccf68a6198a5a94dcd8298677db9cf3267e6de198cd79f26af2163f2d526dd8b8a6198d3b4c90dbc3272d4a6e6c2543e19b2d9ed4a6e6c14c33bed99179a56558a7695373bfd6a2977235f56e8ae6d38ac06f98167cd1ed1a81a5f0c0b (by decide +kernel)))) (s 139 (s 61 (s 94 (k 5 7 13 0x149721d3d09a9ae6fba143a595329b75eaf6382c5e63e4c95511c732362e2b62f31b640734d798ae9f958ec4f9217e801f978e9e87b0d5ad1de4732395618a62b62634d56df7d25c877bcead6158a6499eda8fc97327e981087794ad703d9829932e76a1dd6946e1437db66e65d3165a16bcd2b (by decide +kernel)) (k 5 6 10 0x576ef961e8d48d4d757b2752c3c5126c4dd263841bbfcf61ae6b7e17fd0938a0da35f1adf85e24c16c562cd06c9a3a2a09ad9341000dd335c8bc291cd5d374e463598e4b (by decide +kernel))) (s 100 (k 5 6 9 0x3242fece3a7c530bc59be66f1e30d4db74d93f5d47a5fe457a1482ed8936d843badb1dcf8d9649530a1137ccf761c530ae475b4898e8ae00e56387cbaf27003ce2b (by decide +kernel)) (k 5 8 11 0xc42f0551aa55383bcbe315c4fcb1aec8978a1bc59a0cd69b00ec9f2051a21a3bfa1a0c1df9305a2e34891ab1828de64a305ac7a1b3345548f79a61b4698315c2f05b15c798d785c96a903f6418ac142be95203c1df93b4cedfa00bcc46b1e2bcbc4ef9f227bdaa938a4af89aad0a9af6b77c525785de62f865a5132754f5f63ba62bf5913d486d860d335a95a8cd680c57cf5cae7d9a5623446fb34bd6b1e056cccab (by decide +kernel)))) (k 5 8 12 0x108df08d06a11bc63765bc518fd1ec46e68a0a2b6e9c207518c742fb58af35d0c6b9db15e7206732e4bb5aa5ee82f3575a15435acd58b9832cabc5928a9ccdfb4e542b9caa589ebce469e8e17afb4ae6b5e242fb592df343a68e61ae62e6d0c49e9635816398a0552ccc69fad8af2c10bcc98b04c5e34638481f4e6decf85a21251cc3268a8e03bcbe6c9d21dd68d9e8c0b0ad92f5ed6fba919263667a5c0ec554683 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p56 : Impossible (0x200800980200000000000000000000000, 0x20082220242000000000000000000000000) :=
  (s 130 (k 5 7 13 0x18d8918701ac7c1b87b1acd4a6d4d30e13723f2c92e44f2ff29588d54cbeaac7c1a5397a3e544dbced9a667cb0ad79c6d463f3060aedf4565cbb6ed5cc68567dd2b5278ab7da9ef2c1db0c5e733566dd3159a4a5879694f53cc2ee1414f6b07ab67beadb1c81aeeb51be7d489374f9f3dc4649f2966b359294c932c24e8c29d8e4b (by decide +kernel)) (s 133 (k 5 5 8 0x1db618ff92eec78d225555f568b3762564248eb496ecb70fe392d8313 (by decide +kernel)) (s 136 (k 5 6 9 0xb3756d1e83669e0e54bbca42b62c6ac6d1f87d3924afeaeab2cee25cf9325b13bcf979d57c86929fcdfbc9b92f652ddcc7617c1324c9f22d76c5c33 (by decide +kernel)) (k 5 7 12 0x42588635183e8d5612c7126c4f13a79e19a27ded444b0fb8b3f5b2c10a5d1b86d16624d2bf2d36eade263b6ab89d99acd9a6d92eec58d18d74e5e491a293d1aaf5755be48ea5ed6cb24b62619909445b8c5c337ca97b5f6e7df2b11a0a215b9d6eb33348e45949a33eaff22dfdbcb0c6a97919edcbcf6e5fa385ad5d4988e06e36869b04f958a94d23a333da2df06f61fa1a151c3e62cd498934ae8b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p57 : Impossible (0x200810180200000000000000000000000, 0x20082220a42000000000000000000000000) :=
  (s 147 (k 5 8 12 0xc512e9a3d56c44501e0c86897166c782ac2498c9ba52c68985766d4e794a260bea70c1ec551b751db87948573df5712e6eb834a62db44b1f61d9c2fd7a35270a37a240ec931c93948d1cf84d531caf56a4e12ef6b608c9c96490bc36b1e65b4a1264bc2a4d6b61dd7998af7de1c1caa933698ebee1b74f83e674cdf2f995e66f4ca6a3792b666cd73c5f326784377a9e276bb450266615d93 (by decide +kernel)) (s 157 (k 5 7 11 0xdb51b15bb51bc5e79a30bb50a0cd861b44e64a582df3e48b5623b7cab1859d182c19e6ecd99ed3259f0a0de1769c2bf361ca81eced5ca49377d5659d627d7caba6b9816236a7096195c9243f9cbf39e6b9c020d9a2f565792d9a8358b478a080ac6c311dded464bd668f5764a0d62ec30ef6b57c4c2b4489eab83d78929729a225ea9c164946f3b54580eae02b35cc96e3 (by decide +kernel)) (s 167 (k 5 8 14 0x6ab13522729c1ee962f9901db795b3d00ad49c912a2d8c6bb508dd3dd316c38511b241788dd3dd30d8bb571cab57bcc4688db7ce3d552e17daa9761b16235ab0e6d372ba916b859ae236482f60c582672c585ee339a2c0a1adb20a9311ae36af5992f32890788d71b646becf530be73079934509a75bda05f07ed31fd90bc6b6183078268e23406c5b57c4d725b6c9ccfe955bb04a73901ac394ca6c6d5b160c30c96dcb6992a965c28d7da2918705833 (by decide +kernel)) (s 47 (k 5 7 10 0x11b4dc14ae6cc1867736ef7cd93b2c9bba6aba9093d97198c460a978531b568b67a4ffd7649ba536261ea89c544f436c6d5b04ae4344e7ce524de954996d26ff7a5186c5c2dd3e6c9992cfd5e3f549b9b311d4d04f9e6cd8705c13 (by decide +kernel)) (k 5 8 15 0x44eaa260817b565382e544f6431d6d6a3ee8b1725d6decf37dad86d90bd8ffcb56035158f46c7e4f068828f93c1b8f79e6d3ef872526677be4af56c5e26e8438c934789d89ab0e77b5ce3b70f25f2843b69ba7ba31dad753666b1eeff2ee306899a6d73e3658b0ac6b69a673ee89aa45ce354580d3e69cc92d370f4cf138e1e69b67ab8d78b168d000d58575351f26890ef0ee382f89d17 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p58 : Impossible (0x200800180200000000000000000000000, 0x20082230a42000000000000000000000000) :=
  (s 122 (s 118 (k 5 7 10 0xe4e9ffbef35548c16b95fee4352bb9f8be5c3e9c9699d49ef3d4d8d965566002d6acf9205aaac3a7f311a0369b3dec3b25ec3a2cf868b9c69ec25aa4e6bb9d574588d71fde6f6db44d5eaea5e6a8f6e75588d94f0c07e3 (by decide +kernel)) (s 130 (k 5 6 8 0x39441f7dad5e53e7b48b91f7dae2744e86a977095d13e7cacb44ee3a260ce7691ed7e2b6bf526e4236c9853 (by decide +kernel)) (s 133 (k 5 5 8 0x29419cb06af6724f1223439fb7a5e27890665cc0892e38945c18b358e6ddc61623 (by decide +kernel)) (s 142 (s 92 (k 5 5 9 0x1aaedd1354d901e0d1289cae6aafd532f25df997cd2572324c973201593 (by decide +kernel)) (k 5 8 12 0x474e592c9645b761b2c9f32c8d31db5973d568a5624c59a297802af5714f9ece680b4cb640f83e4dcd7e0170d46857fee136ab9188d11a89567558108dc60944c8c87a7ccbd482325ef5ea4b2695a6d0a587f66dd344c8cb351faacbfa846d5ef3c492db7db9c87b25e588d6af8fb35b6bf149c912d9ae4789f6292af6c8162304f9e3b52bb261cc92d4d3852204e34549dad6e6125e0239e2d4a6ac8ec865f578f21f9a6d21d57ed046acc46bf7029ad6b (by decide +kernel))) (k 5 5 8 0x133e74e14d7e05e273e60921a273e60ccb3c7bcad77159e1799abc8fc7b2053 (by decide +kernel)))))) (s 92 (s 147 (k 5 7 13 0x9adb83c6d90c57fef837ef99aee2c0dacdf07cce99f2bf01b820c8c58d976f75df36cdf7b5fa2ed1e9d4de1a283722fd321b3ab3d678371e264fae38d5a2d5de7ade1b5fd87eaad9e4d69baced97cf6986d06e35dc3f39ada6887f56e3f6bb33bf1a681741a681fe4d149375963e8f51b8585a1e1789700c960b34a2b3b4d31f57b4c2b (by decide +kernel)) (s 157 (k 5 7 12 0x11314a6f8b339aff27879cccdc1ae789e20cdf9a290ec22e72bea07bbb0eab3ae68623b31a2c050125f57130acc6a270f9449caf6bbda08ecc967ca65329e27d4c172fea4488ec99857c1c78972b3d1d2680e6b (by decide +kernel)) (s 167 (k 5 7 12 0x6ac97448176bb3529821795752817df6c93675b57af01b4ec7b49973d0d7275febd7203b5e6f44060f24d8275b4480da763dae573f661be203bae87c4c87a01fb98d3ad828b344817f35f94a94e958bb1ed267dbd72e9fbb8a1833 (by decide +kernel)) (s 47 (k 5 7 11 0xc6b57bbdc18decb1daa199cd9adc7d65b5fb94db2c9bb2d82e1b55174bd7f83009a3cc580190ea6a2b1df998d3ee64b3d9687765bf5f0dc704d96f64f999fb2c7d0d170f0de1335b8fae97575723625bd57e4135cb8aedd1609a3d96d8cc6dde6321d13 (by decide +kernel)) (s 177 (k 5 8 14 0xbf931b2df3d8a1a8dbee9364f24dd464cb8bef80eb699b571ed3fad14098f75b57df6d158f3ada8d02d9b43a8d8367a0d340bda745eaf5faa0386c5d64305258e41e593e66384d0c1dac67be2e4acbc0766cfd598e87d7d9a524dae6a36eb706926f54eb7b4ec87745b7cfb3e4c1249bc4ed3c8d896da682d3e41704d16e2c175dbfc997a9b0783d4da6c130ad33c39e745c299f1b3a77a5b05f5625d8251fb40321f13 (by decide +kernel)) (k 5 6 9 0xb6709b07ae42f3e663ecddf4385c0325b4deafeb9cb9f1335cf7e3b534d45bac2ba2e105a9decbb47d27e0beaf561bac0643 (by decide +kernel))))))) (s 72 (s 132 (k 5 7 11 0xb6dde4a5586decc331aea33bbdc689c7fa75b446be8cc0bab71b77a24eb6b946604035cd5783c1967852655d168911a5589e6695e04c31db4781357b5fe797f3c4e89e2b99af04f96898330a22decf17a274a07a4fc7019f8d024efe363985396663 (by decide +kernel)) (s 142 (s 147 (k 5 6 10 0x62ae4c6897eeb4d5619274b61304d32cccb9cad32699e035df25dddbcf73638df9c325e680b91dadaac07ac9d6460108d01ff3acd5743 (by decide +kernel)) (s 157 (k 5 7 12 0x146690fda8dbde78fc188c9288577b5c7c4c669b7a5006ddc60cd12ce5f2cf549bcf762e39a0d3da274ad140b44d57c4e9782b9eab21da2aaa5761b6a5cd1c0705ae4eb4d74522fe562b64e8a57d5ab39a (by decide +kernel)) (s 167 (k 5 7 11 0x5cd19b090bdc74369a97d0b54be86a957c2f16dd86da80016234c7fc417f045020bf838c1217a56236f6b1e5dc1215b8dabd66836b74f15bc17e0b90bf838c1217a57d9a256e63dabe27c358f3259faac7f0c26b1ed5833 (by decide +kernel)) (s 47 (k 5 7 10 0xd37b207e1fe487547d8847f9a8f8d189ab21b49f21b799a7dce67836b771eaf4a67ca5524110d566c5eade5299f0c9c13c524b57d97389ec809ebc4ee7e4dd791b12de2a573e412304cb559b1704ff3dde0fd56bd29f64fb993aedd13 (by decide +kernel)) (k 5 7 12 0x51ab932fbade3b8d2914b827e0add8b9e68cb7d9a604f3cc4689d8b4e7436a3f55aa8b6abe95f33b5caf34e744804ae79b14174a01ce03517190ed72e0c77d96beaf6218fd670f61c1394a015956e73b4c93aa64da9e6b3539dadab8f54470590ed72e0c77399a9eefcf89d13 (by decide +kernel)))))) (k 5 6 11 0xb9327939c17eb4a52cb3d556f9de671f3adb2de43133388d618505cb597a68c02a5a03fef4b42f59af4fee8c7198d59e20400bb88dba0adc31743 (by decide +kernel)))) (k 5 8 14 0xdb7ce09126082c5de77e85b70846e9b26598ef84c5b2dfaf35d3385f0eeb7090dbc3bac19aed93adaaf8d33a360b5ca3bdc735b6c9f15233eaee986d2bceb52de78f05c96a33b6d964abeadf209b6df109307c7dce8b74a644b81689d4a518bc70cd55f305fabaae1203b1a26af6209c954b967ab6183e11eadabdadb6d92d4fba36405a4a7cf89d13d489d834dd3a9209cad97a260cc290592496f968d170a38ec663 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p59 : Impossible (0x200810100280000000000000000000000, 0x200822202c2000000000000000000000000) :=
  (s 138 (s 151 (k 5 6 10 0x65abcc22e1dc66db2646da6d76ed44fc3ba5c73cf89d17f5b579cd318b7ecb0b751365b39a6716fa24aacb791b12d8a89fe5eaaab53620bc4ffcfe58baadd2e731c13067094eea495ea2ae1a18f3 (by decide +kernel)) (s 163 (k 5 6 9 0x32d3e225efdeed789679c3b8e2f44d76d6f598a7e0f11dff5ed58f324fa4cb66dd76ca5999dd26d0f07a39572ee342e969ad27fa119c4b95f2ccb (by decide +kernel)) (k 5 7 12 0x196a9fe788d09b5dfab09aa5d16d9d56afe7ab3ddcb8928b31dad14e73120da17b2f1ffc92d1b6d52ef4e3f2c46c8daeeedfabaa1ccf752e8b8dbc4cbc4cb65ba2aad96a9763bc917c734ce68e919abcdb2fde6841d314c66973c189679820371e356636a788cd35bd4e4987a5ebf2de6d17abd7a7744c5712eaf52b1b33 (by decide +kernel)))) (s 75 (s 151 (k 5 7 10 0x1e7c9e6f0da20f2ab3e6e9a0c5aab973083449cad577a13e8763b1b0c101b8f0f99ad52ee931f0d1e43302a2cf3a36af35b0ccc37c4e358016c5dd304b13cd31aa05d8d39fa55b94d33f570ca64b94f5624feb (by decide +kernel)) (k 5 7 13 0x116c27ab98a3d16c130676366732d2d31a7342e126b54bc930f2d96cbe27d8f9698e527de080de66c2cce3e453520f365f3db345d842eb761b6cbf6714ccee94cfd4607ce16c6f96c5dd30db45c3419c24a6c57c1f171e67933c906d7ad0b4e6d4d26b93d68624f3db68f14bba6849745e289abdebb1b33f4baf555159ca589ab47cf3b063a1ac7aed9ef5b9396361ca6f7ee9bbe810ee1361b92f0b (by decide +kernel))) (s 68 (k 5 5 7 0x73426f9124c784ef2558a538b7d5fab0544ace121b93 (by decide +kernel)) (s 152 (s 61 (k 5 5 7 0x38d85c26fcd3cab9e5599a16e995666659cd39b836c9b77e6735c6c2709bf049e8f0b (by decide +kernel)) (k 5 8 12 0x6d74ea654dbc13f27059cd55bafff3ab39abb64ba6d0e7d589310d898746134cfc1f93a2c928962cdbc2f655989661d24d53719e4122464f86b082e19bd349aac123a897ae69b5fb8f3abde70c3e4dd24dcaa54436134c905e4e8b74c974b8d96cf249866ccc76c2a5fe5fb8b219d17397ee65f6a92eb767986e5b5fbeaa1e7932f06891e664d1227a247ba96494a38f0b45b389f05bd37524fb64cf54faf45864b0db4449feac49d73f99adebf69e73 (by decide +kernel))) (k 5 7 12 0x4eda640f5fef0c96d9a2da9ccd527185c16ae6d6aea587b81cf93c1916dc6e1dc06db5ddcdbbf0fd7c5399ccccc683732ebdc81b6cf29318935e61b436f73f4d56b7baf5655ccdaa42a4c27a77e364e6ddf8745d197349a40abc2d7387e5ad5e49eb47ec31a55a16cba74db873199623612b5bf214b8a55bfd4a9384a7859e492a5b2e1dc685ca6a3fe47cd39969cf8b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p60 : Impossible (0x200c00100280000000000000000000000, 0x200822302c2000000000000000000000000) :=
  (s 122 (k 5 8 12 0x4aa6dd3c9309ba7caf1263e4c9759c55955e9c08c564978f55e9cc01196fcb01b25d36ea58fa932de8eabbcda7f8badfec92adbe7b0c0b62c26c9709a29bddc932fc4b0eabd3dcdc5c4a179592c9792d4bc4fdee4a5ebb598f069b6af53ce698db2c38f5dc0b6acf6d654924eb365bacf7325e15ddc839c25dbf2c774671289c254b92f416c73a260cde6e5fca63c2d6bdcc9739bab60990ff735cb0de567931a16e3 (by decide +kernel)) (s 87 (k 5 7 15 0xc1be7f2d31eade2ec4e2ce27cce0bdb3dc6165bc6d4d97cf84d8d99c2d6e56fe713fd78664f136e07d6426e8d89e984d09be5b1196f1bce8c26a968b64bdab0cc783c57209ac5b9d1c7f53366e3c2e1c256fe0cbbe5824b6b0ec8c5c2e270b09b2401b33fb2789aaf46036cb98e19832db59d043b652cdb8feb05bebe356febedd59abab04c8767b6afc552ec363ccae4a8b (by decide +kernel)) (k 5 7 10 0x153549abaaa4fd9827cf82c16ab3d5cbf14c6e73ec857c4e8988d2dad7a97f67a92ef05cab8abe19aa05c13c8edae5ee78265b55b825cf95d76e89833ada61a394a07c16acc2e66c325ec82596db196d616462c76d97aad3dab1c06d9331dad66f0cf06e34cf0c3db0c16604d5924b6e77ec857f5d6589b383b56afc7458f3 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p61 : Impossible (0x600800100280000000000000000000000, 0x200826302c2000000000000000000000000) :=
  (s 107 (s 120 (k 5 5 9 0x16b7fe52c53cfbbaa9773cfb8ad1ea49cda9ca4527ccc9ae78fc4f95172952f0b (by decide +kernel)) (s 71 (k 5 7 10 0xed16e41e972c5de876d87c5989679cc89ec5255f960352bf9c972368b6e824b2d80df392e46d96cb6259277cf2c257afcb9260351b957ae9d09c9b2d8057cd3f54afe956625fa519e591305b2922fab089daf7c62b456c73f134c9463fb780df3f1312fab (by decide +kernel)) (k 5 7 11 0x2698d5216d42c8b84d167eccf6d97d89f2f2e56cc3ea495b24126f5a2df1f47b72f2a9391385b4ff562a8b6c6a495d9659b1056bde65be5922ac91cf227f3da16625af36cf9f9723493c48cf6d3e2c367ca8cecb7b973f2349725554639765b25864f77a22665b2593e9b89665cfdac86b9f918976f36e8cb2dc93f52bdcf226bcfcb (by decide +kernel)))) (s 87 (s 133 (k 5 6 10 0x3d5b6907a367390253f1367e5ee4dbd8d7a52d2b05a2b33bb1b2c5aef261fb2fbd66c0d4b12c26d66cbe33487f24debfa85ef724fb9e7eae5e59aafdea7bd6e3 (by decide +kernel)) (s 157 (k 5 7 11 0x66d0ee41f27d9417b89cd8e552f573bfde494a6171e056cae5bd3fe62a1f82948b32b6584db2ce5f073cfd64bf9e13589d4e15866ce171c60bd9616dd86f08b9f3e0b84db2d90d29f168b7d67b9b087fea3cfeba2e56c6857978924b (by decide +kernel)) (k 5 8 12 0x70d0bdc2948dd4cb7c2eb5ce40f52d39fae06c81fe5ccef56087c19b8394b6094f96dd715b678cd5afc765d2227324a54ed4e74b7cbc74594dd004d9e5be569b5e7b96cda6db3ab42b45b47e8f89e0d2887eb2dd3b964b32cdcbba40da990f4839c0a727b643d2d739f4917badbd3462b5cf0a6ddf9dd7f55e9fa70ee79c817b4ecb7c5c2f9d544ffaec6c0ff9d644959127d64204973b6412b57707dfa992bb76aee09f745993 (by decide +kernel)))) (s 122 (k 5 7 12 0x65ae7a2bae8b753fdf4ed4cf3b5cb394dd765bf96a7b52ce89a270e0b581b34a4b7c2db6d15d709b2932dd27fcf71abc5e8984d32ff9e0b7060b6e8e3c2e79873e52cd5f44ac22dca69360341297d1fc4e89826c3f47a97dee585cf745ad5f6916b57dae2f44d16cab53dafcb57daa260cf522ac3dac2e59ad65905b64c9b80d6aa2ba649c7467cd4d29061e17cb876adae598f3 (by decide +kernel)) (s 77 (s 132 (k 5 7 12 0x1a5b4c9a2dfab5f1c16a37ef11abdd28b9b64c752d17a5a2e63b82d669663bb0a27858570a7932412f36a86783be56ae6431a3b42f72c2d19a8db3f9f2582d7a0be19a94a6a31dd2e164afce0b1da6cdaed376a3b5cb94c1f45ed70bfcd1799d07ced0bf0b9a6d930d99fac4ba1b87ccef2f06b351bd14a70bdca373e51417cbb5a57ab42ff0d5f13 (by decide +kernel)) (k 5 7 12 0x52ff0b6925ab8996d223f34664992d97a98ba92254ffe7735c6f56c076e1c89a24a82bc5c6896c56fb7aadcb46679f292f0bfcd2d8c12cbe369bd5637a7f9e5b1a3324c9705964b244e76b967b54bd689795965ababc1b9dc3855ed65b7c11176d561e15b4d71a45c56cd359be5e0c12179112bd5a17f86af89b4df3e6d7e6892f64ce6592262ce8b (by decide +kernel))) (s 72 (k 5 8 12 0x54d32fb845a9584dfbfc41609fa966599196ddaccf871ead97fefd5227d90afc713a260b7c4b0a6957ea3f5523066490be427015ebd47eaaf3052cb2deabb72a72113bc85fd5fd7858ed7639df6cf70bd2b2583dabd5f3b90adb1ad5c931482c2b72e2744f46b500681197826f3689927cf84ed5cf44566aa49709ddc87b60955826ab54ca0bdca89bd3967b34eb2f1eb067d91efbd25bacd7a4e7d97a55967f5acd2bdcee5e1643 (by decide +kernel)) (k 5 7 10 0x12b5c0a9c8538ed60f6af560f0bce6f65c645f542be2744c06d2db059fa8ef97059cdb55e75932f04f4e36a82729da3c84d71c1744c19f676f3cedf4b69ba738509ae7b2db0faf8b05b3dd2844d12cb5c689cab3b930af0b (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p62 : Impossible (0x200800100280000000000000000000000, 0x204826302c2000000000000000000000000) :=
  (s 133 (s 96 (k 5 6 10 0x164b397ff341a959782d957bccb0da4396779621d3c66b54bb08195639f3fd6c6e4f56d3f33897fbc0d974e65893 (by decide +kernel)) (s 138 (k 5 6 10 0x1c909aa79d7a2d132a24dd3279e7c9eb3a665f67cfb4ed8c52e355b4ed8fab5511ab40dd09c6abd5d57895ec4c862364aababb0d3faa1f1dd48e36ce255f5703 (by decide +kernel)) (s 152 (k 5 7 13 0x25251b0f949d6cca5244f539902c4f719996e2ceaf5b644afd9eaa5ea51cf369645b833c48f3526d34e6e1fd791392f72c79b761c0e172f4aecd511c72f5cb314c774be8b4496639b6d527032af55956f02dd52b1ce7375d58155baa56ea6dc4be2d94b2fdd572b43cca05d6e539c0e21fb4cb274c89b93 (by decide +kernel)) (k 5 7 10 0x5506f835cf85c1cc6e836ee10b91a25ea989a732dd7afd5ea83896aab4d552ec20755a25c8959133da8425e8f3cf9f450311a27a941ef2b447800cf548f030b6cbd217c5aad5e472c8f72a72517a96232ffab0c1a540c89a73 (by decide +kernel))))) (s 136 (s 107 (k 5 7 10 0x96cb3a72f92ee61b53ba244f7a616c596d3216df6e5b59b99239f73f4a9e2364a199136ca93ab5e7ea9dc66bf04b2da2798d4a783bd4d6f7bb9104b44896cdf2d29f9315bd7e5492279225bd6ccfb6caa1689f3f17e227d89e6352999344a9e7952c1da24154b27de1783 (by decide +kernel)) (s 87 (k 5 6 10 0x2cd4eef37c2d04b74d172924fab087090513feba220ccfd2f786d13c49b65e849f5ba68b2064d975bb9d0685fc3154fc3b8bddbb309bdcd94af7211304b0f0b (by decide +kernel)) (k 5 7 11 0x74b16ae5faaf5c300956abaf863112e1f2bb2f5b8f89d13d1ad5cf3f4cce0f84daaf382759f3c1ecae7ecb9cab5e557098660544c19bcdc699cd7564a638c3ababc0b0b553a12ead6be39d65af527ab72a13d5c97233cecd13cc9aedc2c49a2d11a2cd685b56934dd355ed64bc182618c588d93b57458ff58b32d5f5e5b566c1e8cb4faf7c15595624218f3 (by decide +kernel)))) (k 5 6 10 0x1b91e1adaa6837af15726ace951b8938e595add2442c95e240ac79e243b82d6665946689127f9b50e6e955e261ca268912ee9a260ccb23cfd9c0f2b14c25a8c7775ca6cd7626ac2fca4b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p63 : Impossible (0x200800100202000000000000000000000, 0x200822202c2080000000000000000000000) :=
  (s 112 (s 116 (k 5 7 11 0x9249c3cdba270ef4c4b7ca92cb6a85c93943c4fd24e7e91af5cfaf8b7c89f5798b3ef2d5b9722779f4d0e16afa0fb4c6ccd55cbd5e620b0ae1227a52bb8cdb50e6b47b42af3e7d86ac19daf1e1394f5a42c6980d6da2bbb5faf81e9f66080dcd9f5779aa5a8b3b50efea0cd0869f67683b8d3ab727e3 (by decide +kernel)) (s 86 (k 5 6 10 0x1b689f67e9438722e897b2ed3c5a73f4c2b320949f64c6e992d12e474a93ec98e4ae9d6d82ec98dd325a730ae5342491648cb735cc6a31688e6379b2456e4b6d4291cf6949f5603 (by decide +kernel)) (s 81 (k 5 8 13 0x344f4a1e47685705830780d01b65896d56301af97e596140b44928d5be546c972261505d6dfbd28c5c1306e035f3a2c69b7daff6be4b68e7e4844e0f06664e575bba77bfa78bb3be4dbed60cc4bb2e5365d13ec70ad5d99fad9caf7a8d8edb00ce0b0ae13eb4359bd1ec5d0c9656af52727637cf9c0f2b57b9382dab6e70994dafc4fec504c1f5ac5d81fd82d01eba2c664d12074481c1be0fd2f9038e6267fcb2fd6fa6a361583a782f678535705853 (by decide +kernel)) (k 5 7 12 0x3b2179e789824367985eeb279b04bc2c06bd713d0b7503d51d70f92d06c1614ef235c26f8a51a6e4ed265fce24c0689f07a51aee4c95b24cc2fceed9be624d8b1660c1fe72af84d7268a677c90726793024f0b4225eaaae0b9369a136e8ca6e9aa70583d78ad726acecba8b4ccb6bd7c2824499312fb265d5998f06135cbde494b9893b1a5c0e097721cd6a4666316763 (by decide +kernel))))) (s 118 (s 122 (k 5 7 12 0x136852b3c9926f3559dcd6b39badc4f6ae85de4065e0c93acd5f4368f01f7362d33978d0956b19bb7bd76a09e1442c26d5e04c58b38481daf0aa50a333da526cb41bc268f6e7ebedc16f9e4b3276a499e6737d9c9664695cbc8b39af0be184d32e4956f85c2f5d99c30bd35bf93a3fe629b3d5ba9e65f72adf0be2d32f5c4fd2dadcb (by decide +kernel)) (s 92 (k 5 8 14 0xc5b3ea669a6716c378a9492d33f5fcfc701d160b569ebe5fa98f568571fcd4861bfde27b6429bd3b1dadd777b4d8d3bdae93160853a2d998282787934b6a524f12fc64bf5c52dc12ec78b478514b32699c56ce0ec64992f55dee6a58cdc1676cc718bca7081db202121dbf2cbbdcda7a5cb37f2a918c4378dbe50067b3a9156f142ba950d62fd9cf305ac98b1f2a9694f0b84a65c9e989f29acd1f67327796212ecb867b88ff0fd2f6b (by decide +kernel)) (s 87 (k 5 8 12 0xf3e7e1f7be6cf32e136b93b40b91be44fb3c29eb3db87fa70f7af87c5cab2e564a01e9bf0e6e5f24f57bb25b3c8aef597aecb78b8afc9e66c09a65ecb7d659d9259b5dc0614f16c3eccbdc0d96ebbd1724dc6fa559bd577d5bfdc53eca65bc5faa2b0d92de15dc07959cdf387706bbbd65725f73c192d09b45d8dfbdeb89f636885b761b29acaccf8b68b36537293234e4b1676aade4983669ebb9ce4c7f3ccd89b49227b337af390ae2cf3b5fd699fee7340614dcb (by decide +kernel)) (k 5 6 10 0x394cbf2f0c2ffbfaf2a9eb340f87b9ae5ff3c2c926199bd351b0e168ce941aef25fb983064bd77c3fb3b501ad5d65aff66a4ce681e3996df3c2406ace8b (by decide +kernel))))) (s 130 (s 122 (k 5 6 9 0x5a40f3b7dbc977e3d3b9a072e60b72f1660977da527b365bcf16b44edfbf7ba139395f6f25c0697339a2b426a173ccc980dcb (by decide +kernel)) (s 92 (k 5 7 11 0x255dab7890064b6b939926bc7dbede4bdac1179e66e8c9cf372c968fe24c372027f9de996d13f0f890a68464c18efcbe5e1763e1a3f8fb9e7c7f9c3d1707290ba9aa414cc99e48bb93658960073344acea51cf0b91dace428f367ee4fbc2f8c2be2744c92eb44b3c88de6765f8dc0a40ac199e6cf6a0c22fe5ed6160b45639f2ba489f9614e0b (by decide +kernel)) (s 87 (k 5 7 10 0x12dc4d4d15fb973cef68959057170af5d94c998db0f5d96c3d7b23270af5ee7a6c3cf538513c9f664dd9d96c96ca4494681c29bd36511f997b2c969932360fde27850e6832319af5993b2dc9365a0def814bdb6599722783 (by decide +kernel)) (k 5 7 11 0x2964bb6d0a5d3b5e2525cdea82eeb51a4a65eea8bae70b12c16f9e14ec6237cf6b07f9c5685713a275b44f6ab511be38276b87a260cf09eb060fe5f2d96fd1938da8ccee2c05161933e63b659535ca46c4cf2ac73d4bd4ae60b2ccb351be24745daf4bb93e522ae2e7ae4b4d9b974b61f2592fd575e2f5ebda4d9b970586d1da1592d5260dd6fb4d8e5cb35db57dcdbaee6f56f590d6b (by decide +kernel))))) (k 5 7 11 0xae1d0896026dc5a37eb342326ea33759b270b74a1625d96ead5b6d52f755780c579be04bc1ea4f307b77f18576b1dc6682e0e4b157ad0b3dbadd9419acc2f0e844924a16eb87e1d09e9897a5b5956a360e895a74aea65db9a16e60f064bc2f8b4cb678be3c8dd300598cd74f1f27bd32897f2d68858235d8c522c7adac0b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p64 : Impossible (0x2200800100200000000000000000000000, 0x200822202c2082000000000000000000000) :=
  (s 112 (s 110 (k 5 6 9 0x649579d574f82bac56808d35aa5e4b2af19e78be23cf15249655d59ad6be73279e7ef61e0ce6fdea4e06c59adc38241354e0b4489e6aefdc0959924af52763 (by decide +kernel)) (s 138 (k 5 7 11 0xc548c79adebec6fb6abf43a926e8ea6263913cc6f5da5b69b353ed3f79e5eba5b26e469a24cc6e986ebc2d5784e1ecb0b4d9e6e8f5d0f462cd12291a623487713148d753e49997f5a531d0c73ea62ff6397bec8ece13d7c0a1f5973751cdae2e7ea6287c586d63d12c5cc3d6fce4bf536e49b25a549e8cc6e1ecea4eacab (by decide +kernel)) (s 152 (k 5 7 11 0x7224d354bf4a9f55cc76796a249965cfd47263b2acf2a52b85e946998eda6b517302c12091a75c7e6ca67991d7b9b2a96f913d0f35ad5e24cb31d88db24260f4059c325bad02cb986d1ce1ecbbb29b36532323edee625bf3ce6296381f0c171c9730db88166cf0f6736158f55897792bd4be2e1b2f57c2a4e5d59913 (by decide +kernel)) (k 5 6 10 0x3a6a989a769a24bdc73836a31aed69b833391351b874224bde25a9124b9ccd2e0256bbcd61dcc4b7e6299ef8b70a1689e85a539cd93e2dd20c1e34d06e85c5bf089a73 (by decide +kernel))))) (s 100 (k 5 7 13 0xea5c4c8b77e6cb64f5be7a4ca85f176943f8f857e644dd45343b1d93cd1d8b1670943deb1da65d8593c60f418fb02dde85227df736593ce6a358e87b2a1f87b4dac9be6d4fb5a699342c4bb495ea5f16eb65d2f7a227f5bab5ec91ef85ec603 (by decide +kernel)) (s 118 (k 5 7 12 0x126af65fbc16c0cc623739f7b2f8e6b9cddfc5e14198de2358a06796187ba1e603b4f1fe2d2e582d43e06287c0aacf2a5e8d934ac7b212a1635f5c03188d63b53aab28b39fdf29802358ed40cc5235f7d13e46a079cfc70b593a5b072e6b1670fde297513d89f739a647b90edd4b9a64c3f3f1b2612a48180fd411ae136481f17259e4d885cbdc8459c0cab (by decide +kernel)) (s 94 (k 5 8 12 0x73a7a1630732c39d6c722ce552f4666459e6d76e2952f0fc4df2a524cc9ca9b2d267a160c13c91c94cbbedb2a9e64c79af36533c730597b07a1e76365658266dd487bda4788599759579aed1e6658e614d99654bfbe57a97bf8dd4077ccc776983929832cf284658714a57c344ff0a524cc9fad573621ecaa78a5cf31996bcc539953f419763e2df6ad0f08f00d89b44f61003bb67efb6ec04f1e78385290bf5ad9fa466eaf5a33065bf3 (by decide +kernel)) (k 5 8 14 0xea279887af81f5917a553c52341a6aa5e26f9fe61073fc13fab5292664cd6ca4cb39911798e457ab9a13d4ac7e35c80c10e41df38246a2407659875a6e069b35fd6c31e70bafd645cf6c25ef1e7635f3f5e0fc6659738695b909c2c3903a5b26e52e1635ce44f6085c26ce404bb1166bd18febd4c4245385c4bd1f8ccbe2c36cad149930cc7c7ba89eb35e8c644dd43b8d1e6cf24cd30c79a650b84cbf1bae30389c227dd0f301bf3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p65 : Impossible (0x200800100200000000000000000000000, 0x220822202c2082000000000000000000000) :=
  (s 73 (s 151 (k 5 8 11 0x25a2b70e3cc93bb40a0f3122f858d64906e1485ad97a2db6cd860c79c2e1e4b42f5af1c38f331956e964f0f1646f9c2e08f3046bb1a256f15a3cc1b3c81acc605a4d86ea5ee82f63e55c957c328b39bdcba03820912d5619e387c73b8b3d1b2c3e3840725fd63cd32ddfef06abe0a97aac39e086020912e15b1699e382d05b44e29a667988d9be1018331e78c19a2672bc4a926f01e339a63b18d743 (by decide +kernel)) (s 157 (s 112 (k 5 7 11 0xe364ac6d5eebf5ba80d874362b9e40e534293cc13663c2e7839574f1ec702c59a26e6a26a9ab319b8991bbcda115d9998e3682416cf3bc897367c594de25ae133ce0d19b0ec70a27a738fa1a37e2d5d99894577cc235f178b16158a5b365c32415e374b9dc626180eeb32eb908909ce75f57d0319bf36e8931404bfadeb (by decide +kernel)) (s 118 (k 5 7 10 0x132f5ce6ef3955ae0e49fbc7bbed0a02c319a15a178340e2c81ab34ca64436d9eaef5d39dd48753ae0796745e234879b0269b7838f066c1cd83caaf478a2936e3c6e6cbe7f73b1b9b558879b3618176b5d5874a5c24b1c4b9e613710670724ab763a166ccf68f301b1723405a99d966b00859cd338d763 (by decide +kernel)) (k 5 7 11 0x9a67822cba966c991bd4adea9c9911306bbf2c6247395b99227e58e78f9da44e86cf70ad876344d5e0311e76a010b6562e658282b13149958c53752dc923c42b19e7ef7ac86632adb2c7c8a593e47169916789ad45a0b85cd98f10b1a6d408d76319a44c2ed56764b6709da8b391bd18c0b (by decide +kernel)))) (k 5 8 12 0x63e733c739dc53b4d16b1ccfd1d8c52352349a7dec1171499147c7384fc6f5e3871ee852a5b579b8dd3e0ccb3ce4efe0371533f47670da27fdfe246397da879909ff5bd6632acf686dbaf27c8c113c786c43c6bb50235d8c11bda81918a7ef7acc60596da3c526703dd64a8925deecddc998debc70e0df685b599b2caa933ce4e06f4a75bda596ef227b33de63986e237eb11a44c023311aaca2ec683 (by decide +kernel)))) (k 5 7 10 0x5acf70e0df4056d46b02c33b439bc04fbe60cd92091ab1b26868be4252aa8ded11676aaf8eabd1fa6d55bd150c0b2525b1aed2bfcea4e14b3fa2eb01a0db9d2d7703e1612ae140b5a21a2ded11f85e23dd2e10be4b02c6b3c8edbadea940fb1b8703dd74582090017e5395a502c01b362d161de69774cb539c3f580b1a0f0b (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p66 : Impossible (0x200000000800900200200000000000000000000, 0x20282220242000000000000000000000000) :=
  (s 109 (k 5 7 12 0x4ac65b38cd1b9ea91f36ce8e8bebcd297c940e52a7a3772643b54a5a72b75cd3fdc5991f6ae42a75d0d4a25e2cf19aed8da8cc5bf8cbc90e8bbc85fa287230562e0a7c4adb389d3c9db2f5b53f4fa6cb11a96a3 (by decide +kernel)) (k 5 7 13 0x459ca9e830da47d1c56192a45a0df9aed59b79cad2bd4b8dca05d18aa334adc9f254e4ac5997c36e4d52d09d0e54d509af10623bca506dfc9d3abfca5e24d1ba258bc9745ea51bc244f36237a2e134b61225f56c492c8b7cb17d3d520e128dc588a37ebf06947d1b8b067bd4f1351bacf508d2b22c36d0e46f923e9e96d2d46f236275923e4e95a8ceb (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p67 : Impossible (0x200000000800100200220000000000000000000, 0x20282220a42000000000000000000000000) :=
  (s 103 (k 5 7 10 0xccd467873c93e425f73ce0dd6caccd46783d6645a2ef72bd151996647285740a307e6ef0ab21af30af33ca630085d56b0d3664f8142b45a4fbe68564340bcdd394c34ab0584a8cf6ed745aa90d2b119edc014035086c27fa3301a2cdb68973da03d388dab (by decide +kernel)) (s 91 (s 112 (k 5 6 11 0x95f9b85cab849160ffcb8cf58febd26f972ad127b4abde62c667eae354f3264463b4262a07152ad79a4d03e9dab (by decide +kernel)) (s 132 (k 5 7 10 0x16a2b4492a8cf3c065351885d7975f5da74cabdac1427502c3579828cee6f66c84f6070ac7d88ecf3e4c344bc979e65abbad98c13daab959264ad26a4d31daaef345b6c2be576f27da33426d54b75f46f0a37ca91cedd0035e6a3 (by decide +kernel)) (k 5 7 12 0x164af55f3aaa5603dbdd34b752bcda8ab76a1ced7a7b7c9f1119daf52f6adae48c6a933c257ba548d46a9e89dac06a384f245bb57435584a9d9b8ad5a31df6daacabe5fab17b5a13d49501f6f41a24e9f2cc75900a35e739044f789067b7aad5f6dea82431c279344ee8e3676d574cfe914a34af922dcd40fa36ae8b (by decide +kernel)))) (k 5 5 10 0x3e5335b859a1d7685f25d2af285a459a1e732582bb74b2ae57aa481d22ac4f74a0cf6b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p68 : Impossible (0x200000000800100200200000000000000000000, 0x20282220a42000020000000000000000000) :=
  (s 147 (s 109 (k 5 6 10 0x153ea35d76d9ea7b972355b395ee15a928fd4029c6b54937f551a0e181faad0d7ab2d0ad8680521a634cce15501f9643 (by decide +kernel)) (s 103 (k 5 7 13 0x4531ca673a28c93999a0034d32e5c8e9692546bedd799e5f9e319986d3064c36b37f222e95fbf57a57efa3870e24d58be5c93a53261ce52c5c159b9f73cf915663ec99e95460331b35ad64335310917899bc06337cb8dfe6255b65b91cc6fcf934381be74ea7f382346ad3d908683 (by decide +kernel)) (k 5 7 11 0x5aaa5522cd077b6df3adadc14cce4b64a82a2db3483552db27b50df4382c557bc23585f3445bf3758ac6eb36498ddf85582828d6b354f81d0fd5a690c56c5683dc8d29c11be87e922e0152a341b8d5bc694ee35a69d06ba1acdb220c199932db475bcd7cf471acd4b68d721c520e0b85a99b2fd432bcd123585645813 (by decide +kernel)))) (s 167 (s 112 (k 5 7 13 0x4a5ab96d82e73b5ce7496883618a596d12669bbcf2c5d5da83c7b1f75badc5590d798cdb3f4866d9e1cd7681ecfd25ac69a8d625223ad1ab4cd977cb551a355172962fb2c7ad304eb6bb502e2219eb394a26af622d34748a5d8dd3f6be260345446e9a1e9013ab6e5b76f076f3260344bb2c69a240bad7a4c331acd2d5833 (by decide +kernel)) (k 5 7 12 0x1796afe54a2ce8e0a75fad6f45b669c660349be7cfa911d8d0388ff8f050bee58f03f1775b3da27b3ce9956b356fa562dd6ee60be1acd5bd10ef25d556b62e8b3da27daceb65a27557231fd40bd7688c399a68f9c956b5e9321ce40edb60f7ef1b6af74bf32dbe5c6db20b3027433cd9f89d2f498d6eb692fc2af1687b78aa0da262d96ed7a4cb38c92e25b780de19d703 (by decide +kernel))) (s 177 (s 57 (s 112 (k 5 6 15 0xe933c31d26787eb226aba7ea23ad197af31a39ce1227e389ad5fce6371fe23f55bad90cb6c56a3a1b8f8f375b23b500c4ff237cf091313e688faddc4da1a234e7091f196adaceb (by decide +kernel)) (s 122 (k 5 5 7 0x119da2be123f93b5d0e56d94225b2dadc45e93adb51d4cb9645c65ab6b3523e4bbf2870ceb (by decide +kernel)) (k 5 8 15 0x196c3e03679b2c8f49d318dd5e6916fc643ff193a0c6f198062cd26dd52d400c6b48656d26f14979f76a00a3aa6aa45a58dcd27cc6996d45b8f847e7923c1975b33e65dbb57a1b35d2a99c6516dd6319b35188d13c93e233a3eb69e64e45ed18ccbbd7917fcdd60b4d9a8ceb463221d9b57448a99e9399b0c46dbd321823bacfa54f34cb6cd7621213fd24199d5b33db7ceeb67923eb766a00e80681f5982246c865b33a65590cb698d0409d0eb7b194a7a4c6b (by decide +kernel)))) (s 47 (k 5 7 11 0x228b533109d65425f471b9f312e5c4ed5d76e0680d26d989b8789b5b92b2ae36bdeab4be0eb2cde90c669b502e20c76a23fadc97956b590db3081e84e749bf32ce9815aa329b433ce9302635d0d4599b35b5e90099e5aa1dae19d703 (by decide +kernel)) (s 37 (k 5 8 15 0x34bb741aa02b31fd27299a48b6a99d289e92236ad5e8c655ca7408a53ee44672cdb91d63bd23f6b49aa89e8a0c75d9d575e05e63fca5aa5f134ab074cd6b21a4d025ae52af62e1c1b5566ab9de2ba4d2b1de9a629e1f152b34bf724dc4d4bcd315f0fe4cd249bea6893bd1409a240497192aea37635dbe53461cd26cadaa61798fe9394c552fa66b5c0d12b924fa833c97490be9203a180dd2635d0d5381c8e8ad3cda27aa91c2f49afde2b896bccc685e35917b483 (by decide +kernel)) (s 92 (k 5 4 6 0x1b3b55b6cab75642b026d903e93 (by decide +kernel)) (s 112 (k 5 6 11 0xd4abe6a146b392661455b5ae2690c569d09355de2d5ff4abe07ba89a17cae9701956435c9a74624dd315af30626810e887498ac10e60d27488714b58d344e9ab (by decide +kernel)) (k 5 7 12 0x249264714496a3a669440863bdaedb4df49a2746bc636bb7012646496a3a655baacd26916d9a546336a00c59a469da95e05e12bdda846aa672cfc0dd02119aab9675ccda4857a4d54c7fddc2fd2ff342f3ae3339c3dfcd89b6585604fe6c6d366235ac868a05ce8d3a4d140b967cbd47f452e26abc6740eb074987334d24ea8733749ad703 (by decide +kernel))))))) (s 57 (s 197 (k 5 7 13 0x1e49255c4959e20fc33cc2279f3354389d4b667eb8dfd6abb57cb75f13cafa4faf1c46a33a21a28d66a47a4fcd7e08cc68a970c41993349a7199a6abb566901a28d7c9f3d4698c4feb7d688ed1a8ff2d26fabfad13cc9dd6cf28f533a655a2dada259d643b1b800bca64be30eb81aabadf3ce619bf3a5a5c7d8fecb6bf0c99a80b3c099d20f6b (by decide +kernel)) (k 5 7 12 0x1a75cab1bd6d223e76901d5701bf78b7ef3bc9fa7b58ccd20362e545bf69c667c1a71902f478c9e48beba4d17a4c6b3cbf723e32fcdacaf4c91f434c965cbb211f034abd908fdae19d72b6c806b57020966993c5117a4e060dd7d39b79e568a18ba489fa4ebe141160c6709e82a11a968969a47cf731c6569c3049b27cf51aabd274869c676849c5683 (by decide +kernel))) (k 5 7 11 0x46b6a9ce8f9c2e5c4ed5aa80d4688feeb1d0afa510a351b5fbd65598d1553c98e49990eb841778673ac13bd46336d688ecd35bb4bcab5ac876b07ed16d0103417e663054725d2406817faf536a2ce8ba18d62a741b60b3ced70b4b6edf49327091ed71f626de25d9634cc6b4d85a24c098d6835884e7b74e75b5683 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p69 : Impossible (0x200000020800100200002000000000000000000, 0x20282220242000200000000000000000000) :=
  (s 133 (k 5 7 14 0x923dc4ac9d254822f32cf38bf3cd9e437ce4401479e60886231e6cb54f389e8582d22e7913c578c554665e4ec9365d46c578bf94dad8221926d9642a237ad1a3d04563cd0854495b729d325c566589edd28ab374a24fb9aa2e5257d0fae16228c56087bca62b018a481904dee6e913d874f2d4e8fa1bd6c9b2659139551e6515f8c19a8d69a25a73 (by decide +kernel)) (s 151 (k 5 6 11 0x61d90dc0a22779a72fea13a566b158f3a3e52ddcefd4850c60987e44a4ef50dcc28b58267dda273acb36dc4ea31e64334d1190296dd15b88a14c2b1adb2c5d171a7590ccb (by decide +kernel)) (s 163 (k 5 6 8 0x10b6481689335a0de2b13e9ae0c15eb0e0a83a11d1643873bfdea951dad864675b1325a3c35a23549576b552637a64c96a394dd7fbbcd5cf6efa3deb61a3c319d7e3 (by decide +kernel)) (k 5 8 14 0x15a0352a9c04bf922e028baee83312d9679e5a1663148e73989002a8f7c6e95216d932fc743549117680d06d35036db2fd4c2f85b87b203e22b12c1f480f5b47c24873b48e85996562a84652592bd6a394b65e90b14e1d8a4624a18a58f74c531f25bd20c46cce72209b894a5ef1221a231e68a2c8ccb25c6e6b7ce406bb4d1ae8b6e619b26e4257693fc8e231e61365395996d4d948e8b7385059092131fe8932f57b7d29266231e664ccceb (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p70 : Impossible (0x200000000800100a00002000000000000000000, 0x202a2220242000200000000000000000000) :=
  (s 109 (k 5 6 9 0x2c6f57aae91647f4ad70bc598a7d2432c98deb7c93e43c5245b7bd30cd9715b29d7e32f93ac5b669c6747c25868d321d6d29a408f8e61442ca68510f23e0723 (by decide +kernel)) (s 103 (k 5 6 9 0x8cbd1ad03f4097eab262a34838061a45d0e1b240b86479a3b2e63b563c968f08b8cd971be8635cf2c798a06b48b027d523 (by decide +kernel)) (s 112 (k 5 6 10 0xa34d6a159096d348ba1a23f63fd6bd71659079b566b73bd2b938ac123deac84325212a24ecbd2d1223f6a2b3192d56148b229c9ad3 (by decide +kernel)) (k 5 8 12 0xc57bfab93c7a1b64ff8d378097035480c545265f80287c032df96295e6535ab15a65f0b8b24e0a9348764c6b3182d1e47bd741ad5be64e479e689769d3dad0bb1b1912ed93a7c58b38f6348f9182e28171260a74ec98d60378fe764d57b2f4bb7f0ce9c0e8709baf2784d2509a171d69390a64855d314c1f8602464596452e4d5203dada681769a85da68531e68d9223f69a378531e4978a4527051bc49bed8ad0b31e2c9f1449d0c0b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p71 : Impossible (0x20000000080010020000a000000000000000000, 0x202a2220242800200000000000000000000) :=
  (s 130 (k 5 7 11 0x1768d79d92d4435c91d6f1a4ad19ee2b05917c3160f64b24b3f00fb90d13efc12ba260ccb3d5da6b4de26d5b24152b159382a57c4c8b8ca5fc3c2e96cf713bd706544f99110e268ad5e7191ae4685b2f043c8855e70cc952bd6e36c990e268ad43d79d4d5041a486b91853 (by decide +kernel)) (k 5 7 12 0xa2923e8017194192f48f91879d6d348f408ab4da6a8da691e8bc35a4a9928e0b0cf05a2b3aa6c949b61f42e4e4781eeab4914315ea5ae832564c8d8b8051c97b93215353e7c046391cb132039919d6f58adf4d1ef5bcd16e19bad69d251947ca682f71a05314b164b5088b9190d0a36db2c5ab79307773c21a94d8b51e93 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p72 : Impossible (0x200000000800100200002020000000000000000, 0x202a2220242800208000000000000000000) :=
  (s 131 (k 5 6 9 0x3e632a16f21f26d3e3fdc3853048d712685c274ff40dd0a32acd52634db0ed7198ce0ee57035793de6a34398285c9703 (by decide +kernel)) (s 133 (k 5 8 13 0x39440e23f91b847bdf6d93bef0b41eaf45d65eba5f6dc86231e66b6dc9f23e798c090b352489f466589eeb33992d151506f5f9d412bde2b97d57391279d4313d19267691c4b3c8815f3957e598dd23dd9454cfe35055a564355264cb23dc4603066a932e240943d8fece9c7ba575992a3e12bdeb23dd2b21e1ee52f3418592264312c469cd15bc8e8110cb1744060cdb9b6d82c0230b6527ccabdcc6a902edb8261f3d7bdb7f262342f8b (by decide +kernel)) (s 139 (k 5 7 11 0x124d2e9fe607ce66980c614c4fb67b4d3ac7999432724aa54e058cf44f61c076ccc90b14af71ce0c4f6415aae3de0b35a881d0b2c997958355ffe72589c9787b13e82e991ba64f14c56cd7689e04af7b67336668fef062342c36996d4e725925ce64413da275bcd878b008d0b54c832c4b (by decide +kernel)) (k 5 7 12 0x329acb335a846730da33168f3c99875184fb149af9d066b616a1d79b510c32fb479f9311ca5ef23a28d1315a25d63c319d633d33c179c5690c14d58ba24c6f58ad500a400b1541f93864ea7c2c959594799928e0b13d86dd498c9414cea38507e4c554f85a2f9c369851c160cdc6b1790796540c4c86d374f74633ac29d2c126d564921c32b4e40a64f6cb33825188d8b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p73 : Impossible (0xa00000000800100200002000000000000000000, 0x202a2220242800208020000000000000000) :=
  (s 45 (k 5 7 12 0xb141984f9f0865ba770c93ecf8d4c327c6662365f3dc69031c27c6a68b333ac193c3270a659b619cf9e9315befbb614a62376eab45e060d0b8aa0dee6f93490e048d141158f3c5660cf4461e3981d0b89a9799645ca5959be8d11efd5bacb7e0037da57b66eb0cbd6c37af0679f33a38b84062321bae2e42e3c4ac1c389e4f45f38a599bd629d2674f6b (by decide +kernel)) (s 35 (k 5 8 12 0x9364a8ee4c531a394865723598fabc5bc0c00ff267f1a0ccd31346b89b034266495a309d6d5a283258a749ba886cbd6df438c9d7c35a1d31ce9fa9a6bd18d94ebf47c90a78bd900d96f4442e8ccc62301adc42fc006ab186e56600605b2833aff3c37784da3d0bb508c068394b0d3222d5bbd12db2fb9a2e7dda6853966f4633ac86ca778a4d22db92d2759d22173222c96e1d6896b4ddef759de84c8e0a16081edb48e758d6633498d06902e8723 (by decide +kernel)) (s 25 (s 100 (k 5 6 11 0x1a9c2f2c44ef84f02488c0625bf489f84275926e13c2f9ced3a89a458a95007218cd34391b24e6c1fc690d099a479a56a34d688f16bb99ceb6af36c65e9831e21e822b (by decide +kernel)) (s 80 (k 5 6 8 0x871626c5e6391036539b1599d06d93ae8b2332cd699e326046d9daa498cab6541b29d643 (by decide +kernel)) (k 5 8 13 0x2de11364e759a71432f5f8c56cb714bd6432523e38148acd26996e433491c6a478b15a3331b24cf0d170671360e84c174865aae90d699cebaa70b55171a39b03c3d910b9a479992334ac16284228791fb58744f9c73e4c9fa41ac544ed4ebc33ae33c5f0fc789ab9c2f4a3db31b3329a0dc6b6db45db875996e122112180da1c34784518ea9c2dbe45764e0db8698689dcf616d6ec6b39b03c3a1347ef8cb676bc18f346603 (by decide +kernel)))) (s 15 (s 109 (k 5 5 9 0x569d72cfe62b31c245cb3e35a6292a3a14951d0b6e48c5049a6791723 (by decide +kernel)) (s 39 (k 5 6 10 0x4a3dd098855031353a53acd2673273995a3c87080f17ecb6103d6ecea89a17450b22c538714b93159e592586344f9d1b210c13a7259645be19218a64b7af6b (by decide +kernel)) (s 179 (k 5 6 10 0x84c264b1cf9deb349f762a3c97bddc4ec56422cd6c264b7adac86693ee2961a85159166b76b31a29c22e8c5e67f1ad3 (by decide +kernel)) (k 5 7 10 0x2b42b8866e3922ff55b727e3913df10e6db913f18a40645fa4c852474a31bcd1cdefe4843440fec3a725f27ef47c71c7af6b51a873aa3d86a119116297bc287c61a844598e12cc86e845d1227f1916b4d10a1f0cf43b6d110ba119117230412bd078c52474a31c3e74491744f8c870b47b81fd874e4b25320a446f5ed617b (by decide +kernel))))) (s 109 (k 4 5 7 0xe4b2a512d8acc6397a0b2ea29698e610a64523 (by decide +kernel)) (s 179 (k 5 5 7 0x693ef6b44f64cccf0c689f3ad322f938b90b92bedb263cccb6b (by decide +kernel)) (k 5 8 14 0x39420cf5e057db9c917fae151b9c8addf22f99d6c93d7e2e1c0629c2e0481ebbedc0856ccc88799c381256d93a7b58e51bd911eca2b1cf928cf6b11b6d3bcc86b638695666b4b3390c61942ea9c38f34232addfa50f324a659d1e59322e52c3479d5c20344c641e6ef4f0b95604d35079b5e955e1c262321a503ec93de8e9ed617b861a0233a0a701def1e16c8cebf0b446883238abdd83274a70b6c3a3cec991783b (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p74 : Impossible (0x200000000800100200002000000000000000000, 0x8000202a2220242800208020000000000000000) :=
  (s 45 (s 175 (k 5 6 9 0xa5068f787cf27dc2d1ee9799d01f3118ac4dc3ed603589e9d28cb14f119e2ffbc7375e4f0b4ca2b2274b4cea9adf8f7eacd69ad2af4895f8c8b (by decide +kernel)) (s 185 (k 5 7 12 0x14d1e8054989dc133a0829ae691ee8b56f21a567cf332c53967d6f9e944301ed62334ea76fd4b13d1a2779f74accb85eb36925e99929ceb0b35d4e1d4e6b871aed99941614c550f64bd0573ae196ec9338aa13d6c4f0b29a8a6a15ed9e0c6f82d9349f61881ed7c3 (by decide +kernel)) (s 108 (k 5 6 9 0x16af5a8ca3e5a175e62e0c5516ab5a627a37534f1c4557199ae471a627d58a72fe3f66484603 (by decide +kernel)) (k 5 8 12 0xcb35c699472a7627a931e8c923466e49aae679a635d5f678eb93180cd36dcc85282db91e6575bd025199791fc38cf9023dcd691fc269c357f96bcc720a17c47447c6787831190e1688440f1491389a04e69b6749d90ae2922edb88666391ce131cdb335a64438c8042e69e0cd203147245d56cac4c6986de3c1e35c8f140f3a23c69d9864f0533d5669939f38045cd3840f151380fcb01a35927b36cc2bc2dc034939160a47ed08d99893 (by decide +kernel))))) (s 175 (s 35 (k 5 7 11 0x3e792a1d94eba2d86ea50b319289d69a28d74a9182b443b2c83ae8fa527d8484633e75913e2dc26ac129dc8bf85a7218b468ba1715a659169b7efe3e97ef1644d62cb289fadeb226594541a361a44eafc72ac7dd00f6b (by decide +kernel)) (k 5 7 15 0x2cf651ea3a65603050613594cbb5446f07bd1f362a2e12adde906758e749b0d44e9af1e6892509848a171e6d59f3f1a85d86bd008c34463cd52859166335b4a7cd53e722d18671ce974ae122e8a1fc7d5ad37532d2e39307cd162c53a5c8bdd71ca5fe30045c8d5387ddb47427a6298ab660b589a732d3699420286a91ee27b8a46807a639b66836af6b (by decide +kernel))) (k 5 8 15 0x6281e879962c032c6f8453e5eea15cc78b428f586d0498c2bfe52f32ed76758e7499a8910ba11abdec5f4e9465b25002504a59482148c4f60c51b24ce097aceb0a70bab1147c33276bd15c1b291ceba5c3c280474a9ca5c7f8ffc08a33a11d92dc3c533e68b531689abc57d9c93d29e55d205d0cc70f0b2ca2dc2c9932265986832a0f46c3489d5f8db3878dfa9427b0c01e4b25c0f877930474a2c9d364d1732edcf1a8f6b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p75 : Impossible (0x200000000800180200000020000000000000000, 0x20282220242000202000000000000000000) :=
  (s 107 (k 5 6 9 0x5dbd5270da43eda59b67a772b9aadf2a461b5294645ba4688dcdc38d2abbc897627a3d9b8c1ae23abdad548e95204e0ae5c33 (by decide +kernel)) (s 112 (k 5 6 8 0x6533a2547e72db07cacb38657ab874e0311b0d61a63bbdeb86efb26435c84db272a2256c990d72d5a731893 (by decide +kernel)) (s 122 (k 5 7 12 0xd652f2480ca6cd65366fcc80c7378cc26e516766b9274210ae2c5516028bf5e5edcf081bc214f868a34852b72f46f90398c5aac15c1b8f0921c1e0e6f19c6de39ad1af3582e8c380e49c215c383c02e4bccc6d0e49f24c0bab (by decide +kernel)) (s 132 (k 5 8 12 0x22e89e56825e9b2af3460d3e4e311324c8ba23bcd375e614935d207d55931a7a9b6f24cb85b67cf7206609555e3549332053d18734c967f1466d96bb6c9950d365c3d5694460cc29a3861f3debe2b568ccaa4ba6dde55e5564d4bce36b6d82e4bb0daa623bad6b0523debd9430cbbc143bbd5aee29b2ea489ebd90fec36f57863d5df14e0b651ae75f01a25dd3a3ba5e61b42b8d77af25d93a5b522d944adfecb87f7a59273dafb68535433118f3 (by decide +kernel)) (k 5 7 10 0x229298d14af3a28d72f9eae465b6412a5e4a97c3351231996d30d5d2dde03a2c94ce44bb4434dd08b446959d36b21b6b58bd4dc2f872abc623866b992f3b4d126d91a3d70a91f654614d961bf94e47f76ad4f7c53052286416cafb74654742cbdfb7b2d5f0cfa996d82c4783d8cc8d43edb26542e8b7a988f6bb27458f3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p76 : Impossible (0x200000000800100200000020000000000000000, 0x202822202c2000202000000000000000000) :=
  (s 91 (s 107 (k 5 7 13 0x3979569c80db5952f53e5f26b33c3957eb5b619b9351fedc3a9c92a7ce74391a5b655c99134196d23897dbcb6d0d000d01a74cb696d74ed63db01a74fc79cd76a0d63d957b956e4dacb6b910644eb2fb72f23ad1e906b93cc893dadcbaca97ae5fe79573b7cfc1432cb935189edd22dd14c3330488b25eab74b13d1ede797212e4ae5d46037cf433541c330669c (by decide +kernel)) (s 112 (k 5 7 11 0x7a6e8e9d3f5312248bf1dac77cafd979b45d5301f66897bba489e712cd6992d71ad52dab31a29052ba2a891c9e35a7a9d490e2836ad79262d12c3578438a22e3255d95943f6cce9556d36cacccc36ca29c1dd96a5a8db28364f6662b60bb56eee91e66b64f66e6b60b62de9ba628cb7d951b0583ff26db60f31dded1eebd2a98abd6ccd79c33 (by decide +kernel)) (s 87 (s 71 (k 5 7 13 0x3d68e6422b5ccb0ca3ded51b33b5eb30eb76b6c8bcdb3e9538343ee764e2c4bacc01aa79d0c373b4039473c2dd259facd4dde675b0982d668725fac3007f596df3a845f3a8c66db42b2f92eb6c375003a2eb6c701048b02e5689e9344f06e25f1cde4c9448ab69bc6153dac06cb3cf31c6d0a074651fc9b8caae12936f6e5769b22d4643 (by decide +kernel)) (k 5 8 12 0xb6d0acd1c0a39f268e8a05ab345ac80e4b4519b2467ac8bf42ba1fd76b27d177356f9499e800d52ee699e8093cafd72fa3857e5da96da3e5724c5996d723de46f9ec4cbbcdd275bd1a13acb17522dad922c0b65748f374e8e66a2db66535eb460df2128660cf2bdac8ba3dffbd1490a8bfcb6f9c1bcad57ed9f9332cb412d5329f1ae5732cc87ca9b479893f2cc7a9b9a63fb3e466b485d759d3b9351af3 (by decide +kernel))) (s 132 (s 77 (k 5 7 13 0x464b69100c0f65ca73cb36de0f9522c060897cebe556ffd61277796cc19cedf2625ef791effd12bc3fb644b524e7b5e664889124191897832dba736ba5867d95efe4aa59f7a4adaad36bb7c806a56d58ccc743707f67b67af13fa3305fbcafb219cb360351bb2dc666792d1bed2bd54a3f6ca4df66ab866a3 (by decide +kernel)) (k 5 7 11 0x35561ae0fd899972cc6aa034c6f5e9dc6a6d4efc369c6dc2f75838516987af47a5caf28c6d1b99c0ab9b0d3a029b48b02d36aed06684d3b0d8ce0eb9ed72b4cb24372ced1306f2b5c39b44d09faf935616630e6cb1b72b3ca2ddaccf79ddaabd472a59f7233d13066abb7b8dd4bd7d3dd656a36e66acc6db09ea273dad09f8d0255fbf6b01a63c2d6b (by decide +kernel))) (k 5 7 12 0x30df380d2db47f1e25478ccd61bc1356ca57b658ff3aaa5603dbd46916d10df3af76a866437cf554af32d5da6c56e5ec42aea5ee58b331aafac8db3a218032c8b731a8cf203439d4f2f9263e3227f01a0cd0996d6ae86cb73ddbd59c2597acab01af7d93653a6cb579168cd4288f65651ffa7381ac427be602d12f6b5501b55de4c7ea35501c33ea7190619c17458f3 (by decide +kernel)))))) (s 61 (k 5 8 11 0x15a52386d6ef84b4d07c1548f6992f40af81aedb48d3418aaac0d32c7a0c476f9de185bdb2834583e0c32bdc33430af59a2d27d02285e34c6d99768e83d9913d3080926d9e4c77c18d286d915a635e655a16458ace50769b4cd6195ab2f7367e96b39540d92aecf9a066dcc16808ccd0256b21b4d69a47f0c1e93666b81c248fb3f490785ce7cea435df263fb6f65a324c77927a6552c92632acf264c51270974b138ac0b42f6b (by decide +kernel)) (s 133 (k 5 8 13 0x6292668c819a660ee589f4722cd076944df721c01eedb4cb2db048ce5166cb05d93ad8b249993b4b29d6d180c28cf94598e6e18399493c67ea2c87cecaa5e8eea873913c9ce049320663972c572f54f918c06bccab69a94ea51b53aa50b8f006058a40f7ce5e55be64b14c3699f31cf4b72e143c69a2168f335149939655813d6391ca0d26bdf67b2997459997259a9904acf6caf732cab067c96204fd6f993cb2558140f8663b (by decide +kernel)) (k 5 6 10 0x73a7ba13e8ad0a16683b51eebb64e85a9c1c8d25d73245ee291a765b7ce1743ccbb9d0d1459748392dd4482c1485ed951b658f49a34c07238a75c3e564feee85f0c0b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p77 : Impossible (0x200000000802100200000000200000000000000, 0x20282220242000202020000000000000000) :=
  (s 149 (k 5 7 13 0x664195c238cd62f543c57a7e516028175cef99e6569e6b7a45f93a1b5c2388e89aaaa8b3d498ccf4695eba7f50532645e4d72a479a2d188d199978375c2f278a7ae4913cd49689f11904a0e793a7e4d26cd76cdb6b704604d559548818cd4c5de795266e1491c0d1e248bbb1f2f4c0b443fe44d38d394afcac06099ad0b (by decide +kernel)) (s 53 (k 5 6 9 0x19568748c90e72210f320c89d143dd9b1639c1a85916d4c53271cb161902f2a8588d9249debd06a702f15828447c6daee0743c479932f06a5aa74ebdea6a339cb139e04e6b (by decide +kernel)) (s 173 (k 5 6 10 0x6a24ab44bc99f705148960a55c928425f9339a853591649c9a6424238cf1667c19e47e0c722788e468e3e7ad26dd7cce878ad4b (by decide +kernel)) (s 41 (k 5 7 10 0x42547449a834e98d709da13c8a0749a4a97498ad06a36cf1545aa588fd70e45e16a9061d0170a6aa8e24ab31cd2afdea00b0553ebb89caa13200b01a16ab875542d724922ea14b4667376bf57ebb5e6691ea5834accb (by decide +kernel)) (k 5 7 13 0xe5aba385a2243923825699250a46eccf28535b16a9a4a2858338946491380d94722762d39a97991cd568d1ae604950242cb3e9b2d3a528c72e5a203066c906e8e0f8ba9a8d1732c1810ebdad328780db2cc8db6c80bce4f89c42c4b1ddf37 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p78 : Impossible (0x200000000800100200000000200000000000000, 0x20282222242000202020000000000000000) :=
  (s 103 (s 79 (k 5 7 12 0x277be1c57c99ada6655e532712e185b55bb2559c32cb9754cf2eb091e7e4d930cf2b25a94ebc32491c68570e6b6f9404b4afc8d724d9395c8cb2c94a1255364dcd21a3372cc65360f84b671d2699e4ba4d23d2698c0bac9d71be87235da47baaf0c6eb4372e6b (by decide +kernel)) (s 77 (k 5 7 13 0xadbb407d97067ed32c19d7c069378ae5b6698b01b64d79c26c967826a98356efb66b467097be103debd932da2ceb9acd46f0c00fb5a6d968dc02f32da8dc050eeb01a6a3922c73b5f932ae2a0aacd6691f6f318965909a608b04b3cdc4a8bd4eed6e73312eda4f8a990ccb6ba66232da4c864ee583bccd11ec59e633adfc980d13e6bef7a764c6b (by decide +kernel)) (s 71 (k 5 7 12 0x66fd2b7b4119825586aace180db2754c1365e56f1795ca48e64f58d7a9b47a6d84b6c97326e340b466ca33779c4d88464307161925ccbd046635e240688ccbae7892ce8d191d6d1264c7275fc66393ae734b31677a9eadbef5cd4a332a643449931cd371cc33c6724ee7b14239908f92379950eeb (by decide +kernel)) (k 5 6 11 0x256adf5dca6f16572d913325cc9d66861902d19d6459d7745c533bd2d62c448de6595dd77cc1324ca2db428a6b04bd635c723bbcb92f76a198cf78adbd92379aeb9ed3 (by decide +kernel))))) (s 91 (s 116 (k 5 7 11 0x2a2a873e64b47de68f44a0cc946a59a9a833e22ae0a25d6df3de41285a8eb681e9cc52cce2d4b04e843f8664cb34dca8a933a0f822f1e337eb0c913e0a5e16ab7d2a5824a6f5762e3dd96a96ccf07292a02f2cd686df0434ac5bb47a1f2bd465c2544312f6b (by decide +kernel)) (s 130 (s 112 (k 5 5 7 0x7e6ebfae12e88f9e6e93e191d33dc8b12fd5ab (by decide +kernel)) (k 5 8 13 0x8cb52ad54a9603406f93c1d80d96f69b79b4b9b52b4662cd66a9e6a8dc482cdb691169d163ccf29447f28f0f3e74adab6bf52a090f752b23cf2791edb913edae929ca273cd469f14b323c55bc5740cf2fd5abdae59ced22fa37125d7cd47b647957054be523c4b9190fd714c9fad52e185925a86a409224ca9a9116b348e040116f0b2cd6e2d931520d9ad27deed01be4f4f5c02e320312625e2986c5b2c06fd7001b49b02dd2a58403f2d0b (by decide +kernel))) (s 144 (k 5 5 8 0x72d57d48295d33d491d1b964599533c86d62f4f27a19ad7480d8ad0b8ced31086058283 (by decide +kernel)) (s 60 (k 5 7 12 0x2f2279f2eb8152606913334191d17863962e494a2499714c5247329e60b7ce09a027b450663cf6b4523e6bb50e5731b4c77563cef68fec389e06216d374fc5b33f5fa43c9371d4af166990c06f10cbb2cd691cd69968cd4639cc89fc0b23e52074191c32b4cb35ba7bd1ea7fab331495f35c8b51b4da21ee8a8b1405a17198a3ed13faaa7303fad42c3f17bce52c4c866a2794f15bd5997b5c73 (by decide +kernel)) (k 5 5 8 0x9ad13dc850479570491ea58280fba269889a6337c1a244f7119934c8b45a5a87816a5b53 (by decide +kernel)))))) (s 133 (s 79 (k 5 7 11 0xa90381e2ae9a6fc34572d768205c560923ba69bf0cb25541cb94c5724cc6c973f93cb1cf15c8c6258274f563ed04e966304f53e52a74ce13193115a970caa6eba7827878bcc6a5cf4abc502fa9f29533563cd68d456a5c332b (by decide +kernel)) (s 61 (k 5 7 10 0x2930494670b615103d1c3b4955e3ad42a18b341bed0c89ef5eebf5c3f0685eb7350b96078cc14240a7af3d2cab6513c3364efbe0d3b4dbef4b83ae709167083aa507a5beda6ea5a7e2d9342c0b (by decide +kernel)) (s 49 (k 5 7 11 0x6b4ca96558b06629e1aa44f4ae77224a83316683f551b8ce496935b7db6af69bed8c7a7ea64d79c274e3c42a18e72f2c98dcf862b81beb432c9937ac4f60c2ad5375dda11354a8cd6c5e0365b491157ef5196d1ee038ac4f6f97cc5687f0c0b (by decide +kernel)) (k 5 7 10 0x14dc221f4b7c466eb0bd09f1962d0b32d182add73b41e18e541bd2bd69f398b3418a612a7df7f5d2c15c81d79d08e795acd148972abdfcb4a319e4ce65f19eba286f5956a975a2ddd6c36298ac26d5f5da787192ab48d6f3997aa4c6f4a35480c0b (by decide +kernel))))) (s 79 (s 139 (k 5 7 11 0x3264e29854b8adc69828da9f331dc6807aab240b8ac0709924baf2669930bc925cabe4c1e86e59a92f69be372bcd686e58656827a6d28ca775baf80d4b8aeb77cb840745cbcc6160ed9eb7360156834be2c54ab82d1bd3303a1a2ba8d6dd51234c4da828d817c3 (by decide +kernel)) (k 5 7 13 0x5d719c978552670181709f5860960a0dc15c8cf830a743c4c315a0c66f1754fdfe79278a6702f94afc5bdfa9f0c54a9f0cf678a5b6d9953cad56f9735b17a96a98666351fafa8b33cfdfea35fac0f866a1374f340cf178b91e2c3a7759afc6e5d0cd62f4199305e2feb24cb365fe399c0b0dbc7c52afe4ff3092d21b65953e1d33549975485304a99798e1a96a3854f17a0f0b (by decide +kernel))) (k 5 6 10 0x73a743dc68b741a6459a71e3a8b7d2cd6be5798b10b02e56183f97c2c1a12e5c68b341da492a7c7324e95a493a4a5e1647fdb8465fd3a6dd2e079582c0d3c925580216632af8b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p79 : Impossible (0x200000000802100200000000002000000000000, 0x20282220242000202020200000000000000) :=
  (s 75 (k 5 7 13 0xe5f3cd2c7828b6d952fc66028bc5ac7a56968d100c6e6131e95d590e12275daf9e2e56da7fcf11d96cd58f7a0ac718f5211b730495e01b2b4e7227af71a48c13842212a4d4d47dcd0bc4c268f25a8445c8e0719420a4256ba852cd40e0b1e2384bd64341966dba90282e5363e0b4491c86c1ec7f5f233accb (by decide +kernel)) (s 69 (k 5 6 8 0x1142e3c727592db4f1e85d0d061d19714db20df29a650f32e23a9e6993cf973e7ca79118e6d7e224639b5f9e446f5a975bb (by decide +kernel)) (k 5 7 13 0xd91093400d354ca83712e988a96b5cab1f140c97cba77da6580623b5b0901957958ac248e83d3fa8d606eb3729da7cf28d6eca2973565826cfbdb2a27caa9765e131a7399512ec6d3379a09d3d96a5ad61923c59a17c5e65dbcd2227f54cd765e246fd6ec9b7fd379a16e85f17a5b267b89f74929b2de6769a64e509932587eca9d650f1c917168de223d8bd1a975932faf3cf548d69535df3 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p80 : Impossible (0x200000000800180200000000002000000000000, 0x20282222242000202020200000000000000) :=
  (s 77 (s 91 (k 5 6 10 0x176d5fa72a95126e340633d4bda8fb9118cb36ac5c8c54a3e54f2eb95ef4cd26ea68b5521a00ad46592bfdbaaaa90d022e9ccb28dca84ee2f67b5ef40e66a4740bdd552b5cb5755c33 (by decide +kernel)) (k 5 7 11 0x139d39570abc9d21986d86f231caa85372df2d417ed5ac337ae66cd02cdf4b0cc9996d2cc8c96b972b34f5c163fbe493786e033217c320b963642f9a86128d71ac279918d6bdceeb91fedb9e8576b37daeed5185404266e5aadd5aaf71a496f5c5305f2e27b28657bd96b95ac56c8c5456c8c89a9461594d6af4accfce392bc010ea6850151e470cd8b (by decide +kernel))) (s 107 (k 5 5 7 0x5b72aef1513d730cf47b45cae5cbcf0ce06d0ea91ae5299719a257990c2b (by decide +kernel)) (s 147 (k 5 6 8 0x156ef65064d68db689eea35ff6db34735ed33593b90de8172ec5ac2b4cdafca8e8f9b5fc1f09ee46ba67eb8d7237c8d26606e5813 (by decide +kernel)) (s 167 (k 5 7 11 0x56406e9deb6cf9f3345ed32ad643c5818a830ccf3b5a0d942f0262e9cb685679026ecc55069fb3421815f2813b2c86894d7ace925b42bc51ac54ac0bbb30ce9e1b96d0acf3c009d97c4c5602e507a7bef2abc7ca4d7ad1c97b4ff693009833 (by decide +kernel)) (k 5 7 11 0x12b44f4619f25cb4f5344f7652619ad643e53ae05c6ba49af9d7259f75b65bcb2189346835cade270becf76202753432b91ac2bc9a37c9dc809c535daca191cdb2af3020aee6c9dc809d9749c50ef03414993a281772c6b9ac33241911f28de9404d92b94185e65d4ae51ac09c53e57a64b2719dd617dab1e65fe54af946b02765f136ce5eeba3751afa24fda69926e04c19d13 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p81 : Impossible (0x200000000800100200000000002000000000000, 0x202822222c2000202020200000000000000) :=
  (s 91 (s 112 (k 5 7 11 0xf2b48655741b0de0b0618accd506c143392fd4560f8665b64f056985c1316f4f7224b593d69c33d61b92a8fcbb593e188993d46c5996cd5548e248e755c66a248f14a3ca1ad2cfe92a91c4934d8aa9c17e97ad36f1f1982d06d16a23347896635e66b4b3e672ae242a15da91ed569b170e1f79a0f78f352dab (by decide +kernel)) (s 107 (k 5 5 8 0xb6cd0d6e9fcbf5ecf64fbe5775b912b53bed32d43 (by decide +kernel)) (s 87 (k 5 7 11 0x4d9cd1e4b458e66acaa5a4d95f6724a70db1df40149d450d8b7a70a0db21250e33c7a3d8d1218feb74d173953f8e675a7975b426d974762ccb72a05093206fd4edcfd698a7d382d6fc0b926e923c0f04a8fb9af3 (by decide +kernel)) (s 132 (k 5 7 11 0x9101f4a638c81ebb42fa2e598af8598ed6d52f6ae260ca2eab55d5576d5795b7351ad709cbc880e07bedf2222f78ca92568929bd7d96dab31aadf2f4c0552eb36dd99050dcb34cc4f633dfdb85d6a1983386b21db0b956f2c154b5572c2b518f3 (by decide +kernel)) (k 5 7 12 0x90a050516df8d4bcf9c2d5fd68be32dadb5abd4dcbf880c4bcf9b5513a56e6a32dbd4e94bdabd7a9e9ff3928ca5e04ccf4bd7a4d4a2ae32a36335bb0a52c06a30563daa860974c37450262de98ad33b8d3e65f2b75a8dd39795016bcdd267fce5f65d9cbe19c71476aaaa302d2b74e9e49d52b77f528e801357458f3 (by decide +kernel)))))) (s 133 (s 131 (k 5 6 9 0x65b1be73a50ed3eab6cbfbec686d858914c3be17c9a3fd63582568e805e1a6629222a63bd6ef39a3e9c090b12d93474a3a4d703 (by decide +kernel)) (s 61 (k 5 6 9 0x2940969062579cade4779ae7c0cf3a48311db73c5aa99ad93a782d5f33a491ec9d2e29e17eb34994cd9609d2f99827d74bc4cd73ced33494d0b (by decide +kernel)) (s 47 (k 5 6 9 0xe74f4a65b4c79097afa79533f69d28f3419e45ba65eb89f4772c09a8d12b3ea6b5665259e4b2f799712b2cc8ab (by decide +kernel)) (k 5 7 12 0x51a0b40b91619d2e979bd272ffcc8a623ba55518d8b27257e336cda4abcda65d3305a0e49fae9e57aa45854835e70b44a6f06cb6aa1aa74f6a54a8c00163cf93098a9585b27cd79cfc6f9b6ec5a754816a335a8a04ca9cb42cd6c9e19f66a7c9735ba36d7ea7956ca835e79984e8e8665aad53a1f69e25a70b6542ef98a5cf85a892ac09eb351ca11d24b3505a0302e2b1e627b (by decide +kernel))))) (s 79 (s 100 (k 5 6 11 0xf56216f6a02460f1456a953c53c59afad0d0fe1993058ac51ac54acc659154ae2f09c7864a46c9e3c56a354a0f0bb5160a5b2a30017c8c5315bab242f9ac2e66d9e1485f0c8b (by decide +kernel)) (s 118 (k 5 7 9 0x2d5f2c42cc66b242bfbd33c4290afc723d499fce7983a96e5d8de29cc0e1f2f0c57232df97ca2953e0fc31a60f9c669d79be46f972c6b3266b4168b405b6af053a635c176a37d338bb25cf046f73c2b0a6c91e6c9cae5fbdc96585fa9f562f470b9e0342c8b (by decide +kernel)) (k 5 8 14 0xa46b8d65ec992d4e80b692d2a797c95cf593ecd9254d53bcceb65ea992f0b2da2a34d4db237dd382d4e4b1483c661916ee5cb278a53a01aeb23795256aa67f551f1cc98aa515febc7649962cb8d4662c5af4b0b2cfe46b82d47898a41e33e26ea9795f6906d36fb28dad1938a95fb364e9febc3c67691e7e69bd90d705aad4bd56a5e036ca96f94a14bb0a835fb322c5235d53ca431ad929599351c93 (by decide +kernel)))) (s 139 (s 100 (k 5 6 11 0xeb5b2402b165a5d6856134ac4df7127c335a45f35b44e4fb535b259666bfa6eb59214420ac164e47c0e44adda642b1e784d268de45dd6855d3e02ce46eb4d40e3ce2b (by decide +kernel)) (k 5 7 11 0x16b3437b25d9d97d923de4982cde87daa1e74fb9c377c53258948486b62b16683046fc62a5536bb05227d4bcc52a7c24680725c723c850bf5ea9380f6629f2e55d48c9af351fa9ad5ee08d791b92fc943f8f2a35d0f4c8d723b2d9ad078e9991a17dce87037d6862cb9b42eb3592f15a0e4b (by decide +kernel))) (k 5 4 6 0x999cd1c2fe0dcd57d82ac4875e7430b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p82 : Impossible (0x200000000802100200000000000000000000000, 0x20282220242000202020202000000000000) :=
  (s 107 (k 5 6 14 0x11dae6af7c97222ed16773c19a70e27c9c67af97a66a443575f7a0d7ae09ed398752d19e66bbed705d2fabccd7741ac5f952f69e246b9676cfbaf066a7df1303d2d2b (by decide +kernel)) (k 5 8 11 0x15d3e66b50a84711d0d9ad3d8b75a2a07c1cd116a962f73d7ce0ecb151ac39162a8046a5b245927e646fae6fb46bdf269f6cd1d7b4ca686709facd653dc8d74cc50d765ce79235b9feb15d6ec1820667905ecdb369cd6758135dac94660cdf5bbd2c29a2f92ac56e1c68c6eb769c47963c6691725cd66b7952538d393c015878ffae337493c51132ac0b467bf9f9542970984a9cbf5ae61c464345f247a892dd70ef9aadc33cc0b9180d0b (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p83 : Impossible (0x200000000800180200000000000000000000000, 0x20282222242000202020202000000000000) :=
  (s 107 (k 5 6 12 0x16d01ae9ee65b58bbac570e233572cb3098664913d370a23daa8c36c33aa705f261ba2c371665b446aced454af8664911d5c960ac5d29eb (by decide +kernel)) (s 77 (k 5 7 11 0xd9c2cee5946fe4d1a643703bed9acf28c336bea98338c94df2f0c03e3335bd349a37af70aed603577ce961bc214b593b168e10e90cf07633d13dc6814336c857c4d961323c2f922745abdaf69aa89c16d576ae332756e0c96cb7681789df0c7e5c4b5db6b6a989e99bed30fe72cbad96c89ec89ef30ad159bed60ff56b5fe4fef5c89e1de67c652ae8ba5f2e8c164386783 (by decide +kernel)) (s 147 (k 5 7 10 0xa4af7a4d9702e169becda68175de4999096b6d26f0b0ba248e1bdb56678523b260b3782e0c28e98d699ace17c3c207c97d5bcc164ba80f24817926640e755da9b6bf9e67990e5831ae06e9b2ee9b2e635083 (by decide +kernel)) (s 157 (k 5 6 10 0x28de0458b4c6a3664ea388478560f1e6b1ac13279a23f6a32f49bf87034c91e070da4712683 (by decide +kernel)) (s 47 (k 5 6 8 0xa4a3b5d24c6e479a9b82198a81751b25896d17cff5c9a2ebb6937cff5090dcb1ac14580e1c69ccd9a02703 (by decide +kernel)) (s 37 (k 5 7 12 0x226b804a4edf4922f0632cdb900d93fa813127f507381824c02c7c960933d102c59104d31c9a3e4b1cddb6db204aced332df25588ac5ff32da2b8cc16905e70d0fc635d285ed364f02683 (by decide +kernel)) (k 5 7 11 0x109e54ac9249e0941ce062b7535bc0e20f932432f493af437502c6b84f01bef38b0324c9316cb6041add50623be4d140404cf0768a30897259f4618c9205da68170e7036c91c2f86cb81341bed6c81fcbbd3066be5de815f24930ad46cb69d6c098d6cce32090487381d257bd240b41d2e300bcbbd30e041af6b (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p84 : Impossible (0x200000000800100200000000000000000000000, 0x202822222c2000202020202000000000000) :=
  (s 91 (s 107 (k 5 6 13 0x938489dac521ff12daee34af42cceb315a4fbc1f939c966eb9ad2d1ec748e754d585b64bc18fec0680dce78d4393d3b4b8d5ef95c79a274ab9b7fa546e351943c189ec530df0e0ccb3410273 (by decide +kernel)) (s 87 (k 5 7 12 0x25225cce5b687b5cb685759748170a9430060ed77481f590181385954b3a05665bf2d15990e0f7cba2f13252be833386754eb3e931ccd2db74d46535dbe27b9d0c2bacf0b9b5decbe2a44c4f2dbe598c5682e56a32daa474a180d15c8b7d721c57260087b9a3b31959bd17b921b2c94d3918cd0ef5dc4981783 (by decide +kernel)) (s 77 (s 112 (k 5 4 4 0x25722a55af3fcd91ab (by decide +kernel)) (s 132 (k 5 6 10 0x2b2178205965ab93b4f569d765de7832489efd539aa81c19ed6495e12f4b34ccf994d2ad76d5f64cc7c95ca56d555c169b95c355eeb5e6a3 (by decide +kernel)) (k 5 8 12 0x1087769ae9c1dc369b162f365b4f8b0d4f9826af3e6f3052acf2a5b7a83a783076f7db8156ab7ea2412cc62b6b2bcea8a34ad14f889b26746af939dfd42b02b5862a9acd3c662c15a14b4d79dcd0e2f0127cf1357824f9ef3052acf2a006d0ce9e0ed51bc644999ed7ae37e915c4e327de0fb49565786656ccd46890546e15c2a302e16e77249132489efd539b2f9ebdf9354c19ed6958ff45809de1f387afb26746ae8b (by decide +kernel)))) (k 5 7 11 0x2d768e68561f89dadad76c1980d8669c20c12f0e034c3560361ea4161f898316b21d2f1741fe42ffca7301a2dfaae99cf9fd6037d4cf34fc97b80d8c83c7d9e639a78bf5e5e0c06f299e69c3e5af744e28178339bf7f04ad6b21faad2328931c2b4e69f920f0b (by decide +kernel))))) (s 79 (s 87 (k 5 7 12 0x27254e46ca1df3277229d06164bd22f19fac9e197b78f69b340e7e9c2645d0c2f15a478d71a8cba46bbe5c9e535662b4cbbe58d18d17c9158bc2e3492c0bac99cc98acc12116a915b17996fcb45911434c12675127726c81f158d603 (by decide +kernel)) (s 77 (k 5 6 9 0x9973d4f2481c4b068e6a000bb67eaa741a5ccd4607309cacdedbe533cf32196df0627b54dae75ad354be2647aa82489b9006671954e9785d6ed26ed3af9a7ae5b66ad9833 (by decide +kernel)) (s 147 (k 5 7 12 0x1d592cdf898cd78ab70fcae493a65735fc8141c3de7f0fb2c6b071bfa99381a8da69d0159bd972da74c6bf5f5061932281d0c1870bc8e1872487381a657bed06921f315da90d6b24d5770fb2c16060a17f0b2635816bb65b92e672bc9113150aec9f670b2bdedaddc5683 (by decide +kernel)) (s 157 (s 112 (k 5 4 5 0x5b378b056897b266b39eac0a2b (by decide +kernel)) (s 122 (k 5 6 9 0x4c98f5848d2240493f67ea64ed55203c66a3054f97c96296649993971998cab25eb1fb9c553f79e0d3262b3899ae76d9731873c5c6e40cb605ad2bb5e2fd5e1355b1ac0b (by decide +kernel)) (k 5 7 11 0x3034ab05aa00016d34af8cf002ef698d9b8b558245e5639d44e5fc4e48558af54f01c5eb595e69415816b590e0683d5bcd120706f378707aaab60b878afaecb2ce5f5991d9353c6693f1c9c8739ce0eab627ebb5deea9b2ed6c9be6cfc188ecc3a51f318b65ba6c9f1302c6b (by decide +kernel)))) (k 5 7 11 0x643bf246bc1c09339177254a1ecb45c18aa519d16fb927e19856ccd5367e0dae168de80cbc372586e6412eb74365ea3e8a49b86feb60be522c2b75da86c88f12e3215f0f89f291cd7968635a8dda81833 (by decide +kernel)))))) (s 61 (k 5 7 9 0x15d2eaf6ac5b2786c981691620cd70f348a37eb02b92cb307408a8bacc3377f130ac3377a96559169923f8026cfda60c6568873993c086b6cc0f060b5d70623fe20deaabdc102d07a5ed699b2cc99bfb9a66c9ae68e837c8e643e3792038df7c85156c1f674392e131dcc365c6f13c6eb97ce02adb928615daee6d6956ed37cf06032ad0b (by decide +kernel)) (k 5 6 8 0xb9daf99c18f19267538035a0dcd6e73166834daca65e1c93d78f32ac4faa381af0e27ebea51b249462189e003cc0b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p85 : Impossible (0x20000000000802100200200000000000000000000, 0x200020282220242000000000000000000000000) :=
  (s 107 (s 120 (k 5 7 14 0x21afdd4e89804321aa77ef0047b75b46634afcbcaedf95abd33704cd176f4cb2be5ae34d9713532a6b36cb49abb0cce79cbcce6981ad33e6eb47b172b99a4de66060b0d26f4f09f3ccad790220654f130762c8b (by decide +kernel)) (k 5 7 11 0xd497b83b593be48f55e8e36b975afa9abd476a7ca27a21de63383848572371c2b1e338caa21e656685ee391f5729beccb74a311795385364b8d5eacf9f2d47c4117a92ae644e666dbb574e1f322855eee02990ed5ce15cd254a4fd822e476a690a793db2d26ae7cd8663 (by decide +kernel))) (s 147 (s 112 (k 5 6 9 0x85d6a3fd7d56a7255157ea98d76b8023e74b0190cf22b57c298c5406bcc11a749ebc00d6c364b1faff39025abdc18e2b (by decide +kernel)) (k 5 7 12 0x2a927c0f51f842f1a4e5c6abe5b168e53d7b1e65f3daab7dc08ecc93b9df14abe44ecbf9b67856e3d524d149490e3e2c56e7a8d9975dbb9efb85197648a9c597a30e70304936354365246803700b80edd2d614971d240649ba8dbe4afb3f4b464abb5f3a3b571d56b9c669e4bced5c6633480d46b5820926eb249af804e3f53ade380ea36635f251f3004faf00eb456cb71a8c6b (by decide +kernel))) (s 167 (s 37 (k 5 6 11 0xcea855f3c573aaa578ae7d50bc8fda4af1629cf194ac39c0d05243bf51f1add9b24768d20f4b (by decide +kernel)) (k 5 7 14 0x6296569c83da043da0711de52acb2c805ac867b5ceaa47dafd67495a259458be2c66883660b42af3c3b2c39dace4466dd6b819ed03be6af00c38a41964ebeaf971eaf4a8501ca56b219a5ce694add6eae2957db2c916c76df289bb395b2c66821445bb5a266cc39ce4122c0d13366b5c0e120705871483a4e9034976fa41dba8d9652680c93635eb3 (by decide +kernel))) (s 177 (s 37 (k 5 7 12 0x75e6e803217db3b523f997cf5529d68ad22dce2b52b84dac248116e3b54ac39c0d03abaff7a4f8c3bf51bc5518d6ecc93b2a9791e5cdd46af9aad46043f09e1449b9608eed5831e49d64df3e1f337555757185647ed1277470e99e0c54681c38d20f4b (by decide +kernel)) (k 5 7 12 0x1a645ad4aeafd1e99cc1321fce7199d3848f0787037ce018b95aa4ac12205c747a88c98d6b21a24cbec7c24d245b8f32959a7068d3721dc7c562dee159d1cd018739cce4d40173367816b8182036ab41b630652c7b8e060adf348500c590c9267352ef09a4de801b0301b0f54a300d51c568375b33707a40f2ba80c3b751b040bc65c72449b75b0a59fb2f49d6e11d9a8c6b (by decide +kernel))) (k 5 7 11 0x18a9cb511dc92ae66c59670f15925171cd7625523d8257ab8916d18d552b84a806b590d12c7bad63dc76ac7b04addbc50b3d5e49dbaa91e15e0dd6b1ee74a76e692ef14cd269a8d9cd2a24de0c3994d2ef15eb2e72ac1ad70394f9eaf24c0db3f5444981f50937692eeebe763e2af9838ae30ed82e093751b84f1d2697761a8c6b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p86 : Impossible (0x2000000000000802100200200000000000000000000, 0x20200020282220242000000000000000000000000) :=
  (s 107 (s 135 (k 5 7 11 0x6ad9f3965acb6f3645bd5fa615e0db541b5bb998963413dc177cb91ed53b9117ff245fd51a6a772b2c154ee445fbe78fb1fdce42f1553b9590566dc3852573e5e6c8b7e923fd3cce1c69b533da334b26cdd9fe75505e6c8be6ae5fe9d9623 (by decide +kernel)) (k 5 7 11 0xcb97949df57ca9dec4fab51acb6029a2d0a1f33191f5756859e89a2e9d8b953155aadc77ea91cc9c2d0c29a26a3b0b1cd6955c2b1362e462b4365bbcdbcf917c49eb33ad0f9f664ec5a568358896a9f0bc9d89c2c5c86c9ec8533c9f30db7df3dba362ec6c3 (by decide +kernel))) (s 112 (s 111 (k 5 5 7 0x8b9e17ab4ae89b04166af770630a6cb7afdae7223ce8a8d4b (by decide +kernel)) (s 123 (k 5 6 11 0x10ae091f17e6a95e09a1752c954fd1b5f7715bc92d2afc705bafde9403b10d54b3dbb5faad362d15ae25b5e3416b7382c16b175262d56d3a30a763 (by decide +kernel)) (k 5 7 10 0x179450b95307eba36c3ceb342744d94cecaa30a60b40e8b9d69acdebe0ea362db6aed1621336e43529ed749b2b5a3d9c9685ef598ed41bfa44e84d6992d4a2d189f24b6cf0abad28c47ad46a5de772274a6b4440f3354b51a6df6bbadd6e29a07abca6bd58fafbcdaa96e4fe9de6f2abd580d958929aad47746c5e971cb3955eee288c3130a643 (by decide +kernel)))) (s 122 (s 147 (k 5 6 9 0x5e5cea7ebc079c768104f7392b9cabab016335d5f2f17a9eab350190ea3a0d8d80af9e2be7a13fcbb771c5663 (by decide +kernel)) (k 5 7 12 0x10a6be3856e6a9b6557f169b77388d803324db04f21a27f2526eecc54ab89fcd9b6d73d13156e6236084ed221862591183354b1eb7be7119d1a6735bb478f4a78bb4267cefba23cea016abd4d1257a9cc9b761a94c4ee385239560362d13cb0c93094bf1018338278a1744efc5fb710b8978837c509b166ce86b73106788842694f6b (by decide +kernel))) (s 92 (k 5 7 13 0x2d349a48f6c831f18260cdb9887762f5194057a5ac7a481ca98215ecf719f3fc857b3e92c352e12a58a173e7ccc7770aa7ed63f7eaa17b3d82970a425207ba62c31b5c13aae9e61cbfa9752abec4c39eaa9feb0a714f168387b112e72e30a63b506b012e142bb8cf9fe43815dc6f559d86a5d6ee1510f5f08174aed9e906dbcd57cb98ed1da84c8733125261a53 (by decide +kernel)) (s 132 (s 72 (k 5 6 11 0x7aaed7af46e64f9c5667b510e34477b8ff25b65b81ab40ede26e538c2c85ee4034079594dbafa5e0096c1f55f8cc6b32492579e132aed4f695e2304182e430ceb (by decide +kernel)) (s 62 (k 5 7 12 0x1edeca53c52ba2c5b7384fbb1e88dce27a9e6f144529a264867926cb1f0f6a7c13b8e57a92b2aeeb7f95265b89f38278b73addeaef7b3c97d30679934a37e546e55dd6f33f4c369d313cedfcd8e430d09aab9d5351b054b34a24ab7ad1fada8ef53eb8589aa733fe1e8f9c537cb9f57eb621f3542f7e75bb13e9b30db47caca9772aec66129853 (by decide +kernel)) (k 5 7 13 0x45b44f5b2fd36728fe108be65db8312be8d5295d8948d9dd7cd3aae4ff203fa61b4e988c0682a9e94e86a92a4cf04cf9b0e93334a9a96aaf7b3f54fbe1089fab8cae29d254f7c8fff5967b8eb76a9a670d73d966cf5726b9dd98122929853 (by decide +kernel)))) (k 5 7 9 0x6ab285ea5a285e6901b0fd4d549ebc6e9538daed9f78acc76ac7abe551546c4cd7c7ca17a972331a0425a2db954a1fd92d8dabc7ae731598c76dde17cad1c46e305e2aac1792a1711c2b405b23d6655daaaeb706e233ae8b (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p87 : Impossible (0x2000802100200200000000000000000000, 0x2020200020282220242000000000000000000000000) :=
  (s 177 (k 5 6 11 0x24e916539396eec5bb3ecd336aec351698d8680c681942f39448081a02a7041903b7362d46e6586af761a8ccafbadfd0860b58f23e06959b37ca55a4d897e1eed237aac110be1c8fd24ada9a53 (by decide +kernel)) (k 5 7 12 0x2ad4bc33042ae84f369372ee85d49299e7d5d9c423b64fadb5c833609f435299e47bed9c388ed9227d9704c19e64592926e5cd4b15b689d8b839e5066cf15aba533ca93ae29ccd30740259b34a62ef322c21a5cc86d929715d2827d2c90c76a0cd9c13427ea27e2a1723c32259b3c71f0a9b76a290fee92ea2311da536e783b (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p88 : Impossible (0x200000802100200200000000000000000000, 0x2020200022282220242000000000000000000000000) :=
  (s 177 (s 149 (k 5 8 13 0x1d7cf6725518282f57fce926ae335eadd4ca463972d9319819d3aac723922d2b94bb73603252ea4db2afad17460324850e6a3ba7cca57832cef78399057e4c72534870560ddc6391dd6ddb6e65d98776dba34270b616a13750666cc4623b41a4b47f0e0bc0db10741adda9aad5a50d0c9061d3bcf82547413c7382f99c2b5208d7af3572d12a7839d3aac92b5d2b85e0032672b74f19822578742e536af83eaa0ddb853048f88d789b571c0c19bf3 (by decide +kernel)) (s 65 (k 5 7 10 0xd5c513b8052ae8bcca82ae1447b3ccc39c6693f65cc5ac872b256badd08232c8b36dbbde337cf07edb7c4c11b8f33254455c0ed508b5d406d250190e158b8061a0c145bc972a378cc96db64e2cfc982fdf1b5f365e0f1b8d164ff7c2df1b908ccb (by decide +kernel)) (k 5 8 12 0x4ad19ee65d995334e1c3365896ea2b8741db7b20af102e1911e2d7663911c4aecb2ca9e2876ae3982c4b0cb09495e4b7c64394f0d560f5a6158eedd68edde21c6b066459710732066eb5e6c1f83ece96c92cb881833e26535ce17838729a0cdd4cbb66ea179277bd9ce907db3e26c98e41f396e6fccd2540cb82a0e6889fe25c1395baddd75bd9c4b6e35342623b44a859420642b26e1912e098642908dc0c896d4c36daad7bcdc720b1ddf33 (by decide +kernel)))) (s 185 (s 107 (k 5 8 14 0x124f305f580ced576db3be713f5abe0beb2d706c136e72bac0676b65dae97c5b670f99fafbde05b371abcb6fc4cf375cef34b9f077aa77c134272a15a7e65dbca856a439bf4ad71591947c592a83053ac9b66930df1623b94c975f1b7a8a48cd56f822f6782e0dc714fd47bffc8efea4f8a89cfe4777512c4f705c7f4a8e7d150136c889c721192fa569ca947de68b371233cdf7f430e0b367eaebf5d3b90d56cac1e204b91a53 (by decide +kernel)) (s 167 (k 5 7 12 0x6ad56725b7e0e801bb243365e919744fa772033e2d93c7df2d44fa7f532ce1c9833b5e2be697c4e728837ecd961cfd68f5ac8edb6d41b88f4a076ae01b98db2d0623b7564966c164cd3ea4606937ab7303bcdb26568540eab61cc33a921e8c32f58eec155b0d4f489c39ea56b2182d1e0d8e073b4a689c8e03419b3 (by decide +kernel)) (k 5 8 13 0xd9a27a21356b21ea9e68b2035a2d9db47d812e06696cad10c1c5a2c80d72b44089c87d963e0c92c71ad071b5ce74d95a21fcdc571e2d16406b3532fa57139645982e37a271c0d06fa7058cf3a3c606838260ccf26a49a2c6fc4d44703c50783b353581e2836a7f9f6f6713d16a2de0a5eb11d9a27a532e783ba4db70c88fcba90efcf29c3668c1f59b6d3609d2b9736a78bb3cf1fd223f9a6ae304c738a2c6b55a95c4e43f52389d820e09a13 (by decide +kernel)))) (s 107 (k 5 5 8 0xa45d7e17d149f41b6ba4ec04fb1ea88fe4ec04fc4a5703 (by decide +kernel)) (s 147 (k 5 7 11 0x33371f12348574944dc7f59e94ad12f17727465b0caf30ac77799a4bb712c568ac75e00b9e2ba95312fbdc8ab448099d38e29da51690e33d7802af6a25c0f1419b3c1b836c37ec11c0e87a1fd8a8ffdf89ce927425a53 (by decide +kernel)) (k 5 7 11 0x66d1295ac38847679208b4567c7068344801add42fe055d169b73ac1aa1588edd54fc7f4ad78025d968b52bbf38260cf149bf26a3ea515f9294c6bc4bbb88afaa94e52a0d9c0cd54886b0d07fb510dca5bad566ae8b04e7052c7763b5299e4af0c88c183b5399b3c5d9e78fc921ca44fb07405b7fb81338afea94c6b3521eb7fd9669461a0e09a13 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p89 : Impossible (0x802100200200000000000000000000, 0x2020200222282220242000000000000000000000000) :=
  (s 149 (s 177 (s 107 (k 5 6 11 0x42832cbe67d5519ad5ec431d9f3df61ae1b0dc660a6990ea3b434e4b5fb88ddb05ca6833c1b8e163b917f1d5c8c36f0d3a31b0e36ae48bf49f35aadf9e3a3ccc0d2b (by decide +kernel)) (s 147 (k 5 6 8 0x1edb0db34156b15423b741d87dc60d26df073d5a8da81ad941b9d1a5f9c2d57dea59a209b265869d1daec4b (by decide +kernel)) (s 57 (k 5 7 11 0xdb46355f5413bad11aa2f8c77b7b0da2d61c3173254d13638c8b9a78a5643c40be20ce102f831ad13c9776388f44f7023c1d9e693c38dadb5c6236a72905e3e73c491322e071915aeddc6db0d988c80ad96e0410c315aedcd827604a45c5683 (by decide +kernel)) (k 5 8 16 0x1d5dba26cc15b924024291f798a1df8d0148f71d4770734f16b9e57c1e95c661b0dc6555b9cd3954ad6b21924efe063b142bf9ae7548291f34c76896e74a76609b355a8fe0c39e2e0fe0947e2917e16b8182491a30e28923471e341badd5c1e90d7acf1476b9c46ab35c4ee7656095aac1710e7c52b5ac868901c7603582d1f55f3ce0c96abfc90ae36f90db88dc6356ac12b81833 (by decide +kernel))))) (s 185 (s 107 (k 5 7 11 0xe533a572926befa833b299d2b267d99a7805254acc6cb05d93e6432a6cb29befc509360c3398d73a8d46dae0da3514e1add86dfa6434e70965fbc978d86f953b57eef23c8d6c799c38cd1198d4b (by decide +kernel)) (k 5 7 13 0x153914abe56b07a7229c6940ca6f3f8d338a2ad6b21aa75707c7840b90618d78a2e324b1c6b4192f1eaf83a064f1c862b002fd511a73c552fd50e199a634ea95b0e09ca6db89e05e16f00cb0f07749e3a06a68b7f689e02082ee8d9e2b12f07ef926e2a272e714d4f13c8112b33b24d5810f59e2a88acc9e2ec9379fa26037e39353bb9c46434693ea2361a0e09a13 (by decide +kernel))) (s 193 (s 73 (k 5 6 8 0x1c85e390bdc6391cd9f810f141b9d34e76b8ae321ab2a25c8f55d44b3a614e1e10c8c4f1c98f25e25056c3 (by decide +kernel)) (s 31 (k 5 5 8 0x64a2c109e2aab591c6b12281b73c62f9aeb792cd7818d05361ba72ae736c296e0cb (by decide +kernel)) (s 17 (k 5 7 11 0x575506491aca685ee71a6c813d78ee3c1c1329ae72ce2fcb2887381a006717b9d63b02f15deee706e23366dcf3387027af97ab8c16ef03edadb62bf573c134188d09dac2d420136da05e9215b8c29da8cd61bc549bd192d450bb6de2d4bb18cdd5c1c0ccb (by decide +kernel)) (k 5 7 12 0x6314c906eea84cc8a9e2eb2795033f532c7b788ef5932595033427f364f1d5b9e4a9a91a58452a419b7355b8ad4d155bfb419f16a37878bb54b73426698521fe0d31da1048ab97315abf0bc03a0136db7ddb6813d6e19766db4c70ee0adc614d193fabd70c9dea937a780f354fb19978fb (by decide +kernel))))) (s 107 (k 5 7 11 0x276f50cd82ea12bc3edd7ff3e5f8be9b2f97add90e32c4d3cd7354ae4655cb307ba91ceb0ad1d3daffcfb15bdbcffd300822d4b31b9915b14c182332e917d58fde00a9df054ccc6d332f29b75833c1f64b275856e3 (by decide +kernel)) (k 5 7 11 0x169c7eb9c4644c2288fd92cde6dc8b4cb30791f6d06cbe4782c554a4f4eea982ed77aa2266f0cabaad326635ce349ce098aa541745b14477388cb2c36e60cf16ee49f2eec0c9b345c62adccc982d36e276ee45aad02725c08c8f49c1c76035e25432623dbc7e9a0e09a13 (by decide +kernel)))))) (s 177 (k 5 7 13 0x1491ca9c7763bd73d9f5bb054eb53986aab83bb1cd9f5bb851c88ed86837b2cd9b8f93f782d1ddd6e1aec364b07b3c2c88a31897d9c9fc13481693f57e3eed7afcce1d0988ed76ba957d9beff66a3649b1deb9c29cb4622cbadf82ad2f214a4db64596be4dc79c72e58e52f1cdb7c1851d623b85a5913dc2d33c474ce36c1db265d966cc8bbc91f35c8f0817ebc540635c289e1445adc8deaf22e07c3 (by decide +kernel)) (s 185 (k 5 6 10 0x3275bc519723e2f4d477e4732684cd6088e6b835ef31a5665e4d42e271ab53542e2341c0df489fcb32d4bc5b07d86dca94d3ecf66f375bbb334fb2430efab05c860c6b3c9d125c904e07c3 (by decide +kernel)) (s 193 (k 5 7 10 0x1ca9fceea6b71bb1c2d465039918662b31c2de468cea2c36a9f2c86598da8c72e2b8e4925cc968575bb1cf9c72e58650b850c8eb366458e794cf9668ac4df2e467933d3bcd0e12d702b25d9e35a299ed569a0ec6f98a23a02ad4b9c817c6e27ea90c77b5b81529cb8ef3689a4f5e3bb25b14febc03584db0604f3485344b7722e07c3 (by decide +kernel)) (k 5 7 10 0x1938a6dc8b64daa970b345a73c099b6435f0c19a35bab7a64f17e7df16d97f89d5023322cb315cd905eb7adce93c71ac544e8352d09a27cbd6fc8f0a84acb3e7728afd979b57c8eb760ac5eebe69a4d9a64f5582c0cd9917f9d16b693e45d6f74e6352ccb (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p90 : Impossible (0x20800100200200000000000000000000, 0x200020282222242000000000000000000000000) :=
  (s 161 (s 107 (k 5 7 12 0xcc94a9b2ca56d772abdd28b2c56598ec464aa21c3a0ed541ad0e0be4916a911bf36cd65f94106739574a0c89c2d1f050aa7916a3b3f93236a3ea1fb9d2299a8efcd6eba248b6b924fa92b38a765e0cc68570ae3694d31db977e09f5f995d9f2b7b3042af8ac1379d966cc46e3 (by decide +kernel)) (s 147 (k 5 7 10 0xca9fcf23866d73f05609a970db5c2b5b8c762afcd4604c57412f9e3543f541b8f562fa3fd3659ce87bca9f00170ce9eca76a9c2b71f964382e93497e76ae32bc87a49267e55bd73cd4ab010ed8ba198de4a8f2f92c5d1c6bb563a0c8b (by decide +kernel)) (k 5 7 10 0x221922e964f2eec9b0ee0c336fb026236bd1a47e9e1e4ad643e48d6a3449148371a39cf380a3eaea957b443d545f8bddc0567b4068384ed11c4ed91be876a8b001a0f59b739cb518d05be28fa2e27b8cc9c8d22725cf471acd5f88322c1d524a8d4aa26dc2ac87eb61f60d5471acc681229d2fddc59ee97ef838278dbfe16c3744d07b5a13 (by decide +kernel)))) (s 177 (s 91 (k 5 7 11 0xb5c7c23f3563ff9af7354ae145166e931a36aed768f6b8f5ba2ed564a9c60ce113fe6b16bdc06a84acd45bb563ce8b84990c6d6b701ae7b533b560cc06eb7d5dbc19ad7434d52b55c7c23ffa2f38743563cc87fb45488c7e3ce13add5479af3708385256dae76a694d881796937f3672e3aac157b92c9dc76322ccb (by decide +kernel)) (s 85 (k 5 6 11 0x294926594d1541896736a8cfe711e866cba2d5351f0db41068c29b250814a4d96d4673e664ec3bb375becd76657dada1b160b45c6d3a0d66a0b430665916aaf7a507740c922c161a436af6b (by decide +kernel)) (k 5 7 11 0x4cd6e0a74a0cd4735bfbe6195c8d615c968be793c320a3ccab0c937e526f83bf261963d55009f66aca0986f42b1e76bb64a00cda8f392cc765ce964f2cd9e55d28de8032db6298e35b54965cf6b94d875a69d06b0a7095ec95198fcf9c24168bf9a23a8e35a022f161a0c326a943ee586a0ec3634d5265c8e57a5635b5813 (by decide +kernel)))) (s 185 (s 91 (k 5 6 10 0x6a6a63f5ee943ce12ddc131ad7cd5eed46297e863f518f321a0d82f07bf3b217a4d01b7341a89610598fc79ce412a1e6bce1305e12dcdc683f5b3d96b15d354a5149470a872ccb (by decide +kernel)) (k 5 8 12 0x542191a95e2a830a62a579f31ca8dc9576b441b4cbec06bc5e85ea0cba1c16a953fcda1faaa54e14e8b350561431ac368579ca9c02968384bf3a947516b459ad642f61431afe6837124520e0b0266b677e66dc199e0afdc1b92837c199e2b79f8a05a1a0b5b1551b54e8c29aa42b99cf9993358a43ba50f65b254edb54091061584db3c26e0c8bc22ae4d476b2a24e290665c16e3 (by decide +kernel))) (s 193 (s 107 (k 5 6 8 0x19920cba54634382c89f9dedc3a5754e1d2b99354a8859ce0d1a0e0b71829ac57a78498fdf819a1a3266895ef397efa771d26e13275efd9bafa5083138ec623 (by decide +kernel)) (s 77 (k 5 7 10 0x3242f93e9416c1e57d97b5c25555739f8c9695ee5aa8560b58fe70127ed65cc06e3e11f9264be33b5247b6738fb11dc26ebed4244bfe6bcef279dab182d9c599aed68dab2cc288efa2f301b6785a8df46d590dd2aabcd0623 (by decide +kernel)) (s 147 (k 5 7 12 0x67d64f8a1deb358ac09f28662b71aac242f1db74178d74371b678529e125474a1ade634e9471ad558faded47d87148302703589550f65aaa1c2b71c161bd023f0af0579bf5e9234d8ba182bf73a51c6b84a0c8b (by decide +kernel)) (k 5 8 11 0x2922ca3d2b8d558fb7988612a35ac867949b7df31c9ea354a6df2a3ea3eba5a2e8635ea89dabe295d48c9eac17d94a6d68331b4ae3da55f3f6fd501b65d90c7abab5599e12a35ac86493127a8d5aae0b58ed41ce8635fa9971db8dc418fd171c1679b3d86d683826d368faa57ed10e9221c05f880d067921cb5b791c6a92e04b8520f5990da3eaad6de43d501b88ee82c39df28e35d24768136b54daa96e3f56035a0c19b73 (by decide +kernel))))) (s 133 (k 5 7 12 0x18b86ae192e69ddb2fc0cd8c40968b48e820b2c95eb447451afb283b5daa91d009f8c176bfc50e4cd29b2dd510634af5ac866368381ae7263586838274a9dc3225d24a9aa50e4dc76a734a684db3cb758ab92b5e95e8b55a43118f3 (by decide +kernel)) (k 5 7 11 0x1164b701b9251419d949e65c1ec34c88b21b471bc1bc24dc36d1d399978b50b9911694df98653914dc864f32e0ff533c8b45a22182e9dccb1c91694dc62a8b80bd12380d0679dc95f41fbdab8e0b452080460ccf26dd2bf2d5965abc98f36cd1cd7bb916a983c9245b8e169b0f24ddf9ce74ee3119976bb (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p91 : Impossible (0x20000002000800100200200000000000000000000, 0x2000202a2222242000000000000000000000000) :=
  (s 57 (s 112 (s 177 (k 5 5 7 0x1799cd5ed5b9f56afead56b81a31acdbbd8ed403 (by decide +kernel)) (k 5 8 14 0x429dc4bd2526b573add4efc3dc5355ae29f7dd31cadd2eaf798ed6bdc7337cea782d319cd01d0e1fbe031eafea34893349a71f08ecd652635c80eeb6a37f99a80300b6030eafea348931eddc6e148126d0c72553deb31a23d648f6efb793dccf1713d99331ef3a599b87acb71ca6739cf8b66da6b9da46b01d0f1763ddb48f7eab15b67d29ac715965d56e39c89fab67e9557d5e24d38f8476698af430bd92eb739d21ed98c92c7d26a01c13 (by decide +kernel))) (s 122 (s 167 (k 5 5 10 0x6ae73a91b8b2ca13ab65c3366334ab0687aa44ca29a3f87696446eccd9d90eb (by decide +kernel)) (s 177 (k 5 6 9 0x69a5456a74ce7399163b3139651d6644edceb2a60d1ce8b9cade3c678256278ca5e759b33db09beeeccf6c674e279d3d4e475bb311b516727eb348f13dd96e3 (by decide +kernel)) (k 5 7 13 0x2cb1e4792b9e36f5ee444c56967489f9f8d188f55abd52242e5675d2b9f121de3691311ea9d714f148f7389f77bdb1169731190d8ae59f443988f5d99d66cd540b8ed02151d783452c9d764d5713ac22765ca4dc48d989e95c564d9800743a553d153d2899fb34482518fd73227f4e1b3a4e1fcabf50062865959a033ad878bb (by decide +kernel)))) (k 5 8 14 0x1954fedb042cd13e48c6eab0548952b3ce3001d30ff8275c636c5aad0249d754cd234e32b96bd46e7fca5f75f33dffff251ff23dae36668904a37ca07f2f4689f8f847eab6eb6633c9f219cfd34e6e38260911edbaf98d12edca6d96e3a27936ce09d36e62354f179f8699d46eb5cbb4f1ee5aae451b4517e146d1c27390278fb11dc0dcbf944e6df023728da2a7440784c9204eeb66bd79ed1380ce995643f51504838d47ebaa03eb9cb9f540745d0c6b (by decide +kernel)))) (s 167 (k 5 8 14 0x45dbf1f2b44e6cd56cb05162d2a9257ad643f5f532db1e99e16421c7736738dd7121b311a5663442265b63c668d39c93784f9f8f7cddbd31c6336db9df25d2b0e7aa279a76fc7cad9a366ab65ad7034c9d4e58f5e7eb69018d37083949372a79e0ec93a7db432c5867f9f5619c4eb9ae526dd691def073ad2b59a871ab3a21dc68d9350385a6c9a3a603d66089e0ec782a4359a52b55d2e9237ba8de833a9ae32c2c9f13 (by decide +kernel)) (s 177 (k 5 7 12 0x453a2ca2b590db28a04dc03279281e8745c25c4910c6b4cb1ed48b54248b71e24db89ce92bd5a3ead1c3b751fa573926e94461ccd38df54b86dc46535ce0286b59a8177035c0d33654aa7a5920197344d86c3e36fb4cb1604e95c699b6ff34b99d6830714a992432077615304b99a66b62c3207a4c903d4c9361358e8703d46cc682c7973518d7b92bc921c5a839d695f13 (by decide +kernel)) (k 5 6 10 0x693a22744e7c9554ad8b8a4512ad556b218345471acd35924da5e9932d9a70699c497332f9a4d351bebc9360d2839a28926d2f45f865bc0b5a28d703 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p92 : Impossible (0x2000000002000800100200200000000000000000000, 0x202000202a2222242000000000000000000000000) :=
  (s 77 (k 5 8 13 0x5a5b68b34382bdecf92e5540053f3333609e9655c2dd2f9b1b493e6cecf4595a3f39f9d4117259732cb112a252bfe60e2528ab3a6cae94ee09732cfb7d3bd1b3c3d8932f9c029745a24eb8251b9528f81fcb749160af761a8ceebebb4e995643555200abe40c73a87c62d0982d722cf8f74e9a34ae57cf6ae062375a6a195e6d360177f67acc1695761a6ce36aa8b34bc19ba897005cc46db733836aceb (by decide +kernel)) (s 101 (k 5 6 10 0x109c3fcd0ed59a75b73c4bb99ca93324fca1c258e3b7ef1daa36ae89b7389d29773661ff16a6a74b47c4e869cd60ccf367df1f8eb43a576093f741e3889675a13 (by decide +kernel)) (s 149 (k 5 8 13 0x233195ac8faa358edc3fa2b538cb8e071924bd13341867c62436e6a9bafb67e9e257dd7fe8b591e946b85a69e3dab54b0d064344e0a9e4ce3f0356caa7b0e09fe44f334985df0356c289aa5ce27255261b73066a9f38244a97189d9718ad5a2775b3a1564324d1c6b31a57d2d3753d850cb3e0152fd7bbb0f17719c3fa2b536da2745ab71d13044fc4dce06cbe731aa3d512f39e54b1edfae2ec44ff44ff9d25eff3eaa8c07d341a13 (by decide +kernel)) (s 65 (k 5 7 13 0x6cc65c62b00478f1fe7005941195afeb0c90e2cd8ed21dc41cdb9966284eaab790f1fbab658813e8909458f61fa44b6e703f532e2567b9ce9060cd13ae4973b9a0dcf357d85495704c4f33488eb9c89cebe9eaf0d119d1d321b6dde466f9b9e33bdc130c4446627f8483384a7311a32b5b825ecd29a2322ceb819e6cf3a41a13 (by decide +kernel)) (s 177 (k 5 7 11 0x4e67204c412a565eb3dc6ea55cf9ce580173a70c5d577bbd0d9cb8e7335fd649b273c2db24ae7335d564592695fbbb36c9736ae3b48b1f1f0a998d43cd7c4d145ab07f375b6cfd30556eb7f45ac8699fbd8ed435d2f5763e95ce7ce060ccd2692e6d5cb3004e54ff2645db678108bccad11ca6d5e47c0c462a7ddab71a13 (by decide +kernel)) (k 5 7 12 0x1f91a8cd37448fea6abf789669f5119f38182e0e9068a492bd688634997eed9105ce070a55978f865f5482775212d548ee7754ac468b58987e949a1cdb3b911d9781ab066e344e354a5357be5f65b9fd251f55466b423c6ebff43a1d6439c9d20d09c13 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p93 : Impossible (0x200000000002000800100200200000000000000000000, 0x20202000202a2222242000000000000000000000000) :=
  (s 112 (k 5 7 14 0xd54e3e6db9d7aa55d432f7df51b0561bf5b07b16493500c5be5c66cc76b5f7dfa5b7deacd586d29d2d93d66eb66f45b61b0e3782d5f658b8a66ad7d93e278c64db953c9e8edb2e27bc5facdd513dff759b55f533277dd24fa88af2b64d39c670fe3b5af7ee046a62b628d5cb8e34a684e96d254e68932789fc1826c783278d65cd33ac60d4758f3 (by decide +kernel)) (s 122 (k 5 7 11 0xd53ae9515c7957d28aa50f32a7037544f42abb5aaa9780fadb9d0d2e3844d9d298fc7995362cb227abcab8adabd669d7042655cd297fdedccd9a3579571e645fe4d361f1a6350a77b569ce9694b99b30ff691bcc6e29d695b64ef6ada9acd73c55d36fb118285dab71a53 (by decide +kernel)) (s 132 (s 92 (k 5 3 4 0x64bb8864b (by decide +kernel)) (s 77 (k 5 5 9 0x55552aeaac795755555e6c5990fdc1695b508d552fd6e5911aaf9d2f61ccd6aceb (by decide +kernel)) (s 72 (k 5 6 10 0x52b9fd22304f6a50c675c2714a764849aaf12b51a97d30a8e31f623bd581a1dfc4f81106927439eb34aeeb7097074cab (by decide +kernel)) (k 5 7 10 0xa362ba501c7c23f51b75b50e3d5ccc53ccb9e552b366637d361b6a4a62384993552f4a764a4888c8871d24422e3c7d88ef32a36c36e7058b051baed5195a5775b3db619cec474caba5fa2773adb6c53f6aa50991775d3664d4a6db5fb88ec47d93381d5294ec9d94aee7139d5f6dab07ef2a1ed62e020b62c9755a6e3ef540bd95d6cab65aabe761b51d695873 (by decide +kernel))))) (k 5 7 11 0xb495f8b1f27973552ae095ec7957cc92e2ed56b1705a5709576ac4699d6f594bc460b0f32076aceb46669b0c6f9c4ee32ac16a849d3a1d2883ae95abd379a6c9732c9b711a675b8899ad59d63ce8b4505c29c192e1d2e1e7058743faff2db7a825b8249f8be79bc940743a2c6b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p94 : Impossible (0x2000800100200200000000000000000000, 0x2020202000202a2222242000000000000000000000000) :=
  (s 193 (s 77 (k 5 7 10 0x2966811621e53f52a0c64ff7ce7e3756380e4b2e73911ff904fc47f591733cb1e85c1fe79d79d6493a84ead2b366ab7eff209fa3528b982958b67254d09f247ff64bccd990c13cce44f24da57b92ef7fd2ae6cd16837dc8e7eabe4fb12d09b540c47099a27f92f648aaf9e666b59b0d2bcb20361a55d8f21c011be4169a2790cb3033cb120cb98ed83c6d2ee8313f06c361a276aceb (by decide +kernel)) (s 167 (k 5 7 13 0x8b9cd29dc8e336f8894d2aecb9a81ce5ef4189704a9ccd9f92272ad1688ffef3ad1c4efd51188ec39aadbac57aad26ce8b590d16967cf9609d86df7063b710758978a45c0d53c79d0d79cb8d066cd52a9c7da675580333dae780274263fbd481d94abf5f3d2848399e44e579d2d6473ca7796236381c65820c47694d32d92e739067002789e469baa5675d93 (by decide +kernel)) (s 57 (k 5 8 12 0x25e3ead10d6b349baad8612e56b8e1dff781574e02d7209c4b3674911fb574a669b270384957c7f9e4999e4d9e3f5298ed3ab268307fbe328f81b03454f719348fa37ea066ce950e745dec9a732490d3bf59d0d34c1c999773676412fd68e81598a636ae94f176d34ef69a279df8ce84a5ce35dd74e960af69aedda84f3acf69573dac555db1c2e6db2fe9a731190e561b27892eecb78b3ab18cd714341c13 (by decide +kernel)) (s 47 (s 187 (k 5 7 13 0xe49df8ca08a5114a6577c4581b311fdcd15a27c53b2ec8ab8df5446b590e72e7851ef9d19689516424b1ad56fad4e7736abf81c6917fac4b55b096197939a2ec11fa3435c725f5489d96259b3a56ae9c4a6cb6c9c0dd4eb8f3dac7d9ee306e927ce5c65ce964b93294599558e964f9cf16e28683 (by decide +kernel)) (k 5 7 10 0x2aa7754b5e94cd225a2d13e08f689f05d4e94f2c36a679a4fc1fd9ea6ababece4b971a9ad643a49e5c74ad5d29b66c98d70a7b5abd9c4b45a23f6bdaba5364810e8d26cd2964b5d90d6389e94b2173ecc5683 (by decide +kernel))) (k 5 5 6 0x2d37c3cdf0476e4687f714c76b53a9de25c1593 (by decide +kernel)))))) (s 77 (k 5 8 12 0x14aa7cd197559c99741896a982fe6d9ec01166325a0cb99e6abf65e78ed13e092bb5a27a9356233cb1e9658279f2063b4f34ddab419d6d91581a455ba45bb5e839cc9e5cf96954f8a5520cb495dd6d86b51d361b87d12eebff44bc872a2df13e5de52b6a8188ff6a5e5981ca89e25d0ed59d654d33a7822c43c9173aaee826f075e22d527512c550baf3f2c14ee2a25a935623bca026e5dd8ed53475a53 (by decide +kernel)) (s 57 (k 5 8 12 0x8b7f6896aa0de2ffbea9529cc49c70d37fc89345aff3896693c973c54e0a896e382714e16bd0e745dec9ee4882783ba506aae7f48ad466b42323eaa0e09953f5a4fa7292c743ca7cee3266ea27d5b7c9cd154a2da3edf60cdce64df20ddce8fd33a0d7a984561c0d52a9067a43dffa20c99e2ed112e9dd16973453ba968b5197c9a476a4e6e3251ac9a9dc86e9c0450b568312e09a53 (by decide +kernel)) (s 187 (k 5 7 13 0x14b35aa7c4e74a25a2406b5998d4e414d456694cbf7b2d808b5d9a52f31a2780e69120348116a4e62a258aa082dc7ea3423d669868a709225b576bb1daead559b2dc7b9b2119538a68b43265d396bbb274b4a5ce954b34c1c9b8ac011b538f54cbd2a739afd433c9aad4adf74aea234e625a53 (by decide +kernel)) (k 5 7 13 0x129fa6a73cd0254c4e0e79a4e70a87aae8d20a2d46b1daad31962189689e569a88635acd14ef053515a38f9526eb1d256834af5ac86346344f0469ce46b41daec76cd2aa1c16d1665d396bbb274a63787aa659398f6649991562bb5daa996554e6792bed76b590e964f94d0c6b85b937d4698d30e1476e8dab41a53 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p95 : Impossible (0x20000200000800100200200000000000000000000, 0x2000222a2222242000000000000000000000000) :=
  (s 103 (k 5 7 12 0x62b9c1c9b5973808264a41ffaeccff9a8df2a7abd99e5911274e233382839d2969a665bc8fc6917c968d3abe32958051d170a25dcfd52bd7b528f52992668b55f9d1abec779ebd69b0d0729a11b7928b95cb31024e53403b7248fa12ce470a17b0ccb (by decide +kernel)) (s 139 (k 5 7 13 0x3d21df16faa1381ba56bfac0ccbd52cbaade34e359bc4e89a67f814ca3bd7f8d0a4d6ab7cf208e0b4435e64abcdea50371ba88d09a8fc6fd0f2a44a95d166aa4eb7ce95f2df7a20973b4b245bf498da264b444262587361a27ad643452f4489f8a566344f05a95d1355be7a5edcf8985110a1644f6790a56ef8909c0caba129f391c971fe62a25f564bde2fe094d60b5bb9929683 (by decide +kernel)) (s 169 (k 5 7 13 0x106a0daad490eeac3616af0014d46c9e1a0a5cddbf57aac00576aac8fff8fc065d0d17abad7abc72a59a9001a0dc62baa0a53b381bad1d06d5e534068375060f4341c4db9cad4a1da0383cadc3fa9fea03418a8abb703a0e0983a38f83d1db9a13758eeeb43f54199623 (by decide +kernel)) (k 5 7 10 0x75e140f287f3d0250bf89d132543d06e68b614849178767a1345d4bb7e3d068b072571a2eaa0db9eb335a10715dca9c940f4381eaa0e89babad0f5506dcf899292a8c8e0a37c4fd102892af8bba228cd48bea79a80e87033da55faf600c1ec78e38bb52c94868342623 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p96 : Impossible (0x2000000200000800100200200000000000000000000, 0x202000222a2222242000000000000000000000000) :=
  (s 103 (k 5 7 12 0xb5a390d7cd5683bcd10f1032d6231e88792bd7a0fc6a3749668b4ca51ad10bee899644b99f74d1478591e516d36f3e832c89732fe9ad3d5a3e2436833eb8d2e374451c666fb54ae8bb53ef401b8d44538532ccd5163ce3340cb919aa2d4c3349b624a7af81b75df1957291269598d0bcb3e7d5768b955188ed60f6ac0643 (by decide +kernel)) (s 112 (k 5 7 12 0xf352bd9fcfd96275bd52f46de7e5227ea603d574ded4e7c59125344a51c8bfeaf12774d1483552893fa615eaba6f368b12888ba9de5c9f8d69fa6a92bde4af724b344af6266b44ea5fa8021fab9700d5a8d86f1efc23c3685fe9124d6a404fc6c29b7e2031b9af216831bbb579341827444262361a2249ac7ce8ad3aad16a0d51a962b5aaceb374ea589c0703 (by decide +kernel)) (s 118 (k 5 7 12 0x2b2d1a51f8d1cdd3a48f28868cbe9ba8b735a5591e0aea84c47a3b572e4d10d30d32e46f97cd1634a341aa781b8eab35a49ab8c7814c942bb9c6b05927020cb6276b549235722e639e2c08ea64e3353522db541cc846a5e34b67e5b3a908e0603 (by decide +kernel)) (s 124 (k 5 7 13 0x7a91e0b7d607b356bb48ffc7fb65d9079f15abf323cab048ad682916d572bfd3a51a7196a05c6f49feaf57853a2c121ad62b586dd665d0192d0bff245f2264b5dbe025b6785795f5635b0df1acb68884c8b41b45dab4cd5000a70371f8d4215fc917d45d1327ba7eb95fb22ff22da3a2c79fad10b2b592917d0bfe54b4a003cc8775d239d392894a78d6955b0da51e6a58a80e0623 (by decide +kernel)) (k 5 7 10 0x4ed9db27a2c943b8f326a97ca85c785351980c87f9464932d4e39296d901c0f129442f19ebd886ce729c7252c66bafd7ea44dc66582d1e0a0b4788c7996487ea950307d51f3d17ba00c3982881c39c0d12a4936735484d86f717988c79d8cab (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p97 : Impossible (0x200000800100200200000000000000000000, 0x20202000222a2222242000000000000000000000000) :=
  (s 177 (s 103 (s 107 (k 5 5 8 0x6af264e23b05a4ff5e0a0a24c4baab1de6867944ad36083 (by decide +kernel)) (s 112 (k 5 5 11 0x1076cf49a6a53299ab27cde53d7f9ec74984b8501de743ba2706b4e9546499a41b604b00c3 (by decide +kernel)) (k 5 7 14 0x1706f6606916d968d3aac028e55f2e3abc050cf202691569f25f88a579996f35c8e96ab9110999d3bd116e5469d5e9401474582a9ce6b4de265931db0e95869e68140614d3327509990a3899a98ee8b1e7b98e3d3520b9bd2613d12bd2b44af01cacaa5ff4559e4e9917c35081ddf3e7920f1d21ddc72995b25dc073eac4b9480ec689570a02b5823cd4643 (by decide +kernel)))) (s 139 (k 5 7 14 0x3a92b9ccb75adef5e9463fb2ed5869469adf9ae52bf9cc6d5e636afadfa138198d1af37ad6b99ce5f95fab1adc725291ee5921929d2af8188d460b57a0d4ae8f19edafed7afe262079caf53b38cfbdc825ca6d676e06e9378d2b2192f2b8c97ab13c16e312b819566a3b716a1046fcd1baade34a771d0c948f55a7150bd408f7f82555e3eac56b7ec3529bf7cca9c09cd683 (by decide +kernel)) (k 5 7 11 0xaa1c4fbcd853864f9e08615a2b57f926034315355a6830556f8c8e790103fc91ff207819579490c5abc040d29a8f135b45e281e074365ac0183d8c820da988f5454c7e3cc95ce659e494078f975ee63f1e65586d41b45fe486ab64e0b68bfc90c79fcdebc0b92db3dc635a8d06a2c4c050ea3ac055464ba75a0aa8dc78aadf3d9f1fb51f8e156430da17a830fad311a0e0b (by decide +kernel)))) (s 185 (s 103 (s 107 (k 5 6 11 0x7edea4a9539ae18975ca64feafc6199528fd1627b1128499644bfd7948904b5a7c961b7d81b8813dce8f5763d5a1c8e144f6c98fe16d9856c3 (by decide +kernel)) (s 112 (k 5 6 10 0x6d25ba7eacc6b2d57a9d1a307812c6c385a4bd2e7a74492dd605a9e8dd364c836f3513e30145d2d468e526c861b6f3f2992fd7ba6f3625ad3 (by decide +kernel)) (k 5 7 12 0x1b5f9f77afaeaa34d4fabc7bcf83f4c11a7436daa755b4305bcffd04b89cab1cbbaed6a0acc763cd174e09d3e3ad0a6eae0dea476a238bda8831d8f3a2d5668d6a3701d0d955a72705af8d1de6db254f5896895e95ca9500e8b19a79a2cf37df25be7d1c90f35b9bb851c61cc11e763042be28d75ad323cd4643 (by decide +kernel)))) (k 5 8 11 0x66cf05f6ec9c581d0c550704dd78f473c91d06dcdb6fe4aba708f00798e687295e354a63bf910c56a85a683f5a38f0d486c35cba9e00d6a9feb406a3d4b0dd1f1c0f6b45854a5d0e06b360fa761ae4d4f94f910d06d4c4608263f1e647d532cf3f3479957a358815c784b46b92d71c90d6a31cab16b92d051065b130143458f2b2454337cfa750e355f21190cf2886d12ea61cd33eb5bbd246814dc6e4dd3d4738832d69a0e0b (by decide +kernel))) (s 103 (s 107 (k 5 5 11 0x253e7adc47d386d711b7a9b6897deee7eabed88c74625d8e53d7ca448b4cb28ae3919d3 (by decide +kernel)) (s 112 (k 5 6 10 0x94e9c1a8dc72544f8e4ed20fd109fe3b1ba44fb26d3497afbcf87374de7c4fc1ad3bcf5e41a946b3449f9f347be8eabce89c3ad3e1b5bfe3e0ac6c3 (by decide +kernel)) (k 5 7 10 0x916bcfb2fd361a34d4eab6af22d79f0dbf4d5469d0ed60f04f2e70104c19c6782133c82cd7adf9a933aac29d168c1507ca8c16b7f0a4cf896a63b61821534a76099bcfad30a699909951d163cf1606f8dab8224955bb35a27a556fd5596de6aad8cca99172969be795926e039823cec6ab42b82b583343cd4643 (by decide +kernel)))) (s 139 (k 5 7 11 0x1a6fb7dc90f730313cafa0190ca6529b532c93335839aa0ca99e416e0746990cafa06ba09547568382684e55c935fc75d147406351409a8eab0a76a4ae45983857e5ed5859389d0c73bf9d57af0ad065cc17cf55a755f9a84fab752bd2b118f30cf1f5bda0894188ccb (by decide +kernel)) (s 151 (k 5 7 10 0x2248e8932cd6956db692e0298a8f37caedeac16d9e49ca05615dc60c9635a8d0692d6260b58e03a186dd154548d8d8ecb5e6c2d6ee96d9fc625b134692d8c06431ca281385719adabd88235a683 (by decide +kernel)) (k 5 7 11 0x3ad0e3e2a72f30706684c6f8b8a35fa81781d0c5508838268b47b8e6866abc6a1ef834cb41b67ce4735a8df13f24d9c5ab82703c9a9dd2847f5003bff5e155c0d466a0783d0e9614841306fea891df9b0f6973c5dfaa9d84134272bd44a0a8931e6836a623 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p98 : Impossible (0x20020000000800100200200000000000000000000, 0x2002222a2222242000000000000000000000000) :=
  (s 107 (k 5 7 11 0x1ea85cebd75285c46bb42f3acc7719d499d4846ab64bdf12f850acebe2cd3a7d492445335da7785663b54adf98ff79227ff4fde3fbaa6634399648bf60e8bcd16a2d82f0fb044521d9174cf0eb360ff5b3d0d31ff1333f491782d46e9339d6159ac511245f33a37664b0e5097d192ba72fd1bb727df162b579876efcc46e3 (by decide +kernel)) (s 147 (k 5 7 12 0x5874d7999779a7ee2a6790e385fb89f5556b351adc66a677ef0cd0d22c0dc734c8ba5be73a39e96b540f5516cd36af3b0419d63b668336b25f0d64c976aa79ae1e0e632acb9a67fbbae1fcc6fcc8b45dc92a0e5992c28d376e14a58130669932abcdf8a7051a8143bad82b40547ecd92e52794b908663719ac06541be6020f3b0ce875b33 (by decide +kernel)) (s 57 (k 5 8 12 0x1497543b57c35d789f8033523a254508192a9e020dc6eb410356234540c7710a1dc013735839ed13f8ffcd5a9d9a0d4b21a87827ebc507a3b7311b338757568b1ad52439da6715abc2698f277aa27b4184dabc686a35e24315d531a0e09b70c9eed9be8e37aadf5027150386537fd667e321b35d46838529548e80a98666f61c132cd31d9a5358b503335bf32533a51299efb8813d92a9c8e3504dc744f948f00afa0dcc8b (by decide +kernel)) (k 5 7 10 0xc89c32759a44530f88f5e943bb22c56af0ebb688da9aba2196ae0b053a101a2cc0c8b71c295e474510595ae75c0e16f90d216b5683dc85f2b6f935bf30c9656ac15e0b520c87490a6a8cade2aa5eccd2acc470371baead47c6f060743bcc280c8eb44186496ce3342f29ae35a7033af59b73 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p99 : Impossible (0x2000020000000800100200200000000000000000000, 0x202002222a2222242000000000000000000000000) :=
  (s 107 (k 5 8 12 0xcbad92c3325eb7df48f845f160b448a2d4c1150d03f3c4fadd1f37441913c4e5fd54107d7eb47157e6eb406998dbad47e9aaebc538aa250113500cdd47fe8722f9972ea3ca783e1a6360bacdd3f054e9a8f86b528615b8d7682d71c9dd2e78182da1a061aa7a37f5f242ebcd1ca98d22f028656e471a8c47190ceb7222a6ca14d811f469570a30ccaada222cafa92b15fcb9765df1a97d11137ac4998ceb (by decide +kernel)) (s 77 (k 5 8 12 0xd95da350db0294f0d0e4be5c1a55b8abbddec82a39f5e23306894ac2b2acb9faa9c1a1ee77883953db6cca6d9cb98968b034fca03f2ed6d68af254520bc8763ac8ae9c06a340bcca3b95d1b8b333a3751650d035623a530fda91682d4a9acd220a64924eb323d76d5e5decb856d4632cb5166d52fbcd8732ae8918b85e63062b6c8179f35a7191145c548f1054ff6852add6e3b42bc18d029a8ceb (by decide +kernel)) (s 147 (s 103 (k 5 6 12 0xcab356ba835c5da7aad2dde88719eeef4c359ab5d66a8ce9ad64b75ea3b64fb82ba79670369b6b4124dd649eae5990c55e98683 (by decide +kernel)) (s 85 (k 5 7 13 0x59aebe976f81a887a36485ed4a5e648be498c75f75da43aefc3fed957673582f702b5aff68adea0ac6bfda2afc55b637677dfb6bb7c1c0d460a6731aa3bdb0a1ce92b5cad9c3bd256b7660b4dc496f0ac868341bd9eebe5430ede0655fafb7eefc9967492a06d31c8f93ade15f8740ac6ba553ce903a1be6cf2a6b830210d3315be6cf0b8008431541b638add9be41bb5683 (by decide +kernel)) (k 5 7 11 0x33872e4d2e54ebdc68c916687b592dd468868df2590da6054506dc3d3721a2c0cab2e70b064a9cb9e1c2a69f9916eb6a60970e67218267819560b2ded6af2a52ea3b6aa58d775d1aeedd4f81d0d3245d13e99afc70a0341813 (by decide +kernel)))) (s 57 (s 91 (k 5 7 11 0x1f903dd7fe88955019d3b3aa6ebee70493769fa2ad8a3a663b5191ce695776e536d855dc9c510d76ee75182a7d0ef2e735eaf56ce038ce65c6a7068627b54b9d4f4019d13055572febecec7ebec61436e7036da3fb1767a515eb072aef5eac31edff0d4abb0c9ff102440676cfa7ea414f2b5e94f61c1321be7603df448076f6cfa66be7603dffe09ee924a41d9c13a2683 (by decide +kernel)) (k 5 7 12 0xc70f4174394754e6a51f72c8e5973e063b5d74be2df8c98607431dedf7b48b3b4c17e2d32fcd064592556db360478c895b76103c46fc6074319be723d3201ea29868302619bee3b68bc1e99adcc6f8d3e3f2077de69d9916eb42543b83741b56e3 (by decide +kernel))) (s 47 (s 167 (k 5 5 7 0x96ebf00afc43b8df8c0e868c5e8b0d0683685174cb0ceb (by decide +kernel)) (k 5 8 12 0x214be2bd754af2500633abadfd3131aa33a2beebff45ac8789c6c14d91c97aac1471b5c62fcec50c6b152aea4797bd87ea2aa4c3c3dfa83f4e698f6bb462b41baa053d142be5a0818605c55146b0bd159506d5b8f1c7ced59d61926e5473824dfcf61ab11c13454fe79079bafb9cafb3928172bdc1d5d7cc7895f75f33e2a35ac878d1f1a381331b078ad51d0718d679614ae315deea2839da8462be0eb81d13 (by decide +kernel))) (k 5 8 14 0x253bd6bda49bf9d466b23d513de77cf672531dd7ce855c3f43a41ef475d2911df2b2c3beebe63b523d46b590d19db2c3ad126f4c71d2632d4e33da5c6a11b4dbafdc3ac399a4d4e88b84efc66209686b5c0f185bf42662a6cb6fab94d1fa74cec889d6045c6d5bcd96bb16628fa6489f9f13e73af101873bda6cc0b5a0ea3b8a0c0b9ad022718d6835191a2de7569e3e755a23daaebe4ab4910582bd74cec944cf334c3bcf9d0f15b73 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p100 : Impossible (0x200000020000000800100200200000000000000000000, 0x20202002222a2222242000000000000000000000000) :=
  (s 85 (s 103 (k 5 7 13 0xfcc1ef52b25fce599c84fb19a96569c951d1729abeef01736ef006321ad62ab4448bdf2d6c6d13fce42c61cd66ad7acf86dae13ca68535614e1686d9eab755d13c298ad11c6d36e5c6ac19c0cf2d4ede06c176a086ad672976f83d96eedc4b23b505341de6ce808eca47851270a25f3998d963d25663ac89d7215a8ccb (by decide +kernel)) (s 139 (k 5 7 14 0xac2ad152060b05d190a0d83ec227c6e455f254f7b4a6d33fa2ad6b21aa9ada95654cc0a95f40c073452a185ae06eaa7e4d0c6bd660b150f29565994926f86bb731da8c87c9d6e35a3cb79b87eb15a3b7462b51be53b9a6cefbaa49f08c4f68a394eb7703427c9d9b6a57ad63561b0a68b995388f62f13db0d27d88ccb (by decide +kernel)) (k 5 7 12 0x2290fca9e840c1b8ad06efc32c26a2fcae09fe30c89ccafbe95344b635192d1c960e6427f55839a9960cec7230c8e7cf57d280efbf2992f38976321b53e4ee48e55ee48e8046196af5bee48e2b5fba81ae15a2388c1982a0b5b3e86dadb629bf331a832e0b (by decide +kernel)))) (s 73 (k 5 7 11 0x1505414da18d60ddd217b242f8a6a2d62b99e8665cad2543e0f1a3a09ad0bdacd587c29925ab8644b32c8b5db0865db831b9bb5d86445a13dda85cc9798960bb742ed588cb24494d813d2b15ac870b55f13e060de9615bbbae9ece5ce568f95b1c1325cee67b5d89614e160ef9aaf4e2abc9513f06636dba0cea12b32ceb (by decide +kernel)) (s 49 (k 5 7 10 0xb5608a378333caf71a85420507325a8d3235d324c02490d74305a45d122535e34ca8d06459ac1d01570c8f0ca0fb522d7983e73a18ddb4dc8b42f6a47403dcc97989623752275065af4299918c323dcc9b23dd04214ed4cb12d79d243bad2640b833850209e14c7691e3b5863cc69dac91f23dcb98109688ab8cda8f721992f34aceb (by decide +kernel)) (k 5 7 11 0x61b80af648131caf723c463b52fc5f92d8065833af92eb6d90b477e84c8be523d0bc2984064bcc4f0cb17063b8668763826ac470b6f859c389f14ca69b70652db36e65985b8322ceb11dd247388f72e6043acf380922504d542b1ef6a0c220263b4d83dccaaba5dc7b99096bdcd6b5623f276bb (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p101 : Impossible (0x20000000020000000800100200200000000000000000000, 0x2020202002222a2222242000000000000000000000000) :=
  (s 103 (s 107 (k 5 6 10 0x2f3d97eec3d512f07b1ae7abce2483c96d8dd2f590d16897cef672cbb7d3e010f5aed31f9e6df7168e071eb32cbb731ae3444ba770a30a676bb31b61eb564b24d9fab728a663 (by decide +kernel)) (k 5 7 12 0x2183cb855d862b591f55af2ee8319ad7c1d042f1e0f8941d29732a7d943f9d8704e16a5da346da63a56830c75aedf2d45cdf9e29a90cd4e9b8d6b15d3d83cf0c974e27eab5704e113daad770369aeb637cd4632f47be5c3b712c16ac864996ef4c3418530c957a54e788d1a829e2474188d34a31d8f3 (by decide +kernel))) (s 151 (k 5 6 10 0xa94e22c0ceb443c5a4b0d4f406b1513b0418a9254f406b4104c76dafd5691d018eda87986648d6d62b924c7437e64915b15d3be1df998d51b6dd3e1d06e3c5e892f76dafc7188ccb (by decide +kernel)) (s 163 (k 5 8 11 0x4abd19ea0a694dc191cab44d8c6099a9a973c609a1325c3c3e7505ce68299920e1a21bd06304c321963c134268aa06fc50614c0994d649299727a1ba55347c978c020f1432d5d2c13a5a582684ef3bca434eacc29e0d9215be2460ddb6e0ccb31b8cd6d2c111698508b58413426a95ee0c31f8f3219a9a98e706782685c76dae1dabdcc763cd070b270ca821f28cd2a72719b2ae58933199623 (by decide +kernel)) (k 5 7 11 0x5504129509c2bac57bcd33c1f6d0ac16866b4c0661d066586755aa098643263b6a1e6795eedb43bbf1c66586614ef04fd60e4057cf31e4d5223e4d23a775241c1342779b5deabcf3cc763cd16a1706066d9fa8ae8fcb75b3a2d21b8ccb6a623 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p102 : Impossible (0x20000000800100200200000000000000000000, 0x202020202002222a2222242000000000000000000000000) :=
  (s 193 (s 73 (k 5 7 13 0x7cb54d71f7c7556629d351b23453264cf3e78521daecb8c983c2f1104db89cc5505afe08196e6c30674bdb786a73119adbff566939972148e87826dc3264484f563335e4f0ab3b7df658b91e17cf5bd21c2eac5756624cc69ccd28a593ac2b61996b34cee7354135be6c3f674cc8c8b3cef740b5a7b570659e7ce743c90ec79b6b7fc35dad417cd3d675853 (by decide +kernel)) (s 101 (k 5 5 9 0xe542eaac78a1e70b5bb8132cb773ce239b2ee344a1e675f9754e2d0278b47855d81d663b (by decide +kernel)) (s 31 (k 5 7 12 0x292993ac94d695ee5b24098e57b98748885c72bcfcb61ad5e0ed588c5616065932cabcd1d7e4db24b54f25dd68604cd57bc2d33e9cd680fcb118235d2a68eb31d8e4aba71aa0f5495e85c8b1c9d7c58a99f72ece5601d6aab7a2b778188c96adf43606d5a8d3a06ee9b3e0fd284119a6b9996e3 (by decide +kernel)) (s 17 (s 85 (k 5 7 12 0x116e0d43b73320cb5facb5ceb47450704dd48373cca880804e8a81ab426eaa79a91fd9926b9996d4d55926527a1aa8041acd0cff1d305e49833b0c34c83305c26c1742614aaec68cf2472acc664ed514e7046e1941779860bb70c959866b21cbe413edaf5ac32d06b732a6834669969ce369ae8e1607e7953da25b510cd65bd83a614ceb (by decide +kernel)) (k 5 8 15 0x737b42b813e4e2dc82e168efd0baa66b85322c32656de16830d992988a4ee19c3d149dd5239bcc986fcb0c8e6fee8c6acf3a7c4c664c7245a1311eedb60e7594adcc19c2d6ee9cdb2043c9d3c38d1b6b5614c928b77366c33afc99a5688e806910cb03afb387b95d6704cd32214ef5a21a28b581d703bdb88d334b56836e6db44e19d3df79a22d099a5b6b2947cebf66d910756ce16b0d76f7cc8b32f8b (by decide +kernel))) (s 199 (k 5 8 12 0x969de8b6a42d64f15032ac09191c91ebcc4952642242e395e7e588e1472f5c29d73261c5469853bc997619d7e4c72f992a192a0d5682082027195eec34aba909719de7f70221735a64bcfcb1192d3233e66484f5e66b6144f0a634c72959d663bc51ae34db5b9a8d13865ab95316e645a136da697668a969465f17ea3480544e8a178338a6e6899109ba9d109b3686c1c39f160de1707db42b32e190d9d0a2cfc0eb0a6e3 (by decide +kernel)) (k 5 5 10 0x36d4222e7ff742e6912cb9b24183c0acd22417991863b62b52 (by decide +kernel))))))) (s 139 (k 5 7 11 0x310bcafc4ebb53a5ac8e8b9c14e92b8182d4186da3aadf3a0c54b379b3aed7d225dae535da5788367c5aa9d11c54ab87729ae4d69b8f59aaa5e4dc32e1d499953bceaa9c76fd50c6b05bc4a7a0c9baa91d05e7ca9c133cc1c95c88e0b6065582d1be050db9a130513c177696611b8c33ca2345db897bb4d46693ec46e32a6d9d26ce97168b4ddc78b6cf65d9188d4badea840278accb (by decide +kernel)) (s 151 (k 5 8 13 0x86a2dbdfaa6d76b443b5edd7e93f7d10f6e4fc49bbf7a18d67b447e276083c4ce758fd2bce96b23c3471ad0413b5607791e95162f799c8b4d820d10c9d76a947962e010e6cf4b8b54d2872f3ee45a6e3d66a93a23e2359e4698e83066dccf6f9e1913e12bc079663b6ac4c7e758f3b496699b542276da210789d625c3477eee9238cd0eefc319d615d2fed0ef8346734e990d21b15cce9cdf9b8ccb (by decide +kernel)) (s 163 (k 5 8 14 0x3e6a2f1619e0c209a678f426dc3da25a90c9ad5e70f9654c321ff2a63fc4b31dc30a1721c30f962465f16231c8e58e27cd18ef182edc7bd956b23cad13ccbe2ceb0ca1761a658b6fb0c9861896193bc1be305d0e84e6b7e6134cf5933defed73f16886354a6741aad949508c32d599c546b8704e94ce471a85062ba72aa10a0e09a1344af4117b738534cb76cbf794e5f75a37ac26c958cc7792ae6705b4391996e3 (by decide +kernel)) (k 5 8 13 0x6ed73a1c5455a9068b68f738f75ab33c13555a39d0edcc198ed362aa1cc770ad1ab1e7eba7f3cf2bcc6686d7e6e332e160e81324cc54b854ef3ab5e1668e4434cdf1f9b841a43b689e2a15e538b71ace16521def3eb4c80336e6ea8079a2d73ea99d3b8970a7214e38d1689714e5360411db99970b07d541c2c7a573b7781e3889704a51571b73418331da876398fc79b64ce2a670ac949bc29cdc665daeceb (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p103 : Impossible (0x800100200200000000000000000000, 0x2202222a2222242000000000000000000000000) :=
  (k 5 6 10 0x12d83d32aadcada57a132e78b719ca1e2b426990a6fcc8bf1adcf53057d0b59af3a0c2981341a8368b25a8fd6d966ab6dba17e4d4624c1cfaf31a85d868d39ac8b81babe48b1220ceb (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p104 : Impossible (0x20000000000802100200002000000000000000000, 0x200020282220242000200000000000000000000) :=
  (s 107 (k 5 7 10 0x4650f93927698f291da85632293b8c4b150e210d7c466c6dc190f47b9539090e3aad96cbb24c25cd5aeeb49b67557ac862926e2b57bb80a64a27ff70a117230564d9c2bb24bb9f325daeeb426198d72a7604052f7967483e4b91f926c2eb31a57dca9ccf77bd1f35cc05cd27e05b34222d2b (by decide +kernel)) (s 87 (k 5 8 13 0x7cd0bfe685f7db29a44b50ee440edda926ea36b9966cbc91674dcb2056cf12aa44e168518aeb0af26da8b373e274a307e66fab1cc692bf1c293760c52701bb38499212c36af1903f3232d4e99aa46ab68d2570b48b8170922018972b552f4dc714c56c262b991a9d0d23e56f31874cd52943361691302f1622201897097aed98ae0bd322dc78354aa49f77ce1a0a64fceeccf20c9e288b7a6ea03268d30ae6b (by decide +kernel)) (s 147 (s 92 (k 5 5 8 0x4b47d546e3481928ad9bceac699e1e13c5764dec0599ac2edfaf639773aeeb (by decide +kernel)) (k 5 8 12 0x42a949b1465bf2cf3a9e3c894f1e4196eab62fd327164538d12a7210ddec3155caf770638ad078a04f9c2fe1d69d3cfe1d57abe4637cb8b9ae791d26486984db22cf53228f13eab54cbe638ae073913e2f33aad9cc30d52acea21a0c39eabade3876dd6dab02e649b3ce2488633adaa6eb476b77a8df69e5877c0245354d053e1fc87a05d137587e44f9cb989665dbbc2bb2c76df254d44bf75d96890acd9eadf3864d7be2acb0a9ad6b (by decide +kernel))) (s 157 (s 17 (k 5 7 12 0x196cd72cd76ef731edf02e08a23f76e1f8744f127c491afdad968c32da654000ab6db176b6b6a21fc6dc2799ea58a59b0e290709e39264fd403c493fd268b02b249d1b313340ad878b15c0e13bde831e29061ced6e9e9952b05c6e74d339ce3a88ac19bc288789c7876a47c8d339ce3a88ae06a941ad6b94bce8696a224ef0025b0c6b (by decide +kernel)) (k 5 7 10 0x213bb58fe1e2d174a7795a31ec78a41dab1c163f878c9cf8892bd8bdda54c7f0e0709638ad8ad061ce138aa786c7c0e124741dabe64e4dd52c5f0e8b5af924dc934c04b9ce5a9a0de025b0c6b (by decide +kernel))) (k 5 6 11 0x54f24cb72a17c666b62d52e344c642f61c520e56bed24fd56c0faa49a049a01daf1e2b18a32da658b49a071a6e207190bd8f14830e7f361365b804d9e890acd9ce4542b9ad6b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p105 : Impossible (0x20000000000800120200002000000000000000000, 0x200020282222242000200000000000000000000) :=
  (s 147 (k 5 7 10 0x12990a22939d669a19e7af0eeb457a258f549a5a02c860be0a3b434ca242b02e1ebc0b112dc6df02bc66b3ac6b87af2be84642f02fd6b266b02ef9eaceb81ee4f6ba6ab8578582618459d1e42a1817b71a17e1f0c308b3db55d6825cebea609d08b25cd683 (by decide +kernel)) (s 57 (k 5 7 11 0x22c9269e8d5a88912e32799ae23d38cd1daa3bacab01aa00b21ce76bc9c6bc327ebd2b163c8a19d738ceed76e5de19c2db2eaeeb3bc6b049a469826b9c0df2e98601573ba91b4a25e6b457af4683 (by decide +kernel)) (s 37 (k 5 7 12 0x8923d33b5a27684e892ad3217817885f35030e6ca092a21a6606b5fe6d539c661997c93176a6398635b24336def827851f3b5c3cc905c70f6d4ceb62f19bf6ba266963c124580d01ab591dd2c7a0cd2fb477635c33448dfb7dadf31b2d8b9adb9aa4d21fb7609f893bd01804817d154d93779a6cfead86158ab1f0922d53f7a2f528f6b9af0b (by decide +kernel)) (s 157 (k 5 7 12 0x1294c46bb5e66e95ba0d32c7c7eb6c91395a078570ac5b503b556ed4830e6034b2b4ed69546435ac06dbfc06933b56ca8ce987f35158ea72e669dda15d96c58d76a6ac5c248b35dae104b164106fb7176ff5de42b7dac7e3fef4495e04159d40ed55bb520c3982ed2d2d556d3ea3219ed565ab0f76cd70354a0d6b05b2b64e7589e8944e56a7853ae6b95a4f9e8158d623b (by decide +kernel)) (k 5 5 8 0x4ba6566b0241daaaf8e32c70bc06cd703449fe4a25c9686f4d061ced4dbed09fe6396b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p106 : Impossible (0x20000000020800100200002000000000000000000, 0x200020282222262000200000000000000000000) :=
  (s 107 (s 123 (k 5 5 7 0x91b095682155b9542d0e0b15aa92aa1e3dae570e3507d9ceb (by decide +kernel)) (s 88 (k 5 6 7 0x3e6ef108df1584325bbc40938515125d674d46f9d01ac17c9c1de7c105309b1b6c3fe5e3dae2b (by decide +kernel)) (k 5 8 13 0x96dde6b7788219a528694a133450a7232501aa38af5215e29d3a9f3d0d04a4eb5664a57c5f234fb954fdfe339ee76844ce9c669b2ec5fe7f8eeb252521da710b31c93152be859c0680d266232533ca60b5573f9f6bec890538aea984dce1139275e0f65277916de84bb580d26e9c8a82643b34a53689ba7319c64d3e35c99dd9c383b5b87aa629c03436784c962f13d2df3f25465590f2b (by decide +kernel)))) (s 87 (k 5 7 11 0x42552258ad003bdcee01e99275eb8533371a2d1ecdd289bc2822bc5a2426304a7237ce4409a038563ee789db0d8ccd8b1192866eb052bcd7a291925c2503e04988c288a990007c8d29b20d0ce9b160a0a1dba8f8ad55620ac937bb77b810eb649a6e491fed3336623619161368f1474fbe46ab0e89c55fac89a34763c57df0b44e178b305c4ef44fb462ba2f121f8f6b (by decide +kernel)) (s 147 (k 5 6 8 0x3535f3c6bc6a941e152a321ca553e790e0bb563c5be217dd68be7d12321b400940d6808b (by decide +kernel)) (s 57 (k 5 7 9 0x9963c8fc4ed978b37849160a2c4afafd6d2663c8fa2c6b34d1c009006c5683c9b756780d50578110df682cdec44582d000474c31ae7269a3806189273b7c568382719b3f121c64ef76f3435b73 (by decide +kernel)) (k 5 7 11 0x4d7a63e2a1367076beca9d6b21daa778c85317493bf56e1c59f590618d6cae7b0fcd15683170991c5426cfb403532a35ac8719daf3dc0ef48f62c26f9f1962c39de406b0e296b41de6176806ad643c406bb3c4cd635a245f5d70bd9bc2b1c8b45bb5a0f89b73 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p107 : Impossible (0x20000002000800100200002000000000000000000, 0x2000202a2222262000200000000000000000000) :=
  (s 107 (k 5 7 11 0xca47d1b8cb3f9d868ab20b13628ea9f392a8d06c3aac56acd8a559222e43fad939b4f3d4c4ef44cf53a761865a8abe5c57e36cda7d52c9a278c99a8cc6a9eaf57f261567090c545689c57d644d9610bc85a243f1244c6ca17b24f53266e921fd66abd4897d489ec9225dd227b2262926e25c876638afc759f3f272faad731443689f9c818d46e3 (by decide +kernel)) (s 87 (k 5 8 12 0x3c9e7078e2f8dd9aed4706b370e4fb24914530cd9f25e9804ed9257ac4b15c50ec758478cc6eb5e8890d12fc3766fb48ff3e0c2f70a75fef4489e25e8444911f8c9f6e315b7355be5f75a9dcc7731b9311ea89ca31474c3fc375b87e2cab4acb2278caa447f5c2248ae19e7ef75b4dd5448ecf8617b3dbc5471fee009bcdcd8643da23767c3618160b6dff441284c53d722c26bad0faeb28246ab287e361bac9f89d2868aecf4a571405f0e6b (by decide +kernel)) (s 57 (k 5 7 12 0xdda27be6204f183b278edcd1ba23a08af99b5152c76a2e78a2f589659d27c675ce56f4ca2b52b3a6ed73e37590e558f0311a3a770d5bb345cf2b456c013b8c9f6b932ed41261d96b9fee87def4b4b03baee2c7dd7f341d0e134c27f891171583 (by decide +kernel)) (s 37 (k 5 7 10 0x9b7146f452ba26ebc77511b161912fad7530f73258008d4d9294ebc76af83a66ca8fb0564b4e6caedd8ba9a4762a4ed18785896ca05ca6ad4662f41e8ca6c258e65f4192f10b06b92e6b (by decide +kernel)) (s 157 (s 17 (k 5 7 12 0x1e369587c96efd54ac362d1337b545717df8fdebd464963b500d06ab8fd6092a018cdfbe17922301d2b1f8703a554f17d601061cf1300b24189183b0f8b84d4753261fb262d8f03e1aa613033dae26906a3a501ad709fa04c93b719a8a1ce6b71c3a5daee269474b19e4c53c1cd00c6b (by decide +kernel)) (k 5 7 11 0x84ba74f9dfa9a9878fa489aa7affac87bd7a8d72c76a01a0d57d3f5fa7ef226893a15e0384dbe44a2c4d5b0e07884d2268ad515c413489fd70a034187385181d2b1e5360ec3e2d173913c60fc354c26074a9961a0d474af99ac06b5e2937c56ca6769b56c5a2c2817c74551926ea498f01b0c6b (by decide +kernel))) (k 5 6 8 0x2c782c7b8d1337b1ee107aaeb4ab0203f27cf058b81a266f418737563d57c0fd521ff17f3a4cd00d6b (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p108 : Impossible (0x20000000000800100200002000000000000000000, 0x2000222a2222262000200000000000000000000) :=
  (s 141 (s 103 (k 5 7 11 0x312ef8856090a63825eb766899ac155beaf1d1646f5dcf7cf891afd523054735d16590276ee35639e5f51d44ad34da45a6db1c9d59d4d9383274da95a8e6b0523c97d8894655e05a8cd64f63a0c31ac96930d46bd57e719a790276304f5eb4d8e83 (by decide +kernel)) (s 139 (s 87 (k 5 6 9 0x88ade007b658187616e0db234da980cd9b641586078656f018567b42fb9b71f62c13ee644c1b8f36da807a60a0e6b (by decide +kernel)) (s 147 (k 4 4 6 0x9c4af021a3541ff3 (by decide +kernel)) (s 57 (k 5 6 9 0x38d04e578771ac0464963a2b06a65cc3324454576f6ce2aa98270e8a04ecf2b12c26d9ee32cefd773cad73fd7c2016826b (by decide +kernel)) (k 5 7 11 0x944996dc5a7c0e0ff10755dd503c0f06a0c39e2199ad6b3ce305f1ea6dcb4de376588341a07d5744a060a0c39e2199ad6b0c9240f718cd9ad144b1af0b049e72f02c686205c0c39e3075acd7103e06741ac32797124f542aa9aac00efaa35e568c1c14185ec3b5ae7024135d138544c0d8e17b819b35b7309bc3586178255be538f143cd785f13 (by decide +kernel))))) (s 157 (k 5 7 12 0x1a9038af9fc3916bc169a6532848192de3cdef4b5e38f1e6b921ad474a07e3e7b53127481f8a30066cf722471ad053b4e3c974239d978ea00b91d0cf3b956f34033cc9e890261ad3418243bc1c150bbca0e9432c303e06e361bf609e1963d5644f769f75a3aa06185774dd287639e607f5de46f51bac7745b6fdade2e0eacc0763 (by decide +kernel)) (k 5 7 11 0x1e752c95a74b6302c1493c3a1ca89e475a20e1614dbb1d070b0795ac741873c560b5a2c1c3bad0aa04527db0a278b8c5d9b73e26836a6bb30cd9ee36084c182e14ede14d9bed0be92ecf69c5216230cd5f2b67154185e05e2d420bda9b23b66b0a6e3dce284c32c776e84852085b738a11b33 (by decide +kernel))))) (s 107 (k 5 7 15 0x1d307b38aa2d8cad582af5b9d8557a9bbcbb8522e3d513bd55364e13a5b24d511bd2d68d378efe5f7a8a5a277aaa6c34af4084c992f099ac97d511bd2d643948b2e9e894ab25a1c8d72b90e6778a4522ce48682f76a136ebdde15dc783bd564a7382c4992e1cbbddf239bae4aa0f3a0ad8663057a22f9b42baca8e13ad2b (by decide +kernel)) (s 87 (s 112 (k 5 5 7 0x2675a22074e10c10799d3704d9cd30d173cd01093 (by decide +kernel)) (k 5 8 12 0x1aa00b22bc007aa07b19560a6d3270d68937049d26c9c49c9ef37082c93cd76a00430c8b09b2056ab79a7a1276302c56d8e0bc51b27a2e069f059a8d7ac148f74df6f162bf3791b2b779913c2c196693489ab95ed392c86a73efa245a438ce0ed481c9f624f52c3118ae1f2c06d6f3645f452a069b48a9985edd70769b79bd375c856c32ad1063b9f2475b6892b95b85d9385e6b7a126134849f52236181663 (by decide +kernel))) (s 147 (k 5 7 11 0x69850bceb80174ae91ac26c93270fd5e205c0d07f324e9dc0aa9ec1931545264def5c3c2f1568caa766fe33aeab8ce36a434ca0d728269af329b5b4bbe1ed7287e67830c871d22cc93c03383bbadc63b7686920fc90b3f77a8ea696754727b53abae299addf239b9777dae3c1cd0d663 (by decide +kernel)) (s 57 (k 5 7 10 0x18b44f8b508b1fe973bcc67810f1607e348fe65cf616a7e58ad15a4ff31865eb7188eb684dc59988d127fb57c57bdc785b56ece143b574499c8fc70fe66893fda9d338cd88c98d828dc2e66d42e7830ce38af4c0b8a8fe7a64f0dc7f4e9384c32197a7a7e2e6b (by decide +kernel)) (s 157 (s 17 (k 5 7 12 0x86dff19e04927dd13b9e9b70a61d2dbfc0e473db34c341d0d2cd17608fd615c2b0e1da81fabab14df69b31180d1b3dbfc16d5c05ed127dd138c85ec3818af9ed4830e68352f851bc8fb6c38aa3a260b4019d320451b0c866913e8868bb00ef14e18cb0cd9c0d32c741ad669b7fbd17217b8f17078a2c9ac6b (by decide +kernel)) (k 5 6 10 0x21b7fd293ea266976e14c3c510390d068d12cfaa0731a367b7fe2d13610374ea89c86830e709375ae836068116a8a5a9b3b7fe2b5513b58a4d30c86b5e2d42e38c3e217f9ac6b (by decide +kernel))) (k 5 6 7 0x1aa6913b567b5c42f14d6838503f5640ab5e2381a67cf6a70830e609dfe706abf5419b4da651990d6b (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p109 : Impossible (0x2000000000000802100200002000000000000000000, 0x20200020282220242000200000000000000000000) :=
  (s 147 (s 111 (k 5 6 9 0x1585f02594dbe2e5735bb1dd94d428a6e335839a9cd23833be66cdd44f8af1b50e6ced98265987f05a498c4b21e97783a09af726cecbc3e9778db6712c336713e29ba87273a3366c3 (by decide +kernel)) (k 5 7 12 0x356cffdc575646c4c5586ac8cc64b88b3b3e3758a541d083d61b7112dd659c267a8e4714d92f41659f1bac532c5e0d2476cc52279b2a31d67bc52f7d5e614674850ff38e6c7232660b6ae1e886c5e0bfcf5e042bd5f0f6b971cd22c9c57a9e3276e66ce1481ab1c36d0e4694d8b (by decide +kernel))) (s 107 (k 5 5 8 0x1b97bf5436d8a2708f7e859c99c8c5594f9a56b9d5b843c85253919cdcef22c6c3 (by decide +kernel)) (k 5 8 13 0x2d44a86b1f15d28c39c855aa2644530ed582d6433cccd9aeb95afa9863580d13c06c84db15dcf70a2ba50bbaa4d9b16c381c26d4860ed2d18fa4a258bdab1b0f162c76b8ad060cd52a9dac32c78658fdad8fcceb728d24a1c9b8960a0461a534265999a978156eb66a961e34358f14d8bc612c7e67b596596173cd5b09999321a25c241713f5ccdb63d64cc2b01ac41b7c48d8694d0b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p110 : Impossible (0x2000000000020800100200002000000000000000000, 0x20200020282222242000200000000000000000000) :=
  (s 107 (k 5 6 11 0xa3bf5178ad2be2f7388b1aa6d6a7014156b052ae8ec3626c954c9281039be482d919576382e15b2c5eb2624f632660ac34a6a9fbd46d6e94a34c8c8b (by decide +kernel)) (s 87 (s 91 (k 5 7 10 0x93486f8e82a4af7260232a7a10a07ce0323f666b19a6735e5334ce72239e564369b92e73c1eef7ce48e4b25858ad282abb60b8370bdf50a6ff3e84cccbbd422e33d5ef6ce2b3e6f5c2a1cfb82da3a062c926dcf6924876d90ae99916c3 (by decide +kernel)) (k 5 7 12 0x6493a4a75b63d8d140a6b92937a2e4729c68be99646995e0b6ebbedae31c69d0c92c74a02d031619b18c8e12178641bb1ff90c83762e29b0deb7db6c13e2b0262a9df0e27b0b39258e4ac04b7ae2b6ba1a5349bca7ce9cc1d66cf15bd37dadb58b0ae53274516ec5916e3 (by decide +kernel))) (s 77 (k 5 8 11 0x12f5b36fb99a3ffbee0a6792c193345aeb49499a5321a9cdad168960963efb82d45a2fce0099916f4d92048116160aa992a70c6a35ebc18101681e804a2bb66cb150c51af5e74d942ff83bc7833c8291719c1d9a4d2c495c541745ae53b8910d0596035149bbd3acd263bb1624fe68a4ddd30555fb6932d995f6d26496c58209fe7f45ee8903d2b8ae8bfcdb0d5a9a982db36fb85cbc93f6cd8bdc9264bc947bff45e71590c92e992de90623 (by decide +kernel)) (s 57 (k 5 7 9 0x2648f54bd3650bfcd59603408e98f3901ac382679f5b959a5eb049d30db990da6fe7d98282a7317663a4810291e75b0e12fb48fb27358d60b1e2484c56998bcd36c65c1fe62b61e2ed5334f4cb8734b1714c382683 (by decide +kernel)) (s 47 (k 5 7 12 0x34d3daf97a64911fe6c9b0db30bb555bc24568ede618f14b591ff30a59ffaff35dfa2da6a73451ae040501b64c12f4e6beb3490d8635aae1c422bd6c786cf89f3fced715a0e13391a6f79a68f05b5eac4f63c76b5a219e5eb8522c2ed7d70a43618d7097bc49391115a0d45b1b0d0704ed66fbcbd76a892ac0acfb4cab590ed514ef618d6e901b15c29d31fb4c341b73 (by decide +kernel)) (k 5 6 11 0x84bdf0913d9f93b5aa583d2d64304b1c09348a158d7937b3238a63f562f8262b3aeddacd56b21b668e17811f6d979ac6bc6cfaa49d92602362ed44b9168b76b41b73 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p111 : Impossible (0x2000000002000800100200002000000000000000000, 0x202000202a2222242000200000000000000000000) :=
  (s 110 (k 5 6 8 0xc48ed961030cf9e121cb34cb6dc70b8a7b906e6ceb28c97343cd8b0cf9e924315a523c73cadd639e792de6e179aec708244237902e8b1e7b979b95c65a8c7b96190e2b (by decide +kernel)) (s 124 (k 5 7 14 0x10d23c122a63f26437a9b644e8a530cf90d08b35a67a02aca75b22bc98c0b2e619651e788125216646cf0f68a576263adec370e23ab6c9d384b56cb4f94ceeba4733cad0e1846b800597359b178e5878443529e2ddd8b367ccd955263852b1def378a726884c4a617b7513b55e48197e4f369b3a9b8e971fbd0b75b65c6b69be7819ad8bfaf7220e6b (by decide +kernel)) (s 138 (s 87 (k 5 6 9 0x42cbe4dceca95cd6e6a3ec7e668b9d2886cadbe674f2723515ad87346cc86865ef61a532ccd0f3 (by decide +kernel)) (k 5 7 11 0x8a35479e44e54434ca540f16aec943cd744d166fb2edcd323547e2b790c36892513883bcb854cd6aa95c13454c8d516aab790f729dfa89481d130cb17d3aa5c7e943cd6dcc199e58e1921a258658e3bbe66197bd8e94d46971d4afa0804bb2684c9317df09234b67645965c3d9b71211926ca4f2ae134354f5e8992d96d1726ef5aa4c709beef5daa6b418f3 (by decide +kernel))) (s 152 (k 5 7 11 0xcbfc13be586d34ce95157ccf3d47aef7a2b0fd207cd6b58665b99eaf8bdd52bb5ac5ec51e1606c36db8e16ea0df142cd9f24dbcd0f3a545456a65cfd68f73673564d8bce6536f8eb40f066799ac2cc8320df19a42d5239b4de7349ae45ac7274cd9b2b04a74a1ffc44f459af89833113d09d93e2c1297aad5e95b9ea8bcc63dba58beaff4b17fcc32e5e6b3a113 (by decide +kernel)) (k 5 7 11 0xdb34791ed51f2398d974eca9588f133d1be8654acabc4cfc60743cce81531cd20c54cf27e3076572623bc9562b8e776aaad0644d12a1ee991ee85d1f09a3b4d02cf31c6023819ad61335c093fcc56834da995bc1bfa442166cd33c5f720cf142764f8b248a4dbb938ee59f3cb3458970bf44a707cc89a73 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p112 : Impossible (0x2000000000000800100200002000000000000000000, 0x202000222a2222242000200000000000000000000) :=
  (s 141 (s 126 (k 5 8 13 0x8b285751d9bee9eab272b25a1535d2fd56ffc3d675a271aad2906de587e9bae290ac04d605acd0ae3caaf9d645f64dbb77d9a45ba81e4b61aa8795719b55a7f931f91586dc32605d761da809ac0bb1e38584abd32c4d968b20b79a5efe6e446ca59ac799ed0a4c916c36d489b8f111a164962e024f856381759b9ec57b230da6fdf359d635a8d86a1e0b5eb438aac968f7b57085e235b133564b0c52f581743 (by decide +kernel)) (s 128 (k 5 7 12 0xb35d68629b66b41d569962694ea8902fe6e9626948a1b5074a440a02fa9873f1b15d7e3d7d566b5af8a02c3355c3325b1325ebc0bfb86589de6cd6c9074157b25056e0c9b3627d4f06eb677551dab1d067cd12879bdc9a2a668b34f8c1478f320d34efebc49406bc66a0755b (by decide +kernel)) (k 5 8 12 0x75bd421a80eea74c962f4a03a1a652820eb1bb2d13b2d3afcbdcf555e495a43c0645a0d946a0224dbfdf57a2c4d076361ea40fb9ea0be6aab452b6ccd79ec22b6cb9e690f8074e537dffe76432c30cbd73555b25ce7415d5506c4d2bc699b59a452b9d771a168924f8d702c6a365c6ee37294ee35e8eb4ac66a57e52a0b35cadd449258170a0922e9441a47bd5382d104c7329a3de0bcac0643 (by decide +kernel)))) (s 149 (s 123 (k 5 7 11 0x2499e4ea7400a0d51b4d03c14c2d146159f384d269bcde03e2d351b27b24a99205c108519a99f4391b1344b9490a609c39b10b64d973da0a2229a16158cdb24d6459aade6b41a69d635c0457bd06ca8a5cf98253484d1287c3bdf6b87f23ec98535510a76541a17e3 (by decide +kernel)) (s 147 (s 101 (k 5 5 8 0x225d205b8d216a24cc6790a0bdecd93c944f349b30a319a48ef5f939512eb404c8e6b (by decide +kernel)) (k 5 8 14 0x173d33ba6e8cee3151219fc9cad6a9ac57f8e9318e5cf4702f649ef4ca45c8be8c3afa89618c2f70ba45bd8e43d7938a61b7d9278e57b8d18ed9b292bd09359b6169c2745186d9a35f0f582d35ba7a21da1092936ccc7232666ae9449d615d1f8ece09539e4f2e70bd9a917c4b07724cd72b64997a7af24ca721f939198dd209312322f75d31e314c9ccea392e151283449d6d14a431218c94a808cf4246693db852351bd783 (by decide +kernel))) (s 171 (k 5 8 12 0x132f7a647bd936505b55a57e3593677aa67f79a5efb251633477bcc7a73429befc577af34f5d9107e3bcee0f38f725bcf92de6c19f06b251ee25d06b4e1451ae3217f1ac2c53279519c368df43fad158b99eb20b47be63b199639d1ab4226c9320ae1fad92674af1d1723856499e8f0da6107e34cd5f190bfcd2170b70f6a3df33d1e7cc6b9562eaa6332e469b74ef364e858d2e4e8ce65a56a3 (by decide +kernel)) (s 177 (k 5 7 10 0x4654eb424d90cf6ab4eaf127f9aa339a569a568993c07644a148b31baa284d11e6b4c52478851f8e17f2879170d833feb149ad4211f64439ccb51c66d7f04291180d140bdb7a3e03ad1ef6bdc08591783d43c47e391ca43bb4d5adaf85ad97a0af56ceb500460ccf2e1a6e0ec9223c9a1324b50d827a1a09b36ac87a479d0012c79fe4cff7c294a384f8447599643 (by decide +kernel)) (k 5 7 11 0x4327a532866bc9de6f7322c862b208fe6537157bd13e615daa119f6bf8ae3923f060b1df2f94b108ef588dc617b0c89ec84706b2a0c557633491deb440e6ddc365e82b91e0ec1429aa6b (by decide +kernel)))))) (k 5 6 10 0x324558351170db4925e89e1cc376190c966eabe2a07a00e714c2bc48e75853a56af4922e744712c326764b0c2b3e60b6af13f16499d80530ad068573a4e62b25ac39ac8b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p113 : Impossible (0x200000000002000800100200002000000000000000000, 0x2020200020282220242000200000000000000000000) :=
  (s 85 (k 5 8 13 0x114eeea1dd684ed4a9fbe9547bb6c99261fce60c0623bc2dd6e1e2bef649578d92f565bcddc90c54cf031183354a20dec847fcce17ac5a0cd29a13b9ee1c962b54bd722c67a0dcdbc0d3a253fbdd36fbeb3bfa489b2df1d17004685d66af1531de58875c26e7375abcc113facb3b65b2a0f91ae44a64dc92cb44685f24a3e65eaba0dcb905c577dfecd502d82eca5331d86fc779452bf8e121a8ccb (by decide +kernel)) (s 95 (k 5 7 11 0x620c8cf006030f0b824556ec78a35a84b5136ab0161b6db8c9e0585c131634c943bb6709f1d178fb9e3b0c59ce780258764c6bc9ae5c0fd22568b50fa70da9de0a4b54e2a53358a11f9ac5713b2785fcd7a1a80be63cdab (by decide +kernel)) (s 65 (k 5 7 12 0x1c94e6385990aa731c2d0196f371af58f1c0b42c1638224e72b59adead538b54059ad01d86c698a45283b9e8f11480123f780c198a7efe1b739c9708b0b8561148b1744064382d8b4db07874f9bf4ef39c2c14490e0b1e69b4269d3c9ae58685bae289d6fc2eb261e84e3cde6a165584d8ef659cc4913fbdd786a00b1581a4d2b (by decide +kernel)) (s 55 (k 5 7 11 0x12b5a90b990e629827fb8234f11ad2879ba6956f51e20cf142788de943cec9aa58ecb71b2684db317a8d8bc4ff6cc3317b0ec879d299787b859699d89d6d97ea1afc78b1e391ad8699356a335b64b370e1350ec58d30da807cccd691ec3411e687618e60fb234dbede2c58d789fbd86e934ac56801de81e7350684c56996d5b53 (by decide +kernel)) (s 45 (k 5 7 10 0x1b0ff646b44786495dab24f1f1629d2e2d1acca0b24a1fdb419f1c1b0fe28d72b4c878d5e1ec920dc86c10f3328a694d14a53a2d780cf9f33c4c86fc502216281719d2695e27ef0c913e0d5b53 (by decide +kernel)) (k 5 7 13 0x192674a2ca518bc6298494dc1858d77932f8ed30ba54a703e18e59294b58640823ab3a26d6ad47d923f861d0912891267426f87421ac538db349a570b612480e870c5ff7912138701a0dab85ac0c8b20cf1d2d27ef3f4bf5e6dfbf0637b0d24b65ab3a146c1903e182d6cf1c7bf71b84b6787bcf983bf44f17328a6d96bd299135c811aad7a443b936c53c180dd9b53 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p114 : Impossible (0x200000000200000800100200002000000000000000000, 0x2020200022282220242000200000000000000000000) :=
  (s 132 (s 110 (k 5 6 8 0x8cc4db194d6ef6782fb24555daaed263e674b1a3347544f141cedbaadc4f82c1866e82688f4745aa66fc5d26a3 (by decide +kernel)) (k 5 8 13 0x2a48f353ae3384148cf8a4f9d129e93c589b69f1a0ae269d67c4dab4e5227b205fc226f5090eb5155b02d563bd0db51a82f99a27dbe3106b53a4dd5763bad30b3bc95c3af56ebc702c26cd1d64582d6cf5fe3449170a0ee3c2acd6b8e1a84aafd59d7f90bce80bb1da947441178d7299eaceb418976b07e97627f9d1be3fcb4d1ede8df19a46993ee26ed01b9122b3cc4dc2f1b7136d36cb5e6ad66b1356bb7d9ae5ef5a4b671342bead2b (by decide +kernel))) (s 126 (s 122 (k 5 6 9 0x2640f23c972f92c48b956d922e0302b18a64f13c87bbde06e09a6278eecf23bb99e389f29bf5f05168925de67927de039c966cc125b458a48b3cd8d29e93 (by decide +kernel)) (s 92 (k 5 6 11 0x465c0325ead0f1541a80c0bd54491226c725d59ce656d95564b6724db626196aafab3cd1e95e560b0c1691289aceb (by decide +kernel)) (k 5 8 10 0xd2cb57b11467b5efa1a64dbc6529e9381a2734c9159c0d0eff477cd7abe9aedcad3bd09bd66af5ecbebdd693a2f1a4c0e3313fb26de6947994da27e8e866a7b687079d626c9a22c2992c9e09f264b2797313d160faef82d4666ccd335d163ce15e9ab4745f4d8da988c9369fb014a222cf3199ac77f88efe8b9982ede32e38ccd694f49e2b50480f00e318e235db25a0d8cb366cc144d98f3c2d0b (by decide +kernel)))) (s 128 (k 5 8 13 0x670f3532f8df0592a51161366a8f49a85ba5f22cec835c4da3fcf4b47f0d440d550fc49a6c98d78b27a881966eab78b573a5cd1f6349a245b4d466906f82ef35b9d74bf8d1786891be0f61a43aef376bc30f822589a95917d4fb35b9d6e9e26c15eeba4fc72913e0e47d0e1a268f1e0d1d755b0e72923d544974dd6c15faa832ce93f1a281f19c5fbb313e3307367c304d1fd7d01be26a0cebc1ba436a8f1419f34cf1e8f4ca17aba5e07aba441b93 (by decide +kernel)) (s 131 (k 5 6 8 0x19277b29d725b07f1e9314c4d1ad86e9781916cac30f14f3181b3c42b64c09ad471371c2e8b9387827422d0b250389e0900ecc286bbc811a80e0743 (by decide +kernel)) (k 5 7 10 0x4664fd2356ac4deafcf15ba40b79a8aadc488cde6d162b7af92c061982d2e69ecadec4c050cb38350eb9deeb59adeac0645baa07513fab4485ec4c86b110e25c0bb1b0d120796e8a560b58456ea74c96e0e96ffdd3247ca5ef3ae52f7e93aac96e9762695e325b29e6e6ced514a1d771a168924f8d702c6a3 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p115 : Impossible (0x200000000000000800100200002000000000000000000, 0x2020200222282220242000200000000000000000000) :=
  (s 149 (s 109 (k 5 8 12 0x26532f4c72d485c2c4b25b494cbd3b5f82d22d0b8532c7774943c16dafc199b232b99097daee126665db36590cab4436da359e58b82a5665c160a941942f39d5af50ff3bd364a5fe7b66258ad42f237ce4442c8b7540852ddd646c3d5fbe1489c2473ace6c6d43f398edaa6e74af199783451a3e48749ce945a656ac3e35e5357809a6434cad39337de6c1383fa1ac9335e3234f4fd7f4e1302674d930058312c6a07c3 (by decide +kernel)) (s 103 (s 107 (k 5 6 10 0x5963f9dd6c7d97571b2f97aad28867913f6723097c93bdebb6f5e9e36d9db6e9c46f4e3ece1cd723e25b1515c4fdd6c83ed435ce659b465d663 (by decide +kernel)) (s 77 (k 5 6 8 0xeccd4cd061e69be0c464b0791f9b867b26312db6972cbcd6c315b5da7139b3b37cc1227c578530f4d5fb26712e99e0dab (by decide +kernel)) (s 147 (k 5 6 9 0x18b60c09ed4792489ed5bcda687381e227b532e1ec81cd07c9a3af068d5c7f9abc6da34ec9ad70d9f113ede7f0e25d26f3ff535f0f10bfe6cd764c6b (by decide +kernel)) (k 5 7 11 0x12b6d887f9a1cf131fad78b4aadec769d04836475a20ed60fe047a3f56c61cd06d375af16c9594119b01cf15acd9bb769a4729a24da6e2dae225acd9dad97da64fb6580803b9246b8a623bc2f14432f1ec6263c511aa2731e2a35ac869913c4f60bcfccd9afaf8e7983fcec31ac2698e3ea88c968ec381833 (by decide +kernel))))) (s 139 (k 5 8 14 0x2ce291d284b45c6095a23dae01af0fade8ad53472b1e64a2799705c2a6d5380739f7a123fcad12b0cad3168624fb2679e4f239a4db2669e46c4b6399ae59ba4c8d513dab5bb11f0427e331c215c4be2ad0d4f2894212646c4b66a59b31e280fc68c1e393a09f63e04325a7b4112c79824a27b8bad9842e4725d8746b9247b9250b9a63bd82eec02173149b32cdafed92c82bbc4056c3a5b9184be4b4b37270582d868281e85f0e6b (by decide +kernel)) (s 151 (s 107 (k 5 6 11 0x55c929e463765b259275345bbd113252518fd96dd244c56ef61c97aa9dc461b7cf4b4860b7c48cab318ed0a2cc25cd3814e35182dc42b64f8ccf43 (by decide +kernel)) (k 5 7 12 0x2952fa54bc477879672bf1c0678b15c47f87ea8970678b44fb1e35d9d259b9ae0cd7c2cc799c3de68335f0b31e2e1e97a8d6b219abd731c8bc3042d56ed7eb8a7f912fe258f5db2cd27da9f751e2cde0287894cd930bc16f0f123df3eec41cca2830c0b06635c2d292529a8b374ac11998e928de56db8962012d5d1679c389c970e54226ba861825ab2192e1c4f60d4358f3 (by decide +kernel))) (s 157 (k 5 7 11 0x2bc0152969a0d8af642ccb7a2e1a8d94ebd1fc7a182e95a683fc91dd2792be81d33c91e39e560923f26ebf1c9182449c978b5791deb041202460c0d59d8c1350af1de964fb3bd1f3218e49691e39b4da521a2859f3a12379b295a67c4ada69f75a52b1217f9c950c4992daafcac1f872dc1416d935676a7cd8663 (by decide +kernel)) (k 5 7 11 0x52d9b39976bf852664af405816732f06437862cd7c1b51b052d415e668f258ee8c31896cb293391c19ca63b89e7cc1ce927da166a878a707709378539f9332dc70b8d42780326cc28936709a4306dbc8c72eb433a7e4df6a1de6d1ec37af5e78bd7e0c860c8c9f61927fd1ecb65fa2b1c28a93eedf7836ce8b42bc9c2d1e47904fb12dc70af5dc6d9d5bca98d09c244003cdab6a623 (by decide +kernel))))))) (k 5 8 12 0x1922b6712e19bc8bb2482653259baad9e439aa91f4615dab27fbb0ecf2913c8675853a5fbc8b9d09e190c99dd26743e66ccb654b4159f385dca8c8f0bd40eee9625ad8feb1ae16cba59327f7cb329a8ad7fd745c0f8639204996f450706f9942fa783b11d6c64923c84cc574588ef87d98a14c9dcf8724850ca0b8a22d52f5c19e40ac9b8425b159d26be1d6ec96adefb4cb8ce0e96892dedb70e3481f0cd9e93 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p116 : Impossible (0x20000000000000020800100200002000000000000000000, 0x202020200020282220242000200000000000000000000) :=
  (s 133 (k 5 6 10 0x25304596094d527cec3b1799f47c9e55296094fc70b5799725267d93e456a3ec91c4f61b68f20f23c5603 (by decide +kernel)) (s 151 (k 5 7 13 0x22b1ec5cd479c241ba5e4b4045689de94f9ebd4e022b1e7459a4d2dce27a995b3c1354d9db98330a2a837b398c270ab386ef562d6a953e275a367019ac2d8a2504156047584c15663cc8608207e2d3aed986d12f473a0ac103c1a182d9d1693f679a7a36ce433ad86358ad54aa569d16a994a8ce8876aa313ad89b26af09a74d39337e877b0cd5cf15d8ccb (by decide +kernel)) (k 5 7 12 0x4b8733cb24dcfbca5013794f77a5a47f2db9b1789f70cb1775c527dc158b01b53118ad9c568a470b04d336cc1044262b21e8336cc442c31e64a42ce4b2332c56b2b1720a369b4b62b54a8fc614c947bd1e821539a315aa7c94e19b6fe4c299f33270f8638f725216732d968f93a5270f9de4284223cd121ea61669b1c6b0515868362ceb (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p117 : Impossible (0x20000000000002000800100200002000000000000000000, 0x2020202000202a2220242000200000000000000000000) :=
  (s 110 (k 5 8 14 0x18aa9eda4c3cb178384b66eb8488f463cd109a270668c22771d97839325eeb84db189f4f4a27a58adc61cd55e6d2e1605c5eb5cadb7d288b1cab3ca1702c7990f14da27dd04dc3d86d4c5f258f2659e096aec61b4f379b6cf17840ef09a3f07c31af15121dbfd16ac3d12491e7d5cf825b168bd5c4f62112b2deab52c594dc260f1f0d87031509b87a8d12d8679c3b1eebfc9adc2a5b8fd10978344e1d8f75b170920996aec683 (by decide +kernel)) (s 124 (k 5 7 9 0x60d63db82963e265a53c5b841ef88d647c49499997058a930b2b7f530d12c71bc72d597304a51b354f9dd6c73599369a478abcd290edf779bc90e5bf6dabec6c314f1c332dd8753629ab62f0b (by decide +kernel)) (s 131 (k 5 7 11 0x81b1790f4e9c25972be7430ff6d12745a170962f79ac88b081ec3c2f93c9267c962e8b0ef890dcdac5d17831acf287d5e992cdf36ac3e56e04ce8dc825b16cb4b32a5982643b95b0d9e6bbf1b529966f39b4d4dbd5eaba94cb365371bf84d6b84e1fd5a6d6ad8703 (by decide +kernel)) (s 138 (s 141 (k 5 6 11 0x332a0dd8bb1db98af57baf07c6d3f6386c72ebf5383a253384f16813dce9dc50d0771bbcea1ee3eeb75e937dcd97488928c990271dd96fbd8de9966d9c4d72265bbbd713717765d16259e6eb91e0b (by decide +kernel)) (k 5 7 13 0xe515cf779e5eb0db07b7333d94bbbd7eee6571d7bdb989f0b64b6fa53419663b966c9ef35b64e26d8c4b89b550a53d66b6c9a53a2c99c4d44a1daf966ac85b2265bb86487e5a665986418ddd55010d89897135b867ced2ad210e0b65438644f21c04a6c36521adcc647732e1b0da52cd43b566b70961d6a73b10cb82e2b (by decide +kernel))) (k 5 7 12 0x19abdb243c3cc83691f1baa91eab32e396e52b2629cd6d3c2e9452958976fbe4d1f57f2529599337c8a52b0cb57159e793a789a95bb39a8a14dc209a740668a166cd8b09aebd5cd3a9d7460ecac45590d8096ebd7f248e55e33483aad52add13144324ab1866375ebdc82775d2695913 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p118 : Impossible (0x20000000000000000800100200002000000000000000000, 0x2020202000222a2220242000200000000000000000000) :=
  (s 141 (s 109 (s 87 (k 5 5 8 0x94a2c72462782dde0c9a3cb7018638776caf364f6bb4a615ea542d790c3 (by decide +kernel)) (s 57 (k 5 6 8 0x3c8373bcd2edd72e3b2e16f9713f92ecf078b51ff2d3aa5c7359e6cf3cbad6e6ede6b8619618eed33c7607982f87bc4b9a53 (by decide +kernel)) (s 47 (k 5 7 12 0xb8dc062daad643c5058674c5a2c80d7889e9441acd051a416b6772f0312d06901a82dd78300c866f3625a538278b6ab591f26cd40c5506c92cfa277379bc6ab61cd53a31dddaade47c42a062a83366dcdd5bbc9d06a57d40bc144b7540c30532b790f11acd4926b69b30d8d40f8699c0e4e387f4bbb0e29b671c1c293e16707406cf0b (by decide +kernel)) (k 5 7 10 0x26455078a335ebcd40c55061ce55eb9b70be683365ad6695493ee1e2c1d030cf36ab7f0cd9e21489e3cd62a83d4f1cf685f8b35c0c55061cd72dddeb85ea97afc79ac14820b2d6bc6cb0f343588ef0b (by decide +kernel))))) (s 103 (k 5 8 14 0xaa0ac47bd478b218f6a6aecec8f5d0e560f4492dc6f270e7a26b4c9d38e09a3c8deba2e174e3b66b6aa21e755da3ece790479675154e0b7cade6a59b4487344d97d1cd6b92a13d29543b89f637ac869905c3d86594a22569966c16d60b456182d27ecbcd759c593cd74782a65689991d162cb1e39543bcddad1e0b6b458b2c78d0eab61ccf327c5aa68b2751959e41473f6df3cf1ff9e16890a6c3c182e5e7cc6b959bdea86f9f49b1ad18683 (by decide +kernel)) (s 151 (k 5 6 9 0x1941569433593d164a35c0814dbb1751d025904b4428e8b1e6595a0bc01289e880c11e7635043248371aee0192c3685e02860a1782a8e81af5e934076302c6b (by decide +kernel)) (s 157 (k 5 8 13 0x79ba9e1c84cda84d4e7c039a65c9ad305b334f5c9d59ade8192fcb64b0f862996ff98ace8b4ff327bd3091a8dd44809d395cc81603cf75966c35a326e8179ed43c6b8609620a46b86a391d0e5375c4ffcb13fcd5756f34030db27ba552e4e6b3561ad341baaaa0d52f5c445294d989f4b6e35a76936f371989f5444d927981e334830aee9baa730da15c7bfe46b80a36cbcd91004b056cc0c4799e283ab79a6ac0763 (by decide +kernel)) (k 5 7 10 0x50bf16f0ec01e29c593c6bc4c0e8729b027b511ff334b4d06137822569d6f64a46435d7d99ad420a92d828c1426c9e8be4ad2074309b258ad341fa506d5315caed64bfc91db204020763c78eb483d0c5568836a623 (by decide +kernel)))))) (s 149 (s 123 (s 130 (k 5 7 12 0x326b539b4d13d168e51b8976bb3af144fc1f8e6d77a4c978e39006be39ae4056c3ea70a723751ef64c3365d81e2feab61dd7472ccc9d2e2ed9ba383acd21a2d22e015984d939f3c2d36d9774f83f09b69b1e62bf9203cf086b2ca2a82e62577c832e0b (by decide +kernel)) (k 5 7 12 0xb2e8f723b11d60bba8f332f1b24c9729b787e5e93048eca0cb721ad3cb418e6eb951979af2762fc326e0046be8e5bf6641f321ea6095696916ba699fa6292cde46dd8ba50d3327e35192d06d7fa4f3c7305f8c978743 (by decide +kernel))) (s 147 (k 5 7 10 0x354cf33c3674e645d95b2accce2a6107e3a5b0a433a024cf61f1a858bf89a72351a0d1cd2992732261561d93c52d7f0f5efb436997233a60d468b47f0da51fd8934cd1ce99a90f8785e2a83cc17a2d16d8d66a9cc9b4d33b4d9af7347bd6431cd1f8ae79a350731da678f375e3b5fbcc49bcd64b26c9cd6f474ceb (by decide +kernel)) (s 159 (s 132 (k 5 7 12 0x5ac26584da3d882383f92a714db3126acc8a6d989055d70966148a6998a4ce31b35b4de0e1b5cf5ce9a34dba98ef093ed0b72623966c34f26c138f3a5c2ec9d576d8241911ea4482b52238270d57ccba8dd2413426490a51ae711b0d6af0b24db048f223ecb563ce26d5f4ab95666332ec713456987d6bd5c38d699da19742699d22640b4945ea6c7859aa17c3 (by decide +kernel)) (k 5 7 12 0x782d1b3c0018c1e0b404c627b458399116f168f9bd36a169341aacce9e299f165379b3e39169a570b438e8b15ccfb1c15be28174b4fbd2d4aa2ec5d33184dbcc9b4f9865c9ad31266b6dd41b4decdf16979b00dfc39a66b47267bacd6c76461a85c3a2c32758ba4e07e3 (by decide +kernel))) (s 171 (k 5 7 12 0x3ed9bf4865c36b0d420ef134537cf07e3053e6359a53304d46f1e16e0cf98b04c6b0553a3782197c5821971ad09f64afb6e0a231e76bd6a024d8e26b4864d0ba2da6ad216a8fce88f7425a093418ad56e25d29d327d9dd347bd7e351b04e3dd26782c9669a8d33c374fc5172387cf99a3e994b6e999e46b99095a8ccb (by decide +kernel)) (k 5 7 12 0x4a67b2fff0cb9a62b8d11e0b1efd932e1202a5ce121b4f0b1ce2e0e13f499a4032994533491cc6d3a5323e785cae87c9fe2703c24116a27fe9229ed2b762a84e1b5375a35b44ced10982de65225d5998d0b948a589c9e14ae6bf270e3459a95d578b35a8d971588f7cb26991d66d8238f0caab3ac32858b8a3c42aad8730ce10f346033276fb (by decide +kernel)))))) (k 5 7 12 0xb3516ce35a2d22e2ac0566b0ac165243852137856ebfde08830ceb0a62b93acec725edad96c906609324de84d15ab4e6d99bfeb9b20eea59baaff246f8160d2430e6aa47d1853e194d238e61c3926ca2b04476091d683b62f31c53619f3d523a10936b74793a0e2b93ac6c34cc1e2fb5b10761ea85fb99adf2f5c2f9ac2714ab8321a73e1e93 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p119 : Impossible (0x20800100200002000000000000000000, 0x20202020200020282220242000200000000000000000000) :=
  (s 141 (s 147 (k 5 6 7 0x1ad3a1053da8f0168d743f5b07de63bf269375bb81a8be3d1b1cb4d92fd5fefe60b4105564cc8b (by decide +kernel)) (k 5 8 12 0x2148f6a35c2ad11ed46b82f11bf14388fb2c06f404de524dd9283236192cd89675b649fe8713b260b9c886075c13067ab40f0404fdf7ffc390ee338bf05a244188f194867ebc5de37fb3ac951482011ae6cfc1a23a1b47fbd030ceb12c544f89de25a53c5105a9d57499fd64372fea4be2a8bf5a4382c79b6d823d032d922ec2802836a62305b790aea79b6db917415bb948512e46c10a827c355bc9166c4b0cc11b225a5322d0b (by decide +kernel))) (s 149 (k 5 6 8 0xb5e8809a74d123d9c0f23a1a27323d7091587436f89a6f5853d499094cbd022919a5eb1cc65b986d22a4d95416c3 (by decide +kernel)) (k 5 7 11 0x146f35e8f94f978d524350f11e2d1e1d6ace15168b93b2414cbb39de01874b6c11cd691c0715c161b66be2e5490ecd66bc5e0cc169333a0ad0fbc554705853e4857601963d8e06851879c7275809192f6c99170a77e2d938de0de1a9b679199705a650f22c1699e548b35b63d60bc9b0d84d12f193a7e5c1614e16f7eaddab89ef7a64e15419f058af83582c29c575bb (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p120 : Impossible (0x200000800100200002000000000000000000, 0x202020202000202a2220242000200000000000000000000) :=
  (s 157 (s 101 (k 5 6 8 0x639b8dbbcda025f658057190a9abfd0a84d9b67c6ddc612edf6198efe4474cf0d12079add2d669d5694b4fa9a0d903cb59a1ad0133 (by decide +kernel)) (s 77 (k 5 6 9 0x8e9dea93f1cc5122feb05ea1301b5da0d918daefa80a4ccb9bad1608fbcd9896fb506b0daa6b (by decide +kernel)) (s 65 (s 87 (k 5 5 9 0x113fc520b88dda4586569223982449158e74aac298315e0b82233c91763 (by decide +kernel)) (k 5 7 14 0x189b91a49c2e93abc5b7c8993c4fb5dd4748f24881cdd4748f06050cb60d1c0b8b4473e65adf693723f25cf244faad77bce26a2d2211d831174951b3cdd3b4fd576bb76ba5e4f6fbb9b29eaed761ce06e93c90e15681b487bcc123a26e817ad30e683b9b4744e934079b7cf37a9ad2432a391f927137ab416bb4491ea3b6fad740d011623b0cda91e44730cb0b2c19e0dd2f13629f1d954614d6b (by decide +kernel))) (s 41 (k 5 8 12 0x3d6d503237fdf25de6abab4fabf06185f79f5ac4c2b8645bdd057134d391f9266be4b422713569d5f0dc64b506933f4ad7bfdba9d2a3f7ff4e05052344cf871941a83c5d27e951f539ac16bd547e93859e6d0b4fe3379b24b4f81153d5dc6eab68b452734bd76fb94dd741b83fa94bd62b8e5ed179327e9eed378e9e3a0134eab76bb4545e1a2e1eab2d355b4ee33cc9de37fd6f5232668a19ce674b4ff2499dd75afd4c4b (by decide +kernel)) (k 5 7 10 0xb5ec1d061ea3a07348df032b600e1ceb49bb371a3358653749ae608444df223e323b5df676983315e177d9615e2a90cb931268e76887f1bfec92d5384eaed7fa9617932f967d69f53448de835064ce6b (by decide +kernel)))))) (s 147 (k 5 7 12 0x5c5c4dde6d566b4694f8d0d89a65337fb359beb7e6a4ceab22cd6f04ce2ec9ba654e9cc8682e33a3a6455eba2f06b2d176312c1506a83591d6ecf382f3f8bf5a0656a3a02d1ad056ec784ceab6526f054735ad4a305a37a0b1b133acd50a4e6a8527aac9b92a9cd589a73c5d71b92d17c321b8dc968bd57ae0442e76c0e4625e93 (by decide +kernel)) (s 87 (k 5 7 13 0x565e832f4d942bd575a182836ccadda714837ea050f141b531184d920bed40f4135e2d515bc901e1993e38033604d920afd214879ac4b6cb00bdf6e3feb7e196a735a5322d329c4c8976a9c30ed812c776994e02b574e389a12e29a2da1a835d6476bb12d29e93 (by decide +kernel)) (s 77 (k 5 7 13 0x76b1e8ea3ef207b6dbd92240f6ae8ba4aa6f98706fbbd312d96a0d83d28d4fd6aa5a9aa5abc136cb6739f9c880a03add8965cfb3179b30cdf7adfb0754a21c4f735916db714260906e135098970b64fd3e3a781caa0c336bf9c90e22feb36623c49bd2c532213d06d9f4349b867fb896c32e6437ef40c79aceb (by decide +kernel)) (s 57 (k 5 7 11 0x27227884ca70ebc56afa5d2990d23f12ef349c3aec9a2d6f5d9958ed3af482782504a4087590dd38ee4a6939ac328b953425a5041e5814d4cfd7b4ceb8ccd065394940258eee3294f49b53c5d8ed711934d8c4f89a94c86f90201e47cadb23ad96e931acd36713e26ad35143528c341c13 (by decide +kernel)) (k 5 7 10 0x19277a288068e137280b22c14854d8e65f0b15d598d6758970a77ad11da685ee06b82cd4e8d227e938503ceb486b645c9d35ac868ba90bc0b4ced73acf294d2635b2d638edda1d679d268345418a1c3327b0c3d88cd486235c1739218ac06bc5ef419d63bd9ce2b8e29c290e839b313ed5abdaa734a7a4e09833 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p121 : Impossible (0x800100200002000000000000000000, 0x202020202002202a2220242000200000000000000000000) :=
  (s 149 (s 123 (s 95 (k 5 5 9 0xd340996a853258128d061326cb9164b6d771c168df64ceb (by decide +kernel)) (k 5 8 12 0x35a645404674065cd72779c7ba105096a73aaecb723b4db0f82dbec14c991785a2473576e14d1865f0f66cc72673bf496ff09b058a54f5f48db5061ceb766b9b2203bc92873291a4cb9daec55b9b4d1ee64778355f56f2599c92f48305d2664c4b0db77c571df99e6925bc7d276bf12c96bd789af5c863996f1991dbee57816668edd1067a721d5762b9176bbc2f8682d33ab7c2c29d996f779969cfb32714a9c8b8c9e4ebf19ae9086dcc2b (by decide +kernel))) (s 147 (k 5 7 13 0x2da50a70e4ed8e962364c767ba15a65f0a46e795ad535d8745bdd39ecf65d93cd76269b42fa5b3c81cdd6e3318ac834e91eb05bae6589714c7365aef64d8e33a491db3b5d82cd7059ae45c320e89cc2353a4832f87b3664a743bc4b05c27ae0a67c274d9ceb32dc7834c9d7fef61d12316bbb0e8a8975bbade8adaee28279d6991bd96b7f21b362568674c4bd27c3 (by decide +kernel)) (s 159 (s 131 (k 5 5 7 0x226ad11f9235ea9974c9970dde2fd09c37df12f47a8d23d8f0b8585dbb8dd6bb79ad46e108d0b (by decide +kernel)) (k 5 8 14 0x6da5ab434a8fc68ad2c98e4d2a0864bab743911ab3a5100598d16a5a7058e4ef34ea54e1350623474f64c86290bd6fea13ae52b31bab57102a27726b4e598e42f83ca541d394ad75069a4ff5e0207e34daadc0968090103126d34737bb07cf7169b3cea9d603169261cdf30ade6f90f7c735bbb5aae80de989ed9224c90ac8b7a4567aa346912fab6cb0d1e08ec8d583f5e9402b33489674c8763 (by decide +kernel))) (s 183 (s 144 (k 5 6 9 0xcd288ce8547ba11b30488d25574b2edef9a6d1e1b76aceb14d288ce9dbd57c06258e5ab86d23b73a513e90727589615c3293bc058c168091daa1012d93199742f86e3 (by decide +kernel)) (k 5 7 13 0x8a6a45ca7866b2a0323e69c9d66b11280528d3818b6abba00e64c0bc5a3d886b2722ea37081c8f939a7e98bbd609971296734c871346b811acb744b558d13c33274b678e661dd2f8a07cde61d7ae33a4cc9824782db1c7364d0e46b34cb88fc78f350b4ad964e07c012729c551f4cd3c21780091896b360674eab (by decide +kernel))) (k 5 6 8 0x34de4c7d95a62b6b554791b1361a6936f343cf4699def32fc66947efd003349107b993a81ebb7e364e1e2b05d0990f4e879d5763 (by decide +kernel)))))) (k 5 7 12 0x64b2ad25b90cf219125ee34c956ee931b0e2615b258f35917882b1028369155f358de4ced5d207da8320b9ad39f0c73279a3499f2773cd453b5f9e4ce742666b15a655337c5325b5bb24ef724d8c1919b322df6831d93983856a971f2484d6435d8a971a2d0a11e6b8a7390bd52e3549913bea58814c8f35d6ef544857cb5bc969277bcb7b0c3819b3e1e93 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p122 : Impossible (0x20000000000800900200000020000000000000000, 0x200020282220242000202000000000000000000) :=
  (s 109 (k 5 7 11 0x257aace5921f8d33a257bd9d87aa0af5d5f8f56afd53190c29a2c9eafd3829e6abc6e3c480ad0a91f5789f22593d1695b16893040f3d7db7870723874e8c0d2b05053be936599022078360a36cb39395654e10a7ab0b4443f93f9fab95c20581a56c59166963d5fdb70ec34f8e9663448b9cd63fce43b3aeaf6b (by decide +kernel)) (s 125 (s 103 (k 5 5 8 0x129948872f190d27cc2c70b05fcd700a1bad7e54c8bd4a9d81d36b (by decide +kernel)) (k 5 8 13 0x5af4c704dd3d707f7cb65977874e5798e6c973dac17efddb678647e35187160a73b910cf0911070a8e2b71cad7a0ee6cc53351db15f39911c72b9c4551c22472d268b735dbc8883475cde723406b961cc47b4ccbe66edfa342c4f7234890b9705cac584db0e890a4abf97e3edbab1590f6b82719d3d71d3a793f95b2a3cad998a4f2bce173edfe7357854fcbace9eb88583dae1da567ef2263b7a847b8dcadafc75951b8c87623 (by decide +kernel))) (s 133 (s 103 (k 5 6 10 0xf3871a69d95122371937d4e1cf234f4eea4dc4ef4e32a7b9aa83ca98fa987236f8eb6ab308937cefdb646937de684566e309a4ddce27eac49d66af12ee75db97d811d59d3 (by decide +kernel)) (s 61 (k 5 7 13 0x206b1f6043650707ada8f86572c4b8510cae5b1655d07491c7be55d812e7391a204bb9133ccad6e95520dc8d13cb37871a556f910d941c1db2f455d052f47eb9953c4b5eeab44e55e5aa91e5b8a64b88d55cbc198e13792aec425d599d1f3077c9568c1e06ad156a790d56d5fdb4af52ce9fd70a43dcbc462913bd153dc8910dcbeab62d96c3595852fc70be7152a77952d46e3 (by decide +kernel)) (s 33 (k 5 7 10 0x2254b4f2a5ce550816917f087c57c91db098e7098a12629b1f8d52a3c1b8d13bc24e5e6742db35cf9359fbc89925e6ad649ddefeaf4f2bf1d6546e3e4f27eb22ee35eac886c158c8689f5971893f1ea6147ff81c6a37dac7e072f4623 (by decide +kernel)) (k 5 7 11 0x366d2638abb4d7307fcac79531190d85b804e54d86e48e57d56d92a2488d4bd1b2b0d74e9c4b152afe588cc70be7ceea2468a489b8d5188f73241045d43d6e391a447263f125449aaf9423aae46910d513ae44d158ab22374c579ceab71866af3cf8c37ae7444baa227d5ea426c5ed912fe3ce61371449d673c57f5eac5fe3226ab6d3e4c518a7cf75ab4472adcb31c13 (by decide +kernel))))) (k 5 6 10 0x3d78fa3a00ca113fd6bc8227ac8faf0b85ca9285ea6162324b9fd56bfac0c4797faad3d6072595e4ae752a192a0c8b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p123 : Impossible (0x20000000000810100200000020000000000000000, 0x200020282220a42000202000000000000000000) :=
  (s 87 (k 5 7 10 0x246ede4963df3e7b2654f9a395016d7c596d0a0ad1aef7d96e3d525c1ad621f99b8ad8c9449e8fd213406b4a5ae5c07ad0d87fb5c42b1d99b666bcad0c8b81b162a17c27d7060366e0b8e19a2dd5cdca093b2623 (by decide +kernel)) (s 57 (k 5 7 12 0x10984a9c06176904b1c87b6c63c93d221ec565cf6be1ac5eaf413fc2d7af18260c1763b17646662b6d3a056bbe862c078588da68971af7475e6df52a3a74f94c469966e648ad3299666091c4985b16693493fdefb2d53a5ed739866e3 (by decide +kernel)) (s 147 (k 5 7 11 0x6ba53505c130c0acd468a99a78358b8617391ba525350993070b15c3d8b1521d07c3371b2f9c958729b3dd0936ca0d12764ceb7516ef4a755b61e685fe1eb2184d5a16f0dd6c3d553caef35a9ce779c9138264b35cd77987087715e93 (by decide +kernel)) (s 157 (s 27 (k 5 7 14 0x11358f854f12220372807f1633489b0febd553d728dc58c35ca37704351da6f689d2991d7313446c301822763bd24dfbc88a2544e03ca7352a5df8a95c7895630cafeb2588d8b5cae45804c37a92e1b35ed6e92164d9681e103b0f49ef3a57ce839ac774e9c46d5c5fd6d374815bae1ec5edd3b169046030e7ea9953f54870b0d471370ec7dd00d6b (by decide +kernel)) (s 17 (k 5 8 13 0x59766bc16aba6945bb0f8b0afaf554fa55221b05180d01a24cebd4cd782a57191cc3b1c3a6180e55eb9a9d60f1217aaf16fb5af71e3d7b505e2a0311b17699a53f13c7ca9d6c3dadd26a43b27098485e45b1f49ef3a524d2bd7b9b2583e2feb01a036af12675bada7cc3e8cc3d8349a5e9e9c460334d97ecb1f498561ce32c7d2f4aa44760a375dbd8e75dac4db4f987e398363e549fe499277580d6b (by decide +kernel)) (k 5 6 9 0x41bb42015bfa9798d1c426e96aa4a38485e036df60354b0190c11391dab34c3a7458f0af799a439893 (by decide +kernel)))) (s 167 (s 27 (k 5 7 13 0x5b60f75628609dd76bc493ec66e5361eacd66b0a0305872a43f53c57a4dd58a1827c4ed7690382c38a440e0b0e28837a4e554fc4440aca6d35d3a392e33b5aba42cddae53b4b939af79cae77051d3e73826090efb2d7f171378f89a230ac39820b0074993edd54f94e26b89ad6b (by decide +kernel)) (k 5 8 13 0x225aa268d76ab8d9a6158fd26890bd76e8c8b9a70b69feac6abf13469cd37ce718f69f9563cd3f2d96b5705d2a57624ced6e339a2c34b1f4834e878c658fa4f4fa449d95a6665a46af3f2d18385f2bc591e99daed51217a2446c38ad26c5cae73a9c7aac5646af7980d4c880a01bbdc99d335cc56737c852b3f3e336ba4c4e335c4d6c5aa58ac8d5873bcc0b584c73b2f1eac4d11ce739ae44f35c5a3a40ad4699f3a2c33aed6d37580d6b (by decide +kernel))) (k 5 6 10 0x2a58f863658f6a11ae58f2efb5f6d9582cd569418b3c99219d8774fdadc733604277b80d81c73b239a73779c2439d8cd6138784f5e230190cd656000d8709d5de7095ad4f15e93 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p124 : Impossible (0x20000000004800100200000020000000000000000, 0x200020282230a42000202000000000000000000) :=
  (s 109 (s 72 (k 5 7 12 0x2113a381c62c8ca3b5ce42910e6a92c88f46e422daa58a89d5233b5abc75045b448f1638a27acdb9e2f249bbedc015b168f05523e8230168b50c588ef14d48bfdcea0586c5eb3c2f12ab841670e44e48915853 (by decide +kernel)) (s 62 (k 5 7 11 0xa5a4765b23b2fc8d0aead1ccc56c3c78f59d5d1bd711cd0cd1015e2958b0a0322d90f40e15c289eb36e688293722f82acad26fd5b17e348f93f27122c4689faa20be1406c5c24eb93761c311da217a291e03d1b8b1e2a45a33b1c3d6785b64596734a2e13348b3e1e0d567d722c6c72391b15853 (by decide +kernel)) (s 147 (k 5 5 9 0xf4f94ac9f8816790be4fd15c7a78993ed7ab32db17894cc56e3 (by decide +kernel)) (s 157 (k 5 7 9 0x49d531c95ea9d326e49452b0ac920a5719e074c9ba24790de1a28c73ab62c2b45b2c59fe627064b6188ef1e38084a8c58fc48b01e3c322de28a91f65b1513f560b0e898ad17b2ff530a4deb3 (by decide +kernel)) (k 5 7 13 0x22ece1aa0352b39bb4978c6c123dcf99da4add9d96ed7411ec78248f3095a2e3eae13c700c339bc7a52d5e9e64cb6c7b88cc9d2b9ca29785645b34b9c0689e292ba27099bea9b2d957a78932db1ee014ac1d39642b22da2439ce0a5744f59b73 (by decide +kernel)))))) (s 101 (k 5 7 13 0x14c9e2902cb82993cab8b24871f3c7a1727be648ab14f1e89638a52bfad4017b59658fb7e394a54afaed5eb8735aa52cd19ca74a1cd6b59b734481f6a1ceebe25121788ec57694f4ad663342839e2b5fd7858adbdb5cd09c3b798e2c9d6f2facf157342c460911fe1e84ea248b01215f0e2c0e72580d45b01cc06ad634ceb (by decide +kernel)) (s 133 (s 87 (k 5 6 9 0x156e68f67cd0cab73400be2f73c7e3e32e9e1e0d17d4c6e5b8e7324c34e2b4865725eb2eddcf05be14b3a1d6f185ac249c971623 (by decide +kernel)) (s 57 (k 5 6 8 0xd31df54efcaf948e8b925663049d02483e6992659a2fa9ce78f47092cd1307c60e7149688375cc46c3 (by decide +kernel)) (s 157 (k 5 8 12 0x10fae0ee6a147af63c9bc64429783b9cbedc1ccdea054b11b0f1389b2c4df3fadc93588eccbb8058094bfd58f83ae709272f92c1dcd38f59eafae0ec4e753589a6f99a7d581a4377aa45bd3c19a5ebcd7aaede184b0de988c477ca0971836cb670767358623c5e5c1dff26bd661ce7395aa4731cd4e5173e57ca4731e2636e9eb823619a40a6b11d82795ce473182753c2bb88d8735acd6b (by decide +kernel)) (k 5 7 14 0x2129499227538f55b3d7b062d283982532e35af13a3c3d0e6996fc866cb363d56aadf190527182416388d2b7dba97231d8f7023c66bb9a9792b8ceb0e68b9477cbd144ec304cd6b5b65195dd322cc87bd789e69176795eac93013cd073463bb09a5af59b73 (by decide +kernel))))) (s 141 (s 91 (k 5 7 14 0x135f6877ca6c31950e6b4e0d7521cb1891b3c5b86e7acf5509fedcaf254485b6728c1158e84c1b391754ff14342d99a0dcafca04c3b39cd03a9f85dd6f05d8fc35a50f0b21a8971fadb328d961ca857031ff138d50e78ad7acdb9b671688ec86917dbbeb3d576e23fc5bacc39d6582d785eaab2369cd466c34277b599c7bcdcaf458264b42c8b (by decide +kernel)) (k 5 7 10 0xa4a3f27d1e55b2b415b650b02db3472ac70e7366b02cb9caa1f27d1d36b650b2af8b04e2d4228f15aa86990aed4ccc16c01e9951d28775aa1e170ba992f6e49cbe48a9831ccab1482dcf9509d0f1205916e3 (by decide +kernel))) (s 103 (k 5 6 8 0x6a89d6b92d8c95c96bd80e68ad75ac2696439ad04d610a1cf156b11de178b7df15e9b9f578ed5d2de3b9073d51602786e4b5853 (by decide +kernel)) (k 5 8 13 0x1259b5e90d6678a9617838a2e62993ed50f2af8b4dbc78abef19f5e1e1fc37822cd70e78924dca1cd6b0a783e595a55e281685825ab719174819ff6fed0e6ac22eb56168595fa88ff0f4da1cd0a4ba56ef97a110ab32535fc88b2a74b25edd58ab55997eb36efabb35588b24fa84762a898e6acd67859cd7187ab0c213b57af6ca5cbf59b77fdb9c73a2b5785c284c39c284f3f042e9dc685e538657d5afae751fb650d8623 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p125 : Impossible (0x20000000000800100200000020000000000000000, 0x200020286230a42000202000000000000000000) :=
  (s 87 (s 91 (s 101 (k 5 5 8 0x1b24bb592ede4a63bacb6f9e871b6d57bdedcac1a568eb83370ad48775893 (by decide +kernel)) (s 125 (k 5 6 10 0x1640892bcb1997636fd5160e86cdd5687a89ffcf45ee7ceaae472c87b5ce76ffbc0690d548bf9c0750124fe01fceccbc93adc7f68f29d16e3 (by decide +kernel)) (s 133 (k 5 7 12 0xbb72f5db6df472368fbc2cab73a1d6ddbe0e12a7ea4c62b486a93969589ec934c5db6cf8b85e9d2246087f95bb771f2b2917dce515709a1fad777d7c78cf08e4feb1eeb64e9e9f977965c4b590f077eb9795f2ac7d0f86cad9f804b727b9d1e9227c9f1b910ca9ba73bad71dc914b397e8727f5ae4b2e4c86c3 (by decide +kernel)) (k 5 6 9 0x454548b02f54a84994b8f29a8d73f0d6963d4b8c1c7ba68b24c9663ac8a8245816c348854ca2d1858db247ad2b6e9f170b07eb61d0d8b (by decide +kernel))))) (k 5 8 11 0x69b4754cac9ec5d900b95e3be717479ccb255ba73bf1c0bdacb395c54a9da54b6cb1657fa8d7b4924c6f992e959562a4cf4ad6e9de7400bdaf8b24eb08f651200e1c678eec2ad53adc8f85c222e18160b14b295a3346bd9763e4c974249e878bac6576605b16cb0c960f76a2fd641cf54eb322d158f55a061fb1f5c2458384bd17c395e1c7eed1ddf422f2bc5bd765ed70982e0b482736ae1484b95ad72d664580d6afcad5c4b7becb866e3 (by decide +kernel))) (s 132 (s 72 (s 147 (k 5 5 9 0xed03c13a04fb7df48c761c62860a19b8e3235d1bbe4ab9c8d7d25e6a971e93 (by decide +kernel)) (s 57 (k 5 5 9 0x95595a5519563302e5d049b0e38c8bb77951aede49ac843b1db54226e423 (by decide +kernel)) (s 157 (k 5 7 10 0x44d2ce970adaa8bc4d2afaedd2e15b53171358b76ed76fb4518ef97982ad4bf5dbf42801a6711faf280dad41668ba2a5ede632ae958f458605e282c5964d58b0aedf30d2623bf5dbf452e3751c223072bc9c44ab160ed76402eaba47d17608962f49eb3 (by decide +kernel)) (k 5 7 10 0x15953ed00d02e12d5c880698f498bf4c712e8cd4e9b8f9466857528c4e335c84fb7eae5e27519568b51daf5547c7a215817ab19b2dc251b2d9567494d57a4f938dc45678f8c85605c26cb5569ce9a4f59b73 (by decide +kernel))))) (s 62 (s 147 (k 5 5 7 0x99563efb956e77cbd70be69f2a9f2e99dadacd785e93 (by decide +kernel)) (s 57 (k 5 4 8 0x1da04aae3e55dac535dcab8e00623 (by decide +kernel)) (s 157 (k 5 7 10 0xb3a5c2f6aa2f4ac5c4d458bdab7daa80d79bb461ebe0ef54c65311a96aae785d481cc62379ba9b195f1902d8bf4e1fef5572f5755eb88e6807b5e28bd77ce0feb442b72b278889a94d9c2bd2623b6cfa54f000ed7a93188e12036eb7f4e3ed4b3c37c9770a01a5302e12f9e6170430fb6cd74a4aef544f49eb3 (by decide +kernel)) (k 5 7 12 0x1104ed68d851be346e305298a39c94676b0911d8c146f09b1f33470ed91a735d2a99e93057bf9ec4e3540fe7b16d62747b227b1d644fb5957aafb4472af5ca3607a5e2c280b5da09d1c5ea5c42bd70188e6b49aed70c40f16d627452ba4d827c254a3607a5e2c280b4ce2f3319b4cd26db7d2944f1b3e207d1c17a4f59b73 (by decide +kernel))))) (k 5 7 12 0x1ca4ff75ae7e33b1b7823b76b02e36d94578a2da2ff01b74d7bc260bf06ac66b972b1a8d96cfd28af6917dd65d6ed70cba655aac5e05b8f166f7b5c70ba73502d2c9370e9c0e24f5493678ef54d3681c0f566c5b2d77dae8cf57233f2bd7a3e5d3a274b87aab9f5315a03af4eeb36998cf5a9cc8a89cad576e654c2682b924da96c3dacd5e9bde69a7b2623 (by decide +kernel)))) (s 142 (s 147 (k 5 6 9 0xb6a9c017795058a2ace899c22262e46e1da8874337192a29d305b2675aaf9d5263504a4a43bb0f9297391e93 (by decide +kernel)) (s 57 (k 5 6 10 0x4c81e3b76bb9b9dc89b7b4d873b9136bea6230528e90c2c9d36fb267582b12297ed699048bed102daa5867d4eabd08956f348b1963a6e3 (by decide +kernel)) (s 157 (k 5 7 15 0xd34131378e756b95f4671ce887761b51aa35465cf16afd2f8ce460a6352a301a75804adaa94044dbbcab19cb0abee43a68b1e0ed6aa8989a43be3d87d1719c8da8e995b8542e4071cc06e92cb84abee4e3e26e721e2f874aa3008cc06e29d7900352ba2609d74a904cceb11dde52f33c4d91ea8264e74cadd944dce71233e1b2b1ee72cb1fa4d470dde05a401eb3 (by decide +kernel)) (k 5 7 12 0xd34833de6b8df2b138276b2da4a4de1be8d94e9b8c06f77eac9b67916034637518f32e3d27136269a619ef389b659575cf77dcddefd7a5f4047a3ec9a78fcad14bf499568b5593f4c17c66973a713533a4de7645b74827d1826c9c0dd2e74f59b73 (by decide +kernel))))) (k 5 7 10 0x16ac78a03e12bed2a75da0302cb9aad6d5192492559d2877b70f1445a2e109f4aba9c8b62f5267528222866e384d5369930ec33a117643ad538467d4d5ea790c5c20793916cb579d1322ccd4e8e32af1e93 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p126 : Impossible (0x2000000000000802100200000020000000000000000, 0x20200020282220242000202000000000000000000) :=
  (s 107 (k 5 7 13 0x2564ebb436e0ec6ca3ff44c17abd7b6d8a132724782cc9c2d82a1c8c36b0c2986d6386d4a2186d4a5a7d99561a44c2ae9e38867ee98d0b303facb2e5c8d8b7ca2b1784d1d69a2b1739b475a645f45b3d53fa6fb440976a34d3992d65bcdfa7e992d8e3d0d3518ed2ce383d1d704f5551e9a4d8d372d4b59ac44744b1ec315d395f2adc20e4dcf52f6b (by decide +kernel)) (s 112 (s 147 (k 5 5 8 0x4b69f23e66c6b354ea5b9618b3350a6175c248ef582d15ba7fa8d3f18ae9f12f5a8e2b (by decide +kernel)) (s 57 (k 5 7 12 0x1e51468bc7375b193344a9a8d21b0bc90ec5e8338af1242284e4b675a30d8b5489eb5d84a61249b99f5293e946228c36b1ec701a96a963be7ce4951892a529e2ef17ce8b2e09925298b1744f6b (by decide +kernel)) (k 5 7 12 0xd7d60b90c9389b666a237553b1709dae66d910c06947739e301aa38ac175f1b0ef2c7a9e1411190ed32a236182d7551c56dce36ad700435466ba90190c161e17acd120a344b6a2b251ed87f8a4a2a76b619e437ef5ff9878a52f159bcdec9abb16a9b055e754d27d4733406a5ce58096d704e12890ed58f8488d868953c56dccf36a20870953d8785833 (by decide +kernel)))) (s 122 (s 133 (k 5 6 8 0x494af97d62db859d39644ec2b9e2c49544e12274bdb983304b1ecfe3516b732e69c928ba30439d7311a13 (by decide +kernel)) (k 5 7 13 0x62f74f44db4f21ff8e213f1c8dea01e721aa0ded8404f23b1c2c9f9320999a8b0943be895be3d3d26daecdc7abd460ab8ac2982937c5068853ca80db98281f0b4489d52c30e6434d5b98385ad7ace575b81cb314dcc540e9cc15a90adcd860ce734b48f234e59015cc105a31f2ccac9f2f643b266a96e6e311824030d09aa4abd9c131443c64614d8b (by decide +kernel))) (s 132 (s 72 (k 5 6 10 0x8dab1f04d26e02bd10a2bdb9fad577b9d4c5e17acff6c509d8057a4c28d52ac7b6a34af5511e9eb88b8de9833f4d7112e313a3a7ae30d09e6d6582d36b1765da4d15853 (by decide +kernel)) (k 5 7 14 0x51a03586140493ece1aac96c922fc00340e3dff505b98ffe48f4c4655f2bd7a3044f5cf96282bb2dd02371b2d24e8384db9daaa5860cdf6a13e5bee7414ed493adc374ab1fc98f647cbbd3c596bd38276aaba36e60cc1d389d96b0d09f3354b77825239bb589e547b0374230c4fa1b6d907c53d30a74ce12aae463c2b84c24e905ed60bfd352c46cb58785873 (by decide +kernel))) (k 5 7 11 0x8a8ac7c9d89aa53323617b5e947e365acb629937e5e57a76515a960ac44354b21ae704ab556e7eab49a5380c2f59a28bd6ab6427c2768465cd54e9171e33000cc06aab1767b2a9ee755f3a83abac4684c15954614e8b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p127 : Impossible (0x2000000000020800100200000020000000000000000, 0x20200020282222242000202000000000000000000) :=
  (s 103 (k 5 6 9 0x65b2196c1257abab55ade430dac741b4d23c0690d02132cb172221a23c68c660a47d913a5745d2b2d11d37ecd964386ef418f3c4b24ce173ecb62f07ed166f397c9ecb22ccb (by decide +kernel)) (s 91 (s 107 (k 5 5 8 0x32e5f54ab7da2b7f9fd7ea478aa2a059726a324e5e65af2e4eb36791891cb (by decide +kernel)) (s 87 (k 5 8 13 0x71a57d0cbc0680d22fe7ea3fbcf45cbe488bac8138e8bf5dbe12a7a8c8729aa23a0e49ee5568bc5c82441e2c7e24599764f7aa2d26e1dc72ed6a087aa831ede2d63c89290a95d158bc40e45fd65963e3bbd517ea83fe78fa5ebfa7bcc951779ed1ad8e755cf38754b8ecf43d76bcad96866a3fbcf69860b8792ceb6e9a3dd357ef741e374ca558907b70aa05695e24fade6fdfe28bfe66b7e9af3 (by decide +kernel)) (k 5 7 12 0xca431c58b2241de772436cb041b7325eca8da6ad10e1553e5c1f0a94d06b1f04f14aea985638feecac8c5b734183344d9d8f01b1c927af2413d3bcc976ee44fe6aa0eb72679ca506f54d974165e8abea755d8be0ba2e1259dadb2a365b054cfb36755bb5d2bd3e8a3b2c86d984bd374af3418f3 (by decide +kernel)))) (k 5 7 12 0x19822e42b1ef3932cd6d1ed9b232cb98e502272f30f4391ce0fc9f50ab040b1cc13d6f8640ccc76391cc962a05973dac1126a06f4a84c9b903cd920c14145980d2be141c56198bce99cfefc4c2c325cab405c8ac89aa54665e6d28e8777bf064af7a722b6af09cda25d977b75be1e172c8b84e73ef518784c5665a16e3 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p128 : Impossible (0x2000000002000800100200000020000000000000000, 0x202000202a2222242000202000000000000000000) :=
  (s 107 (k 5 7 11 0x2112ea99512e3dbfa673d5621d3c1b54c7de44e45a2f42591319a57bd1b2c3bccb7a244b1709171586d63f5589c5910e9fd6b358865fd58617ea2744af8ac8b51cab91974e24d974fa4290618ee18579d8e2fd65bbde232adcbbc8976049eaf5789724d5e4dc4b902a6c04b749022ceb (by decide +kernel)) (s 87 (s 91 (k 5 7 13 0x7268f2ae4fef559572643f5d56da2bbc1f9516b1e4732486d13db899a61be51268ab7a960ef554bc9baba482cd81fd10ec55d54bd0a94ae99953dcb9d28934cb252e39e5759f563e862492c36eb306fa4e9fd6793cf93a2f72745221bd7837ef2009f53adb6de2e06c3 (by decide +kernel)) (k 5 6 9 0x10adb7cef951bd64aa2c9aa41855c8d69aa9827b96383351816caa78d77cdb77cd97a39c8d779af435f4b2ad5367e96a58eb7fd6aa65d4605f168b5ab92993c3c2789efb2ff6d9116e3 (by decide +kernel))) (s 77 (k 5 7 11 0x231c3498cd2834518e6613365c440cd283aada28c734498e4b92092e67459627a735fd6eb447289ce8c427b6d939ade9aab9f6cc3982404e89d6d35ebaedfe66345783492f4609d3c4129934584a39cf27d4266a53929bd4119d3a2ed2579d5a754a529588c864b6982e0c31d9d20deb (by decide +kernel)) (s 112 (k 5 7 12 0xa9ef954b10d20998fed2e3b4b1e69b98299b38141731dc6da0c7c3e9716e971e17acf1c38d0c71262ac9c6cbc7b1c4b21a4356f527aec34a699f512ec812f5e68e98704e7327cd306e7ea27c2a658b61e160cd76a9c032b8f55809086d9179ea81675a13 (by decide +kernel)) (s 122 (s 57 (k 5 6 9 0x2d2e0ea3bbad70493af2b69a63b497703e13f494d3e913741ce2979305be441bae6237c9d6c3 (by decide +kernel)) (s 47 (k 5 7 11 0x75b34a36cbf5b5ff1e3dd7a60c4b3c95721b878e724234ce5fe131df99a294d878e37d6f84cb2d37898ee4128b347a7379a4dd8bcbda2c129d13f59bc49e6c908ee7a274cfdfb90e764d86dce1383b3bc711695399b2589fd5a6f960910c5b0f0b (by decide +kernel)) (k 5 7 11 0x1c9b261e46a26a9b8f974e95c248f2488c39926388c732b3134b5ead652bfbf1259b13eb4d6104ce6b83089cde2d872585e0ce6b84ce71cb101c13d59a21dd644e43b572fe2db9be71e2fef4cb978fde94cbc4e03c2c39a241f639272b9ac489d8f34dcd104906d8e3370f95cd616b5eb3 (by decide +kernel)))) (s 132 (k 5 7 11 0x169c658b4f93ea2a54e00b805da58f8a71da70fa238c1738744bd0e9a37ac47c970343ae5512a59589da6a397b73e5440785eb32489f7dd554b067aacba711b2b81a1d684c39b2a77454bc5e883e8d5edc0488c2f2bd66bb4ef44abbbf5442a72f30558f6d570f13d65e84f83b47a99a586f4c19a6dca308bd689d7536513b14e689c2412f423c2ca99a58684d6b (by decide +kernel)) (k 5 6 9 0x4ca5e74b5bc4444738446e78d3203d67ebeaf4c4f34894d596597bd97cfd4c460ce145eb55d58ef95983ce93d783b84e901eb375daadf8fa9a13 (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p129 : Impossible (0x2000000000000800100200000020000000000000000, 0x202000222a2222242000202000000000000000000) :=
  (s 141 (s 91 (s 123 (k 5 6 11 0xacb901406a7a10b1df0b350db27a163feff582d03ecf0aa54381a4db0246ef85a706eb65a4ddb979c3ec7e91fcddf0969833f516e1b7cea34684f73e704e77b182a5a1683 (by decide +kernel)) (s 88 (k 5 6 9 0x1ad1c1538a14b65b1dcd6ff3c64ab4cd6a8e5654c3af4c79a0fabe4a9f220e0349ba706f0730ec9c483cd17f92742c0b (by decide +kernel)) (s 74 (k 5 7 11 0x144dd3d4ad07b60bfccd6f377ae44b402fd5eb8a45fe45a463dd2ae3952e06090607e5baf8f94cf5a763956e2de0b68855e0e0cc781b676953cb0db4b4a9f8d0b519aa9e0b60ed5ba991ac97f5ee764c18e71801c6d575b35b00c9e99cd93a8fe743 (by decide +kernel)) (k 5 7 13 0xa1c12b4d16468945d18f7518a91e07e0d226e49ccf19a00a8a44305a03328b40b0054c152e0763054f5a41e8683506ab87dae1e4ab4f16a8d078b56bc832e0bca619238ad47fd21f90fe351aa80b3a6deae074191d73d4b4e39864b31cfc0641b8f394cb5a66b54705d53 (by decide +kernel))))) (s 85 (k 5 7 13 0x83726d1557a13274d6f05a39f5e586ae14f4d822d0b81beab5ec703148a7cbf65ed922e6e348ffc1cdaefd8bcc10e4643bc0e3285a2dfae3c8865d8f73614655c6632a343d16c832db2e4a78081d0d52ec54a9db2037a60b0724e168445ee74bacc883b5605c2a85ae89bcfb908615f12f44b7598ff25bcce2b6ae46ad7227d19683 (by decide +kernel)) (k 5 7 10 0xa5cae87065291dd2c16ba0f0b0562f4774b17419960a1e6b87a9f2543c459ebeca125a0cd6e242fd2c2db2c24f1485d900bf5d0d9a18e487e3983f29caf5e024b2afc6dfec529c1f738753a280f0b35b260597305d5bbe1ea78325d0d33acc3ccbd70f1668b25a0ed355dd72f92d6787c2d8e5579242cc8abe2c8b (by decide +kernel)))) (s 149 (s 103 (k 5 7 11 0x1d9a3c8a8b91dd2944dd69d2a5f8f9e06e9a582e546561f8d06ab77ca7470295c4cdc44bbad6bc61966197ac7b74b45d83d3218331fe93759ab97af06836c9adf29c5fef793f0f1b469a770e5b646964e064996e2af5ee48f64d0614d147eb8c9520f69a636c88bcfad30e6e351b2496435ebd97318af42f2a05147a32ca023b4d0bda8c6f58f3 (by decide +kernel)) (s 91 (s 112 (k 5 6 11 0x5ac358f8c0d56c576569fa937aa61ca917818f6cd6e24dc19f13d3f4b822fc5f4fc78c0d380e5773e5e383657192c93d15754c16b900c30fdee59479986c18e6a3 (by decide +kernel)) (k 5 8 15 0x2f6d5106ca8a706e086291ed82ff3cac5415a4ed150183fce4645816e35eaf6dbff16e165ef5acc1786f560cd9509873a5ca927a1e769d53fd5b36af59d32a7c92a2965342c8e2a8dd1383f5167ea4357ce54f96f3f837eb8e7958a99792e07630554d163ddc6c6586aaab72f6155b0d22d6b6ce9c7990c554f8af5f5b4de33e955c969db4e8f6f2b922195391adcabc89cf978503a3ca60fd2ed23c86c342c53b973e572503519ad59b57b929ec20743 (by decide +kernel))) (s 85 (k 5 7 11 0xfb43285344cc2b864d5cf5af4b71bca6395a8592d8499b5714c86a952eb3c3d36eb1af06685c5c30726e435d48ff58231a5eb3c2f9486f9de989e0cc32e5fb48b42e56a9cabe5e0be750e46375b5cf5c1bdf7f3a892c29e0d32ea8445e90a48f5981d9d41562902e96abcd3d20e2b (by decide +kernel)) (k 5 7 11 0x15c50788322f6e60a8186166b602a57ba9c03e48b8b341a647bbe64f0b6c9a1725dac9c53278a7648a02cd69270bb21467572e4af6ae70fa463922ac168f1e02c0d33859ad9302cb990d520cfa95615acf0f5daf951a00559a635ef69c386d1a7632ad0be2c8b (by decide +kernel))))) (k 5 6 10 0x4593b170c90c2bca4af80b7da9570a7566b4efcbcc3e64b919a448126744ad38646bccd234c499ad1db24780759d305239a50bd5e1481a285b0c8b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p130 : Impossible (0x200000000002000800100200000020000000000000000, 0x2020200020282220242000202000000000000000000) :=
  (s 120 (s 122 (k 5 6 9 0x1137bbc33564e26d5e4de52dcd8b34b0d248dbaee5f2c122681c4ee443b62d1abf8645ca45bc4d4a157e3 (by decide +kernel)) (k 5 8 13 0x87a5c220adfacb6f8da69d602b24a67eacd406898665e61e84e55c205aaf9c4e75a2d65cdfa778ce17d4d16b2f5313956048b7ab89ceba2c79aede3c1732012a48f71e2b95cd72fb92afeb15be5e8b11a16abd973c8b47c655d5c89f468957646565a0de2bc6df670fd1adccd265b5a5eec1fbc8fc4ed56f1c97f4fd37ab4dad76b589e8d21cd121f9d22d04477858ad01acd9509ad72a4388f253182272ac0879f5643 (by decide +kernel))) (s 141 (s 151 (k 5 6 9 0x2d28a5cc422bd34489d36ad64a880c7990e321b704530d064b54e7bcc77fa22fd5aae77bc95774b8c8760cf3aab96c4ccb (by decide +kernel)) (s 157 (k 5 7 12 0x33c962ef7957434afb4816eb6abaf016902e09824198250f04c0f8663b058e2c43da58017393292cb9bae9e649973eabbf7fadc6fdbe96704f970e43b22dc62bd5e481da3a64b5990f7a845dbed08106ee307fd42660c1d8623 (by decide +kernel)) (k 5 8 12 0x1d28732d9b49fc20e559c730cf27498e65bff38e5560f281e078b17f3b91978ce26dd725eeff575d89a67ef01c650faa65ff309b1dc36b0ee7597389f72c3fac19827efe1b73c513fc1714905561a7c0da994d827022dd58ed932f16f33b22e769c5a65f2c1087116e355b2c5a85aae376e5910d13248961c0c97998dd15b990f48b32c468872e7ab5d0dd3df21cc16b57c62d7adc1f4996c1c1833c71d388d09c0c1608315be3af32f49953 (by decide +kernel)))) (s 85 (s 176 (k 5 7 12 0x45a7349fe9c4a45382b4dad4065fd255059978314c039b5926f058a48b32c470a0c3a264ace113ae744024d98e5ac86db7ce2945cad36db50899e7324df31533e5285ab31264b7933f39866f98aa1152d715a2b48fde85acd23e064ae372b0faae18659d3 (by decide +kernel)) (k 5 8 12 0xcdb0519d251acb0599783dcd121f0053042922ccb11ee4ca0ffda0cd2e5c3c8b32c1fedcc873afecad69cc4643658ae4de0853a5d932f064ab924fab31ce7345a7780eac4624d33adca30e77bd8f7283b3e7ceeb465e8f7283b3e75a25eaccb2ad132ceeabe75ad0b8ad52ca2314a7314bde2732c2c26aa72b9a22ce9c66d6cb08f91a75ce8cbc1a2dd632ad60f56293207ab1262914d5356e1b5eb3a623151399114576fb (by decide +kernel))) (s 78 (k 5 7 11 0x1999234a2bd304c76c334893ccb4d46e2c61c52d79974dd09ecef1cb0121def4d5263beaf733b6d36478a35a84b5f3738ac5a2a669d255735e29d2cdce2b166ad654ea80b65af7ab0c710d6397365f39d70cc12a903cb9e2dd1d62ab5a4c0761b (by decide +kernel)) (k 5 7 11 0x3a99202da478ad39578a05f2a06dba703817245cf955b9d1b6b92d6472da8ac33a7df4485e207b6566b0c06620629310c32c46ab1b447f8c1c1980f0fec997a784932de4741759d7e98a3a30d32d3dd18f162f02ce6c1d05a7335cc86b360ec301e93 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p131 : Impossible (0x200000000000020800100200000020000000000000000, 0x2020200022282220242000202000000000000000000) :=
  (s 103 (k 5 6 11 0x597511ee6488f78532f0b68900e755e3c1ee1ccfb386414cb31ab369a63f61ae335b83ba2c330ab4470674b6bf8af4a231e694f3696447448156a3f79931232c8b (by decide +kernel)) (s 91 (k 5 7 12 0x14ceadc5343cf45c2e784de5f2629f2f4798c92e10fa1f8da9ca553e332633d13e46e57bdb6fb12738ab56d4d299ae0da26e72912ed7a55e144b35a22063f1ef2b6d88589ec868f3572ba1704cd517eb43c810df9bf37d9c968aace8b066d4d8bc1a7943e8bc1b25e750659671c7eb42d01a99659b35b4799233c7fbaf7b5aa7fa42e66db713c4fe438cb72c8b (by decide +kernel)) (k 5 6 10 0x3ad3284c136c856494a25b2799ec5924999ad93d8fb2cb9c0da392e1ec6adc968b24bd1a929a2f87213da98b94927f699e2bf1c361f862f6ac2999384eb7c3924cee5a1e4b50b0e65916e3 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p132 : Impossible (0x200000000000000800100200000020000000000000000, 0x20202000222a2220242000202000000000000000000) :=
  (s 141 (s 109 (s 107 (k 5 6 12 0x5946e85d06fa60f21f66e98562a2b556d3e61fb2a8fc720b45c1ac089a3391fd6f9c519a0d2adc8e5c0d39b672a73c9d87f347af7167058e15705e3d7c97e3 (by decide +kernel)) (s 112 (k 5 6 10 0x18994a135aeeaa379a17cd011572562661db213c73c00c864b07a32ceb461a0d73f9d06a8e2b (by decide +kernel)) (s 122 (k 5 7 12 0x31ea41a61acb0b0a11e089f102ec60a2b4009fd175bf0c8b15a02c68361587431370a15c117de24c761c056b8268cd53c9e1aa89fe721ef0d69e29e7c723a2c171b82d160b44fc40b0163471389facb3789aafe53d00c918f83de7ab2744f8c87bc3c4061ce4b4506c56834e9de7c6a3 (by decide +kernel)) (k 5 7 9 0x357829c86bcdc2ecafbea90ff8697ab35c8c9568aa14f3aa90fec3fc391a6d25ae351d160a0d4664a07aafa5516a25349f25b18227e672b91a4b8305e8909bcdeaf0b0e729a4fd96af64abe666b4551f94c1f1cd6985ad643 (by decide +kernel))))) (s 91 (s 139 (k 5 7 13 0xbe70cb0f92a7056c9d301946c14328425d3a16a3ce6cb502d616284d5501972b67b253a1644cd5cb354640cbeb25791735aa3eac16a0dcbcab4ae16a9c0b05f39ab0cd6860313ddaf709d4c9c643b755daa7e553da6cc368a001b62f365b95f07630c8f0c7eeb94c498560923b0db4c61fb242c5397ce50f92e07c3 (by decide +kernel)) (k 5 8 13 0x20d418b43ac90d6e496a341a2b448374e31d345d0d66b91298d57dc9698c36d9252a765a2b0466a3d5bf487b660680f2b5f1f1de717151b225b6447e94f077e4c547ba2fd5106d5e685e26b25bd25478d5c0cc768b97b8ec6d4d069e63bad236e5ffef8381ec3b1b66d3187d0f30ea3207c75a367939cf83948e862b6ab4d07859ae327a00aa329ba28b1e64b67255190eb327f3ad28196f348e095a64a47aeda0d2cda0e0b (by decide +kernel))) (k 5 8 13 0x193e8f88b0192d06ead930d8531542d3b4a4d8a42d86e9a18160b4c8193e0e6583bf2e39f3ad2d763913d0431d9274996c1321c4ccd79569ba81e9941b0c12028785b64afb2cb9dcf7ce0aca87f1b90966ab44761b03d2cd642d1d687addd419b5619a8fc708e6ae7ad33561b4391e1639b3a0d5192c2953ceb4d06a8d0705ee452bcc96af775b1f8f06ad335a8f9ae52e64b1582fc7597cf9e4b5a655f29ad5602866ab4a005916e3 (by decide +kernel)))) (s 149 (s 109 (s 112 (k 5 6 8 0x55639ea89f63c489d0985216e0a5ae0464334e1c430c9692e778ca13c9d927486977ce66bd590ee2b (by decide +kernel)) (k 5 8 14 0x1417060a238a54d87f92f5c876038747ca6b9cb61f1a6e129522fb9491ee0937ab65fa2626d961a27b7fb8fd37fa56998447da6f18e68c8ce1e0c3ae69aa52b0e78e1f691afc32522fab01b84de6784e711f2c576b1dceb06b590c154a175a13fed13c55bedc623d1a38c3c146facf1bae1c46e84c8ff134d86f1cc2a7022dd1e2ecd249267559fc719b5cbf877421cdd183de734e4d0f8755b2572625be73bf8ba461e5315a5703 (by decide +kernel))) (s 103 (s 77 (k 5 6 11 0x1523d18a18ffc6d923a0bcf8ad56c3bf648fa312f1f3d83cc1f8d93218d31586cbe8d2bcda090642f5e981588dab (by decide +kernel)) (s 147 (k 5 6 9 0xd9f3d9cc09ed4895ae630e9b4c770ec8b5ea927176387d56c4b85c3c2c9fc36ae069b6689b92cb7b2eef7a2b1c2f5e0ec883 (by decide +kernel)) (k 5 7 11 0x23361a6ad6478556ec04f6485b2e1cda6ad703c6e8aadfa2598ae5184d156d0683717b245d88ca85ac874af5c28b30aacf06d90e6b5035c91d0689341a0dc5c522ec7648f954a51ad64341b47e2458ad8f148fb01cf15ae070a8ca8930174434188ef0b2ceaf8fb32bc3a3fb689f635502d531e2a35ac8609c38b0b20069fcdc78f85e8eabb8710e381833 (by decide +kernel)))) (s 91 (s 85 (k 5 6 10 0xab2b95f0f550e62b5c8af83d6b219a95386d76cbcd74794d0beda4c560ade77b6933eb8e6ac1491153cacc40d36c112906ae27b1561a851dc49e382683 (by decide +kernel)) (k 5 8 12 0xa6d7fb923c285a0e60a42bc2e53ccc3da698fc67bc930f8644998ec8b251498ff0f7ca63a0ff20576bb8ce2630bf0b5e633d23c67a856bbe5e6627430fc702bc2f0734dd5b83c8499ca8f75ee63b2a2a4c7f841dd3685f8323a082c94e96730bde330e1685c355f0eee4422298c1c0c56a0f076259adb3c1c32c5c4770a3dec98658bbaa0b1f937db65fc9058cf47bdaedf6c288ec2f39b0bd78385794c168f05b0c2dab (by decide +kernel))) (k 5 7 11 0x2a458875c892f7148d392c162b8a44bad2870c53c22b02c3235d56cd4d34a7ca518fc99e1173a50cc10935dfacd86b97aae4b4890b6a8a7237ef6db677a09edb74a0b149468739917e38cd97e12ae83978314a77a5d6e8782d325405adc52292ac0887645c56e3 (by decide +kernel))))) (s 157 (k 5 7 14 0xe9a38151f4b63e3a246961f0cd111c4b0afb9d391f128a34e07c33ac148f60393adda03cbf8e7a9f293fc4b15bff891660b930d3d4c484770bacc2b05839938c8fc1e335c552b122c9a7ab8908eed3a61feafacc2beda4c7191e2344a22790eec3e74a3ed4451e1de52b5cd721e28461bf5cb7a21a4d2b244c014e989703e1e93 (by decide +kernel)) (k 5 7 12 0x6436d8d18ed8bc4f0a6ea4a849ae8321ebb0ef939963985b05cad83a0348644f684d86997838a11d8a85f6bd82b67803399c084cd26588e99ee48ea981c2dd5119976591761d1af7923e6991c16e650989ec351a6647e0e164f5034e07c3 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p133 : Impossible (0x2000800100200000020000000000000000, 0x202020200020282220242000202000000000000000000) :=
  (s 107 (s 103 (k 5 6 10 0x1d2c317497716d98626e4378bd5f39379561947589137bbd57a772f54c513a589bd783d5c3937abc4bf6d2188c4be5b6fb7036ead5679b6fd3339e3126e9f054c9227c3e5b0e0b (by decide +kernel)) (k 5 8 13 0x9b337382798851efe7771893d582628af558874f9247aa31235d2acd54e9b8f54f31358b42688f3eac89a2a25ef950ef5524e1512f5c555341b9d12898ee24c19243bd72c6f98aef34b361dedbee913e8b4489ec790deb92ee6a1e3be1ef32ac5a958e1315957e3258bc9bd86c60ff2d47597513f46e5e144fc3e9c498a589e7fa89663cce37b1a7d2850f5ee63bf5d3d0a1747c5b2d66ab81ea631195779d395e737439331a4dcb (by decide +kernel))) (s 112 (k 5 7 14 0xdb5084bda62b74eab93f4bd62ba3226f924d1c4b9562f16f16f92262dc52c77cdb78e62414bdf65c968979b0554e4b4855c25e827d930dd2dc7e365b2cb0ffab0f2f33d7cb763b16a365af9e2b212ca87921c2db2126b9b0e8d374c1e94f2dd70fc3896c33ae56d31374f84ec6d96ccb3be1d5d78c1e6459ac4c7827895109c2658c7c2f0603 (by decide +kernel)) (s 122 (s 98 (k 4 5 7 0x39244f0a0d66fb1ca917502384da5c621cb (by decide +kernel)) (s 80 (k 5 7 11 0x10b458f7762c52edc8bf83a7212c564b49aa23c5cb4a6c35130f8910ba1a64c2f1716ff21a95fcb81b8e16c5e76f1d26e70f45098f1e9ff1b3a43a78bb9678e1e294a7795a4231f0f44c3e2442e59a6d4dac5967bbb1edcc1c70faad8f966c35089bea58694f3b69b58f89bddd8f6e77352f4a779b84b71144e61f122178b44ec7c2eab7c3 (by decide +kernel)) (s 71 (k 5 7 11 0x59a55cc85926e94d46c772c9374a779b55b89374a6d352f32755b55aab6f37036269374a68e90c99a44bc5da13c7d639e294cd36ff63cb33ceb7305364b348061e2ef10657784966e1349ba1a648e78a97a53bcda8d63a9556f0bc574f1dc6e95125ceb7108d0b (by decide +kernel)) (k 5 7 10 0x5a56b1541d0b3348d369a29c488f8789519d0a6ed22dece69e1c2557cb11906e26a17d542fe99652baadb5a4dd29f969b536f9779aede318b2cdc2486b1f49b4cd9fceaac7b9659d1ef65e88eb12c113b925347bb9276937cb1cd8f74f1c438d46b0dcd27d29c34aef36697069b2e95929374afe5a349f03e2d75b85f0d8baad873 (by decide +kernel))))) (s 132 (s 87 (k 5 5 6 0x394af0274da4ab02e2e136427b8c56a8d51b295e6b1ddc9b9623 (by decide +kernel)) (s 77 (k 5 6 9 0x12d8634b13558e6aa04752ccd355b440e43b13ac39824ea726965a031edc2c1e99d047a3348d7c4ef4adeb (by decide +kernel)) (s 72 (k 5 7 11 0x3c8261bece9dc9659e58e75ce612a425aa446b913b0e09e65ce75a7eda55c0d3a67973d54877e9e2f59ea98669b1cce8e6e9dc9658336e769df027aa529ea997f512d2904da6cb78a5562db9a1304a28956e5f6d96fd7951d78e1e5bb100f0b (by decide +kernel)) (k 5 7 11 0x4edabf5659b111f08b9674259e529964cbf2b1ea425a5209be6ab167ce6cb7448770344819e8d6689d4ee4e4db9da58f0270e35c8938e8c06237c9d785fac281edf76c19b8769a492a6759a70fb2124098b527a609b6625c255aae472f54ab9d72bd4e70188f94e9520361873 (by decide +kernel))))) (k 5 7 10 0x84a82cb171cab3502e738a55ba40be2e13c771f241be9c888a24b4fb1f872a85c7fec363be0fd3c9b4f986cb2e5e39ca893066e588e55eacf4671d969373af170fc392716ebd180d13bc002528795231a325e8cd2f58f37cb6746ca44c66954e5c7e3ddb6792a57127c342e8b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p134 : Impossible (0x800100200000020000000000000000, 0x202020200022282220242000202000000000000000000) :=
  (s 141 (s 109 (s 107 (k 5 6 10 0x590c89ee0b8abcd91c172b274a2cc778512f334484c89bcdb283c2bba69b68fc354f21a5273ecaac1f451cc86c1f659e70ef4e70513fabb1f8f1307d893ca957eae4dcb (by decide +kernel)) (s 112 (k 5 7 11 0x49ba2f261bb2c6c6794529c1319a891fd2b5d8615faef1cba9ca68ae8c07acfd39588bf4056e9ce5470ba7018336e7ea6ad5d69be5eb972723f8b8d4c4fe6a0cf1778cb72a6294c4a09a13b5b5002323fa56bb0f0b (by decide +kernel)) (k 5 8 13 0x157585c00ddd0849aa2a3a656e38aae47ab2fd28cc1c3f8f51df285a2ae7a9d3b8c478b5088ce3aa54fd480c461ce55c947b77d513a1345b04ea69e1344729f25a70f0b5ac87ab4c3f1cf9a2c7a1e707634485e59916e9e2346e47dba35eb88e6839ca56b853c8716b0be0ab322dfa6937aced3ba772187e39ab6df044fc5d8c19b7385c1ed17aa2751a13b48855def27a86cda7f4e61b4670f3259ad439e65c9ad3900b6ac3b1e1703 (by decide +kernel)))) (s 91 (s 151 (k 5 5 8 0xe342f50e5d6ba1f964196ab60141b2df2d6843 (by decide +kernel)) (k 5 8 13 0x42de3c18f350b6eee98e79379a8795753d4ad32f050f92d476b64b92094e0921745d664a06654379a475a5577491d6925a0d15062ad2a9ba68f8541aa375a1fb34556795c0d83d57c390b05d0b06ebe7865ebe0a1e8e4b0cfcd6e6c36a62aadd06f5379a8364f81a2d32de6c02a60961d8e36936feff364b41b698c36d993c73f9aecb2d0f24b5f97e6587c992e06654374f17f2abc90aad2e9fa9001a0f0b (by decide +kernel))) (k 5 7 12 0x1412b44307cbc7a569a0d51a0c1436c8a186d5a20ccba512f641915ca82684cd48f0a2481aa5af41b733cd9e85ca43900c8574f74f0ec016cb22af9a4ca64736bce3f96b451ca586c9d0ba5e3ad2060a9c32e86091d0785ee40f41aa3c5b67f3d29107367f1ad341aa341c16e3 (by decide +kernel)))) (s 149 (s 109 (k 5 7 12 0x5c6d3760e953a730f9d2d6473c986b189d6832c84d9afc75ac8e4b57903ca52736103a5ac741c1394a3783e283472b1aa3332e4751a27f24b010d43227381d0d3209fe1419a0f1768b6c3e9449b143991c93eaa7002341c134268b024cc451aca27e09cf144296c039b299765a3d889cd82aa314b5ac8f0ba94ac53a69cf3bbc7d3ab18703f563a0f0b (by decide +kernel)) (s 103 (s 77 (k 5 6 10 0x564844377c94377c9556fb24760f5c464af9b18a966df3d229964b3755bb261ce944e597ae67e4af74adc8d321d93d1864cf4b4b6986990deb (by decide +kernel)) (k 5 7 12 0xa34abd9f196eb591df247b3e38dbe21e8d068c2b570740d9da35f07a5419532561c136523ad2dff0acab591e027365655ac8f013b867830c4767993e688eb4b7fcaf061833c2f16c18870ef994e16e3878d1ec9ad74a59b54a3f6cd5aaf79aa3bb56ab5af070b756abc70fbcf16af5af4729b01ce06cb6485bab83b210d36b0da6925dbb541385f189341853 (by decide +kernel))) (s 91 (k 5 8 13 0x8b4cbd9cd4c3eb591c141c2c261faaec735ac8f79850ac1fa736af8e38387cbb562a55d807ef1d6664e060a0e09a2d8242c10c9faf0d327e4f94560999771a1386181a77a5b3c1d02962a9de0b0516068187858a8af930cb1f0b9512cd48eca83b5b5bcddade6d1896bcd1540af26ab7891ce9a3018a997f242c7c2d09c2877d04740bcfcb65f55a5aee542833a703bd3c2dab1e6d953fd547ea83354061f8e11ca9ba64f4187b0d0b (by decide +kernel)) (k 5 7 12 0x216a66098aa77c2e9608a9c581a0c5d04426842a0bd7416379b04c33678bf36f082684e183924cf61f6a2185304c7784a814cc3a67e1a1664f141b7dd2877355ac8e849cc3334850ad7453e5c1a2f0c29e1679823d745b85c16e3 (by decide +kernel))))) (s 157 (k 5 7 12 0x754eea7ea529a9d6abe59b854f0e68a87e8f86270db6ac744ff7638920682c6f9b0fca44b55f2c8615d1688968771ae4b56b46437db378771af55f81f0ceb34a24cb450e434562e679cd39a67daee29e24705077953aaaae8eb8e599783e55bc8e0a0e36a31cf32c46a5aad92314fb0ecd296f5601966bf9073550db4cc6935fc96b21cacb7154e7a9d4e76f4f618703e1e93 (by decide +kernel)) (k 5 6 8 0xe1e090adcd0e0be0cbe1a85c9304e1adcf1426833c89ed7f2af7cd7c7df9e65a97d95a6ee8481c3 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p135 : Impossible (0x20000000000800120200000000200000000000000, 0x200020282220242000202020000000000000000) :=
  (k 5 8 11 0x6a044741a7ae428716feaedc8e834e55f16335001217392bcf3640582459190c91fa3ae717832db097afa3408bf781685ed67359778e99a64715a6741e8c321932f842cd36cd7e3eb9ed38db420e0941c6d59a57cd323a0d1ba733bde19a703ae78315a2de1162adf3b1e86336113f0fe3127a342c47991bebba24c0df75df72519b631ae0bc55cf698640f1fef10d3cc8de82b9e0ceb (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p136 : Impossible (0x20000000020800100200000000200000000000000, 0x200020282220262000202020000000000000000) :=
  (s 85 (k 5 7 11 0x25512345bc8de94691c06a179923e6f1adcb1ca28514872145216723a57ae724ffbac7f708e5599a680ad3a167231dbd5c7367d65ab27ddd78943c5267cc91f358d67921b9729cff89ecdfd69d6a3e8b9939ced6f5c53a9a4ffb3e739589ed5c335932d99b24c8d2adf2859ce72fbad92e5916c5866133d99ea42b99d01932543da8cfdae2b (by decide +kernel)) (k 5 8 13 0x10b4abd5760ccc3977c457cb0aea5ca6ae55bb31da2b9e010f1a82e19b3d4e19b1b2509cbadd825072d6ecc76458a716e1842c46fa1b971954b0c06ccc09e3878db8733f16a7434c76f35861c08ccd8b5c8df5932d8f5cb33060bf549f3ae37a0026459d63964816398ae75aa45887958bc0b1db5dcebda7834722b449062cc08e6e267dd70a67b9675e0d945bf28fe82e2dd8764aa65a166ae4198cd87c6b8d51342c9dbe46a8bf2a1627b0c9d604f6b (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p137 : Impossible (0x20000002000800100200000000200000000000000, 0x2000202a2220262000202020000000000000000) :=
  (s 116 (k 5 8 12 0x59ada258274e74c1df27a9a2744fb9c89e8b60be970b5df6bf299d6b2208fd53bb8dfac89c972cab21c278ee559b273aaa561352966d01a605fd7ea275515a2dc46e9e3b8dd9d25c1e7578783b449f765fa81fa5d17e913f29564342cd40bd9fa9d2e9349d2e29da509123dbb4c53b8dfa7ab798278f63caf1017f1d0c56a9e42cfcdbc4a790358af4b71a0f06aab9ea5a3153184d621584f8c4bc5b47f3a852e57cfea4331b8d12aeaccb (by decide +kernel)) (s 123 (s 135 (k 5 6 12 0x1d528195671b60f49c3d829a2383b900b04b1f620e83fae934941951660e23f1a3491ad00ed24c95eef32d46092ef8763ee8121349361c86bbc0c4603 (by decide +kernel)) (s 55 (k 5 7 11 0x336be6e848135dd120fdd784df28a4d20dd73818246b8e6eb1ed82487fc5a78dac48732ae7fcf072a09c2e1de29ccd20ee134502003db75e6e43fe2fe7830262b49b3a406131503a2b903ef3aadd203098f6ff9a5ae5dba4db8dca8ef788736099cd1fdc4c2f07bcd36c1e1283a1c265ed3 (by decide +kernel)) (k 5 7 11 0x1d50193ad24abb4dd2d91de0ade04d0a130759b69b04c1e1307b4de176b73f605c3f625a2491a31cab141c4e959abe4eb02f1204aa09e2f4bc2e8b75531da16d4d17503937499e73451b4d51b249d6b582d59535c9df8791a85896ecf86892a82412d5d0665c5e9679d3a02c9560485ee74f42c2e927468503118251062bd1a0772c4f649d2e2d920981f0c09d33 (by decide +kernel)))) (s 130 (s 74 (k 5 6 8 0x2b29c4a5624e18e74f738e4815675758aa515e74e58a45263b4bcaf1502d724713e997a7a138e2b (by decide +kernel)) (s 60 (k 5 7 11 0x252ea95aac5e4755abf0f45fe31cb9e5267f8dd52b2674cd569d19e691cd86f1249be522f4cdc7ca35a52b3d527f8e49fe54f94cf266194e6791390d14ad55ce9515ad689e44e43c51263973c57d59ab9e526a432aeef1482dfee6582e03988d3691f55077953b9ccb8ad4b (by decide +kernel)) (s 46 (k 5 8 13 0x2cda7c57c8692959a297ad62a05d1c2f87470f65d7355c3dd7992ce37d6b5ca77eac3f6258af8f3c68727c2cd138a1cf9c99f33dcd87c9709f51149f6d4d12274ee258e6d3a9567d44314c1c4e95a244e80c849953a6669bbc7255dd225ba7cbcda9588d1441d396396a79e9515973558bc3ba375d90655243d2c169d22b7f8ccb7192a80177bcdc39273bd960b80e623070384a8ad4b (by decide +kernel)) (s 39 (k 5 7 11 0x62eaa151e49db0fdd0cb529db2c219a4cf1276934d1e3dae362b0229e6dd199b2f49c69588f575689a2db4f9312b120e7c6e5aae8dcc57d2c73a1d3a5d86dce39957388d12afcb557391d550b4ae2b (by decide +kernel)) (s 165 (k 5 5 6 0x60db7fde6df0d62a24f025ba7cbe523f2c0d2b (by decide +kernel)) (s 179 (k 5 6 10 0x14dc4dd7aa278ad1aa7128ad775c53453bd129265cd25cc0b79df111a80e5e0c3304c2d2d5280e8bb8addfa98ad798a88ccb (by decide +kernel)) (k 5 7 10 0x3f35d848b9d5a2270498e7cf4a8ad59aa6fb2f71c88c16d0fc64b47bbd7351f0e08cabbb48ad4b74f1c5688794e6590e2962374a551721be372f1289968c57c66506ccfca55092b8ac2f6e9c3a2dbac9486f0d5207b532c896ecd14bcd221c9399662b2e643752add76815169cdc6195ee4b43bbcb21c118315a9783b (by decide +kernel)))))))) (s 74 (k 5 8 11 0x149021c9d6ea078e49f31e75fb3a49d153bcda63863a06a5f6901f1655da4c75a78b02d1237c0c39d6ecc1a480a18e79b965cf12d7969e3c0854c18e655fa7a94e008f491ae53c712f0302e99aa49540204e8639b4f1e042a60d270634058b4a8e655da7efbcd5751aa406471a2491ec7d2c77b1c0c0b52cb21c838e5ebb5e04a5f532f4b75e1f16c9806b473a32c599a472392a765fcd53d4ec467e9775da4aad205c56e3 (by decide +kernel)) (s 144 (s 60 (k 5 6 12 0x52d9c0e4742b481c0b2481d06ab573872e675ee5ebb5f4a5cc42e44597e903d5283d2dc6e48963e15c68033d79d66592dbe738e403568b7e9c8031743 (by decide +kernel)) (k 5 7 12 0x12a073af83d4e74664774a168932fd44e84335ce65d0e148b8b78a73a0c7245c11aceb2c9a44b816c94003052a801200cb531503d00a9908ca9d335cc57da010b27798777bd001e0c124340f8488c07ccc1264873a84d0da9924efebd28d2059532e6337e91f1824400d4bcc8111d01a46bcc952ef1165d4d5481d6bd2f06a979ce832b58b0cb71c93 (by decide +kernel))) (s 158 (k 5 7 11 0x2d2075c81cb9965c6090161fadb5780e54af559295c564ce99e27cf578ae1e3495aa40b00b5829c044983158aa345a56d5ae44097258aefbfab83f4ee4b15b3334951f6d11731c89e29c6c5f562a21a957eb4413f5913f0eb696e769c1bde861603f4b5586154ae7c66667a8d4b (by decide +kernel)) (k 5 7 11 0x2a979f113e79da25c668ba10a6078cd8b44ebe2a140d006793fc11d032eab476ba274f7bb863e94b88ac79170324a2f1e2cd074ae7d5e3fc6a1c8cb9674354884b7e51ca96ea090fabc5321c88ce9b1619f5a57d0fe7c943c6b19f8feb (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p138 : Impossible (0x20000000000800100200000000200000000000000, 0x2000222a2220262000202020000000000000000) :=
  (s 141 (s 103 (k 5 7 12 0x106acdfef2323f103d47496381f8a03a19656bb2a8e72ade6a72747ae4745a2a2ad33cc66a373941a27916adf0b4cce6c74369c8f54abeacd6a3070e04618d6e35404de3c4b81e4a0361a0f1225f86c927395bd48f565397c8fab054accb (by decide +kernel)) (s 139 (s 112 (k 5 6 10 0x3126f891fcc38984d6185e2a7ba9500f8b09ab9a8cc311e1d33e74ca8c099e668168052d0b (by decide +kernel)) (k 5 7 12 0x3d60f5475566c3d72febc6692d93b9735ae6d2bcec65e3b579626b718851d248eeaa3f382a782a7c0e39d571cddeeb6efc1e97a81315bc527ba8a71e564a978083b0cab55b97ab314a997ab1c76b54b35958388f960e5580e8769663ab304663ad2e3051be5303ba7f445e9307cbe6b86836865f34c14629aae29918ac0c57cbb4a130e800c0b (by decide +kernel))) (s 91 (k 5 7 11 0x2553a112a9d0629e5f23e40b1fac1e868159ba83c5e578b41b0f12ea2ddc7eb6723c2ad3aa68ae903fd68703f541b0d99a0d16ee70c91d6954cb2070c90d680c0b1ab3f58147054f41b0f0b (by decide +kernel)) (k 5 7 11 0x95cb9533c702d032e2a5f2c1c32e4e6b51e1739d275148b78a02d02b3b481f69518a45bdd50f2b64e9fc00904d60b1443c166f0a64368f35218d696cacbc7d0d950665b336515d3d978769b181769f6f8b51ff29ade9462925b1cc530159e2c9d0f7ae86089e1441e16e3 (by decide +kernel))))) (s 91 (s 139 (k 5 6 8 0x1c9fa1faa6b34c731cea98e54872a5e348761b73bcd14a964a439a66319a5c21b87d01f1f35fc8a9d6d75ba2ae3e69a96c3 (by decide +kernel)) (k 5 7 12 0x7a8a99cc76ab64b9249f667f3dab8bc4a2e534a52b5e52a38e754d06e6456dbef29f52b3718a453aaa732ea9826bccd154296c3f573a9c954986f5b337502c1898ee28799b50b9c209b7fc510dc664f141e1db5874cff25cf52d54bcb4cf29b530ccd76a03a962a6315ebe55bc581dc89eb83b753082e89f714c133a1f4b860e8dc322cf29b8f0b (by decide +kernel))) (s 85 (s 139 (k 5 7 10 0x333e05315c598262b1c8274b54a9e57d0028e754ca6eb77a3edca6aa044719a65e968595ea40f40531781735e28a57992da2eeb3314e1698a7026daae9ebcdcb2591834724db1caf32a60b79f80a5f1663 (by decide +kernel)) (s 157 (k 5 6 9 0x169ae579a4ca9d3203767495480de9853f543ccfea07a1ef5aa75807d09af86ea9902d03560953e2d0d06d16097498fb690fc2bf05190d33478da05ba4c635c2dd4520f4b (by decide +kernel)) (k 5 7 11 0x554e7e4aa09b257283e2e29334715d3e680be1ba81f99c5f8b2ceeb15a0dabf5f54ac1dab17254eabaa54f432b32f3699d52ede6bdca9dcf5cb919e298ac17525ca0267c5a662bd2c103d32836add6cff785f45696a9e423be56634b51996cce578ee9aa3558c0f8593f0a1a074901cc9c1347c9d329598ec94399335cb905331993 (by decide +kernel)))) (s 79 (k 5 8 12 0x13299a39464cd1dcb4cbd00614c56cee46725725a7a5aa50ec325e6f1583f60337296de16d9ce83790ef131fbd39acc9a67d583d0a8d4d749bb0ec0d9a754cd54f2ac1868aab90c11af4f6188dea78ff66be1817eb17a9c020f0b11e8fe84b837fae97c972c24d663bc5a0993c500f966bc2f52478008d7eba7956eb43f5b3a0f8b1da0a96434e837fac0e86a902f153fce0106ccc8b (by decide +kernel)) (k 5 6 8 0x169c4a16078266a160cdf0b06194da559a8b00bd2cb9b254e61050d602b012fb480ca9820b34d294b2af8b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p139 : Impossible (0x2000000000000802100200000000200000000000000, 0x20200020282220242000202020000000000000000) :=
  (s 149 (s 87 (k 5 8 15 0x3ad9d33278103600d3d52afebb4ea955f35e3d593e5f8d5e95271a7eb55d1d1dd6a391b4991e5f74592adcb95c2e2ba722709cac06cbaaa75efaa44e462b45bc0c86e71954bc4917918ad818d325cbcab002fb0523b1c128ce3b6728299c075ce689372a3ff76e892b0e99aed71d5f2b51a660ae3ae64b66bba6882440b37dac7114ce164e0752e52a9cbde9990871be5ebcd61ce92ab8351a4b5595e2ccd42b82e0f562d8795b13 (by decide +kernel)) (s 85 (k 5 6 10 0x25548979b5b6f28377a0139a62dd68377540ecdb6bd38ac29fac576232d520cca10d13d073205e9a33e5c3cc8975b82eb7b7dc50335acf2a9419ac9ccb16623 (by decide +kernel)) (k 5 8 11 0x3569cd226aa8cf56c9c881fd5ac19e9ce6bb72af34c7a674f15857e54aabf8f05fbdc98bd3e26b99977cf96ef0cf9d41aa3352f11672a37bacc67358e058643691e020118649331187ea49816e982ddcb96a189997a3c1e3074089a6170abcd22c38bfad32eb6dc4b608913c2c38269928f93799a25d134cfa946e14abcd3171414fc788299c93310871b4ebf0b9599e80d6e5e6d0aec973d8619c2e8c066534e2301813 (by decide +kernel)))) (s 53 (k 5 7 11 0xcdab37cf35965d7c64df36d37426190d849be244714dc67cc522714b0f16eeecc15db8b705bca8dcb0ae4360e8ddd500b3119a64e0a95996e3a4f9e4e15e6b62cb23922de2838aedcfce1c463e932d3991339a35f9a2d141853c7aa87c5762cca108d06be746b314c53c1a8d26e00cd771180d4b (by decide +kernel)) (s 173 (k 5 6 11 0x530c1f55060a27a176321c985b4f9d3c989eeb71c1810b9aa56b89dc67cf132bfdc7d244f3cd5e7cb3c8619960ff3798368e6c6f5f4e5327b5b47a562588c33e74428a38ad4b (by decide +kernel)) (s 41 (s 133 (k 5 5 7 0x8b44e345984b0e078a0dd6ca46f218dd7d07838270e1ccb (by decide +kernel)) (s 135 (k 5 7 10 0x22e742451826b932f1285f168b0470834659139cd371a0d02c50530514a5745fe7d305d69b041f8c36ae70f8962e85f33c4c829d4c736745171bd62ab941c567cd469b79b8902b1304c2466a1779b0da3dbc1e3cde392ca48f6c38812eab62b673e603 (by decide +kernel)) (k 5 8 13 0xe482fdeeb2ce15c2119e532312fc7ca05d32e3a4a1715a2529810d13fa8079e0ec2c60a26bbbb3c5a9885108a9d3385aee5cd52e3218287a0a5b2c73ec125eb21e6452e5b0c73cb2cc524ddeb4ac531598f133a314e31ccb7d58ad2b5a67cc52090278e1c18a3af95e2c42dd9e2658725c03404cb98a6c89b92c9c29cd6eb27f4c9d4752727cc299a64f2993a5665b8d8b (by decide +kernel)))) (s 185 (k 5 7 11 0x10934ed707c4d3ace29060d77c48fa344547b78833c539a961913cf9b5e2ed92aa3dfd3d70879350704f0e8fe688c967fab0c6b34c0db6e275a3adc06830278ae53b89d729427daf0f68b74e276e70b14276b8ad0b (by decide +kernel)) (k 5 7 11 0xc4e9c96e9e2b06bbaad2bc8fa3c455cb913f0b924c0ac4d4619bbc547b7f401a968b7ce696189e793e2714bdaf068b25cbfcdb7c075e387fc88c0604d336df00a89d4f754a13ed787b9ca2a56d6dce9225347cda8ad0b (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p140 : Impossible (0x2000000000020800100200000000200000000000000, 0x20200020282222242000202020000000000000000) :=
  (s 103 (k 5 7 12 0x66d1da27d931cb175dd92659b6c863bac5503de1b51b831a6970eb6c31af8a37251675cd964be2f6888f09639965cf9343baf060a479676be59129f3a5466464ce29f2d578cb918deb072921a6b659175932d8b1e71973e337ffb6719723cbd78371b47b260c5813fc8e499c571cb16e3 (by decide +kernel)) (s 85 (k 5 6 11 0x52fb78cc9cc7340b64e67a573e12a94217fb3dd6e47943d03d62b5172b43c68ca4714c99a2a064f2a1645d64cb62fd797c9b5b2d650f7a6258ab562b4d41b95f959832e2b (by decide +kernel)) (k 5 7 11 0x2723dc738755021e65cff2c7c3a2b1789823a10321343f1c650b1fc98c87992a84fde85f2518341ae86e5c664395654fa2f0f5930cb40b8ac0604c1264670c937b60f3655efa740f9aae55c8dfbd401685ce4949b90fed9c50f731d8e70e391e62b871e0165cc94022b9604f6b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p141 : Impossible (0x2000000002000800100200000000200000000000000, 0x202000202a2222242000202020000000000000000) :=
  (s 116 (k 5 8 14 0xa44f8e0c4f47c2852df277aa924eb21e3ac8ac3fe54fa5a0e72e784a244bc1f2e96659a48f493a418eef99c27eff1aa579d1256847ab44c56d9c4f49b7c51fa48732aceb0b21a240a73a4e341a27722c7199714c73c7ca91fd4cb11e1c950e04e922054cb71e39cc69b93352f5c1f964ab3a685a530c8961ee7a2485d9365a43799b4d44e98e58fe665ce56a8741c89fc99648e27a66890349965cca9928e546a58f3 (by decide +kernel)) (s 123 (k 5 8 13 0x34b9f8713d1b3a96081eea2304dd7d1aee8dd749b048b33ae1387839a70e830268c134b51a2557c2de6c389fe5f2f77aa838a506c58eef999a4f3c79d0f6c6baad12baf8e7f9d7306ebf79a4fb908e6932c7b775e1e12450784fa906d060b56fa27193c933e500b5a961604d1a6f834b98e49b81045fee1304e66a904b17d4f4b8a7eaa70497398a5ddc4643512e643799893962a5ce645694dd4768978704824b3f9cc9885d93 (by decide +kernel)) (s 130 (k 5 7 10 0x691ef4924db10d4001e743db553a0009d0f6fb6d5fc7bd3bac8eaa45074bcd2695e65926f7cc6742e9a8d20fe54b372e524dc3375c4990df1ceda596643b27ebeb8cc153d7995e8b68f07ea584302fd70025ab41fe636d5f693e6392ae29b8e2b (by decide +kernel)) (s 74 (s 158 (k 5 7 13 0xc939a04b9badcebc1ea91dc99e5cfd465a0d2bfd3497175bf4bd32bfd2a75480c0b219a43bd24eb0635cedea1f29367720e7eb87ccd026758381c532c9371ca9c059d4b5505a0702e2b4a669348d6cfbfa873321e629c14ce6e897602699b53fca5e4dd3825d93 (by decide +kernel)) (k 5 7 13 0x480265b8265be8e067932fd74fc6e47e5c6f032bce85458c46b1581714d7695ea90e016743cc922aa00b3cf83aec9aedbbc18ae93c96a002cba71d0f1279b27eb2ae38ac0b3cb83afd9a8d023a991d7f96a2542b932be140b048d609b4e16e20714ca682da00404ce879953 (by decide +kernel))) (s 158 (s 101 (k 5 3 5 0xb44e979ad5bc0bea (by decide +kernel)) (s 77 (k 5 6 11 0x7aa57750eeb5f2e9639d3fa9a996b2dc1f2f533e7a9964cd12af67f2c0d6bbad82792e2d60a96696ac7b6890274a56a5fcc1205e93479011fd3 (by decide +kernel)) (k 5 7 10 0x4e40bd2d938d26dd7c97f9977a4c5783fce11a9974b879909ec76bd209a0da60e54e014bc4b57c5e9629b3c768134b1dd9a47b0d7a5baffa99ffceb98aa24cbbaf0e0a9f1b458079732481c0fe2c7223d2d54688d9e8cfd4cf1663955c1d94df3a872ea74a0dcb9a454d6b71c53fc9307367538052fd472a7b505efc6910e54bc1deae0f2715a53 (by decide +kernel)))) (k 5 7 11 0x42693e2c3bcbbe1c08092ee8bb34db4cf4b14c1d00eec33c78278fd2fd387bbc93a5a24cb11ce51b9a88725acd4cf166e38a6092e028702609d7fbd73a37ab21f299623248223e4b16758f3 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p142 : Impossible (0x2000000000000800100200000000200000000000000, 0x202000222a2222242000202020000000000000000) :=
  (s 141 (s 103 (k 5 7 11 0x338e1f1fae59ab443c451ad078d471971f903a9d046639d537a21ba685574ca39d574533f2b8e7cb8f32ae398e795ba58755d9ad6992bdeb341397b2aee01355f9ac8b1db8770cb45a6479905da55d802d9ac6b51d65832594cb3aee36502e8723 (by decide +kernel)) (s 91 (k 5 7 10 0x1cb49ebce843452291bb11691739a0352fd4041ecf411b82e648bd140c59b8c96ce89f3a0c8ff9f04755f3a0d46ab7af52b3a250647aaea2996b4e39d53f593c569f0952ec2a7d62922e000f74fde07d8e154a870305d8d5e14a98274e0752d06c3 (by decide +kernel)) (s 85 (k 5 7 13 0x20d5cbd7d3fdb82d1e39e57697ad174f325491c72b4e39c2bb77214d23cab35f4fd153b4c73a1fa74f02f2bccaa72b05ab5aa40b413586748c9eb8a7e9d3d1501960904c674f4251fb31cd9c6699f43028e7958a48f54e9604826b0c99ef5d6eeb334994222d14131ce560f95cd69769ba59d011705faccb4a6997ae47990e4331ccd5568b6f194702cac59be66f53d072ed264f5e53 (by decide +kernel)) (k 5 6 9 0xcda72f6005fa92c71e6e96c0ab063bbae274b61da66b02cb992458871481c535bb14c732982532af8b79bd7f9dcace2963c0d3d0c574f602bf5816ebf7a24abc2cd7e341813 (by decide +kernel))))) (s 149 (s 91 (k 5 7 12 0x2292649ee9871ab8254c1b38a49361c52e768711b8ad462f059b8d13e701675543f9d4be6d9d1364c86a335b67c62d011552ee86b4d6af37063bb228e39d53d1a8500568a40605fa62b4f9542d474233cc252a66a014beee098ad06c3d5f3a0908993de7c6193252d468a8ba30243b0deb (by decide +kernel)) (s 85 (s 111 (k 5 5 8 0x769512c974182d02ed2846a559a8160b40f8e795820816826b2543faa8deb (by decide +kernel)) (s 61 (k 5 7 9 0xb482cd5f36a15e5327085fc8bc9db2e0e23dfec53335084b149174b4e8d57fb2a7099f0c8deaff40d75a541e4efc60af467da47f2119f93b51a966a3953c73851c9535cbad8e4473cacb28a41f1cc93919647285231ed82b970bfbd331ca64ee535933 (by decide +kernel)) (k 5 7 13 0x42e7e9e0b57b9f3dedd6e14c32d5c22dfef5ca28b32e0ad42eaf51996cb5dd28cfca671499deb918e54e0916f751df2b14c9eea92e598c53e733ca646a2923df7a19e39d87ac2f66aea2deeb2b05bab4b96633533deb2a74b1dfd44f59e40b3721cbd794e29933 (by decide +kernel)))) (s 79 (k 5 7 13 0xf3245491e031cb99e54bd2472a68992473cbdeac62be7f2e0cf30b48e49b85bc463bf57a0e724c17cf4b48ec0586b52b72c017331fac314f13e772c1d178d90fb5f6af3ccc534cdb3c014c168b1e7c941b999be47631afd6ce09872e074324f17df8c5e0302c16fa4cf677da89b66674561bd78bd457e30083 (by decide +kernel)) (k 5 7 12 0xb4e35416e8314c5e0592b919d84ac1ed8651c1524a9f1cf4b75baeac3c2e96631581a4c32aed3891768aa99170533b051e0c0b2e72a673c9aa9783d245c3e28b54c59a0c574f4235011ce570e2b1c53c7254f4bcacf387ba75d2f128598dd4bba10edd2422a6a4c32af8b (by decide +kernel))))) (k 5 5 11 0x5875006d2089f33af1471d6e079d7871e2115314d5f17896299ac8b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p143 : Impossible (0x20800100200000000200000000000000, 0x2020200020282220242000202020000000000000000) :=
  (s 133 (k 5 6 9 0xd239ee39639b196506aa5732c99a24d2f7a56d56cf1b0fa002e532e04c5502773af074a19ae1d60d0ac9bcdabfcf0fdf54c4c16f8a2c975589a731cb04a7aa7ce2b (by decide +kernel)) (k 5 8 13 0xe5e2f148aadc26d7727dd9c7294ef69f326e0940adc4f62cf31592c214cf91799371ce78be1ec93924d9325ab26e24d4e1a4f13c3d90c99f304d9c7b98fdc13735ae09fe25ce7ef9493fe72e727fab312d835362ceb0cb1f0f7b7031013fce1c86b1675e387848670f670ca13175bb027098481364a0c19d7c4d26dd0d1de643dc327781363cc77f9c4a1e993a1ac998e40b9237991d669165d65734c5b8c8b (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p144 : Impossible (0x2000800100200000000200000000000000, 0x20202000202a2220242000202020000000000000000) :=
  (s 85 (s 41 (k 5 7 11 0x72696c60dd6e5c90c99257b0ff8dd52b2663904ff32aab1ce33b4994737527fe9eca6595309ae793fc99a7e16c592d4d94ab7308cd956b21966079991ab5ee448697bf5874edf6cb55bd5ee931d86ccb11c6ddc9562a3595ae77b8e4ab31a3a34cb7ae2b (by decide +kernel)) (k 5 7 10 0x1ca65d38f48a8d066677a8ad36e9f8b4cba515a658e4198e72f448adc2d9afb37af4b8ad96869ae53d3d2d94ef32cb2c5e98064dd70b11c357b9197a506ecba5e171588ef998aa9e55d375e586374dbfdeb766b9b0fb50b70662a2b61bdc8ad86d59e96391cc77cafb6ee419993d715a53 (by decide +kernel))) (s 55 (s 109 (k 5 4 5 0x4358f24a7321bcce86e1d1c04dc09a53 (by decide +kernel)) (s 123 (k 5 6 8 0x39b07b2e437955b993e660904a0e2b953c4a1e130983a562384d974bc01d63cc86dcf612d4d599674f0964d46c4ba3ce06b5813751381d102f4b (by decide +kernel)) (k 5 8 14 0x24a8d1dd86413a5c53449fe9c5be13d59d079ba8142d019649bd331c96459c6db208d6b34e2d26317d5ae70fa4d5c738562a511a274e5d90120434f57c381229c6d13a5e3ccb23dec9a6d4007e66393bd66b550da98262b82528799539260902167fbad7578a6e9b26591e74b4008141f33050e393ada9924323bb0c8274b8a68db114e63cca9d5356639b672cb0a9926c835b2da49376a6544ad52cb769b4d8a6ae54c1b5663 (by decide +kernel)))) (s 165 (k 5 7 11 0x2d287a64251b8b3f3acf0e043acb27dcd3a4c1a6de1fe70e77b1623b24888082937fb0083e749108f9345d9b163bb35c46b6541924690533dc9d1d8ea654cd138c0d2b6a11c53040b967598b1e94b5e6d7a3a62304ade74139d79992e438183962cef1cab73a6ed56ec18bfc908095b508fc9e205f0fc91cc619169163dcf66bd695e0d80d588e998f3 (by decide +kernel)) (s 45 (k 5 6 11 0x1202c3f1340835b5257cdba43c2389fabde7876b7dbb1d289b92d1e8c0f8694e944f87a294cf9f331cf973bf49874db871be9607c3f9a3dd0ac9b53 (by decide +kernel)) (k 5 7 11 0x14a2789b7983a07a63911bcdee37362c54268eed26671a6645835825d447ca3bb49a5664c5227e3aab4d31da8f125ec53c39d785c4dc57a62ad4234a709406b4d6df6d2f2ae136914df6d2f2acc764379be1c7925ec1d78a443bb9894c3dcf50bd271351bd28b345a3bfe62534be0c26e272b5531de961361385cc748d82167f09a4c59964ab42dd9b53 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p145 : Impossible (0x800100200000000200000000000000, 0x20202000222a2220242000202020000000000000000) :=
  (s 141 (s 109 (s 149 (k 5 7 12 0x70d2ef47d3f28b00ab98241249bc579be5eeb87209a331cff33cd1783f4a9fc855db69570ae5ce6b150357e6699823aa06a64cc0992837b3857e1a458e56f6da2cc4f3423b6da25ccc7327504cdc7c9122c8289705db94362b766390df9149d438e690b (by decide +kernel)) (s 53 (k 5 6 10 0xea296e7851b50f766391ceb32293a88cb735491e0d1f0746eea2cc4785aa54f8923e4614dc6698cb738cd2569c3c2e3214e6b (by decide +kernel)) (k 5 7 11 0xf237a06af992af0351bb5719ed7722c4bc19e41bc9d5683751a1679e0274c9d6eb8454756af8425f975489fe36a33c9bb3c19a8374da75d0d13e1e4c94c812e09b8db69aad779a252382685f3339a0f0c5c5199538cc9c19c04bc1ce65351fc7d8136db270202d40c76aea342d94a83b49bca5009704f4686659b703225b53e663bb (by decide +kernel)))) (s 103 (s 139 (k 5 6 10 0x155dc3ecb2b8f0120ae335a9b78626ceb4c6bd59399654f2b4db8746e042affb4aba6d27dc2e101e02f98975bde4ad31cc8dc6acc126b4075bd1e1736190d03f07e8370bc2e0a2472e6b (by decide +kernel)) (s 157 (k 5 6 11 0x2abb1dc4f0a7090aa07ad3fc8576009e1a8d940f93d0ff2937af0a623f2b4d06190cf5683580160aa00763 (by decide +kernel)) (k 5 8 13 0x969cdadfc2ff7a21e609c7d8781400973414c47639adf823cc4f354135933a4d6e13ecf44e0a3ec9f1395a27ca47b97331dc2d9eb4852648c4f21b2713c295bb1c9d7adc15f29b8c144f3c88ef287347827933077e5c96d1e736e8868a278d7c4e935bfb242c9c4f04b98f331d82a8b23e0aa864c9e8674dc704d323ca3ff357d1638e0ecc738fac6bc5068b06e66a470cab313b02a703492ade6a8bc6c625b53 (by decide +kernel)))) (s 139 (k 5 7 12 0x11756df22e1f644fb04d27c5969f0a6b5d267243d1a14fab5535a19d33cf1e4eb403d002d0d59da40f21ef90abf289604d5681a8b3ba8a71e5783654bba3322ea00f052ae27b497301b0d76c5ee754816826b (by decide +kernel)) (k 5 7 15 0x2654e290240ade684b4ca9dd687a592d26b3f00cfa71bd821a8c3343f342c6acfe697714f93856e7f350a0202a6c311866a3b8956e4c7c9957c4b9cd28c96d9e4b74b4cbd69e8af5dcbb480c476a983fe44fe0567406ab785335d2c866ae7ad335a1979abd7238a7cb4104570cc5615e168265e947a5e5371a0d56ee37f2acd858f330a87ff3a2a1827e88b804188f0b (by decide +kernel))))) (s 149 (s 109 (s 71 (k 5 7 14 0x56af1da39a27aa66ac1cc9d8097991acc74979a558ad7246695c648bd278605c2e24094920c2a9c2e8cc6aa9582f1c0b24d8e6683467c40bc4cab7b6c46f4445a5774f7388963599022578ccde18161cf1faf0c9b2f813f8e5b13 (by decide +kernel)) (k 5 7 12 0xc98a4c937c1c435a992d614c85b35b27cbaeda60330dd94d99a0ce66e539ac3df0ca6aadd1864182588f15abe522b0262b4727441a43466edf963bade391660cc3691d1b8e459e5375b991192d94ade230662b48f024a88f29cd456e39513dc09c12edc96bd7100dd1ca6e39a8ad0b (by decide +kernel))) (s 139 (k 5 7 12 0x2494d8af8f8b99262a9688d52c9e19e5808c477e4c869ad02f43c5069964f8e4017a3a6569400be19297180a9ad319ad6e61953a499c4b118a40f9be2b31dc2a99af0b849ba2a293fc4f6392e56ecce234cc56e3 (by decide +kernel)) (k 5 8 12 0x65af255120999a88f65399b1d5335cac4fe6a9ce39cd4570ab7f2f536a96756f2927f98cc768a67b3a2ab3f2ed5e24d63bd5394829c9102c6acdc6234cf1e2b970f1455c3c78406a9518168033a792d43f4a4e4cd06ba8158d4265e90715b8f969b97315949f42c3a6789f0b9cd399a5c6acd6e51a9d299f95ebc1c136aba63e57ac9f625e26a819ade9170147d8d598a8a6462431c245dc9eb7188f0b (by decide +kernel)))) (k 5 7 11 0xed22f8976e87f0e52473e703acd28344fe3bb0cd9d068919f23adde1c530a878e7075bb1191ea35d48fc181398b923f0e04e60eee3249e67939aaddf0fe6d9760f2dc54cb997e8bc1810170ee354cf3591f291a81e439a35b4024d7c3addde4a6c1d1b8b01693fc4e45e2b22dcfc9c58ae6bca785e93 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p146 : Impossible (0x20000000000802100200000000002000000000000, 0x200020282220242000202020200000000000000) :=
  (s 87 (k 5 8 12 0x10f6493367a6769e22df4b6b8828db65dbe5fb5dcf5366bce7e3955bd55ebff7cac068b76e493b97cc06ed372d26df76ca27cf560bb17b4c06f99259e08d6e64965896aa41f5bc168b7d2cb265d33b48b79af8b21ad5f17a76c1ce33594e86dbfde9a5f17aa23b4bd77db6cc29927559295ac8f295a60926fc1763d148d16efe40be304ad304b0ec6c5a4d11743bf7cb80204c9e4b1afae4b3709d1d978902d2cb235d268801e5322c2b (by decide +kernel)) (s 107 (k 5 7 13 0x849560be13b40a5ae4f692ef992ef0a7585709ba7a71c9d87572b4bbed75db670ae525dc56b1e15c9dc66963e4fb5c76ae4eb63e4e15f5625ae40690d1f5197c68d4832b1f2371d560351d3c7738949f3da266cac9b2f9a7abbac29fe76806d13650a64325a44125ef1971c8ed7ab498663250bc8a8ba24cf796a190ceb43e64cd820d65a3d069172362d2b (by decide +kernel)) (s 147 (k 5 7 12 0x153415cf8a71ea51217b162b42f938b229c789bef17b9c39c0c76b9fa7da6a477ec45df4b5573e136575ca91f948cd96c7f56b963f4b0af96fb85453f6aa44ffc795d677cc2b29da8b7fcdd715a5b8d6bc4c9e79ca3b1d48450d79af698ed54dbe9af4b449d2efe4ad0b1cb75b078adc635aa66912a76521e2586158ab0d2ed25c8bdc683 (by decide +kernel)) (s 157 (s 37 (k 5 6 10 0x6add7c5476ff2ccd092a438b507548d6e323d76d4d1af8744c556fb48d6d42ee24eb5d64e090e0990ee1b7de2b86e34712b9b2f496b458e830ad8b (by decide +kernel)) (k 5 7 12 0x1f6a52044966cb5ac2f1db3437aa507a58aaa60647d17058391fc099ce432b415a2482246bd2d8b71824ff9a4ce293771d978ae78dae711cd6d349a2c108c2779b1d072a89b2f1375a5ad61588ee5628e883639aa519dad96090f5c9cf8b45ed2c5856b590e33270522c31f76373d549a202bead83ad4769f1c0073c485f95ec96b81a2a00308a41eb3 (by decide +kernel))) (s 167 (k 5 8 12 0x106a5e17b819aaa17b92d6439cb1f194ac2f54b8ea6873950bf2bd92d703b595b4c8c856c38a41be6ce881f4709cc91f65baad3ad647b481f8eb4abf1b18d6881ed2c38a41a248e43506d1f04f52d4d8bb5b0208fb90be4645ed3e74ee2afd502c070e07ace16d50688d06b26c7b91a51c13c428e9a9b160a19b19644e17b8819176921c75b5bad73eae9d6b23c25c40ed37dc6be1f13 (by decide +kernel)) (s 177 (k 5 8 12 0xb99cd57a3d305c87e5901bdcf199d3e573e2d5f394668ce8b590cb36ae3ab617348f73eaf56c039dadab8ca764b5c0ed441a8b335da7ae12277a21b08a41a676baa66fd2ed2c7e26fb916e31ac1741e64e74c8fda84f0e548f73e8d0bd8fb4a56e16b21e217997d8f4a47a9122e8f5645b8d12273873b5b511d94ec96b81d4d06eb4bb4bad11d6445b8c6b01b0921c53041f13 (by decide +kernel)) (k 5 7 10 0x35d5e3dbeed695e7462d1d3b9ed58f44bd45256ab6d2c5b8d6b2196552eb786e74a2a7c973d0d4add685756c056d1e44e70e72b6b95dc6b5b170306eb4f7575be7e1957e4aa606c5b8c6b (by decide +kernel))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p147 : Impossible (0x20000000000800120200000000002000000000000, 0x200020282222242000202020200000000000000) :=
  (s 79 (k 5 7 11 0x25e2f0de8b8ad72c2d369d05349a51b8b4fe77242ca6c1db3b44620d08968242b90c328424c96c37028accb7e5d64af94d0d085695e831de9e61814d09e9e641416ab52d19a50f0cf72a73a02ccb6c5a660e3dd53d061dcd30dcd205ad68434ca6d66a9a30324b7295bbf1adc3ae1980de25176e6122a0053ac29cd6f993be48b8938a02c6b (by decide +kernel)) (k 5 7 11 0xf5c232e946dbf2f10e49940c99be8e2de4b17ebd7457ae837cc968ac702f6b11c5a174a6b67b54964bd2afd44f5005edf0b66f1beeb41d77cdb285978675ba10b313cac2d84eb36e6eb66f0a675ed3 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p148 : Impossible (0x20000000020800100200000000002000000000000, 0x200020282222262000202020200000000000000) :=
  (s 107 (k 5 6 9 0xcbb6597ddfcba33bd13ada6d984c9fab84cbe35758566a2cdc8eed1a3978ae5e27aa765a32a5cf698ed82e49d777856e3 (by decide +kernel)) (s 147 (k 5 6 8 0x327c992f55bb3594c57e791e0b552399e82094aa6173e2bcb21c16e3d1a74b53a0d6b90220c8b (by decide +kernel)) (s 167 (k 5 7 11 0x23a72a3bc15a0a21c262f53808523c2b3a419a57223460921cb443349a6aba49d7d40efe12ecd26e53b18d6e98a02ee0871d4644b85683d67392af5aac0690e55aa5ac8789159c6b454a08882f3a41f13 (by decide +kernel)) (k 5 7 12 0x8e5e57b1f49717933c1316d2d643c40bc654fca758563580ddef6557a3a351bb40356b219a77b82b96f7b1dadafd677e134c91fcbf59de74c6b9512e47eaed6839501b5580d2ad162dad5aa33b16d2d643a4d30d314d8a93e7c7ebb39d047e45ed0d6693231116d20f89d13 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p149 : Impossible (0x20000002000800100200000000002000000000000, 0x2000202a2222262000202020200000000000000) :=
  (s 87 (k 5 7 11 0x5a646da6f9da6db2ab589c6ace9274ed2c515b5ed2c42dd26d9e1cb1ee6cf7ce96f5f17f5d24269d292a5d25f36cd8b4651bc4c27562bda79cf117fe9cc926ad596994055a5f17e325b2f811f38912714e7759ae4b51b978d2cf4bcaba4c969c668b2568b7126e3e4cd743a4be52b7cda459893dc8178ac0be1bab1e61c2515e99da2648fe1b266fe2e5409954ad9a71d0dcb (by decide +kernel)) (s 107 (k 5 6 10 0xc4c9f65d33f55d7eb04e293e66a915675a319ba71621c769d7b4d522c43fadf0abd2d96296f35820b3acbd5974b646ac533758a5e97c5ae655d9977f5ba7ae3f4bda6e3 (by decide +kernel)) (s 157 (s 37 (k 5 4 6 0x95b3d33b4d26ee40f1bf8604d52078de834b (by decide +kernel)) (s 27 (k 5 6 8 0x9cf00007ce6480812b590f12e704813c593f56870a0380161cc54cec16b81c2d287322feae38ff48706b913fad42e40683 (by decide +kernel)) (k 5 8 11 0x132090ef2b6c96b1ae4340fe38d604c124132078d63b60bf120f4b15bc2101d2d2c53496b218a857d4e0589720e6b503b4ce44bb4f1e2de29ab41f29376cb1635b8f1692035565fadcaa6810060f1f6972d6b21e6db2c4b94d60d9e12c386e41ce72b5c0d46a9c0638873f563c2b57f5a8a5b3dd00f8b41ce7c6825a9e9f4cc8684d8af4f71d2d914778809bb3e58ab7fbad23e89aa76b81187358d623b (by decide +kernel)))) (s 167 (k 5 7 11 0x172f454eb56bd56b8b2196672e384a654fe2ceb1e1873acb05ae0753533ea55bcd2f8b8560243ad078b69da60756fd437d2487ef9d3f8b3a41d9f948f02f8b65d25d98b65c96c3966b81eb3b490ea4bb764d33e1a6768c902675f13 (by decide +kernel)) (k 5 7 12 0x3153365cacdfb4d523781fa5fad27c09d5025ac868a2df93473a72c962be4f52ef040a2ba2f5648088635d270b8240bcd0b3040bb872e073973a4d81b4d52e71a6249a43b3a02683a4bb7c56f405cd73b454d1f038e7404f174b1ad2b89d13 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p150 : Impossible (0x20000000000800100200000000002000000000000, 0x2000222a2222262000202020200000000000000) :=
  (s 141 (s 103 (k 5 7 13 0x1a85e0902eecf26e53553a72595a99132b5722e2744d954fa72a6e6097bc29d17499251f56b77d1729fcd9cd7eb09b45b533cd9cf274fea888b9482d53b5349b60e845f13a269340fabed73bd162d4d4f06e7722ec78f9ecfc4db9e349766f372fd592ed408c38a7cb94c298d6d9a551dab77b5023d05361a0f5792ac15bc5e5ef4e744dd72344c12ce17b0ccb (by decide +kernel)) (s 139 (k 5 7 11 0xea071caf375e3dc68e5e4b7544656c16b06ce35a8c1672879938f1355e0ee7a966b2420074325a95c2ff532fb802789bef8a04c39c1d18ac26871b1dd1cad840d6bc5018e17cafa4e35161b930ad0bb4e3f4e4ee9838b38a95ad98a6cb64e24ca617e131ac0b19a878a831caa60980ace06ded11c97ea880d8615daff04bafc42f02f1c3d094b02683 (by decide +kernel)) (s 91 (k 5 7 13 0x577217c0c56f69175a0bc090315acd9f29c7d2439ad40db9eb315dca28137103e27492630e1ac1b98395f69d9ea6d0d0b15802ad96083d5ca71e0481eaea90ee56a1c2be26dcf153c324342f128b95c9196ccf7397bafa50bca7a5ab59acb730729d90720679e55a6c10b32b1baf1f9569d0c183a9e1340e435a20f0b (by decide +kernel)) (s 85 (k 5 8 12 0x20d75d2e0b78d28c96944f50c0b86e9e8360ba9c2be2744c56d6ca07a9f14bc286ebe7817acc954e17d268fc3e26dccf30a05d6f44fa1a170bc46ee848a67d53a4d1d1496a8fd98241a1c73cac9681e022b92de2938b3299aa9f65c962bc46ee190bd0bb532deb6664b50f05a65e2e2e5393e38cbc7f2ed782d379aac7ab1816cab7b646b519ab51d01a1bc341ac9e3b25cb91e46e49a0d65e1b7365e3f2ad3ee743f50486795293d69a0f0b (by decide +kernel)) (k 5 6 9 0xa7d6875bd53d064b48b82d8c5061581629b55aff4cbc319bf437d8c0bc40f5bf103c6b5182d05a44f192c2e2c0ad420f0b (by decide +kernel)))))) (s 107 (k 5 7 11 0x32eb64b23fd4cf35fc8470abb46928c6179d6aaa75bf72a71670aa0ea152911ec63267fb50b76a9c46a5f162b7c4385c148d448999e09f648770a609ba6d6a297c5c29d7b4f122b540b785badea29d0db3c24ccd5aba97c5856e3 (by decide +kernel)) (s 87 (k 5 7 11 0x67137dd268b318a7c02b02c12090ffb3732dfa87703d00d37c81e806b0263364bcad19b24ecb604b572f593195643486e17c75a2a48b748b7b5f82d16f563c51662bd66302d038d72e4d18d264005a8db7fb074996c07e7d662bed795ae40adc623 (by decide +kernel)) (s 147 (k 5 8 12 0x991bc1304e1538df9b40b0ac12834b0c87721ef05ac1629cb1443bcda44a7020ad33c31ac09bac658605c6ba66142b60741aceba4b3785996702bdb7dc08a993d99a2cd30e7034da43f8bd0683432acf94c7879d02426b9f859d19cd245d86dd62b99d99d66efc5aaee5c54d35ae1b502524eb754c15c87f456535cc90cfc92cfd53cc90fc2b29e9627d34eb321ee9735dad52e59842458ed408cc04cd3819d2298d6e3 (by decide +kernel)) (s 157 (s 27 (k 5 7 10 0x18a8dd28e945c1261f46251d099c56a9813be40b81c0b51baa23d551ead1702d6b21dac52b217e5373a5228c538cdf71194c39d25e6b9c460902f597388e29dab9f29ad70395af952e6953bdd7be9e088dc683 (by decide +kernel)) (k 5 7 12 0x4b274b23c76813dc8cd26f94c3345c324cf4b856f23dac0cb24ccd72bc1d4b22e52a5c371ee65714a301f8839813b57388eb2edc0beeddaee711a2e74a45ca3be5f74b5aed9250043585714c12378646ba52978b7dd124dc6f0adf68501371e53c503f579345c98c08b1af141cd623b (by decide +kernel))) (k 5 8 12 0x3262b8861c11948df6a04819d6d4cb3a73a10053ac5b19d06b45863a79a68382e575552e7ba1aef99656f348d615bab9f1d5264539a1ac09916834103ed4c3f6a8cd6b21a217810b25932de532ce8dc9aa05ddbeae530e76ac75ae0699dafaa04d062b6963a0c99a71534d0f3d10d7899094eb41d57aa048a05271ad06a0ec77351ca6592c8735af5b5c5fb823ca99a559e53cad840f59b73 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p151 : Impossible (0x20000000000802100200000000000000000000000, 0x200020282220242000202020202000000000000) :=
  (s 107 (k 5 7 13 0x6f57ba69eab766edec3c3dd6c9d3c804df66df875dba5dde84c3aa68c864b0f4f8cda58775a33655bec99769a2d33b11160d94ce437c917355aecb684a55d544f22ec58ad63c8bc1c8dc703754c6cbf7c8d81173a8db7c21ae7b2222d6345da22369f77dac5b8f69f8fabd539b2339b0346ebb4532305818d3359399756f161f72231dd62ab93ee63ead2b (by decide +kernel)) (s 87 (s 139 (k 5 6 10 0x143e1f7b967736bf2bc07c58cd058b8ac3a3870fd8963370e048f1f871a00d12bf8f19b65a574ccb2676cb66a3745236c95394d911762c968fd672bd38af0ee36cd9f89e2f137ce6b (by decide +kernel)) (s 141 (k 5 6 9 0x6a4a8f20a44fe80b049271e2c3f096aaecc0759aa94a57277da0af5f060a4b8de4f04ecb12df6ed7b20a6e3c4ca649c9e6b (by decide +kernel)) (k 5 7 10 0x18a5010270ed4ca8edff689e1fda788adbe726ec3a662a5789f0ee33ccd5061535cec0160763040aa6d938c87534120932df97491ae92f4daf64e331853a5a889faa036107b1aad125e0589cd11b923630190e7221552b025a64b76ba2c703f9688ad2ac0866e2558100f07292a44064b4410e29c6535568b21e75572d2b319f3 (by decide +kernel)))) (s 147 (s 112 (k 5 6 10 0x1cd9be155aa79a00a931f8d33d5e77be288604d954f15a921fe6d71772a30f4b35ba151dbb431c56e3 (by decide +kernel)) (s 92 (k 5 7 11 0x1db8509d6d1bd776cd9e74f5f699291ce85983988b38684de01cb04c5604e1477167f8e05d72a7abec61fcb983a93ac3bb1dac5953a9a5c024d7a59875e9a5b9251665cd72e565c2a2cf03ceeae4438ada6e3 (by decide +kernel)) (k 5 7 11 0x54d8497784cd604d52e3c4d7076ed0cbe04e7247a9b231654d02e5c8adc67358fda54d044f2e60a3b7ce34e6b0263b64e2c1db15b8c39c0e122e089ef4cbbead15eaf731927d321cecb04b1fbde1384cbbc646b82493765e96fb553a5bed5cef7d2cb9b8d32991afe9f34c13e5a658bbe74912b4b8ed3653981cd7b4d6b (by decide +kernel)))) (s 157 (s 37 (k 5 7 12 0x848fd523e09925ce45c31db5bd0221c4b1db8a25deed86a973dbecd5d6c570f578f8ae7066b5ac86490231f15cf1582eb7878e1e8ba8cb7aa5587339b8b17b8d6b81bad1da24c33583c5635a0d639244ff15a0d8b (by decide +kernel)) (s 27 (k 5 7 11 0x153c74ca8c0425c8929401c6d3a39f569331f35ad643d5daf8e0ce6946c39d00bedd4d6ce0e937abc795b8701e389d602fb7ab179d1240749b0e749717da12439400a4dad703a4e1c4f63a0d53c5683 (by decide +kernel)) (s 17 (k 5 7 10 0x13255d203481cf8b35e978a99d2c160ba37b7d5963c99b8ecb444f9a46dff6962c162b86e3da6a904b0e720b1c474ccd2c7d31a9e2071bf14e946e2b0d28070306290625c660be2aab1715ba9f762b7d830723c162b864cdc783 (by decide +kernel)) (k 5 7 11 0x13927fdbfd3275c99e2c5649e3b945ec2173cd45f098bd86adbec937aa1cd6b21ea92624a25c725be70e04c522c944dd122fc22b71873a9a8973926c93c705018735ae07d932425a9c20412d8f0917c54715a0f149bba81f67618255b1bda709e2f57ab749cc970362c6b (by decide +kernel))))) (k 5 7 11 0x2af26bbfe4ce55758975379883541f371f266beca66e99802e936325ce6ab9ce4a9c6734e69739a553a38d6b2192459081f0f5ce1204fb6a662b71d24cbf498cd73c1d25535ccb9fe62f71e2cd61ce52442c315de136f9562b71ad703b4ede55d13022b8cf062d33b5c12aee34f0ffed30623ba5be7e3a73b2c3a4f274b24eb2f9c360c5f3315e3c670f6c5abc7b7deb7be2e62bb2c6b (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p152 : Impossible (0x20000000020800100200000000000000000000000, 0x200020282222242000202020202000000000000) :=
  (s 107 (s 103 (k 5 6 9 0x54d05c2e3b4abe558d744e66875cc06c2707704e364aa3e7598775e0eb697215981bbecc2c1762f8985688edb2aac930c8ec73b6a925873a6e3 (by decide +kernel)) (k 5 7 11 0x3d70fc92beef1642c9f872e7b59aae5af16f63b5bbe28abb5bbecb54c100d43ab301a63da60b4bbed09f52bab249a982d01aacc94cbed18e12037c725e0ec06fde45c8699e4bc665c524593ef9215e0bc1b8e12bc5829b2ec3a2b48629826439cfb4fd57357956d62971a472adc6e36b974434cee313deaa57daddb45c0695321a54136cb37d4a8bbf6bec91caf7190ef0623 (by decide +kernel))) (s 87 (k 5 8 10 0x5b263b1f0ac752f18a12ed6b36bd4ea3127d92a5f13b593d4a72c366645d4da39244ff9452c121364832f4f060b7df3adca05b4ecb12db2f5ca6bd7c38572926ea7fa89765b33e5b3ff6d91d7d16d7bf7d8c56d1f23ca78322dc64a497192d17e2e8bb5c26e0dc6d4d52cce170ecdc937b499b8d29ca652e32cf17f4b8da9865284a028b666a5ca70f29024af8b92a930c3a533309bf784d26e43729e1e8b7191623 (by decide +kernel)) (k 5 8 14 0x5495f0baa8911c2c1663dabcc119d46d2d64384fdf6b45dad56131fe9df87353bc2bc9bb5c09d8e3249facef3a635bed10f9548d604c06866cbabd46d9fcbbdc6b51b6483b19a46f3a6e3a4d503978298cab451b2d8b6a13b4b590e32036d6abef3bf099ad2779e13f86a0340bef3c278ec74923f97eb3bce988ef9835ca6cf6274917b483e2744d26f66af3a5aebc9d16f8cc6709d520f898139cc155e7471853 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p153 : Impossible (0x20000002000800100200000000000000000000000, 0x2000202a2222242000202020202000000000000) :=
  (s 107 (s 90 (k 5 7 12 0x3ed44b9aa5c64973e9413e4b9f0e43b54b9c5446a973f26df0913fea8e711fd644d171b741cc6b0eaa34d570ebb469e7354b9c411345c61c9234ca68d61c768d3ce6e34484e44e09a387a9b095a1ac1b8c877e349bc912c684913eb9925d4937584d26f87118936ce1ce9b8ceb (by decide +kernel)) (s 85 (k 5 7 10 0x358210d3ac5bc6d80b58adaae27651a765be56a4bc92e44e3421dce7d22c2264fb86a82746e8ad74cf8ba5ddaf411c2ef34b5c8d0d2f55cecbda6e927f957f4ba6af52926acc54633a5078918ca9226a94193ec57ef55f19d49331c67ce748be73ac8d84d352a7dcd92690e6b444e12334484cfd3e14296ab15a0ea9ccd74ab33a57086dad3bce98961931c9783 (by decide +kernel)) (k 5 6 9 0xcfa44649b4f1620ab4544aa39fed2e6909eb4f16c34668aab330e3554d52890c488cf4f34ad0b3122b83553ac3e930ea98aa9ce9c919dd663 (by decide +kernel)))) (s 157 (s 37 (k 5 7 10 0x7af1eaa0444f8024064946bbc13f5f53a7c5a399eaba2ae920702d6b219275bc66694b44b0ccbbeb8302e65de2ae61cccbb8877c1817f502015cd6b81a2685266f01258cddcf0c0b81709bee4903b0ceb1ae131427de252d32ccc1f89f693d79d7ccd8683 (by decide +kernel)) (s 27 (k 5 7 12 0x1eb49b8f8489f00480e73255b7c84605097020920702d6b21e8de3eb2e7a4cd7b4fd4cf25eac3c18397c961dcfaa07b1e8911c8120352efb709d54ae89b64e6b95061d4d9ae9361cf57954fbedd123bfaf290cc6881ec39a5ae06cabdc1234c0bb8b4c2549c7c5fab9ec3fe49963b17b4fd48e0920d2405c4fb9ea96c3d58af0683 (by decide +kernel)) (s 17 (s 92 (k 5 6 10 0x6710007a015b0ff928c09da6cb6be2fa99e49470b965364bc900f06e394f5f0ac781e387019d6999cdf2df7c9c38129225e99f2769b9c9982493e087352f8b (by decide +kernel)) (k 5 7 14 0xd5f5e2f93c32480c16b95251da6334ab0603f52bdc8b9a4f535c99c936a3451bb96090e61c06b590f13c7ea89f6982e7b2dea04e924dc4f5261e0c153d871f49be739024e5c62369c26120a97ecf57a9cc34bb38e79798928489e0a96c3c1873ace3ab1df2b9aea633443824da2b1f8ee41cd6b81eaa9ce8153e7227e930f8b19ae7d3e12c3da68913ee7aa5b1e2b0683 (by decide +kernel))) (k 5 8 12 0xf5e3d9489f079a03c7e9f349fac89b96a80d26f16d154832e4cee58241241b018270807fac936aa45dc812030e6b590f55116604c49a70e34dd24dd49c669ebce804c39a65ce49fc46688c063c345cb0e6b5c0c56a9ea354689121d6b96380f545bce4099277ab4bde7ab8c560e3364c00987384ae406b5a0f1d2b4b8d7365ce54f24ee973349b94d52dc7c5da5ce4381367e971789d7b4f1426b658b73e0ec9b8edd4dc7d99cc34dbec4b61e0c6b (by decide +kernel))))) (s 177 (k 5 7 14 0x6e412b7d86c6bf2c5636fb55b3561b1aed204ede7335b1605dd4abbb7a608d951b2abed237b2a0ec6c93a7089e07cb655794d461813b940d9274e09d290ee94ebda7db5688f0a65c8a149ff45c648635ce507b93afa21cec8c4940f06e3dca300912a65c04aaade43c503c0bc0f141b16096a2a78e04f15a875bb7a9b35da6c404cd86db305ce98b2e635a665697307a495f13 (by decide +kernel)) (k 5 6 9 0x93cf5046b904d73fca5e4976e55812d64385d3c0f3a9285349d3a2c12431ad92ede6858091da23ae703 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p154 : Impossible (0x20000000000800100200000000000000000000000, 0x2000222a2222242000202020202000000000000) :=
  (s 141 (s 103 (k 5 7 13 0xd7153d8db383f13ce9f268f8cc8e72a3e4e3676a7c922f89d13a489ed9718335c672f9a4ce039ae3927dc35eaed58623b4c91fc13365df70523c2b04c9c05061f13c2c14bb81f85ce8cddb3c366be1016c6c372249d3c2ef299b19d1c614db2a112b5cf205ec6c341a251559ba64b65919242a1507d7a530ccb (by decide +kernel)) (s 85 (s 139 (k 5 7 9 0x2ed5be146ba8e8adf1da760473aaef35d7899250bcac171bd843c9227997259563927f9250be552cd407431481793ba8b38a54f8d54e17c4e368532e6d943e078d0a3650b2a7e3593858ad42f29e0c0b (by decide +kernel)) (k 5 8 12 0x3ae1f2f7a5bdd46b53bad0e06c0dbcdbaa0cd569d0352afcb95d4f04f4a16684be2744dd64126a6c2f53bba0c1bd32572a3a0b2c4b64d803dd4f2434185685dab274bd9b83404963b66b0a60b390a60b600f4015a16cb6b78fa1faa0ccb6668344f43c169978b27e2cd71cf25a1e4296302d33b3669e96b4cf92d06b51b2f1d41d3956bc014917f8f8943dcb93e46e49ba78fcab4fb9d0dd54f3cc9eb4d0689e085321a0f0b (by decide +kernel))) (k 5 8 11 0x124340f666640e52284b4916ab0207ff30a66585825d40e07d7306ebe260d1c72842de69b20341e38d5742cc936a1257698ef87e2d8a08580cabe2c12190a7ea80142f02d0b14a0dfa41bc33cbafd645df23415d8c0b4cbd02d1365a4dadf5963f520d818d6a305a09226f94ce138da2cc2bc54f51a0f0bb526e844b712e5c48839aef6b9743f8b8a5998ac1d268b02f8e6d9fae145a63b66949878581645813 (by decide +kernel)))) (s 107 (s 103 (k 5 4 6 0x42bae1dcec974c97d4e97185663 (by decide +kernel)) (s 91 (k 5 6 8 0x15b6cea7fabd39d468992818a51669e1fcb722c823edcefe9227b4c945489a8c1ee69bfaa1156e4e2dc663 (by decide +kernel)) (k 5 8 13 0x116aa85ec34ae1b0a560d54cfa5bcd30a7f1645aed83def3516fd9ce79d7355d46b594d3513d17ad644fd374f4675dbb9226a30acb9b8da6e8dd542b09a25d44016767ec85f6ba599ed6989251dd73b6cbf093ef726792723c4853e50f2266a17b55d6f5f16c9deeb9d2d36a176951d014b520f6984dc1e8c6ea74a0d768c60522753507d44fb254bcb3e70e624926632553e0e1921966e8151de09462b615064bd598ea9a26c5d11c486792f06e3 (by decide +kernel)))) (s 87 (s 91 (k 5 6 10 0x6699c2fa9a07ba4ce0332dc21fd63f1f44670ad543ffc799d0546a202f075927fbd59c66d7794913ca31a0dae2b78f33aaa0ea30a99e0690d6e3fb29d17838c81e9b5eac78931856e3 (by decide +kernel)) (k 5 7 12 0x1fec97ac93b057aad6d30c65f19a3dd22f94c698d0175b4cbe191a6a903d00d603026ca3348b813148b8e6f1992de0337011724f1319226d9c3faf176bb29b97b91ebb19247363724c93c5c3bede20aec76a2b68b07eb07e2cc655b2e1fc75a6242f71b95f0645e2906cc8f5224ec78b6b69fb3f0c5a2f062cf4bd66302c92497a615d06e3 (by decide +kernel))) (s 147 (s 103 (k 5 5 8 0x10b77b905fc971d4dc0d9c3e56e7c5720e7aa35c0e1c3971d70e25dc683 (by decide +kernel)) (k 5 8 11 0xb5ee15ac9eccdb2a902e69c669691f6bb24d3764cd0b9ded1bd4e0b6ff02c2b79a37d26caf83d02d029785b24152a1b242f5480c0bbdbcc5241b330266a3b614f815bae0fed69bc0ca78331ba977c01525d4d7521fd2ed37533e0f076eb2ca08329993b4e004857f90bcce835442816358283b0d9a8aad2818c920bd30a92d99a2ae6418cd77b9d06b35a10354a0e69e170a741bdd4ceccd927404c0e69916e3 (by decide +kernel))) (s 157 (s 27 (k 5 7 13 0x7e412e74a8ade674b5defa9069b98c468d1754c1605a36bc95eee351ea88a2faac22a0b02d6b2184d30e74abdae74abefded4aa2795b9356e8158309a4dc4bc53044ce0d0d4bbef96632e3a262a676149b0e7ab43815081373ead0c40b11ad703c4fbd31a9881710a58aef7d3d4688dc683 (by decide +kernel)) (s 17 (k 5 8 14 0x16ae793e57e380dd39119c295fa94a02e328b0fe82fa5be40331aab9c8f03c14488fbd175204b0c2b318272f8ee05c93e090ad46b590f32d92aed7c6c775608dce694af2bd5ba61dc9a28d110bfcb4a8cf045dbed70bdfae0eed6f505e090bc09e537187345c9aa3344649b19b8703c2b468feb8a23318735ae0749d552c1a0f1538105e89a4c04814b02f0a75eeda4f0c92f4e33c2f681713fc2bd35da4fb26615b8c6b (by decide +kernel)) (k 5 6 9 0x1a58f87a6625ce9274d4cd4d48a69adf4b50627d03d00171ad294b856f76f6b5e9f248026c1d06b41a5ca49ba970c93bc249570ad64709b7b439c2b5c0c86a0c46e3 (by decide +kernel)))) (k 5 5 8 0x490a94ef3edb6385139102f81b57b0eb51d20b872817c3073a60c8b (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p155 : Impossible (0x20800100200000000000000000000000, 0x20200020282220242000202020200000000000000) :=
  (s 77 (s 103 (k 5 7 11 0xa52af4af7c8267f9a2f6bf2573cb2d47ddebfc9148c99c538caf70be6a4e941b488a9c16091e42f76a8c81d2b1190d459245f21b87fba6c9fa705e530cd1c02e4eb2e4471cc4fa17c1754c96ef1125be42f6a7adf297ce512ae8b1a44cbcad8b (by decide +kernel)) (k 5 7 13 0x5addf2781426cf9c8330274a55e96cef4a5f29336db6bf264535521fdb3fcb5e078e50715ed64a19aaf1cd5394aa41724aa2a6563caeb325677a53fb209b5b3f73021af5795c9316f4c12203ed68244ec60a8dd2835e6e37f25595a9d2b85a3c8477aae6aa4f5b5623 (by decide +kernel))) (s 107 (k 5 5 7 0x1cba73bc158fe563d89857c92a5bdc6ad0b355cbd1aa765f245bd65b3f4fd49b89775856e3 (by decide +kernel)) (s 47 (k 5 7 10 0x16ac7dbe5202f4922fbc3eea92af438e132f8d30b8177cb8c1389d605d1d3aa4ab71ad643b57382d9ec804c6bb555a24e2952a5e27dc558b1385ecbe9b3813176474b1e2302704e13cdc4e17fa8136e683 (by decide +kernel)) (s 37 (k 5 7 9 0xb245c0f02f6a05dc7aa6ae75ac876a0902635ea90e84857ab05c875aad643d504850131ad18481710c3848930bd0744c87b4ac7d6ed142b01baaa75ac87490a1add2000bd6ff1205d72e1db88c2b41b73 (by decide +kernel)) (k 5 7 10 0xa4c17aed9798442f69a778137ac12234d3ac0bb8e521cd34eb84856b590eb277df7e523e2b937620ac103c29a69d604c6b75a8a224c2b0612240ace809a0da6c2613ece0aabcbdf205dc3d66902eeb79964e32565a2cefdaaca8d6b21b4d3befb851a6cb8131add6b2b1f7b44615a3426952f581341b73 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p156 : Impossible (0x2000800100200000000000000000000000, 0x202000202a2220242000202020200000000000000) :=
  (s 101 (k 5 6 9 0x99e1bc4c1919a6ea923ec8b99a44ba58be6b1e7c922390f70662d9ce17c59e5b68f2499e4f29590d126059d604c669ad41810968fa754da7ce9e79ae4b45b4fa802d0b (by decide +kernel)) (s 77 (k 5 7 12 0x993e111578cd9ed464a5965950fe3721c9773ac99d2c1126c105bd8e12e695d7c972e954f09fd29907eed7769d6e3909f9735226714ed3d447120d704a564a2ddab0489edb2278a5952b2a6599ac8776cc67b0b4d31ce48736c7acb9a2c05572c0296c58a415efeccc847aed32e4f44a89c8770181699f3c22c9251a0e2b (by decide +kernel)) (s 149 (k 5 6 10 0x19b49bc539c33adf0ff532d33ebac33f4b0638c72a78374c8b7d2d0be2d3299054f12c198cdc1d34859e548cbbe72b78f4c90e3a6e2a4876315f4b8bc2f599e580338ce0e6085813 (by decide +kernel)) (k 5 7 13 0x183d1fd691a250e499db31cc9e47cd456a9d58260dfd5477712626e7b9c4df30224d5a51b9217cce947681fa5ce5ce0cf56f8192aeede72e39a8c9d604d323b40fd2e0bf139cb9c19d13e5bbf9400303fb881f598338b026195ad6ea903e0bf13d2d96cf9cc139c87ee2d978b940067723db1afc5813d67eb6783371e16d916e192ad2f12b5653915b55f4bdceb3e2dc665c53 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p157 : Impossible (0x800100200000000000000000000000, 0x202000222a2220242000202020200000000000000) :=
  (s 141 (s 103 (k 5 7 12 0x2d50faa37a06ef6a14c796b45291e7f91ad1283f1a8d12afe5c171c6512978082f29fe40ea78cc7325a8957f260856e20baa61b40a4b7a21ba41365ce81cc546aab66b44bf9ea0f9ea89dc8cb5a6c982927a69b55f3222db690b50a63b42879d57756b7ff582d93cf98d6a3c5f2392bd89856393aee36502e8723 (by decide +kernel)) (s 91 (s 123 (k 5 6 10 0x7ae575abda081fa335d381f85f4e4c2bb5fbe8e04d12ab7ef02ece09ac80e870395959506e8ba742dc98577b42f5202683 (by decide +kernel)) (s 88 (k 5 5 9 0x1a810004557b8f702153f260af702173055da3dd466b406a5caaf73542c153a0c2b (by decide +kernel)) (k 5 8 14 0x14768f751aafad9f0b8f702757ca3dc0844c173be1059aad49a5cdc0249f6a22e1b568a10615c1794c96ce297220c8e091d00f769a47050685a8c7257d9c14191d1267ad38e60a1c32b4d72a96aeac7ba8e0baa62ab441a4581ff983fae574232f503c0e39826505fa82a7c73827a6f354f5a4ed91af31c8e60653b54a6e3b1fe48f6bf58f7d52a32d0aed479a17abf953fd982659c15381a8fd4493b5f6996d1b891d0f2b (by decide +kernel)))) (s 85 (s 149 (k 5 5 8 0x32a9c9bb7236c6d1ac19aed539301245a1643dd3e928a05ca9e576b6a0cf292585375a080cb (by decide +kernel)) (s 53 (k 5 7 11 0xa8323219d660cc2d0832658ad0bed4098e72f450480c8dc931c91314813e2e46c9815905626a54314c77ca02c72831676b60f53da408eb1ce86e5faa1c8f49bfc4dd4a8f23b543d028deb (by decide +kernel)) (k 5 7 11 0x4e453c58a488802b5491c72b4e3986d5ae875105d5719a29720565523648337b982dc6f270274319a05c0bcadc682486f96beebf85a7f90c966d465364725828a5028deb155a1ac1755ed45974ebdde8e67f17958e466c8f3682b17520662ced50e6575c962906ed5a56a65bd75bb (by decide +kernel)))) (k 5 8 12 0x9cfeda3e57c2d5432c4d28cb0bfd45360078bae8d56a9de6d5783b96a5ae40f25d0f1c2e17fa8b392419a8014ded82627bc9970152db315c522bf5ba46bca6e9638b364c90a587230ad06d532a438d9242c76c563ced74b02c8b9ce505e87ca5958217eb46b0532da36485f6a15f472725ac36278c1dcf52e872b457eb05c64e45d82262a840a3585605a27cbb1cabb656b8256812f5d5b0c2bc7d342f35bb0ad4b41813 (by decide +kernel))))) (s 149 (s 103 (k 5 7 13 0x1d5e80bee4c8ebe27c25b94c346197aeaffce8abd288b0ccd7e351b4d13d11ee6415e6d10e3a2eca0cb51e654e92c33535a04b2614c862a39966e923d93e3dccb721b96390bed4a9852928254a92b121337ae5496bd71e62a9404ec998c95cf4755cbd573db6d9335a23bcd87355b65cf9ad3 (by decide +kernel)) (s 91 (k 5 7 10 0xcb273ca9fa7dc85e0594d01fab1d42d0cb7e5b6dca69db6a1e15f26ce82d5698327d9e4759ba93a4dd380d463cd5697072a5e96bcf72a9655bf5983365539965dd956f548aeb35bc1bfed32f2be2c57d285856e3 (by decide +kernel)) (s 85 (k 5 8 13 0x16ce7405c3cc899951d699d69c9f673415d4876857bc997ca67d2c99c10fef97721f8cf2e709370ae85cbcb91baadf4359a930bbc17b765aaccb0aed772142cdc8f214f58138a639c1d77b94b7e491ec6391491f93b8c8521e656bb918a7ce67b5c3c1285c265c8cb387a102996a3266292a619b4c1d06b3c3c18aa85b65ebebc053996a5f166a2cdc8d34dae34cbd3d085335f163bd06057be629040b65f38e7c090604e2b (by decide +kernel)) (s 79 (k 5 7 11 0x3b45235ccbbe7e2db4785cd2b319572969b0335a65bcb69b45006982d9e171fe3fb29b6d0e755f99b51d91b0fac6ba1e38f17d65983dd7fa22659c4e5364c5314f1615fac815aaffd4560302f13e7a38205facd79c00a81e65bf2f1c6ecb63f5a1e2058d344d9d8450d683 (by decide +kernel)) (k 5 7 11 0xe42fb533f4b35a4b47865a5c2d1eeb9d2fd78fd3d32357cc52343cc59a0d322dc6f0a2aea9d4f32df22cc4df30a42ed64ea7b5a1af754d04034e46fe54f231ac79c96290bf4bd459676cb27098b02f91c53b21a802ee3de2b02c8b (by decide +kernel)))))) (k 5 5 7 0x7e40b8afde7dc462b5439157850f1a42878d735aad12c8b (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 97 (s 109 (s 120 p0 p1) (s 125 (s 96 p2 (s 116 p3 (s 126 p4 p5))) (s 129 (s 85 p6 (s 135 p7 (s 155 p8 p9))) (s 133 (s 114 p10 (s 120 p11 (s 123 p12 (s 132 p13 p14)))) (s 137 (s 99 p15 (s 120 p16 p17)) (s 149 (s 114 p18 (s 120 p19 (s 126 p20 (s 132 p21 p22)))) (s 153 p23 (s 131 p24 (s 135 p25 p26))))))))) (s 137 (s 85 (s 81 (s 107 p27 p28) (s 73 p29 (s 65 p30 (s 57 p31 (s 41 (s 75 p32 p33) (s 25 p34 (s 17 (s 69 p35 p36) p37))))))) (s 109 (s 120 p38 (s 92 p39 p40)) (s 103 (s 99 p41 (s 92 p42 (s 78 p43 (s 141 p44 p45)))) (s 91 (s 99 p46 (s 120 p47 (s 141 p48 (s 148 p49 p50)))) (s 79 (s 112 p51 (s 100 p52 p53)) (s 73 p54 p55)))))) (s 129 (s 103 (s 107 p56 (s 112 p57 p58)) (s 91 (s 112 p59 (s 118 p60 (s 130 p61 p62))) (s 85 p63 (s 133 p64 p65)))) (s 153 (s 81 (s 107 p66 (s 77 p67 p68)) (s 73 (s 125 p69 (s 95 p70 (s 75 p71 (s 65 p72 (s 155 p73 p74))))) (s 65 (s 103 p75 p76) (s 57 (s 109 p77 p78) (s 49 (s 109 p79 (s 103 p80 p81)) (s 109 p82 (s 103 p83 p84))))))) (s 81 (s 109 (s 161 p85 (s 169 p86 (s 133 p87 (s 141 p88 p89)))) (s 125 p90 (s 133 (s 161 p91 (s 169 p92 (s 177 p93 p94))) (s 141 (s 161 p95 (s 169 p96 p97)) (s 149 (s 161 p98 (s 169 p99 (s 177 p100 (s 185 p101 p102)))) p103))))) (s 73 (s 161 (s 109 p104 (s 101 p105 (s 125 p106 (s 133 p107 p108)))) (s 169 (s 109 p109 (s 125 p110 (s 133 p111 p112))) (s 177 (s 133 p113 (s 141 p114 p115)) (s 185 (s 125 p116 (s 133 p117 p118)) (s 125 p119 (s 141 p120 p121)))))) (s 65 (s 161 (s 107 p122 (s 112 p123 (s 122 p124 p125))) (s 169 (s 109 p126 (s 125 p127 (s 133 p128 p129))) (s 177 (s 133 p130 (s 125 p131 p132)) (s 133 p133 p134)))) (s 57 (s 161 (s 101 p135 (s 125 p136 (s 133 p137 p138))) (s 169 (s 109 p139 (s 125 p140 (s 133 p141 p142))) (s 125 p143 (s 133 p144 p145)))) (s 161 (s 49 (s 109 p146 (s 101 p147 (s 125 p148 (s 133 p149 p150)))) (s 109 p151 (s 125 p152 (s 133 p153 p154)))) (s 125 p155 (s 133 p156 p157)))))))))))

end OMA.W315R2H2R2H2R9H2R9H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H2_R9.H2 :=
  OMA.W315R2H2R2H2R9H2R9H2.closed_to_case OMA.W315R2H2R2H2R9H2R9H2.closed_root

