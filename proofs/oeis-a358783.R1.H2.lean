import OMAReductions.R_oeis_a358783_R1

/-!
# A358783, R1.H2: exclusion of a shared endpoint, for every odd order

Rotate the shared endpoint to 1 and call the two incident edges (1,B),(1,C)
and the third (D,E).  With c=(1-B)(1-C), u=D+E, y=BC, t=DE/y, concurrence
would force F=t c²+c u(1+t)−2 c t(1+y)−2 u(1+t y−u)=0.

Squaring each root of unity preserves this equation because the order is odd.
The corresponding substitution σ on c,u,y,t is Frobenius modulo 2.  Therefore
the integral divided differences δP=(P²−P∘σ)/2 also vanish, recursively.
We carry out the divisions *before* reducing at a primitive root in
characteristic 2, where all the required inequalities of roots are preserved.
The first two equations become tc=(1+t)u and (1+t+t²)u=t³+y.

A short final elimination uses the next three equations. We homogenize c,u
and clear denominators using the scale t(1+t+t²), treating 1+t+t²=0 separately.
In the generic case the packed certificate expresses
t^12 (1+t)^32 y^32 (1+y)^2 (1+t+t²)^32 as a combination of δ²F, δ³F, δ⁴F
modulo 2. In the exceptional case a smaller certificate gives t^5(u+1+t)^8.
Both contradict the nonvanishing established in noFork.

The first section proves correctness of the checker: bivariate coefficients
are indexed by i+400j and carried in base 2^26. The high-level operations
check their support bounds and precision; halving consumes one bit. The
hexadecimal constants encode *multipliers*, not trusted evaluations: even
an arbitrary multiplier is sound, and both identities reduce in the kernel.
The cyclotomic transport and the Euclidean geometry follow the algebra.
-/

namespace Fork358.Packed
open Finset

def ones (n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 26 n)) 1) 67108863


def pack : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => 2^26 * pack n (fun i => f (i+1)) + f 0

def Fits (n : Nat) (f : Nat → Nat) := ∀ i<n, f i < 2^26

theorem pack_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i<n, f i=g i) :
    pack n f=pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,h 0 (by omega),ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1))
      (fun i hi => h (i+1) (by omega))]

theorem pack_add (n : Nat) (f g : Nat → Nat) :
    pack n f + pack n g = pack n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun i => f (i+1)) (fun i => g (i+1))
    rw [pack,pack,pack,←e,Nat.mul_add]
    omega

theorem pack_scale (n c : Nat) (f : Nat → Nat) :
    c * pack n f = pack n (fun i => c*f i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack,Nat.mul_add,Nat.mul_left_comm c,ih]

theorem pack_sub {n : Nat} {f g : Nat → Nat} (h : ∀ i<n, g i ≤ f i) :
    pack n f - pack n g = pack n (fun i => f i - g i) := by
  have e : pack n (fun i => f i-g i) + pack n g = pack n f := by
    rw [pack_add]
    exact pack_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

theorem pack_zero (n : Nat) : pack n (fun _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,ih,Nat.mul_zero,Nat.add_zero]

theorem ones_eq (n : Nat) : ones n = pack n (fun _ => 1) := by
  have e : 2^(26*n) = 67108863 * pack n (fun _ => 1) + 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,Nat.pow_add,ih,pack]
      omega
  change ((1 <<< (26*n))-1)/67108863=_
  rw [Nat.shiftLeft_eq,Nat.one_mul,e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem pack_const (n c : Nat) : c*ones n=pack n (fun _ => c) := by
  rw [ones_eq,pack_scale]
  exact pack_congr (fun _ _ => Nat.mul_one _)

theorem pack_bit {n : Nat} {f : Nat → Nat} (h : Fits n f) (i : Nat)
    {j : Nat} (hj : j<26) :
    (pack n f).testBit (i*26+j) = if i<n then (f i).testBit j else false := by
  induction n generalizing f i with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_two_pow_mul_add _ (h 0 (by omega))]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [if_neg (by omega),show i.succ*26+j-26=i*26+j by omega]
      have h' : Fits n (fun i => f (i+1)) := fun i hi => h (i+1) (by omega)
      rw [ih h']
      simp only [Nat.succ_lt_succ_iff]

theorem bits_ext {x y : Nat} (h : ∀ i j : Nat, j<26 →
    x.testBit (i*26+j)=y.testBit (i*26+j)) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro z
  have e := h (z/26) (z%26) (by omega)
  rwa [Nat.div_add_mod'] at e

theorem pack_inj {n : Nat} {f g : Nat → Nat} (hf : Fits n f) (hg : Fits n g)
    (e : pack n f=pack n g) {i : Nat} (hi : i<n) : f i=g i := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<26
  · have e' := congrArg (fun x : Nat => x.testBit (i*26+j)) e
    simpa only [pack_bit hf i h, pack_bit hg i h,if_pos hi] using e'
  · have hh : (2:Nat)^26 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hf i hi) hh),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hg i hi) hh)]

theorem pack_shift {n k b : Nat} {f : Nat → Nat} (hf : Fits n f) (h : k+b ≤ 26) :
    ((pack n f >>> k) &&& ((2^b-1)*ones n)) =
      pack n (fun i => (f i >>> k)%2^b) := by
  have hb : (2:Nat)^b ≤ 2^26 := Nat.pow_le_pow_right (by decide) (by omega)
  have hb' := Nat.two_pow_pos b
  have h₁ : Fits n (fun _ => 2^b-1) := fun _ _ => by change 2^b-1<2^26; omega
  have h₂ : Fits n (fun i => (f i >>> k)%2^b) := fun _ _ =>
    Nat.lt_of_lt_of_le (Nat.mod_lt _ hb') hb
  rw [pack_const]
  apply bits_ext
  intro i j hj
  rw [Nat.testBit_and,Nat.testBit_shiftRight,pack_bit h₁ i hj,pack_bit h₂ i hj]
  by_cases hi : i<n
  · rw [if_pos hi,if_pos hi,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
    by_cases hj' : j<b
    · rw [show k+(i*26+j)=i*26+(k+j) by omega,pack_bit hf i (by omega),if_pos hi,
        Nat.testBit_shiftRight,decide_eq_true hj',Bool.true_and,Bool.and_true]
    · simp [hj']
  · simp [hi]


theorem pack_lt {n : ℕ} {f : ℕ → ℕ} (hf : Fits n f) :
    pack n f < 2^(26*n) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (f:=fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    have h₀ := hf 0 (by omega)
    rw [pack,Nat.mul_succ,Nat.pow_add]
    omega

theorem pack_sum (n : ℕ) (f : ℕ → ℕ) :
    pack n f = ∑ i ∈ range n, f i*2^(26*i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,ih,Finset.sum_range_succ',Finset.mul_sum]
    apply congrArg₂ Nat.add
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.mul_succ,Nat.pow_add]
      rw [Nat.mul_comm (2^26),Nat.mul_assoc]
    · simp

theorem represent {x n : ℕ} (h : x < 2^(26*n)) :
    ∃ f : ℕ → ℕ, Fits n f ∧ pack n f=x := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => 0,fun _ h => by omega,?_⟩
    simp [pack] at h ⊢
    omega
  | succ n ih =>
    have hi : x / 2^26 < 2^(26*n) := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0<(2:ℕ)^26)]
      rwa [Nat.mul_succ,Nat.pow_add] at h
    obtain ⟨f,hf,he⟩ := ih hi
    let g : ℕ → ℕ := fun i => if i=0 then x%2^26 else f (i-1)
    refine ⟨g,?_,?_⟩
    · rintro (_|i) hi
      · simp only [g,if_true]; omega
      · simpa only [g, Nat.succ_ne_zero,if_false,Nat.succ_sub_one] using hf i (by omega)
    · rw [pack]
      simp only [g,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,if_true,he]
      omega

def mask : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (Nat.shiftLeft (mask n) 10400) (Nat.mul 31 (ones 200))

theorem mask_zero {n i j : ℕ} (h : i%400 ≥ 200 ∨ i/400 ≥ n) (hj : j<26) :
    (mask n).testBit (i*26+j) = false := by
  have hf : Fits 200 (fun _ => 31) := fun _ _ => by change 31 < (2:ℕ)^26; decide
  have hb : 31 * ones 200 < 2^(26*400) := by
    rw [pack_const]
    exact (pack_lt hf).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  induction n generalizing i with
  | zero => simp [mask]
  | succ n ih =>
    change (((mask n <<< 10400) + 31 * ones 200).testBit _) = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm (mask n),Nat.testBit_two_pow_mul_add _ hb]
    by_cases hi : i<400
    · rw [if_pos (by omega),pack_const,pack_bit hf i hj,if_neg (by omega)]
    · rw [if_neg (by omega),show i*26+j-26*400=(i-400)*26+j by omega]
      exact ih (by omega)

def Short (f : ℕ → ℕ) : Prop :=
  ∀ i < 40000, f i ≠ 0 → i%400 < 200 ∧ i/400 < 50

theorem short_of_mask {f : ℕ → ℕ} (hf : Fits 40000 f)
    (hm : pack 40000 f &&& mask 50 = pack 40000 f) : Short f := by
  intro i hi hn
  by_contra! hb
  apply hn
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<26
  · have h := congrArg (fun w : ℕ => w.testBit (i*26+j)) hm
    rw [Nat.testBit_and,mask_zero (by omega) hj,Bool.and_false,
      pack_bit hf i hj,if_pos hi] at h
    simpa using h.symm
  · rw [Nat.testBit_lt_two_pow ((hf i hi).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp

end Fork358.Packed



namespace Fork358.Packed
open Finset

def Small (f : ℕ → ℕ) : Prop := ∀ i < 40000, f i < 32

theorem Small.fits {f : ℕ → ℕ} (h : Small f) : Fits 40000 f :=
  fun i hi => (h i hi).trans (by decide)

def conv (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range 40000, if i ≤ k then f i * g (k-i) else 0

theorem fits_conv {f g : ℕ → ℕ} (hf : Small f) (hg : Small g) :
    Fits 40000 (conv f g) := by
  intro k hk
  calc
    _ ≤ ∑ _i ∈ range 40000, (32:ℕ) * 32 := by
      refine Finset.sum_le_sum fun i hi => ?_
      split
      · exact Nat.mul_le_mul (hf i (mem_range.mp hi)).le (hg (k-i) (by omega)).le
      · omega
    _ < _ := by rw [sum_const,card_range]; decide

def val {R : Type} [Semiring R] (m : ℕ → R) (f : ℕ → ℕ) : R :=
  ∑ i ∈ range 40000, (f i:R) * m i

theorem conv_eq (f g : ℕ → ℕ) {k : ℕ} (hk : k < 40000) :
    conv f g k =
    ∑ i ∈ range 40000, ∑ j ∈ range 40000, if i+j=k then f i*g j else 0 := by
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_eq_single_of_mem (k-i) (mem_range.mpr (by omega))]
  · by_cases h : i≤k
    · rw [if_pos h,if_pos (by omega)]
    · rw [if_neg h,if_neg (by omega)]
  · intro j _ hj
    rw [if_neg (by omega)]

theorem val_mul {R : Type} [Semiring R] (m : ℕ → R)
    {f g : ℕ → ℕ} (hf : Short f) (hg : Short g)
    (h : ∀ i j, i%400<200 → j%400<200 → m (i+j)=m i*m j) :
    val m f * val m g = val m (conv f g) := by
  unfold val
  calc
    _ = ∑ i ∈ range 40000, ∑ j ∈ range 40000, ∑ k ∈ range 40000,
        ((if i+j=k then f i*g j else 0 : ℕ):R) * m k := by
      rw [sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases a : f i=0
      · simp [a]
      by_cases b : g j=0
      · simp [b]
      obtain ⟨ai,bi⟩ := hf i (mem_range.mp hi) a
      obtain ⟨aj,bj⟩ := hg j (mem_range.mp hj) b
      rw [Finset.sum_eq_single_of_mem (i+j) (mem_range.mpr (by omega))]
      · rw [if_pos rfl,h _ _ ai aj,Nat.cast_mul,mul_assoc,mul_assoc,
          ← mul_assoc (m i), ← mul_assoc (g j:R), Nat.cast_comm (g j) (m i)]
      · intro k _ hk
        simp [Ne.symm hk]
    _ = _ := by
      symm
      apply Eq.trans (b:=∑ k ∈ range 40000, ∑ i ∈ range 40000, ∑ j ∈ range 40000,
        ((if i+j=k then f i*g j else 0 : ℕ):R) * m k)
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [conv_eq _ _ (mem_range.mp hk)]
        simp only [Nat.cast_sum,sum_mul]
      · rw [sum_comm]
        exact Finset.sum_congr rfl (fun i _ => sum_comm)

theorem pack_mul {f g : ℕ → ℕ} (hf : Short f) (hg : Short g) :
    pack 40000 f * pack 40000 g = pack 40000 (conv f g) := by
  have h := val_mul (fun i => (2:ℕ)^(26*i)) hf hg
    (by intro i j _ _; rw [Nat.mul_add,Nat.pow_add])
  have E (w : ℕ → ℕ) : pack 40000 w = val (fun i => (2:ℕ)^(26*i)) w := by
    exact (pack_sum 40000 w).trans (Finset.sum_congr rfl (fun i _ => by rw [Nat.cast_id]))
  exact (congrArg₂ Nat.mul (E f) (E g)).trans (h.trans (E _).symm)

variable {R : Type} [CommRing R]
def mon (t y : R) (i : ℕ) : R := t^(i%400)*y^(i/400)

theorem mon_mul (t y : R) (i j : ℕ) (hi : i%400<200) (hj : j%400<200) :
    mon t y (i+j) = mon t y i * mon t y j := by
  unfold mon
  rw [show (i+j)%400 = i%400+j%400 by omega,show (i+j)/400 = i/400+j/400 by omega,
    pow_add,pow_add]
  ring

end Fork358.Packed

namespace Fork358.Packed
open Finset
variable {R : Type} [CommRing R]

structure W where
  raw : ℕ
  ok : Bool := true

def red (x : ℕ) := Nat.land x (Nat.mul 31 (ones 40000))
def clean (x : ℕ) := Nat.beq (Nat.land x (mask 50)) x
def even (x : ℕ) := Nat.beq (Nat.land x (ones 40000)) 0

def enc (i : ℕ) := W.mk (Nat.shiftLeft 1 (Nat.mul 26 i)) true
def add (a b : W) : W := ⟨red (Nat.add a.raw b.raw),a.ok && b.ok⟩
def neg (a : W) : W := ⟨red (Nat.mul 31 a.raw),a.ok⟩
def mul (a b : W) : W :=
  ⟨red (Nat.mul a.raw b.raw),a.ok && b.ok && clean a.raw && clean b.raw⟩
def half (a : W) : W :=
  ⟨Nat.div a.raw 2, a.ok && even a.raw⟩
def zero (a : W) : Bool := a.ok && even a.raw

def Div2 (b : ℕ) (x y : R) : Prop := ∃ q : R, x = y + 2^b * q

theorem Div2.refl (b : ℕ) (x : R) : Div2 b x x := ⟨0,by ring⟩

theorem Div2.trans {b : ℕ} {x y z : R} (h : Div2 b x y) (h' : Div2 b y z) :
    Div2 b x z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p+q,by rw [hp,hq]; ring⟩

theorem Div2.weaken {b k : ℕ} {x y : R} (h : Div2 b x y) (hk : k≤b) :
    Div2 k x y := by
  obtain ⟨p,hp⟩ := h
  refine ⟨2^(b-k)*p,?_⟩
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hk,hp]

theorem Div2.plus {b : ℕ} {x y z t : R} (h : Div2 b x y) (h' : Div2 b z t) :
    Div2 b (x+z) (y+t) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p+q,by rw [hp,hq]; ring⟩

theorem Div2.times {b : ℕ} {x y z t : R} (h : Div2 b x y) (h' : Div2 b z t) :
    Div2 b (x*z) (y*t) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p*z+y*q,by rw [hp,hq]; ring⟩

theorem Div2.negative {b : ℕ} {x y : R} (h : Div2 b x y) (hb : b≤5) :
    Div2 b (31*x) (-y) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨31*p + 2^(5-b)*y,?_⟩
  rw [hp,mul_add (2^b),←mul_assoc _ _ y,←pow_add,Nat.add_sub_of_le hb]
  ring

theorem Div2.div [IsDomain R] [CharZero R] {b : ℕ} {x y : R}
    (h : Div2 (b+1) (2*x) (2*y)) : Div2 b x y := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q,mul_left_cancel₀ (by simp : (2:R) ≠ 0) ?_⟩
  rw [hq,pow_succ]
  ring

def Sem (t y : R) (b : ℕ) (a : W) (x : R) : Prop :=
  a.ok = true → ∃ f : ℕ → ℕ, Small f ∧ a.raw = pack 40000 f ∧
      Div2 b (val (mon t y) f) x

variable {t y : R} {b : ℕ} {a a' : W} {x x' : R}

theorem val_mod (m : ℕ → R) (f : ℕ → ℕ) :
    Div2 5 (val m (fun i => f i%32)) (val m f) := by
  refine ⟨-val m (fun i => f i/32),?_⟩
  unfold val
  rw [mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (f i % 32 : ℕ) + 32*(f i/32) = f i := Nat.mod_add_div _ _
  have hh := congrArg (fun z : ℕ => (z:R)) h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh
  rw [← hh]; ring

theorem red_eq {f : ℕ → ℕ} (hf : Fits 40000 f) :
    red (pack 40000 f) = pack 40000 (fun i => f i%32) := by
  change pack 40000 f &&& 31*ones 40000 = _
  have h := pack_shift (k:=0) (b:=5) hf (by decide)
  simpa only [Nat.shiftRight_zero,show (2:ℕ)^5=32 by decide,show (32:ℕ)-1=31 by decide] using h

theorem sem_red (hb : b≤5) {f : ℕ → ℕ} (hf : Fits 40000 f)
    (he : a.raw = red (pack 40000 f))
    (hv : Div2 b (val (mon t y) f) x) :
    ∃ g : ℕ → ℕ, Small g ∧ a.raw=pack 40000 g ∧ Div2 b (val (mon t y) g) x :=
  ⟨_,fun _ _ => Nat.mod_lt _ (by decide : 0<32),he.trans (red_eq hf),
    ((val_mod _ _).weaken hb).trans hv⟩

theorem Sem.weaken {k : ℕ} (h : Sem t y b a x) (hk : k≤b) : Sem t y k a x := by
  intro ho
  obtain ⟨f,hf,he,hv⟩ := h ho
  exact ⟨f,hf,he,hv.weaken hk⟩

theorem Sem.plus (h : Sem t y b a x) (h' : Sem t y b a' x') (hb : b≤5) :
    Sem t y b (add a a') (x+x') := by
  intro hok
  obtain ⟨ha,ha'⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨f,hf,he,hv⟩ := h ha
  obtain ⟨g,hg,he',hv'⟩ := h' ha'
  refine sem_red (a:=add a a') hb (f:=fun i => f i+g i) ?_ ?_ ?_
  · intro i hi
    exact (Nat.add_lt_add (hf i hi) (hg i hi)).trans (by decide)
  · change red (a.raw+a'.raw)=_
    rw [he,he',pack_add]
  · have hh := hv.plus hv'
    simpa only [val,Nat.cast_add,add_mul,Finset.sum_add_distrib] using hh

theorem Sem.negative (h : Sem t y b a x) (hb : b≤5) : Sem t y b (neg a) (-x) := by
  intro hok
  obtain ⟨f,hf,he,hv⟩ := h hok
  refine sem_red (a:=neg a) hb (f:=fun i => 31*f i) ?_ ?_ ?_
  · intro i hi
    have := hf i hi
    change 31*f i<2^26
    omega
  · change red (31*a.raw)=_
    rw [he,pack_scale]
  · have hh := hv.negative hb
    simpa only [val,Nat.cast_mul,Nat.cast_ofNat,Finset.mul_sum,mul_assoc] using hh

theorem Sem.times (h : Sem t y b a x) (h' : Sem t y b a' x') (hb : b≤5) :
    Sem t y b (mul a a') (x*x') := by
  intro hok
  change (a.ok && a'.ok && clean a.raw && clean a'.raw)=true at hok
  simp only [Bool.and_eq_true,clean,Nat.beq_eq] at hok
  obtain ⟨⟨⟨ha,ha'⟩,hc⟩,hc'⟩ := hok
  obtain ⟨f,hf,he,hv⟩ := h ha
  obtain ⟨g,hg,he',hv'⟩ := h' ha'
  have hs := short_of_mask hf.fits (he ▸ hc)
  have hs' := short_of_mask hg.fits (he' ▸ hc')
  refine sem_red (a:=mul a a') hb (fits_conv hf hg) ?_ ?_
  · change red (a.raw*a'.raw)=_
    rw [he,he',pack_mul hs hs']
  · rw [←val_mul _ hs hs' (mon_mul t y)]
    exact hv.times hv'

end Fork358.Packed

namespace Fork358.Packed
open Finset
variable {R : Type} [CommRing R]
variable {t y : R} {b : ℕ} {a : W} {x : R}

theorem twice {f : ℕ → ℕ} (hf : Small f) (he : even (pack 40000 f) = true) :
    ∃ g : ℕ → ℕ, Small g ∧ pack 40000 f = 2*pack 40000 g ∧
      ∀ m : ℕ → R, val m f = 2*val m g := by
  simp only [even,Nat.beq_eq] at he
  have hh : pack 40000 (fun i => f i%2) = pack 40000 (fun _ => 0) := by
    have h := pack_shift (k:=0) (b:=1) hf.fits (by decide)
    rw [pack_zero,← he]
    symm
    change pack 40000 f &&& ones 40000 = _
    simpa only [Nat.shiftRight_zero,Nat.pow_one,show (2:ℕ)-1=1 by decide,Nat.one_mul] using h
  have hh' : ∀ i < 40000, f i=2*(f i/2) := by
    intro i hi
    have h : f i % 2 = 0 :=
      pack_inj (fun _ _ => (Nat.mod_lt _ (by decide : 0<2)).trans (by decide))
        (fun _ _ => by decide) hh hi
    omega
  refine ⟨(fun i => f i/2),fun i hi => (Nat.div_le_self _ _).trans_lt (hf i hi),?_,?_⟩
  · rw [pack_scale]
    exact pack_congr hh'
  · intro m
    unfold val
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := congrArg (fun n : ℕ => (n:R)) (hh' i (mem_range.mp hi))
    simp only [Nat.cast_mul,Nat.cast_ofNat] at h
    rw [h,mul_assoc]

theorem Sem.halve [IsDomain R] [CharZero R] (h : Sem t y (b+1) a (2*x)) :
    Sem t y b (half a) x := by
  intro hok
  obtain ⟨ha,he⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨f,hf,hw,hv⟩ := h ha
  obtain ⟨g,hg,hg',hp⟩ := twice (R:=R) hf (hw ▸ he)
  refine ⟨g,hg,?_,?_⟩
  · change a.raw/2=_
    rw [hw,hg',Nat.mul_div_cancel_left _ (by decide)]
  · rw [hp] at hv
    exact hv.div

theorem sem_enc (t y : R) (b i : ℕ) (hi : i<40000) :
    Sem t y b (enc i) (mon t y i) := by
  intro _
  refine ⟨fun j => if j=i then 1 else 0,?_,?_,?_⟩
  · intro j _
    change (if j=i then 1 else 0 : ℕ) < 32
    split <;> decide
  · rw [pack_sum,Finset.sum_eq_single_of_mem i (mem_range.mpr hi)]
    · change 1 <<< (26*i)=_
      rw [Nat.shiftLeft_eq,if_pos rfl]
    · intro j _ hj
      simp [hj]
  · unfold val
    rw [Finset.sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp only [if_true,Nat.cast_one,one_mul]
      exact Div2.refl _ _
    · intro j _ hj
      simp [hj]

def witness (x : ℕ) : W := ⟨red x, decide (x < 1 <<< 1040000)⟩

theorem sem_witness (t y : R) (x : ℕ) :
    ∃ r : R, Sem t y 1 (witness x) r := by
  by_cases h : (witness x).ok=true
  · change decide (x < 1 <<< 1040000)=true at h
    have hh := of_decide_eq_true h
    rw [Nat.shiftLeft_eq,Nat.one_mul] at hh
    obtain ⟨f,hf,hp⟩ := represent (n:=40000) hh
    refine ⟨val (mon t y) f,fun _ => ?_⟩
    exact sem_red (a:=witness x) (by decide) hf (congrArg red hp.symm) (Div2.refl _ _)
  · exact ⟨0,fun h' => False.elim (h h')⟩

variable {K : Type} [Field K] [CharP K 2]

theorem Sem.vanish (φ : R →+* K) (h : Sem t y 1 a x) (hz : zero a=true) : φ x = 0 := by
  obtain ⟨ha,he⟩ := Bool.and_eq_true_iff.mp hz
  obtain ⟨f,hf,hw,q,hq⟩ := h ha
  obtain ⟨g,_,_,hp⟩ := twice (R:=R) hf (hw ▸ he)
  rw [hp] at hq
  have H : (2:K)=0 := by simpa using (CharP.cast_eq_zero K 2)
  have e := congrArg φ hq
  simpa only [map_mul,map_add,map_ofNat,pow_one,H,zero_mul,add_zero] using e.symm

end Fork358.Packed

namespace Fork358

def dub {R : Type} [CommRing R] (x : R × R × R × R) : R × R × R × R :=
  let (c,u,y,t) := x
  (c * (2*(1+y)-c),u*u-2*t*y,y*y,t*t)

structure Vec (α : Type) where
  c : α
  u : α
  y : α
  t : α
  l : α

namespace Vec

def shift {R : Type} [CommRing R] (s : Vec R) : Vec R :=
  ⟨s.c * (2*s.l*(1+s.y)-s.c),s.u*s.u-2*s.t*s.y*s.l*s.l,s.y*s.y,s.t*s.t,s.l*s.l⟩

def scale {R : Type} [CommRing R] (x : R × R × R × R) (l : R) : Vec R :=
  let (c,u,y,t) := x
  ⟨l*c,l*u,y,t,l⟩

def map {R S : Type} (f : R → S) (x : Vec R) : Vec S :=
  ⟨f x.c,f x.u,f x.y,f x.t,f x.l⟩

end Vec

inductive E
  | one | c | u | y | t | l
  | plus (a b : E) | times (a b : E) | neg (a : E)

namespace E
instance : OfNat E 1 := ⟨one⟩
instance : OfNat E 2 := ⟨plus one one⟩
instance : Add E := ⟨plus⟩
instance : Neg E := ⟨neg⟩
instance : Mul E := ⟨times⟩
instance : Sub E := ⟨fun a b => plus a (neg b)⟩

variable {R : Type} [CommRing R]

def ev (s : Vec R) : E → R
  | one => 1
  | c => s.c
  | u => s.u
  | y => s.y
  | t => s.t
  | l => s.l
  | plus a b => ev s a + ev s b
  | times a b => ev s a * ev s b
  | neg a => - ev s a

def subE : E → E
  | one => one
  | c => c*(2*l*(1+y)-c)
  | u => u*u-2*t*y*l*l
  | y => y*y
  | t => t*t
  | l => l*l
  | plus a b => subE a + subE b
  | times a b => subE a * subE b
  | neg a => -subE a

def delta : E → E
  | one | y | t | l => 1-1
  | c => c*c-c*l*(1+y)
  | u => t*y*l*l
  | plus a b => delta a + delta b + a*b
  | times a b => delta a * (b*b) + subE a * delta b
  | neg a => a*a-delta a

theorem ev_subE (s : Vec R) (e : E) : ev s (subE e)=ev s.shift e := by
  induction e with
  | c =>
    change s.c * ((1+1)*s.l*(1+s.y) + -s.c) = s.c * (2*s.l*(1+s.y)-s.c)
    ring
  | u =>
    change s.u*s.u + -((1+1)*s.t*s.y*s.l*s.l) = s.u*s.u-2*s.t*s.y*s.l*s.l
    ring
  | plus a b ha hb => exact congrArg₂ (· + ·) ha hb
  | times a b ha hb => exact congrArg₂ (· * ·) ha hb
  | neg a ha => exact congrArg (fun x => -x) ha
  | _ => rfl

theorem ev_delta (s : Vec R) (e : E) : 2*ev s (delta e) =
    ev s e * ev s e - ev s.shift e := by
  induction e with
  | plus a b ha hb =>
    change 2*(ev s a.delta+ev s b.delta+ev s a*ev s b) =
      (ev s a+ev s b)*(ev s a+ev s b) - (ev s.shift a+ev s.shift b)
    rw [mul_add,mul_add,ha,hb]; ring
  | times a b ha hb =>
    change 2*(ev s a.delta * (ev s b * ev s b) + ev s a.subE * ev s b.delta) =
      (ev s a*ev s b)*(ev s a*ev s b) - ev s.shift a*ev s.shift b
    rw [ev_subE,mul_add,← mul_assoc,ha,mul_left_comm _ (ev s.shift a),hb]
    ring
  | neg a ha =>
    change 2*(ev s a * ev s a + -ev s a.delta) =
      -ev s a * -ev s a - -ev s.shift a
    rw [mul_add,mul_neg,ha]; ring
  | c =>
    change 2*(s.c*s.c + -(s.c*s.l*(1+s.y))) =
      s.c*s.c - s.c*(2*s.l*(1+s.y)-s.c)
    ring
  | u =>
    change 2*(s.t*s.y*s.l*s.l) = s.u*s.u - (s.u*s.u-2*s.t*s.y*s.l*s.l)
    ring
  | one => change (2:R)*(1 + -1) = 1*1-1; ring
  | y => change (2:R)*(1 + -1) = s.y*s.y-s.y*s.y; ring
  | t => change (2:R)*(1 + -1) = s.t*s.t-s.t*s.t; ring
  | l => change (2:R)*(1 + -1) = s.l*s.l-s.l*s.l; ring

def form : E :=
  t*c*c+c*u*(1+t)-2*c*l*t*(1+y)-2*u*(l*(1+t*y)-u)

theorem ev_form (s : Vec R) : ev s form =
    s.t*s.c*s.c+s.c*s.u*(1+s.t)-2*s.c*s.l*s.t*(1+s.y)-2*s.u*(s.l*(1+s.t*s.y)-s.u) := by
  change s.t*s.c*s.c+s.c*s.u*(1+s.t)+ -((1+1)*s.c*s.l*s.t*(1+s.y)) +
      -((1+1)*s.u*(s.l*(1+s.t*s.y)+ -s.u)) = _
  ring

theorem ev_map {S : Type} [CommRing S] (φ : R →+* S) (s : Vec R) (e : E) :
    φ (ev s e) = ev (s.map φ) e := by
  induction e with
  | one => exact map_one φ
  | plus a b ha hb => exact (map_add φ _ _).trans (congrArg₂ (· + ·) ha hb)
  | times a b ha hb => exact (map_mul φ _ _).trans (congrArg₂ (· * ·) ha hb)
  | neg a ha => exact (map_neg φ _).trans (congrArg (fun x => -x) ha)
  | _ => rfl

theorem vanish [IsDomain R] [CharZero R] {x : R × R × R × R}
    (h : ∀ k : ℕ, let (C,U,Y,T) := (dub^[k]) x;
                   T*C^2+C*U*(1+T)-2*C*T*(1+Y)-2*U*(1+T*Y-U)=0)
    (j k : ℕ) (l : R) :
    ev (Vec.scale ((dub^[k]) x) l) ((delta^[j]) form)=0 := by
  induction j generalizing k l with
  | zero =>
    rw [Function.iterate_zero_apply,ev_form]
    have h' := h k
    generalize (dub^[k]) x = w at h' ⊢
    obtain ⟨a,b,d,e⟩ := w
    change e*a^2+a*b*(1+e)-2*a*e*(1+d)-2*b*(1+e*d-b)=0 at h'
    dsimp only [Vec.scale]
    rw [show e*(l*a)*(l*a)+l*a*(l*b)*(1+e)-2*(l*a)*l*e*(1+d)-
        2*(l*b)*(l*(1+e*d)-l*b) =
      l*l*(e*a^2+a*b*(1+e)-2*a*e*(1+d)-2*b*(1+e*d-b)) by ring,h',mul_zero]
  | succ j ih =>
    have hs : (Vec.scale ((dub^[k]) x) l).shift =
        Vec.scale ((dub^[k+1]) x) (l*l) := by
      rw [Function.iterate_succ_apply']
      generalize (dub^[k]) x = w
      obtain ⟨a,b,d,e⟩ := w
      dsimp only [Vec.scale,Vec.shift,dub]
      exact congrArg₂ (fun C U => Vec.mk C U (d*d) (e*e) (l*l)) (by ring) (by ring)
    apply mul_left_cancel₀ (show (2:R)≠0 by simp)
    rw [Function.iterate_succ_apply',ev_delta,hs,ih,ih,mul_zero,sub_zero,mul_zero]

end E
end Fork358



namespace Fork358.Packed

instance : OfNat W 1 := ⟨enc 0⟩
instance : OfNat W 2 := ⟨add (enc 0) (enc 0)⟩
instance : Add W := ⟨add⟩
instance : Neg W := ⟨neg⟩
instance : Mul W := ⟨mul⟩
instance : Sub W := ⟨fun a b => add a (neg b)⟩

variable {R : Type} [CommRing R]
variable {t y : R} {b : ℕ} {a a' : W} {x x' : R}

theorem sem_one (t y : R) (b : ℕ) : Sem t y b 1 1 := by
  change Sem t y b (enc 0) 1
  simpa only [mon,show (0:ℕ)%400=0 by decide,show (0:ℕ)/400=0 by decide,pow_zero,one_mul]
    using sem_enc t y b 0 (by decide)

theorem sem_t (t y : R) (b : ℕ) : Sem t y b (enc 1) t := by
  simpa only [mon,show (1:ℕ)%400=1 by decide,show (1:ℕ)/400=0 by decide,pow_zero,pow_one,mul_one]
    using sem_enc t y b 1 (by decide)

theorem sem_y (t y : R) (b : ℕ) : Sem t y b (enc 400) y := by
  simpa only [mon,show (400:ℕ)%400=0 by decide,show (400:ℕ)/400=1 by decide,pow_zero,pow_one,one_mul]
    using sem_enc t y b 400 (by decide)

theorem sem_two (t y : R) (b : ℕ) (hb : b≤5) : Sem t y b 2 2 := by
  have h := (sem_one t y b).plus (sem_one t y b) hb
  rwa [one_add_one_eq_two] at h

theorem sem_add (hb : b≤5) (h : Sem t y b a x) (h' : Sem t y b a' x') :
    Sem t y b (a+a') (x+x') := h.plus h' hb

theorem sem_mul (hb : b≤5) (h : Sem t y b a x) (h' : Sem t y b a' x') :
    Sem t y b (a*a') (x*x') := h.times h' hb

theorem sem_sub (hb : b≤5) (h : Sem t y b a x) (h' : Sem t y b a' x') :
    Sem t y b (a-a') (x-x') := by
  rw [sub_eq_add_neg]
  exact h.plus (h'.negative hb) hb

structure Valid (t y : R) (w : Vec W) (s : Vec R) : Prop where
  c : Sem t y 5 w.c s.c
  u : Sem t y 5 w.u s.u
  y' : Sem t y 5 w.y s.y
  t' : Sem t y 5 w.t s.t
  l : Sem t y 5 w.l s.l

def shift (s : Vec W) : Vec W :=
  ⟨s.c * (2*s.l*(1+s.y)-s.c),s.u*s.u-2*s.t*s.y*s.l*s.l,s.y*s.y,s.t*s.t,s.l*s.l⟩

def form (s : Vec W) : W :=
    s.t*s.c*s.c+s.c*s.u*(1+s.t)-2*s.c*s.l*s.t*(1+s.y)-2*s.u*(s.l*(1+s.t*s.y)-s.u)

def next : ℕ → Vec W → W
  | 0, w => form w
  | j+1,w => let e := next j w; half (e*e-next j (shift w))

theorem Valid.shift_ok {w : Vec W} {s : Vec R} (h : Valid t y w s) :
    Valid t y (shift w) s.shift := by
  have hb : 5≤5 := le_rfl
  have h1 := sem_one t y 5
  have h2 := sem_two t y 5 hb
  exact ⟨sem_mul hb h.c (sem_sub hb (sem_mul hb (sem_mul hb h2 h.l)
      (sem_add hb h1 h.y')) h.c),
    sem_sub hb (sem_mul hb h.u h.u)
      (sem_mul hb (sem_mul hb (sem_mul hb (sem_mul hb h2 h.t') h.y') h.l) h.l),
    sem_mul hb h.y' h.y',sem_mul hb h.t' h.t',sem_mul hb h.l h.l⟩

theorem Valid.form_ok {w : Vec W} {s : Vec R} (h : Valid t y w s) :
    Sem t y 5 (form w) (E.ev s E.form) := by
  rw [E.ev_form]
  have hb : 5≤5 := le_rfl
  have h1 := sem_one t y 5
  have h2 := sem_two t y 5 hb
  exact sem_sub hb (sem_sub hb
    (sem_add hb (sem_mul hb (sem_mul hb h.t' h.c) h.c)
      (sem_mul hb (sem_mul hb h.c h.u) (sem_add hb h1 h.t')))
    (sem_mul hb (sem_mul hb (sem_mul hb (sem_mul hb h2 h.c) h.l) h.t')
      (sem_add hb h1 h.y')))
    (sem_mul hb (sem_mul hb h2 h.u) (sem_sub hb
      (sem_mul hb h.l (sem_add hb h1 (sem_mul hb h.t' h.y'))) h.u))

theorem Valid.next_ok [IsDomain R] [CharZero R] {w : Vec W} {s : Vec R}
    (h : Valid t y w s) (j : ℕ) (hj : j≤4) :
    Sem t y (5-j) (next j w) (E.ev s ((E.delta^[j]) E.form)) := by
  induction j generalizing w s with
  | zero => exact h.form_ok
  | succ j ih =>
    have hh := ih h (by omega)
    have hh' := ih h.shift_ok (by omega)
    have hd := sem_sub (by omega : 5-j≤5) (sem_mul (by omega) hh hh) hh'
    rw [← E.ev_delta,show 5-j=5-(j+1)+1 by omega] at hd
    rw [Function.iterate_succ_apply']
    exact hd.halve

end Fork358.Packed

namespace Fork358.Packed

def scatter : ℕ → ℕ → ℕ
  | 0, x => Nat.land x 1
  | k+1,x =>
    let n := Nat.shiftLeft 1 k
    Nat.lor (scatter k x)
      (Nat.shiftLeft (scatter k (Nat.shiftRight x n)) (Nat.mul 26 n))

def fill : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,x => Nat.lor (scatter 8 x) (Nat.shiftLeft (fill k (Nat.shiftRight x 256)) 10400)

def bits2 : ℕ := 0x40308d25cc081f3641ad000000000000000000000000000000000002ef4fcfe2a13975f5130551e44ae0300000000000000000000000000000000019bcac1f6cb0c99a8e536f76b02f799000000000000000000000000000000000a6e5f4e37124f677b1999f613c614c2000000000000000000000000000000006162a5316080ccf2ea898ae36c864eab000000000000000000000000000000007835cd1e2150aa21a1a408fc17558ae400000000000000000000000000000001cd284b594a8af5973b1034ef0734e21c00000000000000000000000000000003358253996531d8509ff810446d606fe30000000000000000000000000000000aa0b8a758527fbddb352fca112fbb4e3e00000000000000000000000000000001931747bdf1e5e7683a8a109df271f204000000000000000000000000000000207457b69b73e5b4d35b840ef8fad8a53500000000000000000000000000000026a6a8c7da2132eb500017da752e692862000000000000000000000000000000d637c34106e2c22035f6096ca0a93b30b4000000000000000000000000000000509372680603ed5ec76bdbf423d852426b00000000000000000000000000000380aef34bda521f31c55db132c05814c2870000000000000000000000000000062431dd9745e913b34af50b71f5fe9a47a20000000000000000000000000000069daf0695844acd731e4244b6c4e523a76c000000000000000000000000000006fdf1147fa6b96fd34528706305739f169000000000000000000000000000002ff2a1916e7cb646bf5957655e200a15564000000000000000000000000000006693e52e70113496d7a3c5274318e05fe8a00000000000000000000000000000e978b3161640b619c8824c61b4d1e38a07c00000000000000000000000000000bcbe5362a529156b608ca3730a9b5135dd0000000000000000000000000000001faa49c1f37f45c5675f69e78107f7f18f000000000000000000000000000001e51bb0d3a0a0a41c57af25750af4a163440000000000000000000000000000010100d7cc37b9b0c104092ed665c52f3c0c0000000000000000000000000000015010b1f7aea42b536dae67b21240cafe900000000000000000000000000000004d14fd6f316a8b0f6b04d73601ea4c57300000000000000000000000000000008eb26fe1c03382aac8a35d80629f5fe400000000000000000000000000000001099d8fc9d2e194fb2e60f9c672f1290c00000
def w2 : W := witness (fill 45 bits2)
def bits3 : ℕ := 0x7d000000000000000000000000000000000000000000000000000000000000001f300000000000000000000000000000000000000000000000000000000000000a50000000000000000000000000000000000000000000000000000000000000d1e00000000000000000000000000000000000000000000000000000000000009cf0000000000000000000000000000000000000000000000000000000000000a9400000000000000000000000000000000000000000000000000000000000003480000000000000000000000000000000000000380000000000000000000000b0b000000000000000000000000000000000000078000000000000000000000079e00000000000000000000000000000000000006800000000000000000000007e00000000000000000000000000000000000001c800000000000000000000008e50000000000000000000000000000000000005080000000000000000000000d32000000000000000000000000000000000000c100000000000000000000000e18000000000000000000000000000000000000d180000000000000000000000fdb00000000000000000000000000000000000058000000000000000000000006c7000000000000000000000000000000000001a8c28cdec4c66efd2685d94698b600000000000000000000000000000000000179e50a009a19d53dde562e5fa2700000000000000000000000000000000000012563df80d871ee26635a9fd92400000000000000000000000000000000000001df4c3b642eda1bd014e4e2e5fc0000000000000000000000000000000000000184d8d7a1472aa73311212c65c4000000000000000000000000000000000000016db48505f2b05a7b6d4d4a6dcc00
def w3 : W := witness (fill 45 bits3)
def bits4 : ℕ := 0x40000000000000000000000000000000000000000000000000000002ee8689ded0000000000000000000000000000000000000000000000000000019ebd04bfa300000000000000000000000000000000000000000000000000000172f7c7f0ab00000000000000000000000000000000000000000000000000000062119741b3
def w4 : W := witness (fill 45 bits4)
def bits5 : ℕ := 0x2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001760
def w5 : W := witness (fill 45 bits5)

def mainVec {A : Type} [OfNat A 1] [Add A] [Mul A] (t y : A) : Vec A :=
  let q := t*t*t+y
  ⟨(1+t)*q,t*q,y,t,t*(t*t+t+1)⟩

def smallVec {A : Type} [OfNat A 1] [Add A] [Mul A] (t y : A) : Vec A :=
  ⟨y*(1+t),y*t,1,t,t⟩

def sq {A : Type} [Mul A] (x : A) : A := x*x
def pow8 {A : Type} [Mul A] (x : A) : A := sq (sq (sq x))
def pow32 {A : Type} [Mul A] (x : A) : A := sq (sq (pow8 x))

def goal {A : Type} [OfNat A 1] [Add A] [Mul A] (t y : A) : A :=
  (pow8 t * sq (sq t)) * pow32 (1+t) * pow32 y * sq (1+y) * pow32 (t*t+t+1)

def tiny {A : Type} [OfNat A 1] [Add A] [Mul A] (t y : A) : A :=
  sq (sq t)*t * pow8 (y+1+t)

def check : Bool :=
  let t := enc 1
  let y := enc 400
  let s := mainVec t y
  zero (next 2 s * w2 + next 3 s * w3 + next 4 s * w4 - goal t y)

def checkSmall : Bool :=
  let t := enc 1
  let u := enc 400
  zero (next 2 (smallVec t u) - tiny t u - (t*t+t+1)*w5)

set_option maxHeartbeats 2000000 in
theorem small_ok : checkSmall=true := by decide +kernel


set_option maxHeartbeats 2000000 in
theorem check_ok : check=true := by decide +kernel


end Fork358.Packed

namespace Fork358.Packed
variable {R : Type} [CommRing R] {t y x : R} {b : ℕ} {w : W}

theorem Sem.sq_ok (h : Sem t y b w x) (hb : b≤5) :
    Sem t y b (sq w) (sq x) := sem_mul hb h h

theorem Sem.p8_ok (h : Sem t y b w x) (hb : b≤5) :
    Sem t y b (pow8 w) (pow8 x) := ((h.sq_ok hb).sq_ok hb).sq_ok hb

theorem Sem.p32_ok (h : Sem t y b w x) (hb : b≤5) :
    Sem t y b (pow32 w) (pow32 x) := ((h.p8_ok hb).sq_ok hb).sq_ok hb

theorem valid_main (t y : R) :
    Valid t y (mainVec (enc 1) (enc 400)) (mainVec t y) := by
  have T := sem_t t y 5
  have Y := sem_y t y 5
  have O := sem_one t y 5
  have h : 5≤5 := le_rfl
  have A := sem_add h (sem_mul h (sem_mul h T T) T) Y
  exact ⟨sem_mul h (sem_add h O T) A,sem_mul h T A,Y,T,
    sem_mul h T (sem_add h (sem_add h (sem_mul h T T) T) O)⟩

theorem valid_small (t y : R) :
    Valid t y (smallVec (enc 1) (enc 400)) (smallVec t y) := by
  have T := sem_t t y 5
  have Y := sem_y t y 5
  have O := sem_one t y 5
  have h : 5≤5 := le_rfl
  exact ⟨sem_mul h Y (sem_add h O T),sem_mul h Y T,O,T,T⟩

theorem sem_goal (t y : R) : Sem t y 1 (goal (enc 1) (enc 400)) (goal t y) := by
  have T := sem_t t y 1
  have Y := sem_y t y 1
  have O := sem_one t y 1
  have h : 1≤5 := by decide
  exact sem_mul h (sem_mul h (sem_mul h (sem_mul h
    (sem_mul h (T.p8_ok h) ((T.sq_ok h).sq_ok h)) ((sem_add h O T).p32_ok h))
    (Y.p32_ok h)) ((sem_add h O Y).sq_ok h))
    ((sem_add h (sem_add h (sem_mul h T T) T) O).p32_ok h)

theorem sem_tiny (t y : R) : Sem t y 1 (tiny (enc 1) (enc 400)) (tiny t y) := by
  have T := sem_t t y 1
  have Y := sem_y t y 1
  have O := sem_one t y 1
  have h : 1≤5 := by decide
  exact sem_mul h (sem_mul h ((T.sq_ok h).sq_ok h) T)
    ((sem_add h (sem_add h Y O) T).p8_ok h)

variable [IsDomain R] [CharZero R] {K : Type} [Field K] [CharP K 2]

theorem main_rel (φ : R →+* K) (t y : R)
    (h : ∀ i, φ (E.ev (mainVec t y) ((E.delta^[i]) E.form))=0) :
    φ (goal t y)=0 := by
  obtain ⟨a,ha⟩ := sem_witness t y (fill 45 bits2)
  obtain ⟨b,hb⟩ := sem_witness t y (fill 45 bits3)
  obtain ⟨c,hc⟩ := sem_witness t y (fill 45 bits4)
  have L := valid_main t y
  have k : 1≤5 := by decide
  have r2 := sem_mul k ((L.next_ok 2 (by decide)).weaken (by decide)) ha
  have r3 := sem_mul k ((L.next_ok 3 (by decide)).weaken (by decide)) hb
  have r4 := sem_mul k ((L.next_ok 4 (by decide)).weaken (by decide)) hc
  have q := sem_sub k (sem_add k (sem_add k r2 r3) r4) (sem_goal t y)
  have z := q.vanish φ check_ok
  simpa only [map_sub,map_add,map_mul,h,zero_mul,zero_add,zero_sub,neg_eq_zero] using z

theorem small_rel (φ : R →+* K) (t u : R)
    (h : φ (E.ev (smallVec t u) ((E.delta^[2]) E.form))=0)
    (ht : φ (t*t+t+1) = 0) : φ (tiny t u)=0 := by
  obtain ⟨p,hp⟩ := sem_witness t u (fill 45 bits5)
  have k : 1≤5 := by decide
  have T := sem_t t u 1
  have q := sem_sub k (sem_sub k (((valid_small t u).next_ok 2 (by decide)).weaken (by decide))
      (sem_tiny t u))
    (sem_mul k (sem_add k (sem_add k (sem_mul k T T) T) (sem_one t u 1)) hp)
  have z := q.vanish φ small_ok
  rw [map_sub,map_sub,map_mul,h,ht,zero_mul,sub_zero,zero_sub,neg_eq_zero] at z
  exact z

end Fork358.Packed

namespace Fork358
open Packed
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]
variable {K : Type} [Field K] [CharP K 2]

set_option maxHeartbeats 1600000 in
theorem ev_linear (φ : R →+* K) (u y t : R) :
    φ (E.ev ⟨(1+t)*u,t*u,y,t,t⟩ (E.delta E.form)) =
      φ t ^ 3 * φ u ^ 2 * (φ t * φ y + φ u + 1) *
       (φ t ^ 3 + (φ t * φ t + φ t + 1) * φ u + φ y) := by
  let s : Vec R := ⟨(1+t)*u,t*u,y,t,t⟩
  let q := -t^7*u^2*y + t^7*u*y^2 + t^7*u*y - t^7*y^3 + t^6*u^4 - 4*t^6*u^3*y - 2*t^6*u^3 + 3*t^6*u^2*y^2 + t^6*u^2*y - t^6*u^2 + t^6*u*y^3 + 2*t^6*u*y^2 + 2*t^6*u*y + t^6*u - 2*t^6*y^2 + 5*t^5*u^4 - 12*t^5*u^3*y - 8*t^5*u^3 + t^5*u^2*y^2 + 7*t^5*u^2*y + t^5*u^2 + t^5*u*y^3 + 2*t^5*u*y^2 + 2*t^5*u*y + t^5*u - t^5*y + 9*t^4*u^4 - 8*t^4*u^3*y - 12*t^4*u^3 - t^4*u^2*y^2 + t^4*u^2*y + 3*t^4*u^2 + t^4*u*y^2 + t^4*u*y + 5*t^3*u^4 - 2*t^3*u^3*y - 4*t^3*u^3 - t^3*u^2*y + t^2*u^4
  have e : E.ev s (E.delta E.form) =
      t^3*u^2*(t*y+u+1)*(t^3+(t*t+t+1)*u+y)+2*q := by
    apply mul_left_cancel₀ (show (2:R)≠0 by simp)
    rw [E.ev_delta,E.ev_form,E.ev_form]
    dsimp only [s,Vec.shift,q]
    ring
  change φ (E.ev s (E.delta E.form)) = _
  have h₂ : (2:K)=0 := by simpa using (CharP.cast_eq_zero K 2)
  rw [e]
  simp only [map_mul,map_pow,map_add,map_one,map_ofNat,h₂,zero_mul,add_zero]

theorem noFork (φ : R →+* K) (c u y t : R)
    (hc : φ c ≠ 0) (hu : φ u ≠ 0) (hy : φ y ≠ 0) (ht : φ t ≠ 0)
    (hr : 1+φ t*φ y-φ u ≠ 0)
    (h : ∀ k : ℕ, let (C,U,Y,T) := (dub^[k]) (c,u,y,t);
          T*C^2+C*U*(1+T)-2*C*T*(1+Y)-2*U*(1+T*Y-U)=0) : False := by
  have h₂ : (2:K)=0 := by simpa using (CharP.cast_eq_zero K 2)
  have dbl (a : K) : a+a=0 := by rw [←two_mul,h₂,zero_mul]
  have nneg (a : K) : -a=a := neg_eq_of_add_eq_zero_left (dbl a)
  have eqzero {a b : K} (hh : a+b=0) : a=b := by
    calc
      a = -b := eq_neg_of_add_eq_zero_left hh
      _ = b := nneg b
  have h0 : t*c^2+c*u*(1+t)-2*c*t*(1+y)-2*u*(1+t*y-u)=0 := h 0
  have h0' := congrArg φ h0
  simp only [map_mul,map_pow,map_add,map_sub,map_one,map_ofNat,map_zero,
    h₂,zero_mul,sub_zero] at h0'
  have he : φ t * φ c = (1+φ t)*φ u := by
    apply eqzero
    apply mul_left_cancel₀ hc
    rw [mul_zero]
    rw [← h0']
    ring
  have hp : 1+φ t ≠ 0 := by
    intro hb
    apply mul_ne_zero ht hc
    rw [he,hb,zero_mul]
  have ha : φ t * φ y + φ u + 1 ≠ 0 := by
    rw [show φ t * φ y + φ u + 1=1+φ t*φ y-φ u by
      rw [sub_eq_add_neg,nneg];ring]
    exact hr
  have reduce (s : Vec R) (l : R) (m : s.map φ = (Vec.scale (c,u,y,t) l).map φ) (j : ℕ) :
      φ (E.ev s ((E.delta^[j]) E.form)) = 0 := by
    rw [E.ev_map,m,← E.ev_map]
    exact (congrArg φ (E.vanish h j 0 l)).trans (map_zero φ)
  have hlin := reduce ⟨(1+t)*u,t*u,y,t,t⟩ t (by
    dsimp only [Vec.map,Vec.scale]
    simp only [map_mul,map_add,map_one,he]) 1
  change φ (E.ev _ (E.delta E.form))=0 at hlin
  rw [ev_linear] at hlin
  have hlin' := (mul_eq_zero.mp hlin).resolve_left
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 ht) (pow_ne_zero 2 hu)) ha)
  have eq : (φ t*φ t+φ t+1)*φ u=φ t^3+φ y := by
    apply eqzero
    rw [show (φ t*φ t+φ t+1)*φ u+(φ t^3+φ y) = φ t^3+(φ t * φ t + φ t + 1)*φ u+φ y by ring]
    exact hlin'
  have hl : φ t*φ t+φ t+1 ≠ 0 := by
    intro hh
    have h3 : φ t ^ 3 = 1 := by
      calc
        _ = (φ t-1)*(φ t*φ t+φ t+1)+1 := by ring
        _ = 1 := by rw [hh,mul_zero,zero_add]
    rw [hh,zero_mul,h3] at eq
    have hy1 := (eqzero eq.symm).symm
    have m : (smallVec t u).map φ=(Vec.scale (c,u,y,t) t).map φ := by
      dsimp only [smallVec,Vec.map,Vec.scale]
      simp only [map_mul,map_add,map_one,hy1,he]
      rw [mul_comm (φ u) (1+φ t),mul_comm (φ u) (φ t)]
    have H := small_rel φ t u (reduce _ _ m 2) (by
      simpa only [map_mul,map_add,map_one] using hh)
    have ha' : φ u+1+φ t≠0 := by
      rw [hy1,mul_one] at ha
      rw [show φ u+1+φ t=φ t+φ u+1 by ring]
      exact ha
    unfold tiny pow8 Packed.sq at H
    simp only [map_mul,map_add,map_one] at H
    simp only [mul_eq_zero,ht,ha',or_self] at H
  have hy' : 1+φ y≠0 := by
    intro hh
    have hy1 := (eqzero hh).symm
    rw [hy1] at eq ha
    have h1 : φ u=1+φ t := by
      apply mul_left_cancel₀ hl
      rw [eq]
      calc
        _ = (φ t*φ t+φ t+1)*(1+φ t)-2*φ t^2-2*φ t := by ring
        _ = _ := by rw [h₂,zero_mul,zero_mul,sub_zero,sub_zero]
    apply ha
    rw [h1,mul_one,show φ t+(1+φ t)+1=(φ t+φ t)+(1+1) by ring,dbl,dbl,add_zero]
  let l := t*(t*t+t+1)
  have m : (mainVec t y).map φ=(Vec.scale (c,u,y,t) l).map φ := by
    dsimp only [mainVec,Vec.map,Vec.scale,l]
    simp only [map_mul,map_add,map_one]
    have e1 : (1+φ t)*(φ t^3+φ y) = φ t*(φ t*φ t+φ t+1)*φ c := by
      rw [← eq,show (1+φ t)*((φ t*φ t+φ t+1)*φ u)=
          (φ t*φ t+φ t+1)*((1+φ t)*φ u) by ring,← he]
      ring
    have e2 : φ t*(φ t^3+φ y)=φ t*(φ t*φ t+φ t+1)*φ u := by rw [← eq,mul_assoc]
    rw [show φ t*φ t*φ t=φ t^3 by ring,e1,e2]
  have hh := main_rel φ t y (reduce _ _ m)
  unfold goal pow32 pow8 Packed.sq at hh
  simp only [map_mul,map_add,map_one] at hh
  simp only [mul_eq_zero,ht,hp,hy,hy',hl,or_self] at hh

end Fork358

namespace Fork358

open Polynomial

theorem sendRoot {n : ℕ} (hn : 0<n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {S : Type} [CommRing S] [IsDomain S] (η : S) (hη : IsPrimitiveRoot η n) :
    ∃ ψ : (Algebra.adjoin ℤ ({ζ} : Set ℂ)) →+* S,
      ψ ⟨ζ,Algebra.self_mem_adjoin_singleton ℤ ζ⟩ = η := by
  have h : (minpoly ℤ ζ).eval₂ (Int.castRingHom S) η=0 := by
    rw [←cyclotomic_eq_minpoly hζ hn,eval₂_eq_eval_map,map_cyclotomic]
    exact hη.isRoot_cyclotomic hn
  let e := minpoly.equivAdjoin (hζ.isIntegral hn)
  let r := AdjoinRoot.root (minpoly ℤ ζ)
  have he : e r = ⟨ζ,Algebra.self_mem_adjoin_singleton ℤ ζ⟩ := by
    apply Subtype.ext
    exact AdjoinRoot.Minpoly.coe_toAdjoin_mk_X
  refine ⟨(AdjoinRoot.lift _ η h).comp e.symm.toRingEquiv.toRingHom,?_⟩
  rw [← he]
  change (AdjoinRoot.lift _ η h) (e.symm (e r))=η
  rw [e.symm_apply_apply]
  exact AdjoinRoot.lift_root h

theorem residue {n : ℕ} (hn : Odd n) :
    ∃ ρ : AlgebraicClosure (ZMod 2), IsPrimitiveRoot ρ n := by
  have hi : ¬ 2 ∣ n := by
    rw [←even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hn
  let _ : NeZero (n : ZMod 2) := NeZero.of_not_dvd (ZMod 2) hi
  exact HasEnoughRootsOfUnity.exists_primitiveRoot _ _

end Fork358

/-!
Shared-endpoint incidence for the registered A358783 reduction by @nixhound.
The perpendicular/projection, circumcenter and edge-orientation steps below
are adapted from @bdharris26, open-math-agents PR #206840 (Apache-2.0);
the projection observation is credited there to @nixhound. We only exclude
stars, rotate the fork directly in ℂ, and clear the new incidence equation.
The geometry itself uses no cyclotomic-divisibility or Galois-orbit reduction.
-/

namespace Fork358
open OMA.S_oeis_a358783 OMA.R_oeis_a358783_R1
open scoped ComplexConjugate

private theorem incidence {B C D E z : ℂ}
    (hB : B*conj B=1) (hC : C*conj C=1)
    (hD : D*conj D=1) (hE : E*conj E=1)
    (hz : 2*z=1+B+C-B*C)
    (h : (D-z)*conj (E-z)+(E-z)*conj (D-z)=0) :
    let c := (1-B)*(1-C)
    let u := D+E
    let y := B*C
    let t := D*E/y
    t*c^2+c*u*(1+t)-2*c*t*(1+y)-2*u*(1+t*y-u) = 0 := by
  intro c u y t
  have hc : c=2-2*z := by unfold c; linear_combination hz
  have hy : y ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul_eq_one hB) (left_ne_zero_of_mul_eq_one hC)
  have hc' : y*conj c=c := by
    unfold y c
    simp only [map_mul,map_sub,map_one]
    rw [show B*C*((1-conj B)*(1-conj C))=(B-B*conj B)*(C-C*conj C) by ring,hB,hC]
    ring
  have hty : t*y=D*E := div_mul_cancel₀ _ hy
  have htc : t*c=2*(D*E)-2*(D*E)*conj z := by
    calc
      _ = t*(y*conj c) := congrArg (fun q => t*q) hc'.symm
      _ = _ := by rw [←mul_assoc,hty,hc,map_sub,map_mul,map_ofNat]; ring
  rw [map_sub,map_sub] at h
  calc
    _ = (t*c)*(c+u-2)-2*c*(t*y)+c*u-2*u*(1+t*y-u) := by ring
    _ = 0 := by
      rw [htc,hty,hc]
      unfold u
      linear_combination 2*D*E*h-2*D*(D-z)*hE-2*E*(E-z)*hD

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem geometry (obstruction : ∀ (n : ℕ), Odd n → ∀ B C D E : ℂ,
    B^n=1 → C^n=1 → D^n=1 → E^n=1 → B≠1 → C≠1 → D≠1 → E≠1 → D≠E →
    let c := (1-B)*(1-C)
    let u := D+E
    let y := B*C
    let t := D*E/y
    t*c^2+c*u*(1+t)-2*c*t*(1+y)-2*u*(1+t*y-u) ≠ 0) :
    OMA.R_oeis_a358783_R1.H2 := by
  classical
  let Perp (u v : ℂ) : Prop := u * conj v + v * conj u = 0

  have perp_symm {u v : ℂ} (h : Perp u v) : Perp v u := by
    dsimp only [Perp] at *
    rw [add_comm]
    exact h

  have perp_sub {u v w : ℂ} (h : Perp u v) (h' : Perp u w) :
      Perp u (v-w) := by
    dsimp only [Perp] at *
    rw [map_sub]
    linear_combination h-h'

  have conj_unit_diff {a b : ℂ}
      (ha : a * conj a = 1) (hb : b * conj b = 1) :
      a*b*conj (a-b) = -(a-b) := by
    rw [map_sub]
    linear_combination b * ha - a * hb

  let RightAt (z a b : ℂ) := Perp (a-z) (b-z)

  have projection_formula {z a b c : ℂ} (haz : a ≠ z) (hbc : b ≠ c)
      (hb : b * conj b = 1) (hc : c * conj c = 1)
      (h1 : RightAt z a b) (h2 : RightAt z a c) :
      2*z = a+b+c-b*c*conj a := by
    have hp : Perp (a-z) (b-c) := by
      simpa only [sub_sub_sub_cancel_right] using perp_sub h1 h2
    dsimp only [Perp] at hp
    have delta := conj_unit_diff hb hc
    have htt : (b-c)*(b*c*conj (a-z) - (a-z)) = 0 := by
      linear_combination b*c*hp - (a-z)*delta
    have ht := (mul_eq_zero.mp htt).resolve_left (sub_ne_zero.mpr hbc)
    have hcon : b*c*conj (a-z) = a-z := sub_eq_zero.mp ht
    change (a-z)*conj (b-z) + (b-z)*conj (a-z) = 0 at h1
    have huu : (a-z)*(b*c*conj (b-z) + b-z) = 0 := by
      linear_combination b*c*h1 - (b-z)*hcon
    have hu := (mul_eq_zero.mp huu).resolve_left (sub_ne_zero.mpr haz)
    rw [map_sub] at hcon hu
    linear_combination hcon - hu + c*hb

  let Equation (s z : ℂ) : Prop :=
    (s.re-z.re)^2 + (s.im-z.im)^2 + z.re^2 + z.im^2 = 2

  have right_of_equation {n i j : ℕ} {z : ℂ}
      (h : Equation (vertex n i + vertex n j) z) :
      RightAt z (vertex n i) (vertex n j) := by
    have hi := vunit n i
    have hj := vunit n j
    dsimp only [Equation] at h
    simp only [Complex.add_re, Complex.add_im, Complex.normSq_apply] at hi hj h
    dsimp only [RightAt, Perp]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im, Complex.zero_re]
      nlinarith only [h, hi, hj]
    · simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im, Complex.zero_im]
      ring

  have other_equations (a b c : ℂ)
      (hd : 2*((b.re-a.re)*(c.im-a.im)-(b.im-a.im)*(c.re-a.re)) ≠ 0) :
      let u := b-a
      let v := c-a
      let h := Complex.normSq b-Complex.normSq a
      let k := Complex.normSq c-Complex.normSq a
      let D := 2*(u.re*v.im-u.im*v.re)
      let X := h*v.im-k*u.im
      let Y := u.re*k-v.re*h
      let z : ℂ := ⟨X/D,Y/D⟩
      Equation a z → Equation b z ∧ Equation c z := by
    dsimp only [Complex.sub_re, Complex.sub_im, Complex.normSq_apply, Equation]
    intro h
    let D := 2*((b.re-a.re)*(c.im-a.im)-(b.im-a.im)*(c.re-a.re))
    let X := (b.re*b.re+b.im*b.im-(a.re*a.re+a.im*a.im))*(c.im-a.im) -
      (c.re*c.re+c.im*c.im-(a.re*a.re+a.im*a.im))*(b.im-a.im)
    let Y := (b.re-a.re)*(c.re*c.re+c.im*c.im-(a.re*a.re+a.im*a.im)) -
      (c.re-a.re)*(b.re*b.re+b.im*b.im-(a.re*a.re+a.im*a.im))
    change (a.re-X/D)^2 + (a.im-Y/D)^2 + (X/D)^2 + (Y/D)^2 = 2 at h
    have l1 : 2*((b.re-a.re)*(X/D)+(b.im-a.im)*(Y/D)) =
        b.re*b.re+b.im*b.im-(a.re*a.re+a.im*a.im) := by
      field_simp [show D ≠ 0 from hd]
      dsimp only [X,Y,D]
      ring
    have l2 : 2*((c.re-a.re)*(X/D)+(c.im-a.im)*(Y/D)) =
        c.re*c.re+c.im*c.im-(a.re*a.re+a.im*a.im) := by
      field_simp [show D ≠ 0 from hd]
      dsimp only [X,Y,D]
      ring
    change ((b.re-X/D)^2 + (b.im-Y/D)^2 + (X/D)^2 + (Y/D)^2 = 2) ∧
       ((c.re-X/D)^2 + (c.im-Y/D)^2 + (X/D)^2 + (Y/D)^2 = 2)
    constructor
    · linear_combination h - l1
    · linear_combination h - l2

  let SameEdge {α : Type} (a b c d : α) : Prop :=
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

  let Touch {α : Type} (a b c d : α) : Prop :=
    a=c ∨ a=d ∨ b=c ∨ b=d

  /- Orient and permute three distinct unordered edges so a shared endpoint comes first. -/
  have fork_cases {α : Type} {P : α → α → Prop}
      (sym : ∀ {a b}, P a b → P b a)
      (forbid : ∀ a b c d e, a ≠ b → a ≠ c → b ≠ c → d ≠ e →
        ¬ SameEdge a b d e → ¬ SameEdge a c d e → P a b → P a c → P d e → False)
      {a b c d e f : α} (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
      (d12 : ¬ SameEdge a b c d) (d13 : ¬ SameEdge a b e f) (d23 : ¬ SameEdge c d e f)
      (p1 : P a b) (p2 : P c d) (p3 : P e f) (rep : ¬ [a,b,c,d,e,f].Nodup) : False := by
    classical
    have run {a b c d e f : α} (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
        (d12 : ¬ SameEdge a b c d) (d13 : ¬ SameEdge a b e f) (d23 : ¬ SameEdge c d e f)
        (p1 : P a b) (p2 : P c d) (p3 : P e f) (same : Touch a b c d) : False := by
      rcases same with h|h|h|h
      · subst c
        apply forbid a b d e f <;> first | assumption | (dsimp only [SameEdge] at *; grind)
      · subst d
        apply forbid a b c e f <;> first | assumption | exact sym p2 | (dsimp only [SameEdge] at *; grind)
      · subst c
        apply forbid b a d e f <;> first | assumption | exact sym p1 | (dsimp only [SameEdge] at *; grind)
      · subst d
        apply forbid b a c e f <;> first | assumption | exact sym p1 | exact sym p2 | (dsimp only [SameEdge] at *; grind)
    have same : Touch a b c d ∨ Touch a b e f ∨ Touch c d e f := by
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false,
        List.nodup_nil, and_true] at rep
      (dsimp only [Touch] at *; grind)
    rcases same with h|h|h
    · exact run hab hcd hef d12 d13 d23 p1 p2 p3 h
    · exact run hab hef hcd d13 d12 (by (dsimp only [SameEdge] at *; grind)) p1 p3 p2 h
    · exact run hcd hef hab d23 (by (dsimp only [SameEdge] at *; grind)) (by (dsimp only [SameEdge] at *; grind)) p2 p3 p1 h

  have vertex_root {n : ℕ} (hn : 0<n) (i : ℕ) : (vertex n i)^n=1 := by
    rw [vertex_pow, ← pow_mul, Nat.mul_comm, pow_mul,
      (Complex.isPrimitiveRoot_exp n hn.ne').pow_eq_one, one_pow]

  have vertex_unit (n i : ℕ) : vertex n i * conj (vertex n i) = 1 := by
    rw [Complex.mul_conj, vunit]
    norm_num

  have vertex_ne {n i j : ℕ} (hi : i<n) (hj : j<n) (hij : i≠j) :
      vertex n i ≠ vertex n j := by
    intro he
    apply hij
    apply (Complex.isPrimitiveRoot_exp n (by omega)).pow_inj hi hj
    simpa only [vertex_pow] using he

  have rotate_right (r : ℂ) {z a b : ℂ} (h : RightAt z a b) :
      RightAt (r*z) (r*a) (r*b) := by
    dsimp only [RightAt, Perp] at *
    simp only [← mul_sub, map_mul]
    linear_combination r * conj r * h

  intro n hn hn' p q r hp hp' hq hq' hr hr' hpq hpr hqr rep
  let s (e : ℕ × ℕ) := vertex n e.1 + vertex n e.2
  let a := s p
  let b := s q
  let c := s r
  let u := b-a
  let v := c-a
  let h := Complex.normSq b-Complex.normSq a
  let k := Complex.normSq c-Complex.normSq a
  let D := 2*(u.re*v.im-u.im*v.re)
  let X := h*v.im-k*u.im
  let Y := u.re*k-v.re*h
  let z : ℂ := ⟨X/D,Y/D⟩
  change D ≠ 0 → OnCircle n p.1 p.2 z → ∃ j<n, z=vertex n j
  intro hd hcircle
  by_contra! off
  have away (i : ℕ) (hi : i<n) : vertex n i ≠ z := (off i hi).symm
  have ea : Equation a z := circle_eq hcircle
  obtain ⟨eb,ec⟩ := other_equations a b c hd ea
  let E (i j : ℕ) := i<n ∧ j<n ∧ RightAt z (vertex n i) (vertex n j)
  have sym {i j} (he : E i j) : E j i := ⟨he.2.1, he.1, perp_symm he.2.2⟩
  have forbid : ∀ i j k l m : ℕ, i ≠ j → i ≠ k → j ≠ k → l ≠ m →
      ¬ SameEdge i j l m → ¬ SameEdge i k l m → E i j → E i k → E l m → False := by
    intro i j k l m ij ik jk lm d1 d2 e1 e2 e3
    obtain ⟨hi,hj,t1⟩ := e1
    obtain ⟨_,hk,t2⟩ := e2
    obtain ⟨hl,hm,t3⟩ := e3
    have wa := projection_formula (away i hi) (vertex_ne hj hk jk)
      (vertex_unit n j) (vertex_unit n k) t1 t2
    have star {x : ℕ} (hx : x<n) (jx : j≠x) (kx : k≠x)
        (tx : RightAt z (vertex n i) (vertex n x)) : False := by
      have wx := projection_formula (away i hi) (vertex_ne hj hx jx)
        (vertex_unit n j) (vertex_unit n x) t1 tx
      have he : (vertex n i-vertex n j)*(vertex n k-vertex n x)=0 := by
        linear_combination vertex n i*(wx-wa)+vertex n j*(vertex n k-vertex n x)*vertex_unit n i
      exact mul_ne_zero (sub_ne_zero.mpr (vertex_ne hi hj ij))
        (sub_ne_zero.mpr (vertex_ne hk hx kx)) he
    have il : i ≠ l := by
      rintro rfl
      exact star hm (fun h => d1 (Or.inl ⟨rfl,h⟩)) (fun h => d2 (Or.inl ⟨rfl,h⟩)) t3
    have im : i ≠ m := by
      rintro rfl
      exact star hl (fun h => d1 (Or.inr ⟨rfl,h⟩)) (fun h => d2 (Or.inr ⟨rfl,h⟩)) (perp_symm t3)
    let ρ := conj (vertex n i)
    let V (x : ℕ) := ρ*vertex n x
    have ρu : ρ*conj ρ=1 := by
      unfold ρ
      rw [starRingEnd_self_apply,mul_comm]
      exact vertex_unit n i
    have ρ0 : ρ≠0 := left_ne_zero_of_mul_eq_one ρu
    have vi : V i=1 := by unfold V ρ; rw [mul_comm]; exact vertex_unit n i
    have vinj {x y : ℕ} (hx : x<n) (hy : y<n) (xy : x≠y) : V x≠V y :=
      fun h => vertex_ne hx hy xy (mul_left_cancel₀ ρ0 h)
    have vne {x : ℕ} (hx : x<n) (ix : i≠x) : V x≠1 := by
      rw [← vi]; exact vinj hx hi ix.symm
    have vu (x : ℕ) : V x*conj (V x)=1 := by
      unfold V
      rw [map_mul,mul_mul_mul_comm,ρu,vertex_unit,one_mul]
    have vn (x : ℕ) : V x^n=1 := by
      have h : 0<n := by omega
      unfold V ρ
      rw [mul_pow,←map_pow,vertex_root h,vertex_root h,map_one,one_mul]
    have eq : 2*(ρ*z)=1+V j+V k-V j*V k := by
      unfold V ρ
      linear_combination conj (vertex n i)*wa+vertex_unit n i
    apply obstruction n hn (V j) (V k) (V l) (V m) (vn _) (vn _) (vn _) (vn _)
      (vne hj ij) (vne hk ik) (vne hl il) (vne hm im) (vinj hl hm lm)
    exact incidence (vu j) (vu k) (vu l) (vu m) eq (rotate_right ρ t3)
  have different {p q : ℕ × ℕ} (hp : p.1<p.2) (hq : q.1<q.2) (hne : p≠q) :
      ¬ SameEdge p.1 p.2 q.1 q.2 := by
    rintro (h|h)
    · exact hne (Prod.ext h.1 h.2)
    · omega
  exact fork_cases sym forbid hp.ne hq.ne hr.ne (different hp hq hpq)
    (different hp hr hpr) (different hq hr hqr)
    ⟨hp.trans hp',hp',right_of_equation ea⟩
    ⟨hq.trans hq',hq',right_of_equation eb⟩
    ⟨hr.trans hr',hr',right_of_equation ec⟩ rep

end Fork358

namespace Fork358

variable {R : Type} [CommRing R]

def form4 (x:R×R×R×R) : R :=
  let (C,U,Y,T) := x
  T*C^2+C*U*(1+T)-2*C*T*(1+Y)-2*U*(1+T*Y-U)

def act (σ : R →+* R) (x:R×R×R×R) : R×R×R×R :=
  (σ x.1,σ x.2.1,σ x.2.2.1,σ x.2.2.2)

theorem all_dub (σ : R →+* R) (x : R×R×R×R)
    (hx : dub x=act σ x) (h0 : form4 x=0) :
    ∀ k : ℕ, form4 ((dub^[k]) x) = 0 := by
  have commute (q : R×R×R×R) : dub (act σ q) = act σ (dub q) := by
    rcases q with ⟨a,b,d,e⟩
    simp only [dub,act,map_mul,map_sub,map_add,map_one,map_ofNat]
  have F (q : R×R×R×R) : form4 (act σ q)=σ (form4 q) := by
    rcases q with ⟨a,b,d,e⟩
    simp only [form4,act,map_mul,map_sub,map_add,map_one,map_ofNat,map_pow]
  have m : ∀ j : ℕ, dub ((dub^[j]) x) = act σ ((dub^[j]) x) := by
    intro j
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (congrArg dub ih).trans (commute _)
  intro k
  induction k with
  | zero => exact h0
  | succ k ih => rw [Function.iterate_succ_apply',m,F,ih,map_zero]

theorem obstruction : ∀ (n : ℕ), Odd n → ∀ B C D E : ℂ,
    B^n=1 → C^n=1 → D^n=1 → E^n=1 → B≠1 → C≠1 → D≠1 → E≠1 → D≠E →
    let c := (1-B)*(1-C)
    let u := D+E
    let y := B*C
    let t := D*E/y
    t*c^2+c*u*(1+t)-2*c*t*(1+y)-2*u*(1+t*y-u) ≠ 0 := by
  intro n hn B C D E hBn hCn hDn hEn hB hC hD hE hDE
  dsimp only
  intro h0
  have hn0 : n≠0 := by obtain ⟨k,hk⟩ := hn; omega
  let _ : NeZero n := ⟨hn0⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  let A := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  let w : A := ⟨ζ,Algebra.self_mem_adjoin_singleton ℤ ζ⟩
  let ι : A →+* ℂ := A.val.toRingHom
  have iw : ι w=ζ := rfl
  have inj : Function.Injective ι := fun _ _ h => Subtype.ext h
  have hw : IsPrimitiveRoot w n :=
    IsPrimitiveRoot.of_map_of_injective (f:=ι) (show IsPrimitiveRoot (ι w) n from hζ) inj
  obtain ⟨σ,hσ⟩ := sendRoot (Nat.pos_of_ne_zero hn0) hζ (w^2)
    (hw.pow_of_coprime 2 (Nat.coprime_two_left.mpr hn))
  obtain ⟨ρ,hρ⟩ := residue hn
  obtain ⟨φ,hφ⟩ := sendRoot (Nat.pos_of_ne_zero hn0) hζ ρ hρ
  change σ w = w^2 at hσ
  change φ w = ρ at hφ
  have htn : (D*E/(B*C))^n=1 := by rw [div_pow,mul_pow,mul_pow,hBn,hCn,hDn,hEn];norm_num
  obtain ⟨i,_,ei⟩ := hζ.eq_pow_of_pow_eq_one hBn
  obtain ⟨j,_,ej⟩ := hζ.eq_pow_of_pow_eq_one hCn
  obtain ⟨k,hk,ek⟩ := hζ.eq_pow_of_pow_eq_one hDn
  obtain ⟨l,hl,el⟩ := hζ.eq_pow_of_pow_eq_one hEn
  obtain ⟨m,_,em⟩ := hζ.eq_pow_of_pow_eq_one htn
  let b := w^i
  let c := w^j
  let d := w^k
  let e := w^l
  let t := w^m
  have ib : ι b=B := by unfold b; rw [map_pow,iw,ei]
  have ic : ι c=C := by unfold c; rw [map_pow,iw,ej]
  have idd : ι d=D := by unfold d; rw [map_pow,iw,ek]
  have ie : ι e=E := by unfold e; rw [map_pow,iw,el]
  have it : ι t=D*E/(B*C) := by unfold t; rw [map_pow,iw,em]
  have nz : B*C ≠ 0 := by
    rw [←ei,←ej]
    exact mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hn0)) (pow_ne_zero _ (hζ.ne_zero hn0))
  have ht : t*(b*c)=d*e := by
    apply inj
    rw [map_mul,map_mul,map_mul,it,ib,ic,idd,ie,div_mul_cancel₀ _ nz]
  have hs (a : ℕ) : σ (w^a)=(w^a)^2 := by
    rw [map_pow,hσ,←pow_mul,←pow_mul,Nat.mul_comm]
  have hdub : dub ((1-b)*(1-c),d+e,b*c,t) = act σ ((1-b)*(1-c),d+e,b*c,t) := by
    dsimp only [dub,act]
    simp only [map_add,map_mul,map_one,map_sub]
    rw [show σ b=b^2 from hs _,show σ c=c^2 from hs _,show σ d=d^2 from hs _,
        show σ e=e^2 from hs _,show σ t=t^2 from hs _,mul_assoc 2 t (b*c),ht]
    simp only [Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring,by ring⟩
  have hform : form4 ((1-b)*(1-c),d+e,b*c,t)=0 := by
    apply inj
    dsimp only [form4]
    simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_one,map_zero,ib,ic,idd,ie,it]
    exact h0
  have notOne (a : ℕ) (h : ζ^a ≠ 1) : φ (w^a) ≠ 1 := by
    rw [map_pow,hφ,ne_eq,hρ.pow_eq_one_iff_dvd]
    exact fun q => h ((hζ.pow_eq_one_iff_dvd a).mpr q)
  have hnz (a : ℕ) : φ (w^a) ≠ 0 := by
    rw [map_pow,hφ]
    exact pow_ne_zero _ (hρ.ne_zero hn0)
  have bd : φ d ≠ φ e := by
    intro hh
    change φ (w^k) = φ (w^l) at hh
    rw [map_pow,map_pow,hφ] at hh
    exact hDE (ek.symm.trans ((congrArg (fun p : ℕ => ζ^p) (hρ.pow_inj hk hl hh)).trans el))
  have sumne : φ (d+e) ≠ 0 := by
    rw [map_add]
    intro hh
    apply bd
    rw [eq_neg_of_add_eq_zero_left hh]
    have h₂ : (2:AlgebraicClosure (ZMod 2))=0 := by
      simpa using CharP.cast_eq_zero (AlgebraicClosure (ZMod 2)) 2
    exact neg_eq_of_add_eq_zero_left (by rw [←two_mul,h₂,zero_mul])
  have hr : 1+φ t*φ (b*c)-φ (d+e)≠0 := by
    rw [←map_mul,ht,map_mul,map_add,
      show 1+φ d*φ e-(φ d+φ e)=(1-φ d)*(1-φ e) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr (notOne k (by rw [ek]; exact hD)).symm)
      (sub_ne_zero.mpr (notOne l (by rw [el]; exact hE)).symm)
  have hc : φ ((1-b)*(1-c)) ≠ 0 := by
    rw [map_mul,map_sub,map_sub,map_one]
    exact mul_ne_zero (sub_ne_zero.mpr (notOne i (by rw [ei]; exact hB)).symm)
      (sub_ne_zero.mpr (notOne j (by rw [ej]; exact hC)).symm)
  have hy : φ (b*c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hnz i) (hnz j)
  exact noFork φ _ _ _ _ hc sumne hy (hnz m) hr (all_dub σ _ hdub hform)

end Fork358

theorem OMA.solution : OMA.R_oeis_a358783_R1.H2 :=
  Fork358.geometry Fork358.obstruction
