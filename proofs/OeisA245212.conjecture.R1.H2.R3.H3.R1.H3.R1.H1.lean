import OMAReductions.R_OeisA245212_conjecture_R1_H2_R3_H3_R1_H3_R1

/-!
Effective variable-rank bounds by three levels of precision.

For a prime block (p,c−1), normalize its two sums by c·p^(c−1).
Keep either the exact pair, the formal pair with the exponentially
small p^(1−c) terms suppressed, or the pair (1,1/c). Comparing two
products costs at most a geometric factor in the number of indices.
A nonzero rational gap pays for activating one more coordinate (cubic
denominator loss) or for fixing one more exponent (quadratic loss).

The centered residual controls the 2-adic parameter, so the bound has
no hidden dependence on a chosen dyadic scale. If a leading state has
zero residual, its exceptional index is isolated by divisibility and
product estimates. Freeze the index first, then replace its channel
by p/(p−1) to bound the distinguished exponent itself.
-/


namespace OddRank

/-- A rational with a nonzero numerator at denominator D cannot
    lie inside a smaller interval than 1/D. -/
theorem integral_gap {D x K : ℕ} {q : ℚ} {z : ℤ}
    (hz : z ≠ 0) (he : (D:ℚ)*q = z) (hb : (x:ℚ)*|q| ≤ K) :
    x ≤ K*D := by
  have ha : (1:ℚ) ≤ |(z:ℚ)| := by exact_mod_cast Int.one_le_abs hz
  rw [←he, abs_mul, abs_of_nonneg (Nat.cast_nonneg D)] at ha
  have hh : (x:ℚ) ≤ K*D := calc
    _ = (x:ℚ)*1 := by ring
    _ ≤ x*((D:ℚ)*|q|) := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
    _ = (x:ℚ)*|q| * D := by ring
    _ ≤ K*D := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
  exact_mod_cast hh

variable {ι : Type*} [DecidableEq ι]

/-- Active indices contribute the geometric leading denominator. Fixed
    indices also contribute their true prime power. -/
def den (G : ℕ) (p m : ι → ℕ) (A F : Finset ι) : ℕ :=
  G*(∏ i ∈ A, (p i-1)^2)*(∏ i ∈ F, m i)

theorem den_activate {G : ℕ} {p m : ι → ℕ} {A F : Finset ι} {i : ι}
    (h : i ∉ A) :
    den G p m (insert i A) F = den G p m A F * (p i-1)^2 := by
  unfold den
  rw [Finset.prod_insert h]
  ring

theorem den_fix {G : ℕ} {p m : ι → ℕ} {A F : Finset ι} {i : ι}
    (h : i ∉ F) :
    den G p m A (insert i F) = den G p m A F * m i := by
  unfold den
  rw [Finset.prod_insert h]
  ring

/-- All that is needed locally: if T is not already covered by the current
    denominator, any simultaneous lower bound x for the omitted primes,
    unresolved active powers and T gives a rational witness |q|≤K/x. -/
def GapLaw (S : Finset ι) (p m : ι → ℕ) (G K T : ℕ) : Prop :=
  ∀ A F : Finset ι, A ⊆ S → F ⊆ A →
    K * den G p m A F < T →
    ∀ x : ℕ, 0 < x → x ≤ T →
      (∀ i ∈ S, i ∉ A → x ≤ p i) →
      (∀ i ∈ A, i ∉ F → x ≤ m i) →
      ∃ (q : ℚ) (z : ℤ), z ≠ 0 ∧ (den G p m A F : ℚ)*q = z ∧ (x:ℚ)*|q| ≤ K

theorem advance {S A F : Finset ι} {p m : ι → ℕ} {G K T : ℕ}
    (h : GapLaw S p m G K T) (ha : A ⊆ S) (hf : F ⊆ A)
    (ht : K*den G p m A F < T) :
    (∃ i ∈ S, i ∉ A ∧ p i ≤ K*den G p m A F) ∨
    (∃ i ∈ A, i ∉ F ∧ m i ≤ K*den G p m A F) := by
  by_contra hno
  have h₁ : ∀ i ∈ S, i ∉ A → K*den G p m A F + 1 ≤ p i := by
    intro i hi hn
    exact Nat.succ_le_of_lt (lt_of_not_ge fun e => hno (Or.inl ⟨i,hi,hn,e⟩))
  have h₂ : ∀ i ∈ A, i ∉ F → K*den G p m A F + 1 ≤ m i := by
    intro i hi hn
    exact Nat.succ_le_of_lt (lt_of_not_ge fun e => hno (Or.inr ⟨i,hi,hn,e⟩))
  obtain ⟨q,z,hz,he,hb⟩ := h A F ha hf ht _ (Nat.succ_pos _) ht h₁ h₂
  exact Nat.not_succ_le_self _ (integral_gap hz he hb)

end OddRank

namespace OddRank

def Scaled (d : ℕ) (z : ℚ) : Prop := ∃ a : ℤ, (d:ℚ)*z = a

theorem Scaled.of_int (d : ℕ) (a : ℤ) : Scaled d a :=
  ⟨d*a, by simp⟩

theorem Scaled.mul {d e : ℕ} {x y : ℚ} (h : Scaled d x) (g : Scaled e y) :
    Scaled (d*e) (x*y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨a*b, ?_⟩
  push_cast
  rw [←ha,←hb]
  ring

theorem Scaled.sub {d : ℕ} {x y : ℚ} (h : Scaled d x) (g : Scaled d y) :
    Scaled d (x-y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨a-b, ?_⟩
  rw [mul_sub,ha,hb,Int.cast_sub]

theorem Scaled.expand {d : ℕ} {x : ℚ} (h : Scaled d x) (e : ℕ) :
    Scaled (d*e) x := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a*e, ?_⟩
  push_cast
  rw [←ha]
  ring

theorem Scaled.nonzero {d : ℕ} {x : ℚ} (h : Scaled d x) (hd : 0 < d) (hx : x ≠ 0) :
    ∃ a : ℤ, a ≠ 0 ∧ (d:ℚ)*x = a := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_,ha⟩
  rintro rfl
  rw [Int.cast_zero] at ha
  exact (mul_ne_zero (by positivity : (d:ℚ) ≠ 0) hx) ha

theorem Scaled.prod {ι : Type*} {s : Finset ι} {d : ι → ℕ} {u : ι → ℚ}
    (h : ∀ i ∈ s, Scaled (d i) (u i)) :
    Scaled (∏ i ∈ s, d i) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem product_delta {ι : Type*} {s : Finset ι} {u v : ι → ℚ} {x : ℚ}
    (hx : 0 ≤ x)
    (h : ∀ i ∈ s, |u i| ≤ 2 ∧ |v i| ≤ 2 ∧ x*|u i-v i| ≤ 2) :
    |∏ i ∈ s, u i| ≤ (4:ℚ)^s.card ∧
    x*|(∏ i ∈ s, u i) - (∏ i ∈ s, v i)| ≤ (4:ℚ)^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hu,hδ⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨h₁,h₂,h₃⟩ := h i (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,Finset.prod_insert hi,pow_succ]
    set U := ∏ j ∈ s, u j
    set W := ∏ j ∈ s, v j
    constructor
    · rw [abs_mul]
      exact (mul_le_mul h₁ hu (abs_nonneg _) (by norm_num)).trans (by
        nlinarith only [show 0 ≤ (4:ℚ)^s.card by positivity])
    · rw [show u i*U-v i*W=(u i-v i)*U+v i*(U-W) by ring]
      apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hx).trans
      rw [mul_add,abs_mul,abs_mul,←mul_assoc x, mul_left_comm x |v i|]
      have hc := mul_le_mul h₃ hu (abs_nonneg U) (by norm_num)
      have ht := mul_le_mul h₂ hδ (mul_nonneg hx (abs_nonneg _)) (by norm_num)
      exact (add_le_add hc ht).trans_eq (by ring)

end OddRank

namespace OddRank

/-- Rational with an integral presentation using a denominator prime to l. -/
def AtPrime (l : ℕ) (x : ℚ) := ∃ d : ℕ, ¬l ∣ d ∧ Scaled d x

theorem Scaled.plus {d : ℕ} {x y : ℚ} (h : Scaled d x) (g : Scaled d y) :
    Scaled d (x+y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨a+b, ?_⟩
  rw [mul_add,ha,hb,Int.cast_add]

variable {l : ℕ} {x y : ℚ}

theorem AtPrime.of_nat (hl : l.Prime) (a : ℕ) : AtPrime l a :=
  ⟨1,hl.not_dvd_one,by simpa using Scaled.of_int 1 a⟩

theorem AtPrime.mul (h : AtPrime l x) (g : AtPrime l y) (hl : l.Prime) :
    AtPrime l (x*y) := by
  obtain ⟨d,hd,hx⟩ := h
  obtain ⟨e,he,hy⟩ := g
  exact ⟨d*e,hl.not_dvd_mul hd he,hx.mul hy⟩

theorem AtPrime.plus (h : AtPrime l x) (g : AtPrime l y) (hl : l.Prime) :
    AtPrime l (x+y) := by
  obtain ⟨d,hd,hx⟩ := h
  obtain ⟨e,he,hy⟩ := g
  refine ⟨d*e,hl.not_dvd_mul hd he,(hx.expand e).plus ?_⟩
  rw [mul_comm]
  exact hy.expand d

theorem AtPrime.sub (h : AtPrime l x) (g : AtPrime l y) (hl : l.Prime) :
    AtPrime l (x-y) := by
  obtain ⟨d,hd,hx⟩ := h
  obtain ⟨e,he,hy⟩ := g
  refine ⟨d*e,hl.not_dvd_mul hd he,(hx.expand e).sub ?_⟩
  rw [mul_comm]
  exact hy.expand d

theorem AtPrime.prod {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ s, AtPrime l (f i)) (hl : l.Prime) :
    AtPrime l (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AtPrime.of_nat hl 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hl

theorem AtPrime.integral {a : ℕ} (h : AtPrime l x) (hl : l.Prime)
    (ha : (a:ℚ) = l*x) : l ∣ a := by
  obtain ⟨d,hd,z,hz⟩ := h
  have hh : (d:ℚ)*a = (l:ℚ)*z := by
    rw [ha,←hz]
    ring
  have hi : (d:ℤ)*a = (l:ℤ)*z := by exact_mod_cast hh
  have hdiv : (l:ℤ) ∣ (d:ℤ)*a := ⟨z,hi⟩
  have hnat : l ∣ d*a := by exact_mod_cast hdiv
  exact (hl.dvd_mul.mp hnat).resolve_left hd

theorem two_channels_mod {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {f g : ι → ℚ} {A B : ℕ} {i : ι} (hi : i ∈ S)
    (hl : l.Prime)
    (hf : ∀ j ∈ S.erase i, AtPrime l (f j))
    (hg : ∀ j ∈ S.erase i, AtPrime l (g j))
    (hu : AtPrime l x) (hv : AtPrime l y)
    (hfx : f i = l*x) (hgy : g i = l*y)
    (he : (A:ℚ) = ((A:ℚ)-B)*(∏ j ∈ S, f j) + B*(∏ j ∈ S, g j)) :
    l ∣ A := by
  have ha := (AtPrime.of_nat hl A).sub (AtPrime.of_nat hl B) hl
  have hb := AtPrime.of_nat hl B
  have hc := (ha.mul (hu.mul (AtPrime.prod hf hl) hl) hl).plus
    (hb.mul (hv.mul (AtPrime.prod hg hl) hl) hl) hl
  apply hc.integral hl
  exact he.trans (by
    rw [←Finset.prod_erase_mul _ f hi,←Finset.prod_erase_mul _ g hi,hfx,hgy]
    ring)

end OddRank

namespace OddRank

/-- One coordinate, with three allowed precision levels. -/
structure Channel (p m c : ℕ) where
  value : ℚ
  lead : ℚ
  vacant : ℚ
  valueZ : Scaled (c*(p-1)^2*m) value
  leadZ : Scaled (c*(p-1)^2) lead
  omitZ : Scaled c vacant
  hv : |value| ≤ 2
  hl : |lead| ≤ 2
  ho : |vacant| ≤ 2
  hm : (m:ℚ)*|value-lead| ≤ 2
  hp : (p:ℚ)*|value-vacant| ≤ 2

variable {ι : Type*} [DecidableEq ι]
variable {S A F : Finset ι} {p m c : ι → ℕ}

def readAt (a : ∀ i, Channel (p i) (m i) (c i))
    (A F : Finset ι) (i : ι) : ℚ :=
  if i ∈ A then if i ∈ F then (a i).value else (a i).lead else (a i).vacant

def joint (a : ∀ i, Channel (p i) (m i) (c i))
    (S A F : Finset ι) : ℚ := ∏ i ∈ S, readAt a A F i

theorem joint_value (a : ∀ i, Channel (p i) (m i) (c i)) :
    joint a S S S = ∏ i ∈ S, (a i).value := by
  unfold joint
  exact Finset.prod_congr rfl fun i hi => by simp [readAt,hi]

theorem joint_scaled (a : ∀ i, Channel (p i) (m i) (c i))
    (ha : A ⊆ S) (hf : F ⊆ A) :
    Scaled (den (∏ i ∈ S, c i) p m A F) (joint a S A F) := by
  let d := fun i => c i*(if i ∈ A then (p i-1)^2 else 1)*(if i ∈ F then m i else 1)
  have h : ∀ i ∈ S, Scaled (d i) (readAt a A F i) := by
    intro i _
    by_cases hi : i ∈ A
    · by_cases hj : i ∈ F
      · simpa [readAt,d,hi,hj] using (a i).valueZ
      · simpa [readAt,d,hi,hj] using (a i).leadZ
    · have hj : i ∉ F := fun h => hi (hf h)
      simpa [readAt,d,hi,hj] using (a i).omitZ
  have hprod : (∏ i ∈ S, d i) = den (∏ i ∈ S, c i) p m A F := by
    unfold den d
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_ite_mem,
      Finset.prod_ite_mem,Finset.inter_eq_right.mpr ha,
      Finset.inter_eq_right.mpr (Finset.Subset.trans hf ha)]
  rw [←hprod]
  exact Scaled.prod h

theorem joint_delta (a : ∀ i, Channel (p i) (m i) (c i)) {x : ℕ}
    (h₁ : ∀ i ∈ S, i ∉ A → x ≤ p i) (h₂ : ∀ i ∈ A, i ∉ F → x ≤ m i) :
    (x:ℚ)*|joint a S S S - joint a S A F| ≤ (4:ℚ)^S.card := by
  rw [joint_value]
  unfold joint
  apply (product_delta (Nat.cast_nonneg x) ?_).2
  intro i hi
  refine ⟨(a i).hv,?_⟩
  by_cases ha : i ∈ A
  · by_cases hf : i ∈ F
    · simpa [readAt,ha,hf] using (a i).hv
    · simp only [readAt,if_pos ha,if_neg hf]
      exact ⟨(a i).hl,(mul_le_mul_of_nonneg_right
        (by exact_mod_cast h₂ i ha hf : (x:ℚ) ≤ m i) (abs_nonneg _)).trans (a i).hm⟩
  · simp only [readAt,if_neg ha]
    exact ⟨(a i).ho,(mul_le_mul_of_nonneg_right
      (by exact_mod_cast h₁ i hi ha : (x:ℚ) ≤ p i) (abs_nonneg _)).trans (a i).hp⟩

end OddRank

namespace OddRank

def wt (p c z : ℚ) : ℚ := (p*(c*(p-1)-1)+z)/(c*(p-1)^2)
def sg (p c z : ℚ) : ℚ := (p-z)/(c*(p-1))

variable {p c z m : ℚ}

theorem block_id (hp : 3 ≤ p) (hc : 2 ≤ c) (z : ℚ) :
    c*(p-1)^2 * wt p c z = p*(c*(p-1)-1)+z ∧
    c*(p-1) * sg p c z = p-z := by
  have hd : 0 < p-1 := by linarith
  have hc' : 0 < c := by linarith
  unfold wt sg
  constructor <;> field_simp

theorem wt_bounds (hp : 3 ≤ p) (hc : 2 ≤ c) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    1 < wt p c z ∧ |wt p c z| ≤ 2 ∧
    p*|wt p c z-1| ≤ 2 ∧ 1 ≤ 4*p*(wt p c z-1) := by
  have h := (block_id hp hc z).1
  have hp' : 0 < p := by linarith
  have hc' : 0 < c := by linarith
  have hd : 0 < p-1 := by linarith
  have hb : 0 < c*(p-1)^2 := by positivity
  have he : c*(p-1)^2*(wt p c z-1) = c*(p-1)-p+z := by
    rw [mul_sub,h]
    ring
  have hl : c*(p-1) ≤ 4*(c*(p-1)-p+z) := by
    linarith only [mul_le_mul_of_nonneg_right hc hd.le,hp,hz]
  have hu : c*(p-1)-p+z ≤ c*(p-1) := by linarith only [hp,hz']
  have ht : 0 < wt p c z-1 := by
    apply pos_of_mul_pos_right _ hb.le
    rw [he]
    linarith only [hl,mul_pos hc' hd]
  have hw : p*|wt p c z-1| ≤ 2 := by
    rw [abs_of_pos ht]
    apply le_of_mul_le_mul_left _ hb
    rw [mul_left_comm,he]
    exact (mul_le_mul_of_nonneg_left hu hp'.le).trans (by
      linarith only [mul_le_mul_of_nonneg_right (show p ≤ 2*(p-1) by linarith)
        (mul_pos hc' hd).le])
  refine ⟨by linarith only [ht],?_,hw,?_⟩
  · rw [abs_of_pos (show 0 < wt p c z by linarith only [ht])]
    rw [abs_of_pos ht] at hw
    linarith only [hw,ht,mul_le_mul_of_nonneg_right hp ht.le]
  · apply le_of_mul_le_mul_left _ hb
    rw [mul_left_comm _ (4*p),he]
    linarith only [mul_le_mul_of_nonneg_left hl hp'.le,mul_pos hc' hd]

theorem sg_bounds (hp : 3 ≤ p) (hc : 2 ≤ c) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    0 < sg p c z ∧ sg p c z < 1 ∧ 1/c ≤ sg p c z ∧
    p*|sg p c z-1/c| ≤ 2 ∧
    (2*c/3)*sg p c z < wt p c z ∧ (3/2:ℚ)*sg p c z ≤ wt p c z := by
  obtain ⟨hw,hs⟩ := block_id hp hc z
  have hp' : 0 < p := by linarith
  have hc' : 0 < c := by linarith
  have hd : 0 < p-1 := by linarith
  have hb : 0 < c*(p-1) := by positivity
  have h1 : 0 < sg p c z := by
    apply pos_of_mul_pos_right _ hb.le
    linarith only [hs,hp,hz']
  have h2 : sg p c z < 1 := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [hs,mul_le_mul_of_nonneg_right hc hd.le,hp,hz]
  have he : c*(p-1)*(sg p c z-1/c) = 1-z := by
    rw [mul_sub,hs,show c*(p-1)*(1/c)=p-1 by field_simp]
    ring
  have h3 : 1/c ≤ sg p c z := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hb
    rw [he]
    linarith
  have hg : (c*(p-1)-1)*sg p c z ≤ (p-1)*wt p c z := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [hw,congrArg (fun a => (c*(p-1)-1)*a) hs,
      mul_nonneg hb.le hz]
  refine ⟨h1,h2,h3,?_,?_,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h3)]
    apply le_of_mul_le_mul_left _ hb
    rw [mul_left_comm,he]
    linarith only [mul_nonneg hp'.le hz,hp,mul_le_mul_of_nonneg_right hc hd.le]
  · apply lt_of_mul_lt_mul_left _ hd.le
    apply lt_of_lt_of_le _ hg
    have hf : (p-1)*(2*c/3) < c*(p-1)-1 := by
      linarith only [mul_le_mul_of_nonneg_right hc hd.le,hp]
    rw [←mul_assoc]
    exact mul_lt_mul_of_pos_right hf h1
  · apply le_of_mul_le_mul_left _ hd
    apply le_trans _ hg
    have hf : (p-1)*(3/2) ≤ c*(p-1)-1 := by
      linarith only [mul_le_mul_of_nonneg_right hc hd.le,hp]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hf h1.le

end OddRank

namespace OddRank

theorem precision_bounds {p c m : ℚ}
    (hp : 3 ≤ p) (hc : 2 ≤ c) (hm : 1 ≤ m) :
    m*|wt p c (1/m)-wt p c 0| ≤ 2 ∧
    m*|sg p c (1/m)-sg p c 0| ≤ 2 := by
  have hc' : 0 < c := by linarith
  have hd : 0 < p-1 := by linarith
  have hm' : 0 < m := by linarith
  have h1 : 1 ≤ c*(p-1) := by
    linarith only [mul_le_mul_of_nonneg_right hc hd.le,hp]
  have h2 : 1 ≤ c*(p-1)^2 := by
    linarith only [mul_le_mul_of_nonneg_left
      (show 1 ≤ p-1 by linarith) (show 0 ≤ c*(p-1) by positivity),h1]
  constructor
  · have hw : m*(wt p c (1/m)-wt p c 0)=1/(c*(p-1)^2) := by
      unfold wt
      field_simp
      ring
    rw [show m*|wt p c (1/m)-wt p c 0|=|m*(wt p c (1/m)-wt p c 0)| by
          rw [abs_mul,abs_of_pos hm'],hw,abs_of_pos (by positivity)]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · have hs : m*(sg p c (1/m)-sg p c 0)= -(1/(c*(p-1))) := by
      unfold sg
      field_simp
      ring
    rw [show m*|sg p c (1/m)-sg p c 0|=|m*(sg p c (1/m)-sg p c 0)| by
          rw [abs_mul,abs_of_pos hm'], hs,abs_neg,abs_of_pos (by positivity)]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

variable {p c m : ℕ}

theorem regular_scaled (hp : 3 ≤ p) (hc : 2 ≤ c) (hm : 1 ≤ m) :
    Scaled (c*(p-1)^2*m) (wt p c (1/m)) ∧
    Scaled (c*(p-1)^2) (wt p c 0) ∧
    Scaled (c*(p-1)^2*m) (sg p c (1/m)) ∧
    Scaled (c*(p-1)^2) (sg p c 0) := by
  have hp' : 3 ≤ (p:ℚ) := by exact_mod_cast hp
  have hc' : 2 ≤ (c:ℚ) := by exact_mod_cast hc
  have hm' : 1 ≤ (m:ℚ) := by exact_mod_cast hm
  have hd : 0 < (p:ℚ)-1 := by linarith
  have hm₀ : 0 < (m:ℚ) := by linarith
  have hc₀ : 0 < (c:ℚ) := by linarith
  have hh : 1 ≤ p := by omega
  refine ⟨⟨(m:ℤ)*((p:ℤ)*((c:ℤ)*((p:ℤ)-1)-1))+1,?_⟩,
    ⟨(p:ℤ)*((c:ℤ)*((p:ℤ)-1)-1),?_⟩,
    ⟨((p:ℤ)-1)*((p:ℤ)*m-1),?_⟩,
    ⟨((p:ℤ)-1)*p,?_⟩⟩ <;>
    simp only [wt,sg,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hh,Nat.cast_one,
      Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one] <;>
    field_simp <;> ring

end OddRank

namespace OddRank

variable {p c m : ℕ}

def wtChannel (hp : 3 ≤ p) (hc : 2 ≤ c) (hm : 1 ≤ m) : Channel p m c where
  value := wt p c (1/m)
  lead := wt p c 0
  vacant := 1
  valueZ := (regular_scaled hp hc hm).1
  leadZ := (regular_scaled hp hc hm).2.1
  omitZ := by simpa using Scaled.of_int c 1
  hv := (wt_bounds (by exact_mod_cast hp : 3 ≤ (p:ℚ))
    (by exact_mod_cast hc : 2 ≤ (c:ℚ)) (by positivity)
    (one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1)
      (by exact_mod_cast hm : 1 ≤ (m:ℚ)) |>.trans (by norm_num))).2.1
  hl := (wt_bounds (by exact_mod_cast hp : 3 ≤ (p:ℚ))
    (by exact_mod_cast hc : 2 ≤ (c:ℚ)) (le_refl 0) (by norm_num)).2.1
  ho := by norm_num
  hm := (precision_bounds (by exact_mod_cast hp : 3 ≤ (p:ℚ))
    (by exact_mod_cast hc : 2 ≤ (c:ℚ)) (by exact_mod_cast hm : 1 ≤ (m:ℚ))).1
  hp := (wt_bounds (by exact_mod_cast hp : 3 ≤ (p:ℚ))
    (by exact_mod_cast hc : 2 ≤ (c:ℚ)) (by positivity)
    (one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1)
      (by exact_mod_cast hm : 1 ≤ (m:ℚ)) |>.trans (by norm_num))).2.2.1

def sgChannel (hp : 3 ≤ p) (hc : 2 ≤ c) (hm : 1 ≤ m) : Channel p m c where
  value := sg p c (1/m)
  lead := sg p c 0
  vacant := 1/c
  valueZ := (regular_scaled hp hc hm).2.2.1
  leadZ := (regular_scaled hp hc hm).2.2.2
  omitZ := by
    have h : 0 < (c:ℚ) := by exact_mod_cast (by omega : 0 < c)
    exact ⟨1,by rw [Int.cast_one];field_simp⟩
  hv := by
    obtain ⟨h₁,h₂,_⟩ := sg_bounds (by exact_mod_cast hp : 3 ≤ (p:ℚ))
      (by exact_mod_cast hc : 2 ≤ (c:ℚ))
      (by positivity : 0 ≤ 1/(m:ℚ))
      ((one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1)
        (by exact_mod_cast hm : 1 ≤ (m:ℚ))).trans (by norm_num))
    exact (abs_of_pos h₁).le.trans (by linarith)
  hl := by
    obtain ⟨h₁,h₂,_⟩ := sg_bounds (by exact_mod_cast hp : 3 ≤ (p:ℚ))
      (by exact_mod_cast hc : 2 ≤ (c:ℚ)) (le_refl 0) (by norm_num)
    exact (abs_of_pos h₁).le.trans (by linarith)
  ho := by
    have h : 2 ≤ (c:ℚ) := by exact_mod_cast hc
    have hc' : 0 < (c:ℚ) := by linarith
    rw [abs_of_pos (by positivity)]
    exact (div_le_iff₀ hc').mpr (by linarith)
  hm := (precision_bounds (by exact_mod_cast hp : 3 ≤ (p:ℚ))
    (by exact_mod_cast hc : 2 ≤ (c:ℚ)) (by exact_mod_cast hm : 1 ≤ (m:ℚ))).2
  hp := (sg_bounds (by exact_mod_cast hp : 3 ≤ (p:ℚ))
    (by exact_mod_cast hc : 2 ≤ (c:ℚ)) (by positivity)
    (one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1)
      (by exact_mod_cast hm : 1 ≤ (m:ℚ)) |>.trans (by norm_num))).2.2.2.1

end OddRank

namespace OddRank

structure Factors (ι : Type*) where
  p : ι → ℕ
  c : ι → ℕ
  hp : ∀ i, 3 ≤ p i
  hc : ∀ i, 2 ≤ c i
  prime : ∀ i, (p i).Prime
  inj : Function.Injective p

namespace Factors

variable {ι : Type*} (b : Factors ι)

def m (i : ι) := b.p i^(b.c i-1)

theorem hm (i : ι) : 1 ≤ b.m i := by
  have hh := b.hp i
  unfold m
  exact Nat.succ_le_of_lt (pow_pos (by omega) _)

def first (i : ι) : Channel (b.p i) (b.m i) (b.c i) :=
  wtChannel (b.hp i) (b.hc i) (b.hm i)
def second (i : ι) : Channel (b.p i) (b.m i) (b.c i) :=
  sgChannel (b.hp i) (b.hc i) (b.hm i)

variable [DecidableEq ι]

def U (A F : Finset ι) := readAt b.first A F
def W (A F : Finset ι) := readAt b.second A F

def R (i : ι) : ℚ := (b.c i:ℚ)*((b.p i:ℚ)-1)-1
def rho (i : ι) : ℚ := 1/(b.p i:ℚ)^(b.c i)

def state (z v : ℕ) (S A F : Finset ι) : ℚ :=
  (z:ℚ)-((z:ℚ)-v)*joint b.first S A F-v*joint b.second S A F

variable {A F : Finset ι} {i : ι}

theorem exact_at (hi : i ∈ F) (ha : i ∈ A) :
    b.U A F i = wt (b.p i) (b.c i) (1/(b.m i:ℚ)) ∧
    b.W A F i = sg (b.p i) (b.c i) (1/(b.m i:ℚ)) := by
  simp only [U,W,readAt,if_pos hi,if_pos ha]
  exact ⟨rfl,rfl⟩

theorem lead_at (hi : i ∉ F) (ha : i ∈ A) :
    b.U A F i = wt (b.p i) (b.c i) 0 ∧
    b.W A F i = sg (b.p i) (b.c i) 0 := by
  simp only [U,W,readAt,if_neg hi,if_pos ha]
  exact ⟨rfl,rfl⟩

theorem omit_at (F : Finset ι) (ha : i ∉ A) :
    b.U A F i = 1 ∧ b.W A F i = 1/(b.c i:ℚ) := by
  simp only [U,W,readAt,if_neg ha]
  exact ⟨rfl,rfl⟩

theorem state_eq (z v : ℕ) (S A F : Finset ι) :
    b.state z v S A F =
      (z:ℚ)-((z:ℚ)-v)*(∏ i ∈ S,b.U A F i)-v*(∏ i ∈ S,b.W A F i) := rfl

end Factors
end OddRank

namespace OddRank

def moment (p e : ℕ) : ℕ := ∑ j ∈ Finset.range (e+1), p^j*(j+1)
def sigma (p e : ℕ) : ℕ := ∑ j ∈ Finset.range (e+1), p^j

theorem formula (p e : ℕ) :
    ((p:ℚ)-1)^2 * moment p e = (p:ℚ)*(((e:ℚ)+1)*((p:ℚ)-1)-1)*(p:ℚ)^e+1 ∧
    ((p:ℚ)-1)*sigma p e = p*(p:ℚ)^e-1 := by
  induction e with
  | zero =>
    simp [moment,sigma]
    ring
  | succ e ih =>
    have hm : moment p (e+1) = moment p e + p^(e+1)*(e+1+1) :=
      Finset.sum_range_succ _ _
    have hs : sigma p (e+1) = sigma p e + p^(e+1) := Finset.sum_range_succ _ _
    rw [hm,hs]
    push_cast
    rw [mul_add,mul_add ((p:ℚ)-1),ih.1,ih.2,pow_succ]
    constructor <;> ring

theorem clear_actual {p c : ℕ} (hp : 3 ≤ p) (hc : 2 ≤ c) :
    (c:ℚ)*(p:ℚ)^(c-1)*wt p c (1/((p:ℚ)^(c-1))) = moment p (c-1) ∧
    (c:ℚ)*(p:ℚ)^(c-1)*sg p c (1/((p:ℚ)^(c-1))) = sigma p (c-1) := by
  have hp' : 3 ≤ (p:ℚ) := by exact_mod_cast hp
  have hc' : 2 ≤ (c:ℚ) := by exact_mod_cast hc
  have hd : 0 < (p:ℚ)-1 := by linarith
  have hh : 0 < (p:ℚ) := by linarith
  have hi : 0 < (c:ℚ) := by linarith
  obtain ⟨hw,hs⟩ := formula p (c-1)
  rw [show ((c-1:ℕ):ℚ)+1=c by exact_mod_cast (show c-1+1=c by omega)] at hw
  constructor
  · apply mul_left_cancel₀ (by positivity : ((p:ℚ)-1)^2 ≠ 0)
    rw [hw]
    unfold wt
    field_simp
  · apply mul_left_cancel₀ (by positivity : (p:ℚ)-1 ≠ 0)
    rw [hs]
    unfold sg
    field_simp

theorem actual_integral {p c : ℕ} (hp : 3 ≤ p) (hc : 2 ≤ c) :
    Scaled (c*p^(c-1)) (wt p c (1/((p:ℚ)^(c-1)))) ∧
    Scaled (c*p^(c-1)) (sg p c (1/((p:ℚ)^(c-1)))) := by
  obtain ⟨hw,hs⟩ := clear_actual hp hc
  exact ⟨⟨moment p (c-1),by push_cast;exact hw⟩,
    ⟨sigma p (c-1),by push_cast;exact hs⟩⟩

end OddRank

namespace OddRank

theorem leading_divisors {p c : ℕ} (hp : p.Prime) (hp' : 3 ≤ p) (hc : ¬p ∣ c) :
    ∃ x y : ℚ, AtPrime p x ∧ AtPrime p y ∧
      wt p c 0 = p*x ∧ sg p c 0 = p*y := by
  have hl : ¬p ∣ p-1 := fun h => (show p-1 < p by omega).not_ge
    (Nat.le_of_dvd (by omega) h)
  have hh : ¬p ∣ c*(p-1)^2 := hp.not_dvd_mul hc (fun h => hl (hp.dvd_of_dvd_pow h))
  have hn : 0 < c := Nat.pos_of_ne_zero (fun he => hc (by rw [he];simp))
  have hk : 1 ≤ p := by omega
  have hd : 0 < (p:ℚ)-1 := by exact sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
  refine ⟨((c:ℚ)*((p:ℚ)-1)-1)/(c*((p:ℚ)-1)^2), 1/(c*((p:ℚ)-1)),
    ⟨_,hh,⟨(c:ℤ)*((p:ℤ)-1)-1,?_⟩⟩,
    ⟨_,hp.not_dvd_mul hc hl,⟨1,?_⟩⟩,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hk]
    push_cast
    field_simp
  · rw [Nat.cast_mul,Nat.cast_sub hk]
    push_cast
    field_simp
  · unfold wt
    ring
  · unfold sg
    ring

namespace Factors

variable {ι : Type*} [DecidableEq ι] (b : Factors ι)
variable {S A F : Finset ι} {k i : ι}

theorem other_units (hm : ∀ j ∈ A \ F, b.p j ≤ b.p k)
    (hi : i ≠ k) (hc : ¬b.p k ∣ b.c i) :
    AtPrime (b.p k) (b.U A F i) ∧ AtPrime (b.p k) (b.W A F i) := by
  have hk := b.prime k
  by_cases ha : i ∈ A
  · by_cases hf : i ∈ F
    · obtain ⟨hu,hw⟩ := b.exact_at hf ha
      rw [hu,hw]
      have hn : ¬b.p k ∣ b.p i := fun h =>
        hi (b.inj (((b.prime i).dvd_iff_eq hk.ne_one).mp h))
      have hh := hk.not_dvd_mul hc (fun h => hn (hk.dvd_of_dvd_pow
        (show b.p k ∣ b.p i^(b.c i-1) from h)))
      obtain ⟨h₁,h₂⟩ := actual_integral (b.hp i) (b.hc i)
      unfold m
      rw [Nat.cast_pow]
      exact ⟨⟨_,hh,h₁⟩,⟨_,hh,h₂⟩⟩
    · have h₁ := hm i (Finset.mem_sdiff.mpr ⟨ha,hf⟩)
      have h₂ := b.hp i
      have hn : ¬b.p k ∣ b.p i-1 := fun h => (show b.p i-1 < b.p k by omega).not_ge
        (Nat.le_of_dvd (by omega) h)
      have hh : ¬b.p k ∣ b.c i*(b.p i-1)^2 :=
        hk.not_dvd_mul hc (fun h => hn (hk.dvd_of_dvd_pow h))
      obtain ⟨hu,hw⟩ := b.lead_at hf ha
      rw [hu,hw]
      exact ⟨⟨_,hh,(b.first i).leadZ⟩,⟨_,hh,(b.second i).leadZ⟩⟩
  · obtain ⟨hu,hw⟩ := b.omit_at F ha
    rw [hu,hw]
    exact ⟨⟨_,hc,(b.first i).omitZ⟩,⟨_,hc,(b.second i).omitZ⟩⟩

theorem state_mod {z v : ℕ} (hA : A ⊆ S)
    (he : b.state z v S A F = 0)
    (hk : k ∈ A \ F) (hm : ∀ j ∈ A \ F, b.p j ≤ b.p k) :
    b.p k ∣ z ∨ ∃ i ∈ S, b.p k ∣ b.c i := by
  by_cases h : ∃ i ∈ S, b.p k ∣ b.c i
  · exact Or.inr h
  have h' : ∀ i ∈ S, ¬b.p k ∣ b.c i := fun i hi hdiv => h ⟨i,hi,hdiv⟩
  obtain ⟨ha,hf⟩ := Finset.mem_sdiff.mp hk
  obtain ⟨x,y,hx,hy,hu,hw⟩ := leading_divisors (b.prime k) (b.hp k) (h' k (hA ha))
  obtain ⟨hu',hw'⟩ := b.lead_at hf ha
  have ho : ∀ i ∈ S.erase k,
      AtPrime (b.p k) (b.U A F i) ∧ AtPrime (b.p k) (b.W A F i) := by
    intro i hi
    obtain ⟨hi',hi''⟩ := Finset.mem_erase.mp hi
    exact b.other_units hm hi' (h' i hi'')
  left
  refine two_channels_mod (B:=v) (f:=b.U A F) (g:=b.W A F) (hA ha) (b.prime k)
    (fun i hi => (ho i hi).1) (fun i hi => (ho i hi).2)
    hx hy (hu'.trans hu) (hw'.trans hw) ?_
  rw [state_eq] at he
  linarith only [he]

end Factors
end OddRank

namespace OddRank

/-- A one-step binomial bound avoiding real logarithms. -/
theorem pow_rise (n k : ℕ) :
    (n+1)^(k+1) ≤ n^(k+1)+(k+1)*(n+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = n*(n+1)^(k+1)+(n+1)^(k+1) := by rw [pow_succ' _ (k+1)];ring
      _ ≤ n*(n^(k+1)+(k+1)*(n+1)^k)+(n+1)^(k+1) := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left n ih) _
      _ = n^(k+1+1)+n*((k+1)*(n+1)^k)+(n+1)^(k+1) := by
        rw [pow_succ' n (k+1)];ring
      _ ≤ n^(k+1+1)+(n+1)*((k+1)*(n+1)^k)+(n+1)^(k+1) := by
        exact Nat.add_le_add_right
          (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ (Nat.le_succ _))) _
      _ = n^(k+1+1)+(k+1+1)*(n+1)^(k+1) := by rw [pow_succ' (n+1) k];ring

theorem pow_rise_rate {n k p : ℕ} (h : k < p) (hp : p ≤ n) :
    (n+1)^k ≤ p*n^k := by
  cases k with
  | zero => simpa using (show 1≤p from h)
  | succ k =>
    have hr : p*(k+1) ≤ (p-1)*(n+1) := by
      rw [Nat.mul_comm p]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hb : p*((k+1)*(n+1)^k) ≤ (p-1)*(n+1)^(k+1) := by
      rw [pow_succ',←mul_assoc,←mul_assoc]
      exact Nat.mul_le_mul_right _ hr
    have hn := Nat.mul_le_mul_left p (pow_rise n k)
    rw [Nat.mul_add] at hn
    have hi : p*(n+1)^(k+1) = (p-1)*(n+1)^(k+1)+(n+1)^(k+1) := by
      rw [←Nat.succ_mul,show (p-1).succ=p by omega]
    omega

theorem rho_separation {p q a b : ℕ} (hp : 3 ≤ p) (_hq : 3 ≤ q)
    (ha : max p q ≤ a) (hb : b+2 ≤ p) :
    9*q^b ≤ p^a := by
  have hh : 9*p^b ≤ p^p := calc
    _ ≤ p^2*p^b := Nat.mul_le_mul_right _ (by nlinarith)
    _ = p^(2+b) := (pow_add _ _ _).symm
    _ ≤ p^p := Nat.pow_le_pow_right (by omega) (by omega)
  rcases le_total q p with h|h
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans
      (hh.trans (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) ha)))
  have hi : ∀ n, p ≤ n → 9*n^b ≤ p^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hh
    | succ n hn ih =>
      calc
        _ ≤ 9*(p*n^b) := Nat.mul_le_mul_left _ (pow_rise_rate (by omega) hn)
        _ = p*(9*n^b) := by ring
        _ ≤ p*p^n := Nat.mul_le_mul_left p ih
        _ = p^(n+1) := (pow_succ' _ _).symm
  exact (hi q h).trans (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) ha))

end OddRank

namespace OddRank

variable {ι : Type*} [DecidableEq ι] {S : Finset ι}

theorem prod_rise {u : ι → ℚ} (h : ∀ i ∈ S, 0 ≤ u i) :
    1 + ∑ i ∈ S, u i ≤ ∏ i ∈ S, (1+u i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, 0 ≤ u j := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hx := h i (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih hs) (by linarith : 0 ≤ 1+u i))
    linarith only [mul_nonneg hx (Finset.sum_nonneg hs)]

theorem prod_fall {u : ι → ℚ} (h : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ 1) :
    1 - ∏ i ∈ S, (1-u i) ≤ ∑ i ∈ S, u i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, 0 ≤ u j ∧ u j ≤ 1 := fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨hx,hy⟩ := h i (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have hu : 0 ≤ ∑ j ∈ s, u j := Finset.sum_nonneg fun j hj => (hs j hj).1
    linarith only [mul_nonneg hx hu, mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr hy)]

def gain (d R u : ℚ) := u*(1-d/R)

/-- Aggregate gain from lowering all marked geometric coordinates. -/
theorem weighted_mass {u R : ι → ℚ} {v d : ℚ}
    (h : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ 1 ∧ 0 < R i)
    (hv : 0 ≤ v) (hd : 0 ≤ d) :
    v*(1-∏ i ∈ S, (1-u i)) - v*d*((∏ i ∈ S, (1+u i/R i))-1) ≤
      v*∑ i ∈ S, gain d (R i) (u i) := by
  have h₁ := prod_fall (S:=S) (u:=u) fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩
  have h₂ := prod_rise (S:=S) (u:=fun i => u i / R i) fun i hi =>
    div_nonneg (h i hi).1 (h i hi).2.2.le
  have hx : (∑ i ∈ S, gain d (R i) (u i)) =
      (∑ i ∈ S, u i) - d * ∑ i ∈ S, u i/R i := by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold gain
    ring
  rw [hx]
  linarith only [mul_le_mul_of_nonneg_left h₁ hv,
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hv hd)]

theorem two_gain {u R : ι → ℚ} {d : ℚ} {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hne : j ≠ i)
    (hi' : 0 < u i) (hd : 0 ≤ d) (hR : 0 < R i)
    (hneg : ∀ k ∈ S, k ≠ i → gain d (R k) (u k) ≤ -(u k)/2 ∧ 0 ≤ u k)
    (hr : 9*u i ≤ u j) :
    (∑ k ∈ S, gain d (R k) (u k)) < 0 := by
  have hj' := Finset.mem_erase.mpr ⟨hne,hj⟩
  have h₀ : (∑ k ∈ (S.erase i).erase j, gain d (R k) (u k)) ≤ 0 := by
    refine Finset.sum_nonpos fun k hk => ?_
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp hk).2
    obtain ⟨h₁,h₂⟩ := hneg k hk₂ hk₁
    linarith
  have h₁ : gain d (R i) (u i) ≤ u i := by
    unfold gain
    linarith only [mul_nonneg hi'.le (div_nonneg hd hR.le)]
  have h₂ := (hneg j hj hne).1
  rw [←Finset.add_sum_erase _ _ hi,←Finset.add_sum_erase _ _ hj']
  linarith only [h₀,h₁,h₂,hr,hi']

end OddRank

namespace OddRank
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {r : ι → ℚ}

omit [DecidableEq ι] in
omit [DecidableEq ι] in
theorem at_least_one (h : ∀ i ∈ S, (3/2:ℚ) ≤ r i) :
    1 ≤ ∏ i ∈ S, r i :=
  Finset.one_le_prod fun i hi => by linarith only [h i hi]

theorem first_ratio (h : ∀ i ∈ S, (3/2:ℚ) ≤ r i) (hs : 0 < S.card) :
    (3/2:ℚ) ≤ ∏ i ∈ S, r i := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hs
  have hh := at_least_one (S:=S.erase i) (r:=r)
    fun j hj => h j (Finset.mem_of_mem_erase hj)
  rw [←Finset.mul_prod_erase _ r hi]
  exact (h i hi).trans (le_mul_of_one_le_right (by linarith only [h i hi]) hh)

theorem pair_dominance {t : ℕ} {l : ℚ}
    (h : ∀ i ∈ S, (3/2:ℚ) ≤ r i)
    (hs : 2 ≤ S.card) (hbig : 3 ≤ S.card ∨ (3/2:ℚ) ≤ l)
    (hl : 1 ≤ l) (ht : (t:ℚ)-1 ≤ l) :
    (∀ i ∈ S, ((t:ℚ)-1)*r i < l*∏ h ∈ S, r h) ∧
    (∀ i ∈ S, ∀ j ∈ S, j ≠ i → 3*r i*r j ≤ 2*(l*∏ h ∈ S, r h)) := by
  constructor
  · intro i hi
    have hf : 0 < (S.erase i).card := by rw [Finset.card_erase_of_mem hi];omega
    have hr := first_ratio (r:=r) (fun j hj => h j (Finset.mem_of_mem_erase hj)) hf
    have hk : (t:ℚ)-1 < l*∏ h ∈ S.erase i, r h := by
      linarith only [hl,ht,mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ l)]
    rw [←Finset.mul_prod_erase _ r hi]
    linarith only [mul_lt_mul_of_pos_right hk (by linarith only [h i hi] : 0 < r i)]
  · intro i hi j hj hn
    have hh : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hn,hj⟩
    let T := (S.erase i).erase j
    have hT : ∀ k ∈ T, (3/2:ℚ) ≤ r k :=
      fun k hk => h k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
    have hh₁ : (3/2:ℚ) ≤ l*∏ h ∈ T, r h := by
      rcases hbig with h3|h3
      · have hc : 0 < T.card := by
          unfold T
          rw [Finset.card_erase_of_mem hh,Finset.card_erase_of_mem hi]
          omega
        have hr := first_ratio hT hc
        exact hr.trans (le_mul_of_one_le_left (by linarith) hl)
      · exact h3.trans (le_mul_of_one_le_right (by linarith) (at_least_one hT))
    rw [←Finset.mul_prod_erase _ r hi,←Finset.mul_prod_erase _ r hh]
    have hp : 0 ≤ r i*r j := mul_nonneg (by linarith only [h i hi])
      (by linarith only [h j hj])
    dsimp [T] at hh₁
    linarith only [mul_le_mul_of_nonneg_right hh₁ hp]

end OddRank

namespace OddRank

theorem charge_ratio {d R x r y : ℚ} (hx : 0 < x) (_hr : 0 < r)
    (hR : 0 < R) (he : R=(y-1)*r) (hg : 0 ≤ gain d R x) :
    d ≤ (y-1)*r := by
  have hh : 0 ≤ 1-d/R := nonneg_of_mul_nonneg_right hg hx
  rw [←he]
  exact (div_le_one hR).mp (by linarith only [hh])

theorem charge_other {d R x : ℚ} (hx : 0 ≤ x) (hR : 0 < R)
    (hd : 3*R ≤ 2*d) : gain d R x ≤ -x/2 := by
  have hh : (3/2:ℚ) ≤ d/R := (le_div_iff₀ hR).mpr (by linarith)
  unfold gain
  linarith only [mul_le_mul_of_nonneg_left hh hx]

theorem moment_jump {p q a b : ℕ} {x y : ℚ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (ha : max p q ≤ a) (hb : b+2 ≤ p)
    (hx : 0 < x) (hy : 0 < y) (hx' : x*(p:ℚ)^a=1) (hy' : y*(q:ℚ)^b=1) :
    9*x ≤ y := by
  have h : 9*(q:ℚ)^b ≤ (p:ℚ)^a := by exact_mod_cast rho_separation hp hq ha hb
  calc
    _ = x*y*(9*(q:ℚ)^b) := by
      rw [show x*y*(9*(q:ℚ)^b)=9*x*(y*(q:ℚ)^b) by ring,hy',mul_one]
    _ ≤ x*y*(p:ℚ)^a := mul_le_mul_of_nonneg_left h (mul_pos hx hy).le
    _ = y := by rw [show x*y*(p:ℚ)^a=y*(x*(p:ℚ)^a) by ring,hx',mul_one]

variable {ι : Type*} [DecidableEq ι] {S I : Finset ι}
variable {p c : ι → ℕ} {R u r : ι → ℚ} {t : ℕ} {d : ℚ}

/-- A partial leading zero compatible with a nonnegative actual residual
    has only one marked block, and its own base divides its shifted exponent. -/
theorem isolated_charge (hI : I ⊆ S) (hne : I.Nonempty)
    (ht : 0 < t) (hd : 0 ≤ d)
    (hs : ∀ j ∈ S, 0 < c j ∧ 2*(c j:ℚ) < 3*r j)
    (hb : ∀ i ∈ I, 3 ≤ p i ∧ 0 < r i ∧ 0 < R i ∧
      R i=((p i:ℚ)-1)*r i ∧ (c i:ℚ)-1 < r i ∧
      0 < u i ∧ u i*(p i:ℚ)^(c i)=1)
    (ht' : ∀ i ∈ I, ((t:ℚ)-1)*r i < d)
    (hc : ∀ i ∈ I, ∀ j ∈ S, j ≠ i → 3*r i*r j ≤ 2*d)
    (hm : ∀ k ∈ I, (∀ j ∈ I, p j ≤ p k) → p k ∣ t ∨ ∃ h ∈ S, p k ∣ c h)
    (h : 0 ≤ ∑ i ∈ I, gain d (R i) (u i)) :
    ∃ i ∈ I, I = {i} ∧ t < p i ∧ p i ∣ c i ∧
      (∀ j ∈ S, j ≠ i → c j+2 ≤ p i) := by
  obtain ⟨i,hi,hg⟩ : ∃ i ∈ I, 0 ≤ gain d (R i) (u i) := by
    by_contra! hneg
    exact (Finset.sum_neg hneg hne).not_ge h
  obtain ⟨hpi,hri,hRi,he,hci,hui,hui'⟩ := hb i hi
  have hh := charge_ratio hui hri hRi he hg
  have hti : t < p i := by
    have htq : (t:ℚ) < p i := by
      by_contra! hyp
      linarith only [hh,ht' i hi,mul_le_mul_of_nonneg_right hyp hri.le]
    exact_mod_cast htq
  have hcut : ∀ j ∈ S, j ≠ i → c j+2 ≤ p i := by
    intro j hj hij
    have hjq : (c j:ℚ)+1 < p i := by
      by_contra! hyp
      linarith only [hc i hi j hj hij,hh,
        mul_lt_mul_of_pos_left (hs j hj).2 hri,
        mul_le_mul_of_nonneg_right hyp hri.le]
    have : c j+1 < p i := by exact_mod_cast hjq
    omega
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image I p hne
  have hv : p k ∣ c i := by
    rcases hm k hk hmax with hkt|⟨j,hj,hj'⟩
    · exact False.elim ((hti.trans_le (hmax i hi)).not_ge (Nat.le_of_dvd ht hkt))
    by_cases hji : j=i
    · rwa [hji] at hj'
    have hu := Nat.le_of_dvd (hs j hj).1 hj'
    have := hcut j hj hji
    have := hmax i hi
    omega
  have hdv := Nat.le_of_dvd (hs i (hI hi)).1 hv
  have hh' : ∀ j ∈ I, j ≠ i → gain d (R j) (u j) ≤ -(u j)/2 ∧ 0 ≤ u j := by
    intro j hj hn
    obtain ⟨_,hrj,hRj,hej,_,huj,_⟩ := hb j hj
    have hle : (p j:ℚ) ≤ c i := by exact_mod_cast (hmax j hj).trans hdv
    refine ⟨charge_other huj.le hRj ?_,huj.le⟩
    linarith only [hc i hi j (hI hj) hn,hej,
      mul_le_mul_of_nonneg_right hle hrj.le,mul_lt_mul_of_pos_right hci hrj]
  have hone : I={i} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hi,?_⟩
    intro j hj
    by_contra hn
    obtain ⟨hpj,_,_,_,_,huj,huj'⟩ := hb j hj
    have hr := moment_jump hpi hpj ((max_le (hmax i hi) (hmax j hj)).trans hdv)
      (hcut j (hI hj) hn) hui huj hui' huj'
    exact (two_gain hi hj hn hui hd hRi hh' hr).not_ge h
  have hki : k=i := Finset.mem_singleton.mp (hone ▸ hk)
  exact ⟨i,hi,hone,hti,hki ▸ hv,hcut⟩

end OddRank

namespace OddRank.Factors

variable {ι : Type*} [DecidableEq ι] (b : Factors ι) {i : ι} {A F : Finset ι}

def ratio (A F : Finset ι) (i : ι) := b.U A F i / b.W A F i

theorem active_at (F : Finset ι) (hi : i ∈ A) :
    ∃ z : ℚ, 0 ≤ z ∧ z ≤ 1 ∧ b.U A F i = wt (b.p i) (b.c i) z ∧
    b.W A F i = sg (b.p i) (b.c i) z := by
  by_cases hf : i ∈ F
  · have hm : 1 ≤ (b.m i:ℚ) := by exact_mod_cast b.hm i
    exact ⟨1/(b.m i:ℚ),by positivity,(one_div_le_one_div_of_le zero_lt_one hm).trans
      (by norm_num),b.exact_at hf hi⟩
  · exact ⟨0,le_rfl,zero_le_one,b.lead_at hf hi⟩

theorem basic_at (A F : Finset ι) (i : ι) :
    1 ≤ b.U A F i ∧ 0 < b.W A F i ∧ b.W A F i < 1 ∧
    2*(b.c i:ℚ) < 3*b.ratio A F i ∧ 3/2 ≤ b.ratio A F i := by
  have hp : 3 ≤ (b.p i:ℚ) := by exact_mod_cast b.hp i
  have hc : 2 ≤ (b.c i:ℚ) := by exact_mod_cast b.hc i
  have hc₀ : 0 < (b.c i:ℚ) := by linarith
  unfold ratio
  by_cases hi : i ∈ A
  · obtain ⟨z,hz,hz',hu,hw⟩ := b.active_at F hi
    rw [hu,hw]
    obtain ⟨h₁,h₂,_,_,h₃,h₄⟩ := sg_bounds hp hc hz hz'
    have ht := (lt_div_iff₀ h₁).mpr h₃
    exact ⟨(wt_bounds hp hc hz hz').1.le,h₁,h₂,by linarith only [ht],
      (le_div_iff₀ h₁).mpr h₄⟩
  · obtain ⟨hu,hw⟩ := b.omit_at F hi
    rw [hu,hw,one_div_one_div]
    exact ⟨le_rfl,by positivity,(div_lt_one hc₀).mpr (by linarith),by linarith,by linarith⟩

theorem marked_at (hi : i ∈ A \ F) :
    3 ≤ b.p i ∧ 0 < b.ratio A F i ∧ 0 < b.R i ∧
    b.R i=((b.p i:ℚ)-1)*b.ratio A F i ∧ (b.c i:ℚ)-1 < b.ratio A F i ∧
    0 < b.rho i ∧ b.rho i*(b.p i:ℚ)^(b.c i)=1 := by
  have hp : 3 ≤ (b.p i:ℚ) := by exact_mod_cast b.hp i
  have hc : 2 ≤ (b.c i:ℚ) := by exact_mod_cast b.hc i
  have hd : 0 < (b.p i:ℚ)-1 := by linarith
  have hp₀ : 0 < (b.p i:ℚ) := by linarith
  have hc₀ : 0 < (b.c i:ℚ) := by linarith
  have hr : 0 < b.ratio A F i := by linarith only [(b.basic_at A F i).2.2.2.2]
  obtain ⟨ha,hf⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hu,hw⟩ := b.lead_at hf ha
  have he : b.R i = ((b.p i:ℚ)-1)*b.ratio A F i := by
    unfold ratio R
    rw [← mul_div_assoc,eq_div_iff (b.basic_at A F i).2.1.ne',hu,hw]
    unfold wt sg
    field_simp
    ring
  refine ⟨b.hp i,hr,he.symm ▸ mul_pos hd hr,he,?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ hd.le
    rw [←he]
    unfold R
    linarith only [hp]
  · unfold rho
    positivity
  · unfold rho
    field_simp

omit [DecidableEq ι] in
theorem rho_le (i : ι) : b.rho i ≤ 1 := by
  have hp : 1 ≤ (b.p i:ℚ) := by exact_mod_cast (by have := b.hp i;omega : 1 ≤ b.p i)
  exact (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hp)).trans (by norm_num)

theorem jump_at (hi : i ∈ A \ F) :
    b.U A A i = b.U A F i * (1+b.rho i/b.R i) ∧
    b.W A A i = b.W A F i * (1-b.rho i) := by
  have hp : 3 ≤ (b.p i:ℚ) := by exact_mod_cast b.hp i
  have hc : 2 ≤ (b.c i:ℚ) := by exact_mod_cast b.hc i
  have hd : 0 < (b.p i:ℚ)-1 := by linarith
  have hp₀ : 0 < (b.p i:ℚ) := by linarith
  have hc₀ : 0 < (b.c i:ℚ) := by linarith
  have hr : 0 < (b.c i:ℚ)*((b.p i:ℚ)-1)-1 := (b.marked_at hi).2.2.1
  obtain ⟨ha,hf⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hu,hw⟩ := b.lead_at hf ha
  obtain ⟨hu',hw'⟩ := b.exact_at ha ha
  rw [hu,hw,hu',hw']
  have hpow : (b.p i:ℚ)^(b.c i) = (b.m i:ℚ)*b.p i := by
    unfold m
    rw [Nat.cast_pow,←pow_succ,show b.c i-1+1=b.c i by have := b.hc i;omega]
  have hm : 0 < (b.m i:ℚ) := by exact_mod_cast (b.hm i)
  unfold rho R wt sg
  rw [hpow]
  constructor <;> field_simp <;> ring

end OddRank.Factors

namespace OddRank

variable {ι : Type*} [DecidableEq ι] {S I A F : Finset ι}

theorem replace_product {x y d : ι → ℚ} (hi : I ⊆ S)
    (he : ∀ i ∈ I, y i = x i*d i) (ho : ∀ i, i ∉ I → y i=x i) :
    (∏ i ∈ S, y i) = (∏ i ∈ S, x i)*(∏ i ∈ I, d i) := by
  have h : (∏ i ∈ S, if i ∈ I then d i else 1) = ∏ i ∈ I, d i := by
    rw [Finset.prod_ite_mem,Finset.inter_eq_right.mpr hi]
  rw [←h,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hm : i ∈ I
  · rw [if_pos hm,he i hm]
  · rw [if_neg hm,ho i hm,mul_one]

namespace Factors
variable (b : Factors ι)

theorem exact_step_at {i : ι} (h : i ∉ A \ F) :
    b.U A A i=b.U A F i ∧ b.W A A i=b.W A F i := by
  by_cases hi : i ∈ A
  · have hf : i ∈ F := by
      by_contra hn
      exact h (Finset.mem_sdiff.mpr ⟨hi,hn⟩)
    simp [U,W,readAt,hi,hf]
  · simp [U,W,readAt,hi]

theorem product_step (hA : A ⊆ S) (F : Finset ι) :
    (∏ i ∈ S, b.U A A i) = (∏ i ∈ S, b.U A F i) *
      ∏ i ∈ A \ F, (1+b.rho i/b.R i) ∧
    (∏ i ∈ S, b.W A A i) = (∏ i ∈ S, b.W A F i) *
      ∏ i ∈ A \ F, (1-b.rho i) := by
  have hh : A \ F ⊆ S := Finset.Subset.trans Finset.sdiff_subset hA
  exact ⟨replace_product hh (fun _ hi => (b.jump_at hi).1)
    (fun _ hi => (b.exact_step_at hi).1),
    replace_product hh (fun _ hi => (b.jump_at hi).2)
    (fun _ hi => (b.exact_step_at hi).2)⟩

def delta (z v : ℕ) (S A F : Finset ι) : ℚ :=
  ((z:ℚ)/v-1)*(∏ i ∈ S, b.ratio A F i)

theorem delta_mul {v : ℕ} (hv : 0 < v) (z : ℕ) (S A F : Finset ι) :
    v*(∏ i ∈ S, b.W A F i)*b.delta z v S A F =
    ((z:ℚ)-v)*(∏ i ∈ S, b.U A F i) := by
  have h : (∏ i ∈ S, b.W A F i)*(∏ i ∈ S,b.ratio A F i) = ∏ i ∈ S,b.U A F i := by
    rw [←Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold ratio
    exact mul_div_cancel₀ _ (b.basic_at A F i).2.1.ne'
  unfold delta
  rw [←h]
  field_simp

theorem mass_bound {z v : ℕ} (hA : A ⊆ S) (hv : 0 < v)
    (hd : 0 ≤ b.delta z v S A F) (he : b.state z v S A F = 0) :
    b.state z v S A A ≤ (v:ℚ)*(∏ i ∈ S,b.W A F i)*
      ∑ i ∈ A \ F, gain (b.delta z v S A F) (b.R i) (b.rho i) := by
  have ht : ∀ i ∈ A \ F, 0 ≤ b.rho i ∧ b.rho i ≤ 1 ∧ 0 < b.R i := by
    intro i hi
    obtain ⟨_,_,hr,_,_,hρ,_⟩ := b.marked_at hi
    exact ⟨hρ.le,b.rho_le i,hr⟩
  have hw : 0 < ∏ i ∈ S,b.W A F i :=
    Finset.prod_pos fun i _ => (b.basic_at A F i).2.1
  apply le_trans _ (weighted_mass ht
    (mul_nonneg (Nat.cast_nonneg v) hw.le) hd)
  rw [state_eq] at he ⊢
  rw [(b.product_step hA F).1,(b.product_step hA F).2,b.delta_mul hv]
  linarith only [he]

end Factors
end OddRank

namespace OddRank.Factors

variable {ι : Type*} [DecidableEq ι] (b : Factors ι)
variable {S A F : Finset ι} {z v t : ℕ}

theorem pos_delta (hl : 1 ≤ (z:ℚ)/v-1) (S A F : Finset ι) :
    0 ≤ b.delta z v S A F := by
  unfold delta
  have hh := at_least_one (S:=S) (r:=b.ratio A F) fun i _ => (b.basic_at A F i).2.2.2.2
  exact mul_nonneg (zero_le_one.trans hl) (zero_le_one.trans hh)

theorem state_singular (hA : A ⊆ S) (hne : (A \ F).Nonempty)
    (ht : 0 < t) (hv : 0 < v) (hr : 2 ≤ S.card)
    (hl : 1 ≤ (z:ℚ)/v-1) (ht' : (t:ℚ)-1 ≤ (z:ℚ)/v-1)
    (hbig : 3 ≤ S.card ∨ (3/2:ℚ) ≤ (z:ℚ)/v-1)
    (hm : ∀ i, b.p i ∣ z → b.p i ∣ t)
    (he : b.state z v S A F = 0) (he' : 0 ≤ b.state z v S A A) :
    ∃ i ∈ A \ F, A \ F = {i} ∧ t < b.p i ∧ b.p i ∣ b.c i ∧
      (∀ j ∈ S, j ≠ i → b.c j+2 ≤ b.p i) := by
  have hi : A \ F ⊆ S := Finset.Subset.trans Finset.sdiff_subset hA
  have hδ := b.pos_delta hl S A F
  have hw : 0 < (v:ℚ)*(∏ i ∈ S,b.W A F i) :=
    mul_pos (by positivity) (Finset.prod_pos fun i _ => (b.basic_at A F i).2.1)
  have hc := nonneg_of_mul_nonneg_right (he'.trans (b.mass_bound hA hv hδ he)) hw
  obtain ⟨h₁,h₂⟩ := pair_dominance (r:=b.ratio A F)
    (fun i _ => (b.basic_at A F i).2.2.2.2) hr hbig hl ht'
  refine isolated_charge hi hne ht hδ (fun j _ =>
      ⟨lt_of_lt_of_le (by decide) (b.hc j),(b.basic_at A F j).2.2.2.1⟩)
    (fun _ hj => b.marked_at hj)
    (fun i hj => h₁ i (hi hj)) (fun i hj => h₂ i (hi hj)) ?_ hc
  intro k hk hk'
  exact (b.state_mod hA he hk hk').imp_left (hm k)

end OddRank.Factors

namespace OddRank.Factors

variable {ι : Type*} [DecidableEq ι] (b : Factors ι)
variable {A S F A' F' : Finset ι} {i : ι} {z v : ℕ}

theorem active_bounds (F : Finset ι) (hi : i ∈ A) :
    1 < b.U A F i ∧ 1 ≤ 4*(b.p i:ℚ)*(b.U A F i-1) ∧ 1/(b.c i:ℚ) ≤ b.W A F i := by
  have hp : 3 ≤ (b.p i:ℚ) := by exact_mod_cast b.hp i
  have hc : 2 ≤ (b.c i:ℚ) := by exact_mod_cast b.hc i
  obtain ⟨x,hx,hx',hu,hw⟩ := b.active_at F hi
  rw [hu,hw]
  exact ⟨(wt_bounds hp hc hx hx').1,(wt_bounds hp hc hx hx').2.2.2,
    (sg_bounds hp hc hx hx').2.2.1⟩

theorem state_extend (hA : A ⊆ A') (hA' : A' ⊆ S) (hne : A ≠ A')
    (hF : ∀ i ∈ A, i ∈ F ↔ i ∈ F') (h : v < z) :
    b.state z v S A' F' < b.state z v S A F := by
  have hmono : ∀ i, b.U A F i ≤ b.U A' F' i ∧ b.W A F i ≤ b.W A' F' i := by
    intro i
    by_cases hi : i ∈ A
    · simp only [U,W,readAt,if_pos hi,if_pos (hA hi),hF i hi,le_refl,and_self]
    · obtain ⟨hu,hw⟩ := b.omit_at F hi
      rw [hu,hw]
      by_cases hi' : i ∈ A'
      · exact ⟨(b.active_bounds F' hi').1.le,(b.active_bounds F' hi').2.2⟩
      · rw [(b.omit_at F' hi').1,(b.omit_at F' hi').2]
        exact ⟨le_rfl,le_rfl⟩
  have hlt : ∃ i ∈ S, b.U A F i < b.U A' F' i := by
    obtain ⟨i,hi,hi'⟩ : ∃ i ∈ A', i ∉ A := by
      by_contra! hsub
      exact hne (Finset.Subset.antisymm hA (fun {j} hj => hsub j hj))
    exact ⟨i,hA' hi,by rw [(b.omit_at F hi').1]; exact (b.active_bounds F' hi).1⟩
  have hu : (∏ i ∈ S,b.U A F i) < ∏ i ∈ S,b.U A' F' i := Finset.prod_lt_prod
    (fun i _ => zero_lt_one.trans_le (b.basic_at A F i).1) (fun i _ => (hmono i).1) hlt
  have hw : (∏ i ∈ S,b.W A F i) ≤ ∏ i ∈ S,b.W A' F' i := Finset.prod_le_prod
    (fun i _ => (b.basic_at A F i).2.1.le) (fun i _ => (hmono i).2)
  have hv : (v:ℚ) < z := by exact_mod_cast h
  rw [state_eq,state_eq]
  linarith only [mul_lt_mul_of_pos_left hu (sub_pos.mpr hv),
    mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg v)]

theorem exact_nonneg (hA : A ⊆ S) (h : v < z) (hfull : 0 ≤ b.state z v S S S) :
    0 ≤ b.state z v S A A := by
  by_cases he : A=S
  · rwa [he]
  exact hfull.trans (b.state_extend (F:=A) (F':=S) hA (Finset.Subset.refl S) he
    (fun _ hi => ⟨fun _ => hA hi,fun _ => hi⟩) h).le

theorem exact_rise {i : ι} (hi : i ∈ S) :
    1 ≤ 4*(b.p i:ℚ)*((∏ j ∈ S,b.U S S j)-1) := by
  have h : 1 ≤ ∏ j ∈ S.erase i,b.U S S j :=
    Finset.one_le_prod fun j _ => (b.basic_at S S j).1
  have hh : b.U S S i ≤ ∏ j ∈ S,b.U S S j := by
    rw [←Finset.mul_prod_erase _ _ hi]
    exact le_mul_of_one_le_right (zero_le_one.trans (b.basic_at S S i).1) h
  exact (b.active_bounds S hi).2.1.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hh]) (by positivity))

end OddRank.Factors

namespace OddRank

theorem center_small {p t c V : ℕ} (h : 3 ≤ t) (hp : t < p)
    (hc : p ≤ c) (hv : V+1=2^t) :
    4*p*V < t*p^c := by
  have hl : 4 ≤ 2^t := by
    exact (show 2^2 ≤ 2^t from Nat.pow_le_pow_right (by decide) (by omega))
  have hh : 4*V < p^t := calc
    _ < 4*2^t := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
    _ ≤ 2^t*2^t := Nat.mul_le_mul_right _ hl
    _ = (2*2)^t := (mul_pow _ _ _).symm
    _ ≤ p^t := Nat.pow_le_pow_left (by omega) t
  calc
    _ = p*(4*V) := by ring
    _ < p*p^t := Nat.mul_lt_mul_of_pos_left hh (by omega)
    _ = p^(t+1) := (pow_succ' _ _).symm
    _ ≤ p^c := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ t*p^c := Nat.le_mul_of_pos_left _ (by omega)

namespace Factors

variable {ι : Type*} [DecidableEq ι] (b : Factors ι)
variable {S A F : Finset ι} {i : ι} {C V t z v : ℕ}

theorem unmarked (hn : ¬(A \ F).Nonempty) (z v : ℕ) (S : Finset ι) :
    b.state z v S A F = b.state z v S A A := by
  have nh : ∀ i, i ∉ A \ F := fun i hi => hn ⟨i,hi⟩
  have hu : b.U A A=b.U A F := funext fun i => (b.exact_step_at (nh i)).1
  have hw : b.W A A=b.W A F := funext fun i => (b.exact_step_at (nh i)).2
  rw [state_eq,state_eq,hu,hw]

theorem center_eq (hc : C=t*(V+1)) (h : b.state C V S S S = 0) :
    (V:ℚ)*b.state t 1 S S S = t*((∏ i ∈ S,b.U S S i)-1) := by
  have hh : (C:ℚ) = (t:ℚ)*(V+1) := by exact_mod_cast hc
  rw [state_eq,hh] at h
  rw [state_eq]
  push_cast
  linarith only [h]

theorem single_bound (hA : A ⊆ S) (hs : A \ F = {i}) (hv : 0 < v)
    (hl : 1 ≤ (z:ℚ)/v-1) (he : b.state z v S A F=0) :
    b.state z v S A A ≤ v*b.rho i := by
  have hi : i ∈ A \ F := hs.symm ▸ Finset.mem_singleton_self _
  have hd := b.pos_delta hl S A F
  have hb := b.mass_bound hA hv hd he
  rw [hs,Finset.sum_singleton] at hb
  have hw : ∏ j ∈ S,b.W A F j ≤ 1 := Finset.prod_le_one
    (fun j _ => (b.basic_at A F j).2.1.le) (fun j _ => (b.basic_at A F j).2.2.1.le)
  have hw' : 0 < (v:ℚ)*∏ j ∈ S,b.W A F j :=
    mul_pos (by positivity) (Finset.prod_pos fun j _ => (b.basic_at A F j).2.1)
  obtain ⟨_,_,hR,_,_,hρ,_⟩ := b.marked_at hi
  have hg : gain (b.delta z v S A F) (b.R i) (b.rho i) ≤ b.rho i := by
    unfold gain
    linarith only [mul_nonneg hρ.le (div_nonneg hd hR.le)]
  exact hb.trans ((mul_le_mul_of_nonneg_left hg hw'.le).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg v) hw) hρ.le))

theorem center_positive (_ht : 3 ≤ t) (_hv : V+1=2^t) (hc : C=t*(V+1))
    (he : b.state C V S S S=0) (hi : i ∈ S) :
    (t:ℚ) ≤ 4*(b.p i:ℚ)*V*b.state t 1 S S S := by
  rw [mul_assoc (4*(b.p i:ℚ)),b.center_eq hc he]
  linarith only [mul_le_mul_of_nonneg_left (b.exact_rise hi) (Nat.cast_nonneg t)]

theorem center_nonzero (ht : 3 ≤ t) (hv : V+1=2^t) (hc : C=t*(V+1))
    (he : b.state C V S S S=0) (hr : 2 ≤ S.card) (hA : A ⊆ S) :
    b.state t 1 S A F ≠ 0 := by
  intro h
  have hq : (3:ℚ) ≤ t := by exact_mod_cast ht
  have he₀ : 0 < b.state t 1 S S S := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<S.card by omega)
    exact pos_of_mul_pos_right ((show (0:ℚ)<t by linarith).trans_le
      (b.center_positive ht hv hc he hi)) (by positivity)
  have he₁ : b.state t 1 S S S ≤ b.state t 1 S A A := by
    by_cases hh : A=S
    · rw [hh]
    exact (b.state_extend (F:=A) (F':=S) hA (Finset.Subset.refl S) hh
      (fun _ hi => ⟨fun _ => hA hi,fun _ => hi⟩) (by omega : 1<t)).le
  have hn : (A \ F).Nonempty := by
    by_contra h₀
    rw [b.unmarked h₀] at h
    exact (he₀.trans_le he₁).ne' h
  have hl : 1 ≤ (t:ℚ)/↑(1:ℕ)-1 := by push_cast;linarith
  obtain ⟨i,hi,hs,hp,hd,_⟩ := b.state_singular (t:=t) hA hn (by omega) (by decide) hr hl
    (by simp) (Or.inr (by push_cast;linarith)) (fun _ => id) h (he₀.le.trans he₁)
  have hx := he₁.trans (b.single_bound hA hs (by decide) hl h)
  rw [Nat.cast_one,one_mul] at hx
  have hi' := hA (Finset.mem_sdiff.mp hi).1
  have hρ := (b.marked_at hi).2.2.2.2.2
  have hlt : 4*(b.p i:ℚ)*V < (t:ℚ)*(b.p i:ℚ)^(b.c i) := by
    exact_mod_cast center_small ht hp (Nat.le_of_dvd (by have := b.hc i;omega) hd) hv
  have hh := mul_lt_mul_of_pos_right hlt hρ.1
  rw [mul_assoc (t:ℚ),mul_comm ((b.p i:ℚ)^(b.c i)) (b.rho i),hρ.2,mul_one] at hh
  exact hh.not_ge ((b.center_positive ht hv hc he hi').trans
    (mul_le_mul_of_nonneg_left hx (by positivity)))

end Factors
end OddRank

namespace OddRank

variable {ι : Type*} [DecidableEq ι]

/-- Pay cubic cost to activate a prime, quadratic to fix its power.
    Each status change is charged once, independent of either ordering. -/
theorem state_bound {S : Finset ι} {p m : ι → ℕ} {G K T : ℕ}
    (h : GapLaw S p m G K T) (n : ℕ) (A F : Finset ι) (ha : A ⊆ S) (hf : F ⊆ A)
    (hn : S.card-A.card + (S.card-F.card) < n) :
    T ≤ (K*den G p m A F)^(3^(S.card-A.card)*2^(S.card-F.card)) := by
  induction n generalizing A F with
  | zero => omega
  | succ n ih =>
    by_cases ht : T ≤ K*den G p m A F
    · exact ht.trans (Nat.le_self_pow (by positivity) _)
    rcases advance h ha hf (lt_of_not_ge ht) with ⟨i,hi,hnA,hp⟩|⟨i,hi,hnF,hm⟩
    · have ha' := Finset.insert_subset hi ha
      have hc := Finset.card_le_card ha'
      have hA : S.card-A.card=S.card-(insert i A).card+1 := by
        rw [Finset.card_insert_of_notMem hnA] at hc ⊢
        omega
      have hz := ih (insert i A) F ha'
        (Finset.Subset.trans hf (Finset.subset_insert _ _)) (by omega)
      have hb : K*den G p m (insert i A) F ≤ (K*den G p m A F)^3 := by
        rw [den_activate hnA,←mul_assoc]
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          ((Nat.sub_le (p i) 1).trans hp) 2)).trans_eq (by ring)
      rw [hA,pow_succ',mul_assoc, pow_mul]
      exact hz.trans (Nat.pow_le_pow_left hb _)
    · have hf' := Finset.insert_subset hi hf
      have hc := Finset.card_le_card (Finset.Subset.trans hf' ha)
      have hF : S.card-F.card=S.card-(insert i F).card+1 := by
        rw [Finset.card_insert_of_notMem hnF] at hc ⊢
        omega
      have hz := ih A (insert i F) ha hf' (by omega)
      have hb : K*den G p m A (insert i F) ≤ (K*den G p m A F)^2 := by
        rw [den_fix hnF,←mul_assoc,pow_two]
        exact Nat.mul_le_mul_left _ hm
      rw [hF,pow_succ',mul_left_comm _ 2,pow_mul]
      exact hz.trans (Nat.pow_le_pow_left hb _)

theorem joint_cutoff {S : Finset ι} {p m : ι → ℕ} {G K T : ℕ}
    (h : GapLaw S p m G K T) : T ≤ (K*G)^(6^S.card) := by
  have hh := state_bound h (S.card+S.card+1) ∅ ∅ (Finset.empty_subset _)
    (Finset.empty_subset _) (by simp)
  simpa [den,←mul_pow] using hh

end OddRank

namespace OddRank

variable {ι : Type*} [DecidableEq ι]

/-- An initial centered gap can hand off to an ordinary gap at the first
    state that pays for V. This costs one square, not a second full run. -/
theorem transfer_state {S : Finset ι} {p m : ι → ℕ} {G K T V : ℕ}
    (hc : GapLaw S p m G K (min V T))
    (ha : GapLaw S p m G (K*(V+1)) T)
    (n : ℕ) (A F : Finset ι) (hA : A ⊆ S) (hF : F ⊆ A)
    (hn : S.card-A.card + (S.card-F.card) < n) :
    T ≤ (2*(K*den G p m A F)^2)^(3^(S.card-A.card)*2^(S.card-F.card)) := by
  induction n generalizing A F with
  | zero => omega
  | succ n ih =>
    set x := K*den G p m A F
    by_cases ht : T ≤ x
    · exact ht.trans ((show x ≤ 2*x^2 by nlinarith [Nat.le_self_pow (by decide : 2≠0) x]).trans
        (Nat.le_self_pow (by positivity) _))
    by_cases hv : V ≤ x
    · have hh := state_bound ha _ A F hA hF hn
      apply hh.trans
      apply Nat.pow_le_pow_left
      rw [mul_right_comm]
      change x*(V+1) ≤ 2*x^2
      nlinarith only [Nat.mul_le_mul_left x hv,Nat.le_self_pow (by decide : 2≠0) x]
    rcases advance hc hA hF (lt_min (lt_of_not_ge hv) (lt_of_not_ge ht)) with
      ⟨i,hi,hnA,hp⟩|⟨i,hi,hnF,hm⟩
    · have ha' := Finset.insert_subset hi hA
      have hsize := Finset.card_le_card ha'
      have hstep : S.card-A.card=S.card-(insert i A).card+1 := by
        rw [Finset.card_insert_of_notMem hnA] at hsize ⊢
        omega
      have hz := ih (insert i A) F ha'
        (Finset.Subset.trans hF (Finset.subset_insert _ _)) (by omega)
      have hb : K*den G p m (insert i A) F ≤ x^3 := by
        rw [den_activate hnA,←mul_assoc]
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          ((Nat.sub_le (p i) 1).trans hp) 2)).trans_eq (by dsimp [x];ring)
      rw [hstep,pow_succ' 3 (S.card-(insert i A).card),mul_assoc 3, pow_mul (2*x^2)]
      apply hz.trans
      apply Nat.pow_le_pow_left
      exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hb 2)).trans (by nlinarith)
    · have hf' := Finset.insert_subset hi hF
      have hsize := Finset.card_le_card (Finset.Subset.trans hf' hA)
      have hstep : S.card-F.card=S.card-(insert i F).card+1 := by
        rw [Finset.card_insert_of_notMem hnF] at hsize ⊢
        omega
      have hz := ih A (insert i F) hA hf' (by omega)
      have hb : K*den G p m A (insert i F) ≤ x^2 := by
        rw [den_fix hnF,←mul_assoc, pow_two]
        exact Nat.mul_le_mul_left _ hm
      rw [hstep,pow_succ' 2 (S.card-(insert i F).card),mul_left_comm _ 2,pow_mul (2*x^2)]
      apply hz.trans
      apply Nat.pow_le_pow_left
      exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hb 2)).trans (by nlinarith)

theorem transfer_cutoff {S : Finset ι} {p m : ι → ℕ} {G K T V : ℕ}
    (hc : GapLaw S p m G K (min V T)) (ha : GapLaw S p m G (K*(V+1)) T) :
    T ≤ (2*(K*G)^2)^(6^S.card) := by
  have hh := transfer_state hc ha (S.card+S.card+1) ∅ ∅ (Finset.empty_subset _)
    (Finset.empty_subset _) (by simp)
  simpa [den,←mul_pow] using hh

end OddRank

namespace OddRank

theorem double_delta {x a b z Z R u v w y : ℚ} (hx : 0 ≤ x) (hz : 0 ≤ Z)
    (ha : |a| ≤ 2*Z) (hb : |b| ≤ 2*Z)
    (he : x*|z-a*u-b*v| ≤ 4*Z*R)
    (hu : x*|u-w| ≤ R) (hv : x*|v-y| ≤ R) :
    x*|z-a*w-b*y| ≤ 8*Z*R := by
  rw [show z-a*w-b*y=z-a*u-b*v+a*(u-w)+b*(v-y) by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hx).trans
  rw [mul_add,abs_mul,mul_left_comm x |b|]
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (abs_add_le _ _) hx)
    (mul_le_mul hb hv (mul_nonneg hx (abs_nonneg _)) (by positivity)))
  rw [mul_add,abs_mul,mul_left_comm x |a|]
  exact (add_le_add (add_le_add he
    (mul_le_mul ha hu (mul_nonneg hx (abs_nonneg _)) (by positivity))) (le_refl (2*Z*R))).trans_eq (by ring)

variable {ι : Type*} [DecidableEq ι]
variable {S A F : Finset ι} {p m c : ι → ℕ}

def frameValue (u v : ∀ i, Channel (p i) (m i) (c i))
    (z a b : ℚ) (S A F : Finset ι) : ℚ :=
  z-a*joint u S A F-b*joint v S A F

theorem frame_scaled {D : ℕ} {z a b : ℚ}
    (u v : ∀ i, Channel (p i) (m i) (c i))
    (hz : Scaled D z) (ha : Scaled D a) (hb : Scaled D b)
    (hs : A ⊆ S) (hf : F ⊆ A) :
    Scaled (den (D*∏ i ∈ S, c i) p m A F) (frameValue u v z a b S A F) := by
  have h := ((hz.expand (den (∏ i ∈ S, c i) p m A F)).sub
    (ha.mul (joint_scaled u hs hf))).sub (hb.mul (joint_scaled v hs hf))
  simpa only [den,frameValue,mul_assoc] using h

def rate (S : Finset ι) (Z : ℕ) := 8*Z*4^S.card

theorem frame_law {D T Z : ℕ} {z a b : ℚ}
    (u v : ∀ i, Channel (p i) (m i) (c i))
    (hz : Scaled D z) (ha : Scaled D a) (hb : Scaled D b)
    (hD : 0 < D) (hc : ∀ i ∈ S, 0 < c i) (hp : ∀ i ∈ S, 1 < p i)
    (hm : ∀ i ∈ S, 0 < m i)
    (ha' : |a| ≤ 2*(Z:ℚ)) (hb' : |b| ≤ 2*(Z:ℚ))
    (he : ∀ x : ℕ, 0 < x → x ≤ T →
      (x:ℚ)*|frameValue u v z a b S S S| ≤ 4*Z*(4:ℚ)^S.card)
    (hn : ∀ A F, A ⊆ S → F ⊆ A → frameValue u v z a b S A F = 0 →
      T ≤ rate S Z * den (D*∏ i ∈ S, c i) p m A F) :
      GapLaw S p m (D*∏ i ∈ S, c i) (rate S Z) T := by
  intro A F hA hF ht x hx hxT h₁ h₂
  have hnz : frameValue u v z a b S A F ≠ 0 := fun h => ht.not_ge (hn A F hA hF h)
  have hd : 0 < den (D*∏ i ∈ S, c i) p m A F := by
    unfold den
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hD (Finset.prod_pos hc)) ?_) ?_
    · exact Finset.prod_pos fun i hi => pow_pos (by have := hp i (hA hi);omega) _
    · exact Finset.prod_pos fun i hi => hm i (hA (hF hi))
  obtain ⟨w,hw,hw'⟩ := (frame_scaled u v hz ha hb hA hF).nonzero hd hnz
  refine ⟨_,w,hw,hw',?_⟩
  unfold frameValue rate
  push_cast
  exact double_delta (Nat.cast_nonneg x) (Nat.cast_nonneg Z) ha' hb' (he x hx hxT)
    (joint_delta u h₁ h₂) (joint_delta v h₁ h₂)

theorem frame_bound {D T Z : ℕ} {z a b : ℚ}
    (u v : ∀ i, Channel (p i) (m i) (c i))
    (hz : Scaled D z) (ha : Scaled D a) (hb : Scaled D b)
    (hD : 0 < D) (hc : ∀ i ∈ S, 0 < c i) (hp : ∀ i ∈ S, 1 < p i)
    (hm : ∀ i ∈ S, 0 < m i)
    (ha' : |a| ≤ 2*(Z:ℚ)) (hb' : |b| ≤ 2*(Z:ℚ))
    (he : ∀ x : ℕ, 0 < x → x ≤ T →
      (x:ℚ)*|frameValue u v z a b S S S| ≤ 4*Z*(4:ℚ)^S.card)
    (hn : ∀ A F, A ⊆ S → F ⊆ A → frameValue u v z a b S A F = 0 →
      T ≤ rate S Z * den (D*∏ i ∈ S, c i) p m A F) :
    T ≤ (rate S Z * (D*∏ i ∈ S, c i))^(6^S.card) := by
  exact joint_cutoff (frame_law u v hz ha hb hD hc hp hm ha' hb' he hn)

end OddRank

namespace OddRank

theorem Scaled.of_nat (d z : ℕ) : Scaled d z :=
  ⟨(d:ℤ)*z, by push_cast; rfl⟩

variable {ι : Type*} [DecidableEq ι] {S A F : Finset ι}

omit [DecidableEq ι] in
theorem pay_full {p m : ι → ℕ} {G K : ℕ} (hG : 0 < G)
    (hp : ∀ i ∈ S, 1 < p i) (hk : 0 < K) :
    (∏ i ∈ S, m i) ≤ K*den G p m S S := by
  have hh : 0 < ∏ i ∈ S,(p i-1)^2 :=
    Finset.prod_pos fun i hi => pow_pos (Nat.sub_pos_of_lt (hp i hi)) _
  unfold den
  rw [←mul_assoc]
  exact Nat.le_mul_of_pos_left _ (by positivity)

omit [DecidableEq ι] in
theorem rate_pos {z : ℕ} (hz : 0 < z) (S : Finset ι) : 0 < rate S z := by
  unfold rate; positivity

omit [DecidableEq ι] in
theorem rate_transfer {z V t : ℕ} (h : z=t*(V+1)) (S : Finset ι) :
    rate S z = rate S t*(V+1) := by
  unfold rate;rw [h];ring

omit [DecidableEq ι] in
theorem GapLaw.reduce {p m : ι → ℕ} {G K T T' : ℕ} (ht : T' ≤ T)
    (h : GapLaw S p m G K T) : GapLaw S p m G K T' := by
  intro A F hA hF hx x h₁ h₂
  exact h A F hA hF (hx.trans_le ht) x h₁ (h₂.trans ht)

namespace Factors

variable (b : Factors ι) {T z v C V t : ℕ}

omit [DecidableEq ι] in
theorem coef_pos (S : Finset ι) : 0 < ∏ i ∈ S,b.c i :=
  Finset.prod_pos fun i _ => lt_of_lt_of_le (by decide) (b.hc i)

omit [DecidableEq ι] in
theorem cost_pos (S A F : Finset ι) :
    0 < den (∏ i ∈ S,b.c i) b.p b.m A F := by
  unfold den
  refine Nat.mul_pos (Nat.mul_pos (b.coef_pos S) ?_) ?_
  · exact Finset.prod_pos fun i _ => pow_pos (by have := b.hp i; omega) _
  · exact Finset.prod_pos fun i _ => b.hm i

theorem strict_law (hv : v ≤ z)
    (he : ∀ x : ℕ, 0 < x → x ≤ T →
      (x:ℚ)*|b.state z v S S S| ≤ 4*z*(4:ℚ)^S.card)
    (hn : ∀ A F, A ⊆ S → F ⊆ A → b.state z v S A F = 0 →
      T ≤ rate S z * den (∏ i ∈ S, b.c i) b.p b.m A F) :
    GapLaw S b.p b.m (∏ i ∈ S,b.c i) (rate S z) T := by
  have h' : (v:ℚ) ≤ z := by exact_mod_cast hv
  have hz : |(z:ℚ)-v| ≤ 2*(z:ℚ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr h')]
    linarith only [show 0≤(v:ℚ) from Nat.cast_nonneg _,show 0≤(z:ℚ) from Nat.cast_nonneg _]
  have hv' : |(v:ℚ)| ≤ 2*(z:ℚ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg v)]
    linarith only [h',show 0≤(z:ℚ) from Nat.cast_nonneg _]
  have hn' : ∀ A F, A ⊆ S → F ⊆ A → b.state z v S A F = 0 →
      T ≤ rate S z * den (1*∏ i ∈ S, b.c i) b.p b.m A F := by simpa only [one_mul] using hn
  simpa only [one_mul] using frame_law (T:=T) (S:=S) b.first b.second
    (Scaled.of_nat 1 z) ((Scaled.of_nat 1 z).sub (Scaled.of_nat 1 v))
    (Scaled.of_nat 1 v) (by decide)
    (fun i _ => by have := b.hc i; omega)
    (fun i _ => by have := b.hp i; omega) (fun i _ => b.hm i) hz hv' he hn'

theorem actual_range (S : Finset ι) :
    1 ≤ (∏ i ∈ S,b.U S S i) ∧ (∏ i ∈ S,b.U S S i) ≤ (4:ℚ)^S.card := by
  refine ⟨Finset.one_le_prod fun i _ => (b.basic_at S S i).1,?_⟩
  have hx := (product_delta (u:=b.U S S) (v:=b.U S S) (s:=S)
      (show (0:ℚ) ≤ 0 by rfl) (by
    intro i hi
    have hh : |b.U S S i| ≤ 2 := by
      simpa [U,readAt,hi] using (b.first i).hv
    exact ⟨hh,hh,by simp⟩)).1
  exact (le_abs_self _).trans hx

theorem center_law (ht : 0 < t) (hv : V+1=2^t) (hc : C=t*(V+1))
    (he : b.state C V S S S=0) (hr : 2 ≤ S.card) :
    GapLaw S b.p b.m (∏ i ∈ S,b.c i) (rate S t) V := by
  have hV : 0 < V := by
    have : 2^1 ≤ 2^t := Nat.pow_le_pow_right (by decide) ht
    omega
  refine b.strict_law ht ?_ ?_
  · intro x _ hx
    have h₁ : 0 ≤ b.state t 1 S S S := by
      apply nonneg_of_mul_nonneg_right _ (show 0 < (V:ℚ) by positivity)
      rw [b.center_eq hc he]
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (b.actual_range S).1)
    rw [abs_of_nonneg h₁]
    apply (mul_le_mul_of_nonneg_right (by exact_mod_cast hx : (x:ℚ) ≤ V) h₁).trans
    rw [b.center_eq hc he]
    linarith only [mul_le_mul_of_nonneg_left (b.actual_range S).2 (Nat.cast_nonneg t),
      show 0≤(t:ℚ) from Nat.cast_nonneg _, mul_nonneg (show 0 ≤ (t:ℚ) from Nat.cast_nonneg t)
        (show 0 ≤ (4:ℚ)^S.card by positivity)]
  · intro A F hA _ hs
    by_cases h3 : 3 ≤ t
    · exact (b.center_nonzero h3 hv hc he hr hA hs).elim
    have hv' : V+1 ≤ 2^2 := hv.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    apply le_trans _ (Nat.le_mul_of_pos_right (rate S t) (b.cost_pos S A F))
    unfold rate
    exact (show V ≤ 8*t by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))

def singular (C V : ℕ) (S : Finset ι) : Prop :=
  ∃ A F : Finset ι, A ⊆ S ∧ F ⊆ A ∧ (A \ F).Nonempty ∧ b.state C V S A F = 0

theorem ordinary_law (hV : V < C) (he : b.state C V S S S=0)
    (hn : ¬b.singular C V S) :
    GapLaw S b.p b.m (∏ i ∈ S,b.c i) (rate S C) (∏ i ∈ S,b.m i) := by
  refine b.strict_law hV.le ?_ ?_
  · intro x _ _
    rw [he,abs_zero,mul_zero]
    positivity
  · intro A F hA hF hs
    have hn' : ¬(A \ F).Nonempty := fun hi => hn ⟨A,F,hA,hF,hi,hs⟩
    rw [b.unmarked hn'] at hs
    have hFA : F=A := Finset.Subset.antisymm hF (by
      intro i hi
      by_contra h
      exact hn' ⟨i,Finset.mem_sdiff.mpr ⟨hi,h⟩⟩)
    have hAS : A=S := by
      by_contra hd
      have hh := b.state_extend (F:=A) (F':=S) hA (Finset.Subset.refl S)
        hd (fun _ hi => ⟨fun _ => hA hi,fun _ => hi⟩) hV
      rw [he,hs] at hh
      exact lt_irrefl _ hh
    rw [hFA,hAS]
    exact pay_full (b.coef_pos S) (fun i _ => by have := b.hp i; omega)
      (rate_pos (by omega) S)

theorem ordinary_bounds (ht : 0 < t) (hv : V+1=2^t) (hc : C=t*(V+1))
    (he : b.state C V S S S=0) (hr : 2 ≤ S.card) (hn : ¬b.singular C V S) :
    V ≤ (rate S t * (∏ i ∈ S,b.c i))^(6^S.card) ∧
    (∏ i ∈ S,b.m i) ≤ (2*(rate S t * (∏ i ∈ S,b.c i))^2)^(6^S.card) := by
  have hV : V < C := by rw [hc];exact Nat.le_mul_of_pos_left _ ht
  have h₁ := b.center_law ht hv hc he hr
  have h₂ := b.ordinary_law hV he hn
  rw [rate_transfer hc] at h₂
  exact ⟨joint_cutoff h₁,transfer_cutoff (GapLaw.reduce (min_le_left _ _) h₁) h₂⟩

end Factors
end OddRank

namespace OddRank
variable {ι : Type*} [DecidableEq ι]

/-- The recovery without any leading approximation: pay the active
    prime polynomial and true power together. -/
def ExactGap (S : Finset ι) (p m : ι → ℕ) (G K T : ℕ) : Prop :=
  ∀ A : Finset ι, A ⊆ S →
    K * den G p m A A < T →
    ∀ x : ℕ, 0 < x → x ≤ T →
      (∀ i ∈ S, i ∉ A → x ≤ p i) →
      ∃ (q : ℚ) (z : ℤ), z ≠ 0 ∧ (den G p m A A : ℚ)*q = z ∧ (x:ℚ)*|q| ≤ K

theorem exact_advance {S A : Finset ι} {p m : ι → ℕ} {G K T : ℕ}
    (h : ExactGap S p m G K T) (ha : A ⊆ S)
    (ht : K*den G p m A A < T) :
    ∃ i ∈ S, i ∉ A ∧ p i ≤ K*den G p m A A := by
  by_contra hno
  have h₁ : ∀ i ∈ S, i ∉ A → K*den G p m A A + 1 ≤ p i := by
    intro i hi hn
    exact Nat.succ_le_of_lt (lt_of_not_ge fun e => hno ⟨i,hi,hn,e⟩)
  obtain ⟨q,z,hz,he,hb⟩ := h A ha ht _ (Nat.succ_pos _) ht h₁
  exact Nat.not_succ_le_self _ (integral_gap hz he hb)

theorem exact_bound {S : Finset ι} {p m : ι → ℕ} {G K T L : ℕ}
    (h : ExactGap S p m G K T)
    (hp : ∀ i ∈ S, 0 < p i) (hm : ∀ i ∈ S, m i ≤ p i^(L-1)) :
    T ≤ (K*G)^((L+3)^S.card) := by
  have hh : ∀ n : ℕ, ∀ A : Finset ι, A ⊆ S → S.card-A.card < n →
      T ≤ (K*den G p m A A)^((L+3)^(S.card-A.card)) := by
    intro n
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro A ha hn
      by_cases ht : T ≤ K*den G p m A A
      · exact ht.trans (Nat.le_self_pow (by positivity) _)
      obtain ⟨i,hi,hA,hp'⟩ := exact_advance h ha (lt_of_not_ge ht)
      have ha' := Finset.insert_subset hi ha
      have hc := Finset.card_le_card ha'
      have hF : S.card-A.card=S.card-(insert i A).card+1 := by
        rw [Finset.card_insert_of_notMem hA] at hc ⊢
        omega
      have hx := ih (insert i A) ha' (by omega)
      set Y := K*den G p m A A
      have hv : 0<Y := (hp i hi).trans_le hp'
      have hb : K*den G p m (insert i A) (insert i A) ≤ Y^(L+3) := by
        rw [den_fix hA,den_activate hA,←mul_assoc,←mul_assoc]
        change Y*(p i-1)^2*m i ≤ _
        have hl : m i ≤ Y^L :=
          ((hm i hi).trans (Nat.pow_le_pow_left hp' _)).trans
            (Nat.pow_le_pow_right hv (Nat.sub_le _ _))
        have hr : (p i-1)^2 ≤ Y^2 := Nat.pow_le_pow_left ((Nat.sub_le _ _).trans hp') _
        exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hl).trans_eq
          (by rw [pow_add];ring)
      rw [hF,pow_succ',pow_mul]
      exact hx.trans (Nat.pow_le_pow_left hb _)
  simpa [den] using hh (S.card+1) ∅ (Finset.empty_subset _) (by simp)

end OddRank

namespace OddRank
variable {ι : Type*} [DecidableEq ι]
variable {S : Finset ι} {H B X A F : Finset ι} {x : ℕ}
variable {p m c : ι → ℕ}

/-- Compare three-level states with a common frozen frame H,B. Only
    changed coordinates in X need a scale assumption. -/
theorem frozen_delta (a : ∀ i, Channel (p i) (m i) (c i))
    (hd : ∀ i ∈ X, i ∉ H) (hA : A ⊆ X) (hF : F ⊆ A) (hB : B ⊆ H)
    (h₁ : ∀ i ∈ X, i ∉ A → x ≤ p i) (h₂ : ∀ i ∈ A, i ∉ F → x ≤ m i) :
    (x:ℚ)*|joint a S (H∪X) (B∪X) - joint a S (H∪A) (B∪F)| ≤ (4:ℚ)^S.card := by
  unfold joint
  apply (product_delta (Nat.cast_nonneg x) ?_).2
  intro i _
  by_cases hi : i ∈ X
  · have hi' := hd i hi
    have hi'' : i ∉ B := fun hb => hi' (hB hb)
    simp only [readAt, Finset.mem_union, hi',hi'',hi,false_or,if_true]
    refine ⟨(a i).hv,?_⟩
    by_cases ha : i ∈ A
    · by_cases hf : i ∈ F
      · simpa [ha,hf] using (a i).hv
      · simp only [if_pos ha,if_neg hf]
        exact ⟨(a i).hl,(mul_le_mul_of_nonneg_right
          (by exact_mod_cast h₂ i ha hf : (x:ℚ) ≤ m i) (abs_nonneg _)).trans (a i).hm⟩
    · simp only [if_neg ha]
      exact ⟨(a i).ho,(mul_le_mul_of_nonneg_right
        (by exact_mod_cast h₁ i hi ha : (x:ℚ) ≤ p i) (abs_nonneg _)).trans (a i).hp⟩
  · have hi' : i ∉ A := fun h => hi (hA h)
    have hi'' : i ∉ F := fun h => hi' (hF h)
    by_cases h : i ∈ H
    · by_cases h' : i ∈ B
      · simpa [readAt,hi,hi',hi'',h,h'] using (a i).hv
      · simpa [readAt,hi,hi',hi'',h,h'] using (a i).hl
    · simpa [readAt,hi,hi',hi'',h] using (a i).ho

namespace Factors
variable (b : Factors ι) {C V : ℕ}

theorem frozen_gap (hd : ∀ i ∈ X,i ∉ H) (hX : X ⊆ S)
    (hA : A ⊆ X) (hF : F ⊆ A) (hH : H ⊆ S) (hB : B ⊆ H)
    (h₁ : ∀ i ∈ X, i ∉ A → x ≤ b.p i) (h₂ : ∀ i ∈ A, i ∉ F → x ≤ b.m i)
    (hV : V < C) (he : b.state C V S (H∪X) (B∪X)=0)
    (hn : b.state C V S (H∪A) (B∪F)≠0) :
    ∃ (q : ℚ) (z : ℤ), z ≠ 0 ∧
      (den (∏ i ∈ S,b.c i) b.p b.m (H∪A) (B∪F) : ℚ)*q=z ∧ (x:ℚ)*|q| ≤ rate S C := by
  have ha := Finset.union_subset hH (Finset.Subset.trans hA hX)
  have hf := Finset.union_subset_union hB hF
  have hs : Scaled (den (∏ i ∈ S,b.c i) b.p b.m (H∪A) (B∪F))
      (b.state C V S (H∪A) (B∪F)) := by
    simpa only [one_mul, frameValue, state] using frame_scaled b.first b.second
      (Scaled.of_nat 1 C) ((Scaled.of_nat 1 C).sub (Scaled.of_nat 1 V))
      (Scaled.of_nat 1 V) ha hf
  obtain ⟨z,hz,hz'⟩ := hs.nonzero (b.cost_pos _ _ _) hn
  refine ⟨_,z,hz,hz',?_⟩
  have hv' : (V:ℚ) < C := by exact_mod_cast hV
  have h₃ : |(C:ℚ)-V| ≤ 2*(C:ℚ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hv'.le)]
    linarith only [show 0≤(V:ℚ) from Nat.cast_nonneg _,show 0≤(C:ℚ) from Nat.cast_nonneg _]
  have h₄ : |(V:ℚ)| ≤ 2*(C:ℚ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg V)]
    linarith only [hv',show 0≤(V:ℚ) from Nat.cast_nonneg _]
  have h₅ : (x:ℚ)*|b.state C V S (H∪X) (B∪X)| ≤ 4*C*(4:ℚ)^S.card := by
    rw [he,abs_zero,mul_zero]; positivity
  unfold rate state
  push_cast
  exact double_delta (Nat.cast_nonneg x) (Nat.cast_nonneg C) h₃ h₄ h₅
    (frozen_delta b.first hd hA hF hB h₁ h₂)
    (frozen_delta b.second hd hA hF hB h₁ h₂)

theorem exact_law (hV : V < C) (he : b.state C V S S S=0) :
    ExactGap S b.p b.m (∏ i ∈ S,b.c i) (rate S C) (∏ i ∈ S,b.m i) := by
  intro A hA ht x _ _ hx
  have hne : A ≠ S := by
    intro h
    subst A
    exact ht.not_ge (pay_full (b.coef_pos S) (fun i _ => by have := b.hp i;omega)
      (rate_pos (by omega) S))
  have hn : b.state C V S A A≠0 :=
    (he ▸ b.state_extend (F:=A) (F':=S) hA (Finset.Subset.refl S) hne
      (fun i hi => ⟨fun _ => hA hi, fun _ => hi⟩) hV : 0<b.state C V S A A).ne'
  simpa only [Finset.empty_union] using
    b.frozen_gap (H:=∅) (B:=∅) (X:=S) (A:=A) (F:=A) (S:=S) (V:=V) (C:=C)
      (by simp) (Finset.Subset.refl _) hA (Finset.Subset.refl _) (Finset.empty_subset _)
      (Finset.empty_subset _) hx (fun i hi hi' => (hi' hi).elim) hV
      (by simpa using he) (by simpa using hn)

end Factors
end OddRank

namespace OddRank.Factors

variable {ι : Type*} [DecidableEq ι] (b : Factors ι)
variable {A S F : Finset ι} {i : ι} {t V C : ℕ}

/-- A single marker is the only possible obstruction anywhere in the
    three-level cube. This isolates the two smallest-rank base cases. -/
def SingularLaw (t V C : ℕ) (S : Finset ι) : Prop :=
  ∀ A F : Finset ι, A ⊆ S → (A \ F).Nonempty → b.state C V S A F = 0 →
    ∃ i ∈ A \ F, A \ F = {i} ∧ t < b.p i ∧ b.p i ∣ b.c i ∧
      (∀ j ∈ S, j ≠ i → b.c j+2 ≤ b.p i)

omit [DecidableEq ι] in
theorem odd_cancel (hc : C=t*(V+1)) (hv : V+1=2^t)
    (i : ι) (h : b.p i ∣ C) : b.p i ∣ t := by
  rw [hc,hv] at h
  rcases (b.prime i).dvd_mul.mp h with h|h
  · exact h
  have hl := Nat.le_of_dvd (by decide : 0<2) ((b.prime i).dvd_of_dvd_pow h)
  have := b.hp i
  omega

theorem singular_law (ht : 0 < t) (hv : V+1=2^t) (hc : C=t*(V+1))
    (he : b.state C V S S S=0) (hr : 2 ≤ S.card) (hx : 3≤S.card ∨ 2≤t) :
    b.SingularLaw t V C S := by
  have hV : 0 < V := by
    have : 2^1 ≤ 2^t := Nat.pow_le_pow_right (by decide) ht
    omega
  have hC : V < C := by rw [hc]; exact Nat.le_mul_of_pos_left _ ht
  have hv' : 0 < (V:ℚ) := by positivity
  have h1 : (t:ℚ) ≤ (C:ℚ)/V := by
    rw [le_div_iff₀ hv']
    exact_mod_cast ((Nat.mul_le_mul_left t (Nat.le_succ V)).trans_eq hc.symm)
  have h2 : 2 ≤ (C:ℚ)/V := by
    by_cases h : t=1
    · have hV1 : V=1 := by rw [h] at hv;omega
      rw [hc,hV1,h]
      norm_num
    exact (show 2 ≤ (t:ℚ) by exact_mod_cast (show 2≤t by omega)).trans h1
  have h3 : 3 ≤ S.card ∨ (3/2:ℚ) ≤ (C:ℚ)/V-1 := by
    rcases hx with hx|hx
    · exact .inl hx
    right
    by_cases h : t=2
    · have hV2 : V=3 := by rw [h] at hv;omega
      rw [hc,hV2,h]
      norm_num
    have hh : 3 ≤ (t:ℚ) := by exact_mod_cast (show 3≤t by omega)
    linarith only [hh,h1]
  intro A F hA hn hz
  exact b.state_singular hA hn ht hV hr (by linarith only [h2])
    (sub_le_sub_right h1 _) h3 (b.odd_cancel hc hv) hz (b.exact_nonneg hA hC he.ge)

theorem frozen_law (hV : V<C) (hn : b.SingularLaw t V C S)
    (hX : F ⊆ S) (hi : i∈S) (hi' : i∉F)
    (hh : b.state C V S (insert i F) F=0) :
    GapLaw F b.p b.m ((∏ j ∈ S,b.c j)*(b.p i-1)^2) (rate S C) (∏ j ∈ F,b.m j) := by
  intro A B hA hB ht x _ _ h₁ h₂
  have hsub : insert i A ⊆ insert i F := Finset.insert_subset_insert i hA
  have hsub' : insert i F ⊆ S := Finset.insert_subset hi hX
  have hBA := Finset.Subset.trans hB hA
  have hiB : i∉B := fun hj => hi' (hBA hj)
  have hiA : i∉A := fun hj => hi' (hA hj)
  have hne : b.state C V S (insert i A) B ≠ 0 := by
    intro hz
    have hi₁ : i ∈ insert i A \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hiB⟩
    obtain ⟨j,_,hj,_⟩ := hn (insert i A) B (Finset.Subset.trans hsub hsub') ⟨i,hi₁⟩ hz
    have hig : i=j := Finset.mem_singleton.mp (hj ▸ hi₁)
    subst j
    have ha' : A=B := Finset.Subset.antisymm (by
      intro k hk
      by_contra h
      have ht' : k ∈ insert i A \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hk,h⟩
      have hki : k=i := Finset.mem_singleton.mp (hj ▸ ht')
      exact hiA (hki ▸ hk)) hB
    subst B
    have ha : insert i A=insert i F := by
      by_contra h
      have hstep := b.state_extend (F:=A) (F':=F) hsub hsub' h (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | h
        · simp only [hi',hiA]
        · exact iff_of_true h (hA h)) hV
      rw [hh,hz] at hstep
      exact lt_irrefl _ hstep
    have hx : A=F := Finset.Subset.antisymm hA (by
      intro j hj
      have hji : j≠i := fun e => hi' (e ▸ hj)
      exact (Finset.mem_insert.mp (ha.symm ▸ Finset.mem_insert_of_mem hj)).resolve_left hji)
    subst A
    exact ht.not_ge (pay_full (Nat.mul_pos (b.coef_pos S) (pow_pos
      (Nat.sub_pos_of_lt (by have := b.hp i;omega)) _))
      (fun i _ => by have := b.hp i;omega) (rate_pos (by omega) S))
  have hg := b.frozen_gap (H:={i}) (B:=∅) (X:=F) (A:=A) (F:=B) (S:=S) (V:=V) (C:=C)
    (fun j hj he => hi' (Finset.mem_singleton.mp he ▸ hj)) hX hA hB
    (Finset.singleton_subset_iff.mpr hi) (Finset.empty_subset _) h₁ h₂ hV
    (by simpa using hh) (by simpa using hne)
  have he : den (∏ j ∈ S,b.c j) b.p b.m (insert i A) B =
      den ((∏ j ∈ S,b.c j)*(b.p i-1)^2) b.p b.m A B := by
    rw [den_activate hiA]; unfold den; ring
  simpa only [Finset.singleton_union,Finset.empty_union,he] using hg

end OddRank.Factors

namespace OddRank

/-- A denominator-free inversion of 2^(s-1) ≤ s^H, with deliberate slack
    in the constant and no real logarithms. -/
theorem quad_pow (x : ℕ) : (x+1)^2 ≤ 4*2^x := by
  induction x with
  | zero => decide
  | succ n ih =>
    rw [pow_succ 2 n]
    by_cases h : 2 ≤ n
    · linarith only [ih,Nat.mul_le_mul_right n h, h]
    · rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;> decide

theorem invert {s H : ℕ} (hs : 2 ≤ s) (hh : 0 < H) (h : 2^(s-1) ≤ s^H) :
    s ≤ 4*H^2 := by
  let x := (s-1)/H
  have hx : 2^x ≤ s := by
    by_contra! hb
    have hl : s^H < (2^x)^H := Nat.pow_lt_pow_left hb hh.ne'
    rw [← pow_mul] at hl
    exact hl.not_ge ((Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans h)
  have h1 : s ≤ (x+1)*H := by
    have h0 : (s-1)/H < x+1 := Nat.lt_succ_self x
    have := (Nat.div_lt_iff_lt_mul hh).mp h0
    omega
  have h2 : x+1 ≤ 4*H := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos x)
    rw [←sq,mul_assoc,mul_comm H]
    exact (quad_pow x).trans (Nat.mul_le_mul_left _ (hx.trans h1))
  exact h1.trans ((Nat.mul_le_mul_right _ h2).trans_eq (by ring))

def baseCost (r t l : ℕ) := 8*t*4^r*l
def rawHeight (r : ℕ) := (6*r+9)*6^r
def height (r : ℕ) := 4*rawHeight r^2

theorem combo {s t r l : ℕ} (hs : 2 ≤ s) (ht : t ≤ s) (hl : l ≤ s^r) :
    2*(baseCost r t l)^2 ≤ s^(6*r+9) := by
  have h8 : 8 ≤ s^3 := Nat.pow_le_pow_left hs 3
  have h4 : 4 ≤ s^2 := Nat.pow_le_pow_left hs 2
  have h : baseCost r t l ≤ s^3*s*(s^2)^r*s^r :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h8 ht) (Nat.pow_le_pow_left h4 _)) hl
  refine (Nat.mul_le_mul hs (Nat.pow_le_pow_left h 2)).trans_eq ?_
  rw [←pow_mul,←pow_succ,←pow_add,←pow_add,←pow_mul,←pow_succ']
  congr 1
  ring

theorem effective {s t r l : ℕ} (hs : 2 ≤ s) (ht : t ≤ s) (hl : l ≤ s^r)
    (h : 2^(s-1) ≤ (2*(baseCost r t l)^2)^(6^r)) : s ≤ height r := by
  apply invert hs (H:=rawHeight r) (by unfold rawHeight; positivity)
  unfold rawHeight
  rw [pow_mul]
  exact h.trans (Nat.pow_le_pow_left (combo hs ht hl) _)

end OddRank

namespace OddRank
namespace Factors

variable {ι : Type*} [DecidableEq ι] (b : Factors ι) {S : Finset ι} {t C V : ℕ}

omit [DecidableEq ι] in
theorem coeff_dom {s : ℕ} (h : ∀ i ∈ S,b.c i ≤ s) :
    (∏ i ∈ S,b.c i) ≤ s^S.card := by
  simpa using (Finset.prod_le_prod' (s:=S) h)

omit [DecidableEq ι] in
theorem coeff_lower {i : ι} (h : i ∈ S) :
    2^(b.c i-1) ≤ ∏ j ∈ S,b.m j := by
  have hp : 2 ≤ b.p i := le_trans (by decide) (b.hp i)
  have hi := Nat.pow_le_pow_left hp (b.c i-1)
  exact hi.trans (Finset.single_le_prod' (fun j _ => b.hm j) h)

theorem ordinary_height (ht : 0 < t) (hv : V+1=2^t) (hc : C=t*(V+1))
    (he : b.state C V S S S=0) (hr : 2 ≤ S.card) (hn : ¬b.singular C V S) :
    t ≤ height S.card ∧ (∀ i ∈ S,b.c i ≤ height S.card) ∧
      2^(t-1)*(∏ i ∈ S,b.m i) ≤ (height S.card ^ rawHeight S.card)^2 := by
  obtain ⟨i,hi,his⟩ := Finset.exists_max_image S b.c (Finset.card_pos.mp (by omega))
  let s := max t (b.c i)
  have h1 : t ≤ s := le_max_left _ _
  have h2 : b.c i ≤ s := le_max_right _ _
  have hs : 2 ≤ s := (b.hc i).trans h2
  have hd : ∀ j ∈ S,b.c j ≤ s := fun j hj => (his j hj).trans h2
  let l := ∏ i ∈ S,b.c i
  let r := S.card
  let Y := (2*(baseCost r t l)^2)^(6^r)
  obtain ⟨ha,hb⟩ := b.ordinary_bounds ht hv hc he hr hn
  have hct : 0<baseCost r t l := by
    have hh : 0<l := b.coef_pos S
    unfold baseCost
    positivity
  have hV : 2^(t-1) ≤ Y := by
    have h0 : 2^(t-1) ≤ V := by
      have heq : 2^t=2^(t-1)*2 := by
        conv_lhs => rw [←Nat.sub_add_cancel ht]
        exact pow_succ _ _
      have hh : 0<2^(t-1) := by positivity
      omega
    have hl : baseCost r t l ≤ 2*(baseCost r t l)^2 :=
      (Nat.le_self_pow (by decide : 2≠0) _).trans (Nat.le_mul_of_pos_left _ (by decide))
    exact (h0.trans ha).trans (Nat.pow_le_pow_left hl _)
  have hY : 2^(s-1) ≤ Y := by
    rcases le_total t (b.c i) with h|h
    · unfold s
      rw [max_eq_right h]
      exact (b.coeff_lower hi).trans hb
    · unfold s
      rw [max_eq_left h]
      exact hV
  have hl : l ≤ s^r := b.coeff_dom hd
  have hs' := effective hs h1 hl hY
  refine ⟨h1.trans hs',fun j hj => (hd j hj).trans hs',?_⟩
  have htop : Y ≤ height r^rawHeight r := by
    unfold rawHeight
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((combo hs h1 hl).trans (Nat.pow_le_pow_left hs' _)) _
  rw [pow_two]
  exact Nat.mul_le_mul (hV.trans htop) (hb.trans htop)

end Factors
end OddRank

namespace OddRank.Factors

variable {ι : Type*} [DecidableEq ι] (b : Factors ι)
variable {S A F : Finset ι} {i : ι} {z v : ℕ}

def eulerDef (z v : ℕ) (S A F : Finset ι) (i : ι) : ℚ :=
  (z:ℚ)-((z:ℚ)-v)*(∏ j ∈ S,b.U A F j)*(1+1/b.R i)

theorem single_shift (hA : A ⊆ S) (hi : A \ F = {i})
    (h : b.state z v S A F = 0) :
    b.state z v S A A = b.rho i*b.eulerDef z v S A F i := by
  obtain ⟨hu,hw⟩ := b.product_step hA F
  rw [hi,Finset.prod_singleton] at hu hw
  rw [state_eq,hu,hw]
  rw [state_eq] at h
  unfold eulerDef
  rw [div_eq_mul_one_div (b.rho i)]
  linarith only [h,congrArg (fun x => b.rho i*x) h]

theorem single_identity (hA : A ⊆ S) (hi : A \ F = {i})
    (h : b.state z v S A F = 0) :
    b.eulerDef z v S A F i*b.R i + z =
     b.p i*((v:ℚ) * ∏ j ∈ S.erase i,b.W A F j) := by
  have hui : i ∈ A \ F := by rw [hi];exact Finset.mem_singleton_self _
  have hR := (b.marked_at hui).2.2.1
  obtain ⟨hia,hif⟩ := Finset.mem_sdiff.mp hui
  have hp : 3 ≤ (b.p i:ℚ) := by exact_mod_cast b.hp i
  have hc : 2 ≤ (b.c i:ℚ) := by exact_mod_cast b.hc i
  have hw : (b.R i+1)*b.W A F i = b.p i := by
    rw [(b.lead_at hif hia).2]
    obtain ⟨_,hsg⟩ := block_id hp hc 0
    unfold R
    linarith only [hsg]
  calc
    _ = (v:ℚ)*(∏ j ∈ S,b.W A F j)*(b.R i+1) := by
      unfold eulerDef
      rw [state_eq] at h
      generalize (∏ j ∈ S,b.U A F j) = U at h ⊢
      generalize (∏ j ∈ S,b.W A F j) = W at h ⊢
      have hr : (1+1/b.R i)*b.R i = b.R i+1 := by field_simp
      rw [sub_mul, mul_assoc (((z:ℚ)-v)*U) _ _,hr]
      linarith only [h,congrArg (fun x => x*b.R i) h]
    _ = _ := by
      rw [←Finset.mul_prod_erase _ _ (hA hia)]
      linarith only [congrArg (fun x => x*((v:ℚ)*∏ j ∈ S.erase i,b.W A F j)) hw]

theorem single_pos (hA : A ⊆ S) (hi : A \ F = {i})
    (h : b.state z v S A F = 0) (h' : 0 ≤ b.state z v S A A)
    (hd : ¬b.p i ∣ z) (hc : ∀ j ∈ S, j ≠ i → b.c j+2 ≤ b.p i) :
    0 < b.eulerDef z v S A F i := by
  have hui : i ∈ A \ F := by rw [hi];exact Finset.mem_singleton_self _
  have hr := (b.marked_at hui).2.2.2.2.2.1
  rw [b.single_shift hA hi h] at h'
  apply lt_of_le_of_ne (nonneg_of_mul_nonneg_right h' hr)
  intro hzero
  have hw : ∀ j ∈ S.erase i, AtPrime (b.p i) (b.W A F j) := by
    intro j hj
    obtain ⟨hjn,hj'⟩ := Finset.mem_erase.mp hj
    have hnc : ¬b.p i ∣ b.c j := by
      intro hh
      have := Nat.le_of_dvd (by have := b.hc j;omega : 0 < b.c j) hh
      have := hc j hj' hjn
      omega
    refine (b.other_units (A:=A) (F:=F) ?_ hjn hnc).2
    intro j' hj''
    have : j'=i := Finset.mem_singleton.mp (hi ▸ hj'')
    rw [this]
  have hq := b.single_identity hA hi h
  rw [←hzero,zero_mul,zero_add] at hq
  exact hd (((AtPrime.of_nat (b.prime i) v).mul
    (AtPrime.prod hw (b.prime i)) (b.prime i)).integral (b.prime i) hq)

theorem single_upper (hA : A ⊆ S) (hi : A \ F = {i})
    (hz : v < z) (h : b.state z v S A F = 0) :
    (b.c i:ℚ)*b.eulerDef z v S A F i ≤ 2*v := by
  have hui : i ∈ A \ F := by rw [hi];exact Finset.mem_singleton_self _
  have hR := (b.marked_at hui).2.2.1
  obtain ⟨hia,hif⟩ := Finset.mem_sdiff.mp hui
  have hw : ∏ j ∈ S.erase i,b.W A F j ≤ 1 := Finset.prod_le_one
    (fun j _ => (b.basic_at A F j).2.1.le) (fun j _ => (b.basic_at A F j).2.2.1.le)
  have hu : 1 ≤ ∏ j ∈ S,b.U A F j :=
    Finset.one_le_prod fun j _ => (b.basic_at A F j).1
  have hw' : (b.c i:ℚ)*b.W A F i ≤ 2 := by
    have hp : 3 ≤ (b.p i:ℚ) := by exact_mod_cast b.hp i
    have hc : 2 ≤ (b.c i:ℚ) := by exact_mod_cast b.hc i
    rw [(b.lead_at hif hia).2]
    have hh := (block_id hp hc 0).2
    apply le_of_mul_le_mul_right _ (show 0 < (b.p i:ℚ)-1 by linarith)
    linarith only [hh,hp]
  have hle : b.eulerDef z v S A F i ≤
      (v:ℚ)*b.W A F i*(∏ j ∈ S.erase i, b.W A F j) := by
    rw [state_eq,←Finset.mul_prod_erase _ (b.W A F) (hA hia)] at h
    have hh : (v:ℚ) < z := by exact_mod_cast hz
    unfold eulerDef
    linarith only [h,mul_nonneg (mul_nonneg (sub_nonneg.mpr hh.le) (zero_le_one.trans hu))
      (one_div_pos.mpr hR).le]
  have hw₁ := (b.basic_at A F i).2.1
  have hv : 0 ≤ (v:ℚ) := Nat.cast_nonneg _
  have hle' := hle.trans (mul_le_of_le_one_right (mul_nonneg hv hw₁.le) hw)
  linarith only [mul_le_mul_of_nonneg_left hle' (Nat.cast_nonneg (b.c i)),
    mul_le_mul_of_nonneg_right hw' hv]

end OddRank.Factors

namespace OddRank

def eDiv (p : ℕ) := (p:ℚ)/((p:ℚ)-1)

theorem eDiv_range (p : ℕ) (hp : 3≤p) :
    1 ≤ eDiv p ∧ |eDiv p| ≤ 2 ∧ (p:ℚ)*|eDiv p-1| ≤ 2 := by
  have hp' : 3 ≤ (p:ℚ) := by exact_mod_cast hp
  have hd : 0 < (p:ℚ)-1 := by linarith
  have h1 : 1 ≤ eDiv p := (le_div_iff₀ hd).mpr (by linarith)
  refine ⟨h1,?_,?_⟩
  · rw [abs_of_nonneg (zero_le_one.trans h1)]
    exact (div_le_iff₀ hd).mpr (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    have hh : eDiv p - 1 = 1/((p:ℚ)-1) := by
      unfold eDiv
      field_simp
      ring
    rw [hh,←mul_div_assoc,mul_one]
    exact (div_le_iff₀ hd).mpr (by linarith)

theorem eDiv_clear (p : ℕ) (hp : 3≤p) : Scaled (1*(p-1)^2) (eDiv p) := by
  refine ⟨(p:ℤ)*(p-1),?_⟩
  have hd : 0 < (p:ℚ)-1 := by exact_mod_cast (show 0 < (p:ℤ)-1 by omega)
  unfold eDiv
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega : 1≤p)]
  push_cast
  field_simp

def eDivChannel (p m : ℕ) (hp : 3≤p) : Channel p m 1 where
  value := eDiv p
  lead := eDiv p
  vacant := 1
  valueZ := (eDiv_clear p hp).expand m
  leadZ := eDiv_clear p hp
  omitZ := ⟨1,by norm_num⟩
  hv := (eDiv_range p hp).2.1
  hl := (eDiv_range p hp).2.1
  ho := by norm_num
  hm := by simp
  hp := (eDiv_range p hp).2.2


def recost {p m c d : ℕ} (a : Channel p m c) (h : d=c) : Channel p m d where
  value := a.value
  lead := a.lead
  vacant := a.vacant
  valueZ := by rw [h];exact a.valueZ
  leadZ := by rw [h];exact a.leadZ
  omitZ := by rw [h];exact a.omitZ
  hv := a.hv
  hl := a.hl
  ho := a.ho
  hm := a.hm
  hp := a.hp

namespace Factors
variable {ι : Type*} [DecidableEq ι] (b : Factors ι)

def markCost (i j : ι) : ℕ := if j=i then 1 else b.c j

def markedU (i j : ι) : Channel (b.p j) (b.m j) (b.markCost i j) :=
  if h : j=i then recost (eDivChannel _ _ (b.hp j)) (if_pos h)
  else recost (b.first j) (if_neg h)

theorem marked_read (i j : ι) (A F : Finset ι) :
    readAt (b.markedU i) A F j =
      if j=i then if j ∈ A then eDiv (b.p j) else 1 else b.U A F j := by
  by_cases h : j=i <;>
    simp [U,readAt,markedU,markCost,eDivChannel,recost,h]

variable {i j : ι} {S A F : Finset ι}

theorem leading_read (i : ι) (h : i ∈ A \ F) :
    b.U A F i * (1+1/b.R i) = eDiv (b.p i) := by
  obtain ⟨hi,hf⟩ := Finset.mem_sdiff.mp h
  have hp : 3 ≤ (b.p i:ℚ) := by exact_mod_cast b.hp i
  have hc : 2 ≤ (b.c i:ℚ) := by exact_mod_cast b.hc i
  have hd : 0 < (b.p i:ℚ)-1 := by linarith
  have hc' : 0 < (b.c i:ℚ) := by linarith
  have hR : 0 < (b.c i:ℚ)*((b.p i:ℚ)-1)-1 := (b.marked_at h).2.2.1
  rw [(b.lead_at hf hi).1]
  unfold wt eDiv R
  field_simp
  ring

theorem mark_full (hA : A ⊆ S) (hi : A \ F={i}) :
    joint (b.markedU i) A A A =
     (∏ j ∈ S,b.U A F j)*(1+1/b.R i) := by
  have hi' : i ∈ A \ F := by rw [hi]; exact Finset.mem_singleton_self _
  have hia := (Finset.mem_sdiff.mp hi').1
  have hprod : (∏ j ∈ S,b.U A F j)=∏ j ∈ A,b.U A F j := by
    apply (Finset.prod_subset hA ?_).symm
    exact fun j _ h => (b.omit_at F h).1
  rw [hprod]
  unfold joint
  rw [←Finset.mul_prod_erase _ _ hia,←Finset.mul_prod_erase _ (b.U A F) hia,
    mul_right_comm, b.leading_read _ hi', b.marked_read,if_pos rfl,if_pos hia]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  obtain ⟨hji,hja⟩ := Finset.mem_erase.mp hj
  rw [b.marked_read,if_neg hji]
  exact (b.exact_step_at (A:=A) (F:=F) (i:=j) (by rwa [hi,Finset.mem_singleton])).1

theorem marked_order (i : ι) (_hA : A ⊆ S) (F : Finset ι) :
    1 ≤ joint (b.markedU i) S A F ∧
    joint (b.markedU i) S A F ≤ joint (b.markedU i) S S S := by
  have hpos : ∀ j ∈ S,1 ≤ readAt (b.markedU i) A F j := by
    intro j _
    rw [b.marked_read]
    split
    · split
      · exact (eDiv_range _ (b.hp j)).1
      · exact le_rfl
    · exact (b.basic_at A F j).1
  refine ⟨Finset.one_le_prod hpos, Finset.prod_le_prod
    (fun j hj => zero_le_one.trans (hpos j hj)) ?_⟩
  intro j hj
  rw [b.marked_read,b.marked_read,if_pos hj]
  by_cases h : j=i
  · simp only [if_pos h]
    split
    · exact le_rfl
    exact (eDiv_range _ (b.hp j)).1
  rw [if_neg h,if_neg h]
  by_cases ha : j∈A
  · have he : b.U S S j=b.U A A j := by simp [U,readAt,hj,ha]
    rw [he]
    by_cases hf : j∈F
    · simp [U,readAt,ha,hf]
    · have hmk := Finset.mem_sdiff.mpr ⟨ha,hf⟩
      have hr := b.marked_at hmk
      rw [(b.jump_at hmk).1]
      exact le_mul_of_one_le_right (zero_le_one.trans (b.basic_at A F j).1)
        (le_add_of_nonneg_right (div_nonneg hr.2.2.2.2.2.1.le hr.2.2.1.le))
  · rw [(b.omit_at F ha).1]
    exact (b.basic_at S S j).1

end Factors
end OddRank

namespace OddRank

/-- Outer polynomial costs. The residual after fixing one Euler factor
    can be charged with denominator at most the h^r below, with no growing
    c_i of its own. The ordinary marked estimate instead pays all c_i plus
    the marked prime denominator squared. We deliberately use a common
    rank r+2 in the three comparisons. -/
def bundle (r t l : ℕ) := (2*(baseCost r t l)^2)^(6^r)

def markedTop (r : ℕ) := (4*rawHeight (r+2)^6)^rawHeight (r+2)
def maxIndex (r : ℕ) := max (height r) (markedTop r)

theorem bundle_dom {s t r l : ℕ} (hs : 2 ≤ s) (ht : t ≤ s) (hl : l ≤ s^r) :
    bundle r t l ≤ s^rawHeight r := by
  unfold bundle rawHeight
  rw [pow_mul]
  exact Nat.pow_le_pow_left (combo hs ht hl) _

theorem bundle_minor {r d t l s : ℕ} (hs : 2 ≤ s) (ht : t ≤ s)
    (hl : l ≤ s^r) (hd : d ≤ r) :
    (2*(baseCost d t l)^2)^(6^d) ≤ s^rawHeight r := by
  have h : baseCost d t l ≤ baseCost r t l :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd))
  have hx := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 2)).trans (combo hs ht hl)
  unfold rawHeight
  rw [pow_mul]
  exact (Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right
    (pow_pos (lt_of_lt_of_le (by decide) hs) _) (Nat.pow_le_pow_right (by decide) hd))

theorem bundle_direct {s t r d l : ℕ} (hs : 2 ≤ s) (ht : t ≤ s)
    (hl : l ≤ s^r) (hd : d ≤ r) :
    (baseCost d t l)^(6^d) ≤ s^rawHeight r := by
  apply le_trans _ (bundle_minor hs ht hl hd)
  apply Nat.pow_le_pow_left
  exact (Nat.le_self_pow (by decide : 2≠0) _).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem bundle_marked {V C t g r d l : ℕ} (hs : 2 ≤ g) (ht : t ≤ g)
    (hl : l ≤ g^r) (hd : d ≤ r) (hv : V ≤ g^rawHeight r) (hc : C=t*(V+1)) :
    (baseCost d C l)^(6^d) ≤ g^(rawHeight r^2) := by
  let L := 6^d
  let h := rawHeight r
  have hp : 0<g := by omega
  have hlp : 0<L := by unfold L; positivity
  have hh : 1 + 2*L ≤ h := by
    have hl' : L ≤ 6^r := Nat.pow_le_pow_right (by decide) hd
    have hh' : 9*6^r ≤ h := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    omega
  have hw : V+1 ≤ g^(2*h) := calc
    _ ≤ g^h + g^h := Nat.add_le_add hv (Nat.one_le_pow _ _ hp)
    _ = g^h*2 := by ring
    _ ≤ g^h*g^h := Nat.mul_le_mul_left _ (hs.trans (Nat.le_self_pow (by omega) _))
    _ = _ := by rw [two_mul, pow_add]
  have hg : baseCost d C l = baseCost d t l*(V+1) := by
    unfold baseCost
    rw [hc]
    ring
  rw [hg,mul_pow]
  have ha : h+2*h*L ≤ h^2 := calc
    _ = h*(1+2*L) := by ring
    _ ≤ h*h := Nat.mul_le_mul_left _ hh
    _ = _ := (sq h).symm
  apply le_trans _ (Nat.pow_le_pow_right hp ha)
  rw [pow_add, pow_mul _ (2*h)]
  exact Nat.mul_le_mul (bundle_direct hs ht hl hd) (Nat.pow_le_pow_left hw _)

theorem marked_eliminate {r t h g : ℕ} (h2 : 2 ≤ h) (ht : t ≤ h)
    (hg : g ≤ h^rawHeight (r+2)) (hh : 2^(h-1) ≤ g^(rawHeight (r+2)^2)) :
    t ≤ markedTop r ∧ g ≤ markedTop r := by
  let H := rawHeight (r+2)
  have hp : 0<H := by unfold H rawHeight; positivity
  have hs : 2^(h-1) ≤ h^(H^3) := by
    rw [pow_succ',pow_mul]
    exact hh.trans (Nat.pow_le_pow_left hg _)
  have hu : h ≤ 4*H^6 := by
    have hj := invert h2 (show 0<H^3 by positivity) hs
    rw [←pow_mul] at hj
    exact hj
  exact ⟨ht.trans ((Nat.le_self_pow hp.ne' _).trans (Nat.pow_le_pow_left hu _)),
    hg.trans (Nat.pow_le_pow_left hu _)⟩

end OddRank

namespace OddRank.Factors

variable {ι : Type*} [DecidableEq ι] (b : Factors ι)
variable {t C V Z v : ℕ} {S A F : Finset ι} {i : ι}

def eLoss (i : ι) (A : Finset ι) (Z v : ℕ) : ℚ :=
  (Z:ℚ)-((Z:ℚ)-v)*joint (b.markedU i) A A A

theorem eLoss_eq (hA : A ⊆ S) (hi : A \ F={i}) :
    b.eLoss i A C V=b.eulerDef C V S A F i := by
  unfold eLoss eulerDef
  rw [b.mark_full hA hi,mul_assoc]

theorem eLoss_law (hv : v≤Z) (hp : 0 < b.eLoss i A Z v)
    (hb : ∀ x : ℕ,0<x → x≤t → (x:ℚ)*b.eLoss i A Z v ≤ 4*Z*(4:ℚ)^A.card) :
    GapLaw A b.p b.m (∏ j ∈ A,b.markCost i j) (rate A Z) t := by
  have hv' : (v:ℚ) ≤ Z := by exact_mod_cast hv
  have hl : |(Z:ℚ)-v| ≤ 2*(Z:ℚ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hv')]
    linarith only [show 0≤(v:ℚ) from Nat.cast_nonneg _,show 0≤(Z:ℚ) from Nat.cast_nonneg _]
  have hc : ∀ j ∈ A,0<b.markCost i j := by
    intro j _
    unfold markCost
    split
    · decide
    · have := b.hc j;omega
  have hb' : ∀ x : ℕ,0<x → x≤t →
      (x:ℚ)*|frameValue (b.markedU i) (b.markedU i) Z ((Z:ℚ)-v) 0 A A A|
         ≤ 4*Z*(4:ℚ)^A.card := by
    intro x hx hx'
    unfold eLoss at hp
    rw [frameValue,zero_mul,sub_zero,abs_of_pos hp]
    exact hb x hx hx'
  have h0 : Scaled 1 0 := ⟨0,by norm_num⟩
  rw [← one_mul (∏ j ∈ A,b.markCost i j)]
  apply frame_law (b.markedU i) (b.markedU i) (Scaled.of_nat 1 Z)
    ((Scaled.of_nat 1 Z).sub (Scaled.of_nat 1 v)) h0 (by decide)
    hc (fun j _ => by have := b.hp j;omega) (fun j _ => b.hm j)
    hl (by rw [abs_zero]; positivity) hb'
  intro X Y hX _ he
  rw [frameValue,zero_mul,sub_zero] at he
  have hh := (b.marked_order i hX Y).2
  unfold eLoss at hp
  exact (lt_irrefl _ (hp.trans_le (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hv')) _ |>.trans_eq he))).elim

theorem eLoss_center (ht : 0<t) (hv : 0<V) (hc : C=t*(V+1))
    (h₀ : 0<b.eLoss i A C V)
    (h₁ : (b.c i:ℚ)*b.eLoss i A C V ≤ 2*V) :
    GapLaw A b.p b.m (∏ j ∈ A,b.markCost i j) (rate A t) (min V (b.c i)) ∧
    GapLaw A b.p b.m (∏ j ∈ A,b.markCost i j) (rate A C) (b.c i) := by
  have hV : V<C := by rw [hc];exact Nat.le_mul_of_pos_left _ ht
  have hV' : 0 < (V:ℚ) := by positivity
  let U := joint (b.markedU i) A A A
  have hu : 1 ≤ U := (b.marked_order i (Finset.Subset.refl A) A).1
  have hu' : U ≤ (4:ℚ)^A.card := by
    have h := (product_delta (u:=readAt (b.markedU i) A A)
      (v:=readAt (b.markedU i) A A) (s:=A) (show (0:ℚ)≤0 by rfl) (by
      intro j hj
      have h' : |readAt (b.markedU i) A A j| ≤ 2 := by
        simpa [readAt,hj] using (b.markedU i j).hv
      exact ⟨h',h',by simp⟩)).1
    exact (le_abs_self _).trans h
  have hshift : (V:ℚ)*b.eLoss i A t 1 = b.eLoss i A C V+t*(U-1) := by
    unfold eLoss U
    rw [hc]
    push_cast
    ring
  have ht' : (1:ℚ) ≤ t := by exact_mod_cast ht
  have hs : 0<b.eLoss i A t 1 := by
    apply pos_of_mul_pos_right _ hV'.le
    rw [hshift]
    exact add_pos_of_pos_of_nonneg h₀ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hu))
  have h4 : 1 ≤ (4:ℚ)^A.card := one_le_pow₀ (by norm_num)
  constructor
  · apply b.eLoss_law ht hs
    intro x hx hx'
    have hxl : (x:ℚ) ≤ V := by exact_mod_cast (hx'.trans (min_le_left _ _))
    have hxr : (x:ℚ) ≤ b.c i := by exact_mod_cast (hx'.trans (min_le_right _ _))
    have hxl' := mul_le_mul_of_nonneg_right hxl
      (mul_nonneg (Nat.cast_nonneg t) (sub_nonneg.mpr hu))
    have hxr' := (mul_le_mul_of_nonneg_right hxr h₀.le).trans h₁
    apply le_of_mul_le_mul_left _ hV'
    rw [mul_left_comm,hshift,mul_add]
    have ht4 := le_mul_of_one_le_right (Nat.cast_nonneg t) h4
    linarith only [hxl',hxr',mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg t)) hV'.le,
      mul_le_mul_of_nonneg_left (ht'.trans ht4) hV'.le,
      mul_nonneg hV'.le (Nat.cast_nonneg t)]
  · apply b.eLoss_law hV.le h₀
    intro x _ hx
    have hx' : (x:ℚ) ≤ b.c i := by exact_mod_cast hx
    have hl := (mul_le_mul_of_nonneg_right hx' h₀.le).trans h₁
    linarith only [hl,hV',show (V:ℚ)<C by exact_mod_cast hV,
      le_mul_of_one_le_right (Nat.cast_nonneg C) h4]

theorem eLoss_bound (ht : 0<t) (hv : 0<V) (hc : C=t*(V+1))
    (h₀ : 0<b.eLoss i A C V)
    (h₁ : (b.c i:ℚ)*b.eLoss i A C V ≤ 2*V) :
    b.c i ≤ bundle A.card t (∏ j ∈ A,b.markCost i j) := by
  obtain ⟨h₁',h₂'⟩ := b.eLoss_center ht hv hc h₀ h₁
  rw [rate_transfer hc] at h₂'
  exact transfer_cutoff h₁' h₂'

end OddRank.Factors

namespace OddRank.Factors

variable {ι : Type*} [DecidableEq ι] (b : Factors ι)
variable {t C V : ℕ} {S A F : Finset ι} {i : ι}

def shortIndex (t : ℕ) (X : Finset ι) := max t (X.sup b.c)

omit [DecidableEq ι] in
theorem c_le_short (t : ℕ) (hi : i∈F) : b.c i ≤ b.shortIndex t F :=
  le_trans (Finset.le_sup (f:=b.c) hi) (le_max_right _ _)

omit [DecidableEq ι] in
theorem block_power (t : ℕ) (F : Finset ι) :
    2^(b.shortIndex t F - 1) ≤ max (2^(t-1)) (∏ j ∈ F,b.m j) := by
  unfold shortIndex
  by_cases hf : F.Nonempty
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_mem_eq_sup F hf b.c
    rw [hmax]
    rcases le_total t (b.c j) with h|h
    · rw [max_eq_right h]
      exact (b.coeff_lower hj).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact le_max_left _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hf]
    simp

theorem terminal_caps (ht : 0<t) (hv : V+1=2^t) (hc : C=t*(V+1))
    (he : b.state C V S S S=0) (hr : 2 ≤ S.card) (hx : 3≤S.card ∨ 2≤t)
    (hA : A ⊆ S) (hF : F ⊆ A) (hi : A \ F={i}) (hh : b.state C V S A F=0)
    (hp : t < b.p i) (hd : b.p i ∣ b.c i)
    (hu : ∀ j ∈ S, j≠i → b.c j+2 ≤ b.p i) :
    t ≤ markedTop S.card ∧ (∀ j ∈ S,b.c j ≤ markedTop S.card) := by
  let g := b.c i
  let r := S.card
  let h := max 2 (b.shortIndex t F)
  let H := rawHeight (r+2)
  have hht : t ≤ h := (le_max_left _ _).trans (le_max_right _ _)
  have hh2 : 2≤h := le_max_left _ _
  have hg : 2≤g := b.hc i
  have hp' : b.p i ≤ g := Nat.le_of_dvd (by have := b.hc i;omega) hd
  have htg : t≤g := hp.le.trans hp'
  have hV0 : 0<V := by have : 2^1 ≤ 2^t := Nat.pow_le_pow_right (by decide) ht;omega
  have hV : V<C := by rw [hc];exact Nat.le_mul_of_pos_left _ ht
  have hmax : ∀ j ∈ S,b.c j ≤ g := by
    intro j hj
    by_cases hji : j=i
    · rw [hji]
    exact le_trans (Nat.le_add_right _ 2) ((hu j hj hji).trans hp')
  have hprod : (∏ j ∈ S,b.c j) ≤ g^r := b.coeff_dom hmax
  have hle : r ≤ r+2 := Nat.le_add_right _ _
  have hvi : V ≤ g^H := (joint_cutoff (b.center_law ht hv hc he hr)).trans
    (bundle_direct hg htg (hprod.trans (Nat.pow_le_pow_right (by omega) hle)) hle)
  have hii : i∈A\F := by rw [hi];exact Finset.mem_singleton_self _
  obtain ⟨hia,hif⟩ := Finset.mem_sdiff.mp hii
  have heq : insert i F=A := Finset.Subset.antisymm (Finset.insert_subset hia hF) (by
    intro j hj
    by_cases hjf : j∈F
    · exact Finset.mem_insert_of_mem hjf
    · have hj' := Finset.mem_sdiff.mpr ⟨hj,hjf⟩
      exact Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp (hi ▸ hj'))))
  have hF' := Finset.Subset.trans hF hA
  have hfr := Finset.card_le_card hF'
  have har := Finset.card_le_card hA
  have hbound : (∏ j ∈ F,b.m j) ≤ g^(H^2) := by
    have hden : (∏ j ∈ S,b.c j)*(b.p i-1)^2 ≤ g^(r+2) := by
      rw [pow_add]
      exact Nat.mul_le_mul hprod (Nat.pow_le_pow_left ((Nat.sub_le _ _).trans hp') _)
    have hgap := b.frozen_law hV (b.singular_law ht hv hc he hr hx) hF' (hA hia)
      hif (by rwa [heq])
    have hbx := joint_cutoff hgap
    have hby := bundle_marked hg htg hden hle hvi hc
    exact hbx.trans (Nat.pow_le_pow_right
      (Nat.mul_pos (rate_pos (by omega) S)
        (Nat.mul_pos (b.coef_pos S) (pow_pos (Nat.sub_pos_of_lt
          (by have := b.hp i;omega)) _)))
      (Nat.pow_le_pow_right (by decide) hfr) |>.trans hby)
  have hh' : 2^(h-1) ≤ g^(H^2) := by
    have Hpos : 0<H := by unfold H rawHeight;positivity
    have ht' : 2^(t-1) ≤ V := by
      have heq : 2^t=2^(t-1)*2 := by
        conv_lhs => rw [←Nat.sub_add_cancel ht]
        exact pow_succ _ _
      have : 0<2^(t-1) := by positivity
      omega
    have haux := (b.block_power t F).trans (max_le (ht'.trans hvi |>.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow (by decide) _))) hbound)
    rcases le_total 2 (b.shortIndex t F) with h1|h1
    · simpa only [h,max_eq_right h1] using haux
    · unfold h
      rw [max_eq_left h1]
      exact hg.trans (Nat.le_self_pow (by positivity) _)
  have hn : ¬b.p i ∣ C := fun hd' =>
    hp.not_ge (Nat.le_of_dvd ht (b.odd_cancel hc hv i hd'))
  have h₀ := b.single_pos hA hi hh (b.exact_nonneg hA hV he.ge) hn hu
  have h₁ := b.single_upper hA hi hV hh
  rw [←b.eLoss_eq hA hi] at h₀ h₁
  have hg' : g ≤ h^H := by
    have hmc : (∏ j ∈ A,b.markCost i j) ≤ h^(r+2) := by
      have hmc' : ∀ j ∈ A,b.markCost i j ≤ h := by
        intro j hj
        unfold markCost
        split
        · omega
        · exact (b.c_le_short t ((Finset.mem_insert.mp (heq.symm ▸ hj)).resolve_left
            (by assumption))).trans (le_max_right _ _)
      have htmp : (∏ j ∈ A,b.markCost i j) ≤ h^A.card := by
        simpa using Finset.prod_le_prod' hmc'
      exact htmp.trans (Nat.pow_le_pow_right (by omega) (har.trans hle))
    exact (b.eLoss_bound ht hV0 hc h₀ h₁).trans (bundle_minor hh2 hht hmc (har.trans hle))
  obtain ⟨xt,xg⟩ := marked_eliminate (r:=r) hh2 hht hg' hh'
  exact ⟨xt,fun j hj => (hmax j hj).trans xg⟩

theorem index_bounds (ht : 0<t) (hv : V+1=2^t) (hc : C=t*(V+1))
    (he : b.state C V S S S=0) (hr : 2 ≤ S.card) (hx : 3≤S.card ∨ 2≤t) :
    t ≤ maxIndex S.card ∧ ∀ i ∈ S,b.c i ≤ maxIndex S.card := by
  by_cases h : b.singular C V S
  · obtain ⟨A,F,hA,hF,hn,hh⟩ := h
    obtain ⟨i,_,hi,hp,hd,hu⟩ := b.singular_law ht hv hc he hr hx A F hA hn hh
    obtain ⟨ht',hg'⟩ := b.terminal_caps ht hv hc he hr hx hA hF hi hh hp hd hu
    exact ⟨ht'.trans (le_max_right _ _),fun j hj => (hg' j hj).trans (le_max_right _ _)⟩
  · obtain ⟨ht',hg',_⟩ := b.ordinary_height ht hv hc he hr h
    exact ⟨ht'.trans (le_max_left _ _),fun j hj => (hg' j hj).trans (le_max_left _ _)⟩

def ceiling (r : ℕ) := 2^maxIndex r *
    (baseCost r (maxIndex r*2^maxIndex r) (maxIndex r^r))^((maxIndex r+3)^r)

theorem estimate (ht : 0<t) (hv : V+1=2^t) (hc : C=t*(V+1))
    (he : b.state C V S S S=0) (hr : 2 ≤ S.card) (hx : 3≤S.card ∨ 2≤t) :
    2^(t-1)*(∏ j ∈ S,b.m j) ≤ ceiling S.card := by
  obtain ⟨h1,h2⟩ := b.index_bounds ht hv hc he hr hx
  have hV : V<C := by rw [hc]; exact Nat.le_mul_of_pos_left _ ht
  have hm : ∀ i ∈ S,b.m i ≤ b.p i^(maxIndex S.card-1) := fun i hi =>
    Nat.pow_le_pow_right (by have := b.hp i;omega) (Nat.sub_le_sub_right (h2 i hi) _)
  have hgap := exact_bound (b.exact_law hV he) (fun i _ => by have := b.hp i;omega) hm
  have hc' : C ≤ maxIndex S.card*2^maxIndex S.card := by
    rw [hc,hv]
    exact Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by decide) h1)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans h1))
    (hgap.trans (Nat.pow_le_pow_left (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc')) (b.coeff_dom h2)) _))

end OddRank.Factors

namespace OddRank

open Finset

variable {ι : Type*} [DecidableEq ι] (b : Factors ι) (S : Finset ι)

theorem normalized_products :
    (((∏ i ∈ S, b.c i : ℕ):ℚ)*((∏ i ∈ S,b.m i : ℕ):ℚ)) *
        (∏ i ∈ S, b.U S S i) = ((∏ i ∈ S, moment (b.p i) (b.c i-1) : ℕ):ℚ) ∧
    (((∏ i ∈ S, b.c i : ℕ):ℚ)*((∏ i ∈ S,b.m i : ℕ):ℚ)) *
        (∏ i ∈ S, b.W S S i) = ((∏ i ∈ S, sigma (b.p i) (b.c i-1) : ℕ):ℚ) := by
  push_cast
  rw [←Finset.prod_mul_distrib]
  constructor
  · rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [(b.exact_at hi hi).1]
    unfold Factors.m
    push_cast
    exact (clear_actual (b.hp i) (b.hc i)).1
  · rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [(b.exact_at hi hi).2]
    unfold Factors.m
    push_cast
    exact (clear_actual (b.hp i) (b.hc i)).2


theorem profile_state (C V : ℕ)
    (h : C*((∏ i ∈ S,b.c i)*(∏ i ∈ S,b.m i)) + V*(∏ i ∈ S,moment (b.p i) (b.c i-1)) =
      C*(∏ i ∈ S,moment (b.p i) (b.c i-1)) + V*(∏ i ∈ S,sigma (b.p i) (b.c i-1))) :
    b.state C V S S S = 0 := by
  have he : (C:ℚ)*(((∏ i ∈ S,b.c i : ℕ):ℚ)*((∏ i ∈ S,b.m i : ℕ):ℚ)) +
      (V:ℚ)*((∏ i ∈ S,moment (b.p i) (b.c i-1):ℕ):ℚ) =
      (C:ℚ)*((∏ i ∈ S,moment (b.p i) (b.c i-1):ℕ):ℚ) +
      (V:ℚ)*((∏ i ∈ S,sigma (b.p i) (b.c i-1):ℕ):ℚ) := by exact_mod_cast h
  have hl := b.coef_pos S
  have hm : 0 < ∏ i ∈ S,b.m i := Finset.prod_pos fun i _ => b.hm i
  obtain ⟨hu,hw⟩ := normalized_products b S
  rw [←hu,←hw] at he
  rw [Factors.state_eq]
  apply mul_left_cancel₀ (by positivity :
      ((∏ i ∈ S,b.c i : ℕ):ℚ)*((∏ i ∈ S,b.m i : ℕ):ℚ) ≠ 0)
  rw [mul_zero]
  linarith only [he]

end OddRank

open OddRank

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H2_R3_H3_R1_H3_R1.H1 := by
  intro S e hr hp he
  dsimp only
  intro t ht h
  let b : Factors S := {
    p := fun i => i.val
    c := fun i => e i+1
    hp := fun i => (hp i).2
    hc := fun i => Nat.succ_le_succ (he i)
    prime := fun i => (hp i).1
    inj := Subtype.val_injective }
  let V := 2^t-1
  let C := t*2^t
  have hs := profile_state b S.attach C V h
  have ht' : 0<t := by omega
  have hv : V+1=2^t := Nat.sub_add_cancel (Nat.one_le_pow t 2 (by decide))
  have hc : C=t*(V+1) := by rw [hv]
  have hr' : 2 ≤ S.attach.card := by rwa [Finset.card_attach]
  by_cases hz : b.singular C V S.attach
  · right
    have hh := b.estimate ht' hv hc hs hr' (.inr ht)
    obtain ⟨hj,hj'⟩ := b.index_bounds ht' hv hc hs hr' (.inr ht)
    rw [Finset.card_attach] at hh hj hj'
    refine ⟨hh,hj,fun i => hj' i (Finset.mem_attach _ _),?_⟩
    obtain ⟨A,F,hA,_,hn,hz'⟩ := hz
    obtain ⟨i,_,_,hlt,hd,hg⟩ := b.singular_law ht' hv hc hs hr' (.inr ht) A F hA hn hz'
    exact ⟨i,hlt,hd,fun j => hg j (Finset.mem_attach _ _)⟩
  · left
    have hh := (b.ordinary_height ht' hv hc hs hr' hz).2.2
    rw [Finset.card_attach] at hh
    exact hh
