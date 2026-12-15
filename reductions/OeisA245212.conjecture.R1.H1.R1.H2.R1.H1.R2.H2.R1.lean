import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2

-- Credit: @WahajAB

/-!
Strip the full 3-part of an odd number with at least five prime factors.
Two short cases reduce to explicit moment equations on a strictly
smaller support, with stronger Euler and prime-necessity cuts. In every
longer case the exponent is recovered by one Euclidean division and
its remainder must lie in a short one-sided interval.

The initial divisor-moment lemmas reuse @xJayyman's work in #154403,
as in #294303. Neither reduction is imported here. The ordered prime
comparison uses A245212Large.sorted_prod from the merged parent.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The weighted divisor sum `∑_{d ∣ n} d τ(d)` as a multiplicative arithmetic function. -/
private lemma moment_spec : ∃ F : ArithmeticFunction ℕ, F.IsMultiplicative ∧
    ∀ n, F n = ∑ d ∈ n.divisors, d * d.divisors.card := by
  refine ⟨(pmul ArithmeticFunction.id (σ 0)) * ArithmeticFunction.zeta, ?_, ?_⟩
  · exact (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta
  · intro n
    rw [← natCoe_nat ArithmeticFunction.zeta, coe_mul_zeta_apply]
    refine sum_congr rfl fun d _ => ?_
    simp [pmul_apply, sigma_zero_apply]

private lemma moment_prime_pow (p e : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p^e).divisors, d * d.divisors.card) = ∑ i ∈ range (e+1), p^i * (i+1) := by
  rw [Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.divisors_prime_pow hp, card_map, card_range]

private lemma moment_mul {u v : ℕ} (hc : u.Coprime v) :
    (∑ d ∈ (u*v).divisors, d * d.divisors.card) =
      (∑ d ∈ u.divisors, d * d.divisors.card) * (∑ d ∈ v.divisors, d * d.divisors.card) := by
  obtain ⟨F, hF, h⟩ := moment_spec
  rw [← h, ← h, ← h, hF.map_mul_of_coprime hc]

private theorem full_weight (n : ℕ) (hn : n≠0) (h : OeisA245212.a n=(σ 1 n : ℤ)) :
    ((∑ d ∈ n.divisors, d*d.divisors.card : ℕ) : ℤ)+(σ 1 n : ℤ) =
       2*(n:ℤ)*((n.divisors.card:ℕ):ℤ) := by
  have hid : (∑ d ∈ n.divisors, d*d.divisors.card)=
      n*n.divisors.card+∑ d ∈ n.properDivisors, d*d.divisors.card := by
    calc
      _ = ∑ d ∈ insert n n.properDivisors, d*d.divisors.card := by
          rw [Nat.insert_self_properDivisors hn]
      _ = _ := sum_insert Nat.self_notMem_properDivisors
  unfold OeisA245212.a at h
  rw [hid]
  push_cast at *
  linarith only [h]



private theorem strip_three {n : ℕ} (ho : Odd n) (h3 : 3 ∣ n)
    (hcard : 5 ≤ n.primeFactors.card) :
    ∃ a m : ℕ, 1 ≤ a ∧ Odd m ∧ ¬ 3 ∣ m ∧ 4 ≤ m.primeFactors.card ∧ n = 3^a*m := by
  obtain ⟨a,m,hfree,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ho.pos.ne' 3 (by decide)
  have ha : a ≠ 0 := by
    intro he
    simp only [he, pow_zero, one_mul] at h3
    exact hfree h3
  have hm : Odd m := by
    apply Nat.not_even_iff_odd.mp
    intro h
    exact ho.not_two_dvd_nat (dvd_mul_of_dvd_right (even_iff_two_dvd.mp h) _)
  have hn : 3 ∉ m.primeFactors := fun h => hfree (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul (by positivity) hm.pos.ne',
    Nat.primeFactors_prime_pow ha Nat.prime_three, singleton_union, card_insert_of_notMem hn] at hcard
  exact ⟨a,m,Nat.one_le_iff_ne_zero.mpr ha,hm,hfree,by omega,rfl⟩

private theorem three_moment (a : ℕ) :
    4 * (∑ j ∈ range (a+1), 3^j*(j+1) : ℕ) = (6*a+3)*3^a+1 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [sum_range_succ,pow_succ]
    linarith only [ih]

private theorem three_geom (a : ℕ) :
    2 * (∑ j ∈ range (a+1), 3^j : ℕ)+1 = 3*3^a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [sum_range_succ,pow_succ]
    linarith only [ih]

private theorem three_balance {m a : ℕ} (ho : Odd m) (hf : ¬ 3 ∣ m)
    (h : OeisA245212.a (3^a*m) = (σ 1 (3^a*m) : ℤ)) :
    let T := m.divisors.card*m
    let X := ∑ d ∈ m.divisors, d*d.divisors.card
    let Y := σ 1 m
    ((6*a+3)*3^a+1)*X + 6*3^a*Y = 8*(a+1)*3^a*T + 2*Y := by
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr hf).pow_left a
  have hm := ho.pos
  have hb : (∑ d ∈ (3^a*m).divisors, d*d.divisors.card) + σ 1 (3^a*m)
      = 2*(3^a*m)*(3^a*m).divisors.card := by
    exact_mod_cast full_weight _ (by positivity) h
  rw [moment_mul hc, moment_prime_pow 3 a Nat.prime_three,
      isMultiplicative_sigma.map_mul_of_coprime hc,
      Nat.Coprime.card_divisors_mul hc,Nat.divisors_prime_pow Nat.prime_three,
      sigma_one_apply_prime_pow Nat.prime_three,card_map,card_range] at hb
  dsimp only
  have hu := congrArg (fun z => z * (∑ d ∈ m.divisors, d*d.divisors.card)) (three_moment a)
  have hv := congrArg (fun z => z * σ 1 m) (three_geom a)
  linarith only [hb,hu,hv]

private theorem local_linear {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    (p-1)*(∑ j ∈ range (e+1), p^j*(j+1)) + ∑ j ∈ range (e+1), p^j =
    p*((e+1)*p^e) := by
  induction e with
  | zero => simp;omega
  | succ e ih =>
    rw [sum_range_succ, sum_range_succ (f:=fun j => p^j), pow_succ]
    zify [show 1 ≤ p by omega] at ih ⊢
    linarith only [ih]

private theorem local_small {p e : ℕ} (hp : 3 ≤ p) (he : 1 ≤ e) :
    3 * (∑ j ∈ range (e+1), p^j) ≤ 2*((e+1)*p^e) := by
  induction e, he using Nat.le_induction with
  | base => simp [sum_range_succ];omega
  | succ e he ih =>
    have h : 2*p^e ≤ p^(e+1) := by
      rw [pow_succ, mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [sum_range_succ]
    linarith only [ih,Nat.mul_le_mul_left (e+1) h,
      Nat.le_mul_of_pos_left (p^(e+1)) (Nat.succ_pos e)]

private theorem small_product (S : Finset ℕ) (Y T : ℕ → ℕ) (hs : 3 ≤ S.card)
    (h : ∀ p ∈ S, 3 * Y p ≤ 2 * T p) :
    3 * (∏ p ∈ S, Y p) ≤ ∏ p ∈ S, T p := by
  have hle := Finset.prod_le_prod' (s:=S) h
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const] at hle
  have hpow : 3 * 2 ^ S.card ≤ 3 ^ S.card := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hs
    rw [hn,pow_add,pow_add]
    linarith only [Nat.pow_le_pow_left (show 2 ≤ 3 by decide) n,
      Nat.zero_le (2^n)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ S.card by positivity)
  linarith only [hle, Nat.mul_le_mul_right (∏ p ∈ S, Y p) hpow]

private theorem scaled_step (p u w t Z L P Q X R : ℕ) (hp : 3 ≤ p)
    (hbal : (p-1)*u+w = p*t) (hscale : t*L ≤ Z*w) (hQ : Q ≤ P)
    (hold : Q*X*(Z+L) ≤ P*R*Z + Q*R*L) :
    ((p-1)*Q)*(u*X)*(Z+L) ≤ (p*P)*(t*R)*Z+((p-1)*Q)*(t*R)*L := by
  have hp' : p = p-1+1 := by omega
  have hv := congrArg (fun z => z*(P*R*Z+Q*R*L)) hbal
  have hd := congrArg (fun z => z*(t*Q*R*L)) hp'
  linarith only [hv, hd, Nat.mul_le_mul_left ((p-1)*u) hold,
    Nat.mul_le_mul_left (Q*R) hscale, Nat.mul_le_mul_right (R*Z*w) hQ,
    Nat.zero_le (Q*R*L*w)]

private theorem scaled_product (S : Finset ℕ) (U W T : ℕ → ℕ) (Z L : ℕ)
    (hp : ∀ p ∈ S, 3 ≤ p)
    (hbal : ∀ p ∈ S, (p-1)*U p+W p = p*T p)
    (hscale : ∀ p ∈ S, T p*L ≤ Z*W p) :
    (∏ p ∈ S, (p-1))*(∏ p ∈ S, U p)*(Z+L) ≤
      (∏ p ∈ S, p)*(∏ p ∈ S,T p)*Z+(∏ p ∈ S, (p-1))*(∏ p ∈ S,T p)*L := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hm : p ∈ insert p S := mem_insert_self _ _
    have hi := ih (fun i h => hp i (mem_insert_of_mem h))
      (fun i h => hbal i (mem_insert_of_mem h)) (fun i h => hscale i (mem_insert_of_mem h))
    have hq : (∏ p ∈ S, (p-1)) ≤ ∏ p ∈ S, p :=
      Finset.prod_le_prod' (fun i _ => Nat.sub_le i 1)
    simp only [prod_insert hn]
    exact scaled_step _ _ _ _ _ _ _ _ _ _ (hp p hm) (hbal p hm) (hscale p hm) hq hi

private theorem scale_all (S : Finset ℕ) (U W T : ℕ → ℕ) (hs : 4 ≤ S.card)
    (hp : ∀ p ∈ S, 3 ≤ p)
    (hbal : ∀ p ∈ S, (p-1)*U p+W p = p*T p)
    (hl : ∀ p ∈ S, 3*W p ≤ 2*T p) :
    let Z := ∏ p ∈ S, T p
    let L := 3*(∏ p ∈ S, W p)
    L ≤ Z ∧ (∏ p ∈ S, (p-1))*(∏ p ∈ S, U p)*(Z+L) ≤
      (∏ p ∈ S, p)*Z*Z+(∏ p ∈ S, (p-1))*Z*L := by
  refine ⟨small_product S W T (by omega) hl,scaled_product S U W T _ _ hp hbal ?_⟩
  intro p h
  have hc : 3 ≤ (S.erase p).card := by rw [card_erase_of_mem h];omega
  have hv := small_product (S.erase p) W T hc (fun i hi => hl i (mem_of_mem_erase hi))
  rw [← mul_prod_erase S W h, ← mul_prod_erase S T h]
  linarith only [Nat.mul_le_mul_left (T p*W p) hv]

private theorem moment_euler {Z A B P Q : ℕ} (hQ : 0 < Q) (hB : 0 < B)
    (hA : Z ≤ A) (hb : 3*B ≤ Z)
    (hv : Q*A*(Z+3*B) ≤ P*Z*Z+Q*Z*(3*B)) :
    2*B < A ∧ (4*Z < 3*A → Q*(A+B) < P*Z) := by
  refine ⟨by omega,?_⟩
  intro h
  apply Nat.lt_of_mul_lt_mul_right (a:=Z)
  linarith only [hv,Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos hQ hB)]

private theorem prime_min {m p : ℕ} (ho : Odd m) (hp : p ∈ m.primeFactors) :
    3 ≤ p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hne : p ≠ 2 := by
    intro h
    exact ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have ht := hprime.two_le
  omega

private theorem core_bound {m : ℕ} (ho : Odd m) (hs : 4 ≤ m.primeFactors.card) :
    let T := m.divisors.card*m
    let X := ∑ d ∈ m.divisors, d*d.divisors.card
    let Y := σ 1 m
    let P := ∏ p ∈ m.primeFactors, p
    let Q := ∏ p ∈ m.primeFactors, (p-1)
    2*Y < X ∧ (4*T < 3*X → Q*(X+Y) < P*T) := by
  let U := fun p : ℕ => ∑ i ∈ range (m.factorization p+1), p^i*(i+1)
  let W := fun p : ℕ => ∑ i ∈ range (m.factorization p+1), p^i
  let Z := fun p : ℕ => (m.factorization p+1)*p^(m.factorization p)
  have he : ∀ p ∈ m.primeFactors, 1 ≤ m.factorization p :=
    fun p hp => (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      ho.pos.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hU : (∏ p ∈ m.primeFactors, U p) = ∑ d ∈ m.divisors, d*d.divisors.card := by
    obtain ⟨F, hF, h⟩ := moment_spec
    rw [←h m, hF.multiplicative_factorization _ ho.pos.ne']
    refine Finset.prod_congr m.support_factorization.symm fun p hp => ?_
    change (∑ j ∈ range (m.factorization p+1), p^j*(j+1)) = F (p^m.factorization p)
    rw [h]
    rw [m.support_factorization] at hp
    exact (moment_prime_pow _ _ (Nat.prime_of_mem_primeFactors hp)).symm
  have hW : (∏ p ∈ m.primeFactors, W p) = σ 1 m := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul ho.pos.ne']
    simp only [W, mul_one]
  have hZ : (∏ p ∈ m.primeFactors, Z p) = m.divisors.card*m := by
    unfold Z
    rw [prod_mul_distrib,Nat.card_divisors ho.pos.ne',
        ← Nat.prod_primeFactors_pow_factorization ho.pos.ne']
  have h0 : 0 < ∏ p ∈ m.primeFactors, (p-1) :=
    Finset.prod_pos (fun p hp => by have := prime_min ho hp; omega)
  have h1 : 0 < σ 1 m := by
    rw [←hW]
    refine Finset.prod_pos (fun p _ => ?_)
    have hl := Finset.single_le_sum (f:=fun i : ℕ => p^i) (fun _ _ => Nat.zero_le _)
      (show 0 ∈ range (m.factorization p+1) by simp)
    exact lt_of_lt_of_le (show 0 < p^0 by simp) hl
  have h2 : m.divisors.card*m ≤ ∑ d ∈ m.divisors, d*d.divisors.card := by
    rw [mul_comm]
    exact Finset.single_le_sum (f:=fun d : ℕ => d*d.divisors.card)
      (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,ho.pos.ne'⟩)
  have hh := scale_all m.primeFactors U W Z hs (fun _ hp => prime_min ho hp)
    (fun _ hp => local_linear (prime_min ho hp) _)
    (fun p hp => local_small (prime_min ho hp) (he p hp))
  dsimp only at hh
  rw [hU,hW,hZ] at hh
  exact moment_euler h0 h1 h2 hh.1 hh.2

/- The ordered Euler comparison follows the method of the parent
`A245212Large.ratio_bound`, allowing a particular prime to be omitted. -/
private theorem force_prime (m x k A B : ℕ) (f : ℕ → ℕ)
    (ho : Odd m) (hf : ¬ 3 ∣ m) (hk : m.primeFactors.card ≤ k)
    (hgap : A * (∏ p ∈ m.primeFactors, (p-1)) < B * ∏ p ∈ m.primeFactors, p)
    (hsize : ∀ i : Fin k, 1 < f i.val ∧ f i.val ≤ 29)
    (hfirst : ∀ p : Fin 30, p.val.Prime → 5 ≤ p.val → p.val ≠ x → f 0 ≤ p.val)
    (hstep : ∀ i : Fin k, i.val+1 < k → ∀ p : Fin 30, p.val.Prime →
       5 ≤ p.val → p.val ≠ x → f i.val < p.val → f (i.val+1) ≤ p.val)
    (hcut : ∀ j : Fin (k+1), B*(∏ i : Fin j.val, f i.val) ≤
       A*(∏ i : Fin j.val, (f i.val-1))) : x ∣ m := by
  by_contra hx
  let n := m.primeFactors.card
  let g := m.primeFactors.orderEmbOfFin rfl
  have mem (i) : g i ∈ m.primeFactors := m.primeFactors.orderEmbOfFin_mem rfl i
  have hp (i) := Nat.prime_of_mem_primeFactors (mem i)
  have hd (i) := Nat.dvd_of_mem_primeFactors (mem i)
  have h5 (i) : 5 ≤ g i := by
    by_contra! small
    have test : ∀ p : Fin 5, p.val.Prime → p.val = 2 ∨ p.val = 3 := by decide
    rcases test ⟨g i,small⟩ (hp i) with h|h
    · exact ho.not_two_dvd_nat (h ▸ hd i)
    · exact hf (h ▸ hd i)
  have hne (i) : g i ≠ x := by intro he;exact hx (he ▸ hd i)
  have hmin : ∀ j : ℕ, ∀ hj : j < n, f j ≤ g ⟨j,hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      by_contra! bad
      have ht := (hsize ⟨0,lt_of_lt_of_le hj hk⟩).2
      exact (not_le_of_gt bad) (hfirst ⟨_,lt_trans bad (Nat.lt_succ_of_le ht)⟩
        (hp _) (h5 _) (hne _))
    | succ j ih =>
      intro hj
      have hj' : j < n := by omega
      have hh := (ih hj').trans_lt (g.strictMono
        (show (⟨j,hj'⟩ : Fin n) < ⟨j+1,hj⟩ from Nat.lt_succ_self j))
      by_contra! bad
      have hs := lt_of_lt_of_le hj hk
      have ht := (hsize ⟨j+1,hs⟩).2
      exact (not_le_of_gt bad) (hstep ⟨j,lt_of_lt_of_le hj' hk⟩ hs
        ⟨_,lt_trans bad (Nat.lt_succ_of_le ht)⟩ (hp _) (h5 _) (hne _) hh)
  have hl (i : Fin n) : (f i.val-1)*g i ≤ f i.val*(g i-1) := by
    have hu : 1 < f i.val := (hsize ⟨i.val,lt_of_lt_of_le i.isLt hk⟩).1
    have hv : f i.val ≤ g i := hmin i.val i.isLt
    linarith only [hv, congrArg (fun z => z*g i) (Nat.sub_add_cancel hu.le),
      congrArg (fun z => f i.val*z) (Nat.sub_add_cancel (hu.le.trans hv))]
  have hh := Finset.prod_le_prod' (s:=Finset.univ) (fun i _ => hl i)
  rw [prod_mul_distrib,prod_mul_distrib] at hh
  have hP : (∏ i : Fin n, g i) = ∏ p ∈ m.primeFactors, p :=
    A245212Large.sorted_prod (n:=m) rfl (fun p => p)
  have hQ : (∏ i : Fin n, (g i-1)) = ∏ p ∈ m.primeFactors, (p-1) :=
    A245212Large.sorted_prod (n:=m) rfl (fun p => p-1)
  rw [hP,hQ] at hh
  have hpos : 0 < ∏ i : Fin n, (f i.val-1) :=
    Finset.prod_pos (fun i _ => Nat.sub_pos_of_lt
      (hsize ⟨i.val,lt_of_lt_of_le i.isLt hk⟩).1)
  have hc : B*(∏ i : Fin n, f i.val) ≤ A*(∏ i : Fin n, (f i.val-1)) :=
    hcut ⟨n,Nat.lt_succ_of_le hk⟩
  linarith only [Nat.mul_le_mul_left B hh,Nat.mul_lt_mul_of_pos_left hgap hpos,
    Nat.mul_le_mul_right (∏ p ∈ m.primeFactors, (p-1)) hc]

private theorem need5at7 {m : ℕ} (ho : Odd m) (hf : ¬ 3 ∣ m)
    (hk : m.primeFactors.card ≤ 7)
    (h : 12*(∏ p ∈ m.primeFactors, (p-1)) < 7*∏ p ∈ m.primeFactors, p) :
    5 ∣ m := by
  apply force_prime m 5 7 12 7 (fun i => ([7,11,13,17,19,23,29] : List ℕ)[i]?.getD 29) ho hf hk h
  all_goals decide +kernel

private theorem need5at5 {m : ℕ} (ho : Odd m) (hf : ¬ 3 ∣ m)
    (hk : m.primeFactors.card ≤ 5)
    (h : 27*(∏ p ∈ m.primeFactors, (p-1)) < 17*∏ p ∈ m.primeFactors, p) :
    5 ∣ m := by
  apply force_prime m 5 5 27 17 (fun i => ([7,11,13,17,19] : List ℕ)[i]?.getD 29) ho hf hk h
  all_goals decide +kernel

private theorem need7at4 {m : ℕ} (ho : Odd m) (hf : ¬ 3 ∣ m)
    (hk : m.primeFactors.card ≤ 4)
    (h : 27*(∏ p ∈ m.primeFactors, (p-1)) < 17*∏ p ∈ m.primeFactors, p) :
    7 ∣ m := by
  apply force_prime m 7 4 27 17 (fun i => ([5,11,13,17] : List ℕ)[i]?.getD 29) ho hf hk h
  all_goals decide +kernel

private theorem need11at4 {m : ℕ} (ho : Odd m) (hf : ¬ 3 ∣ m)
    (hk : m.primeFactors.card ≤ 4)
    (h : 12*(∏ p ∈ m.primeFactors, (p-1)) < 7*∏ p ∈ m.primeFactors, p) :
    11 ∣ m := by
  apply force_prime m 11 4 12 7 (fun i => ([5,7,13,17] : List ℕ)[i]?.getD 29) ho hf hk h
  all_goals decide +kernel

private theorem need13at4 {m : ℕ} (ho : Odd m) (hf : ¬ 3 ∣ m)
    (hk : m.primeFactors.card ≤ 4)
    (h : 12*(∏ p ∈ m.primeFactors, (p-1)) < 7*∏ p ∈ m.primeFactors, p) :
    13 ∣ m := by
  apply force_prime m 13 4 12 7 (fun i => ([5,7,11,17] : List ℕ)[i]?.getD 29) ho hf hk h
  all_goals decide +kernel

private theorem balance_data {a X Y T : ℕ} (hj : 2*Y < X)
    (hb : ((6*a+3)*3^a+1)*X + 6*3^a*Y = 8*(a+1)*3^a*T + 2*Y) :
    let J := X-2*Y
    let D := 3*X-4*T
    4*T < 3*X ∧ ∃ R : ℕ, 0 < R ∧ 3^a*R = J ∧ R+2*(a+1)*D = 3*J := by
  let J := X-2*Y
  have hJ : J + 2*Y = X := Nat.sub_add_cancel hj.le
  have hpos : 0 < J := Nat.sub_pos_of_lt hj
  have hpre : J + 2*(a+1)*3^a*(3*X) = 3^a*(3*J) + 2*(a+1)*3^a*(4*T) := by
    linarith only [hb,hJ,congrArg (fun z => 3*3^a*z) hJ]
  have hlt : 4*T < 3*X := by
    by_contra! hh
    have hle : J ≤ 3^a*J := Nat.le_mul_of_pos_left J (by positivity)
    linarith only [hpre,hpos,hle,Nat.mul_le_mul_left (2*(a+1)*3^a) hh]
  let D := 3*X-4*T
  have hD : D+4*T = 3*X := Nat.sub_add_cancel hlt.le
  have hden : J+3^a*(2*(a+1)*D) = 3^a*(3*J) := by
    linarith only [hpre,congrArg (fun z => 2*(a+1)*3^a*z) hD]
  have hsm : 2*(a+1)*D < 3*J := by
    by_contra! hh
    linarith only [Nat.mul_le_mul_left (3^a) hh,hden,hpos]
  let R := 3*J-2*(a+1)*D
  have hR : R + 2*(a+1)*D = 3*J := Nat.sub_add_cancel hsm.le
  refine ⟨hlt,R,Nat.sub_pos_of_lt hsm,?_,hR⟩
  change 3^a*R = J
  linarith only [hden,congrArg (fun z => 3^a*z) hR]

private theorem high_data {a X Y T R : ℕ} (ha : 3 ≤ a)
    (hj : 2*Y < X) (hd : 4*T < 3*X)
    (hr : 0 < R) (he : 3^a*R = X-2*Y)
    (hb : R+2*(a+1)*(3*X-4*T) = 3*(X-2*Y)) :
    let Q := 2*T-3*Y
    let D := 3*X-4*T
    3*Y < 2*T ∧ Q/D = a ∧ 2*(Q%D)-D = R ∧
    71*X+20*Y ≤ 108*T ∧ 10*R ≤ D ∧ R ∣ X-2*Y ∧ (X-2*Y)/R = 3^a := by
  let J := X-2*Y
  let D := 3*X-4*T
  let Q := 2*T-3*Y
  change 3^a*R = J at he
  change R+2*(a+1)*D = 3*J at hb
  have hJ : J+2*Y = X := Nat.sub_add_cancel hj.le
  have hD : D+4*T = 3*X := Nat.sub_add_cancel hd.le
  have hz : 3*Y < 2*T := by
    linarith only [hb,hJ,hD,hr,Nat.zero_le (a*D),Nat.zero_le D]
  have hQ : Q+3*Y = 2*T := Nat.sub_add_cancel hz.le
  have hq : 2*Q = (2*a+1)*D+R := by linarith only [hb,hJ,hD,hQ]
  have hp : 20*(a+1)+1 ≤ 3*3^a := by
    clear * - ha
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have hm : 10*R ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos a)
    linarith only [Nat.mul_le_mul_right R hp,he,hb]
  have hw : 27*D ≤ 10*J := by
    by_cases ht : a=3
    · subst a
      norm_num at he hb
      omega
    · have hh : 10 ≤ 2*(a+1) := by omega
      linarith only [hb,hr,Nat.mul_le_mul_right D hh,Nat.zero_le J,Nat.zero_le D]
  have hdv : Q/D = a := by
    apply Nat.div_eq_of_lt_le
    · linarith only [hq,hr,Nat.zero_le D]
    · linarith only [hq,hr,hm]
  have hrem : 2*(Q%D)-D = R := by
    have heq := Nat.mod_add_div Q D
    rw [hdv] at heq
    have hrem' : 2*(Q%D) = R+D := by linarith only [hq,heq]
    rw [hrem',Nat.add_sub_cancel]
  refine ⟨hz,hdv,hrem,?_,hm,?_,?_⟩
  · linarith only [hD,hJ,hw]
  · exact ⟨3^a,he.symm.trans (Nat.mul_comm _ _)⟩
  · change J/R = 3^a
    rw [← he,Nat.mul_div_cancel _ hr]

private theorem pressure_one {X Y T P Q : ℕ} (h : Q*(X+Y) < P*T)
    (hb : ((6*1+3)*3^1+1)*X+6*3^1*Y = 8*(1+1)*3^1*T+2*Y) :
    12*Q < 7*P ∧ 4 ∣ X ∧ 7*X+4*Y = 12*T := by
  have he : 7*X+4*Y = 12*T := by linarith only [hb]
  have hd : 4 ∣ X := by omega
  refine ⟨?_,hd,he⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=T)
  linarith only [h, congrArg (fun z => Q*z) he, Nat.zero_le (Q*Y)]

private theorem pressure_two {X Y T P Q : ℕ} (h : Q*(X+Y) < P*T)
    (hb : ((6*2+3)*3^2+1)*X+6*3^2*Y = 8*(2+1)*3^2*T+2*Y) :
    27*Q < 17*P ∧ 2 ∣ Y ∧ 27 ∣ X-2*Y ∧ 34*X+13*Y = 54*T := by
  have he : 34*X+13*Y = 54*T := by linarith only [hb]
  have hd : 2 ∣ Y := by omega
  have ht : 27 ∣ X-2*Y := by omega
  refine ⟨?_,hd,ht,he⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=T)
  linarith only [h, congrArg (fun z => Q*z) he, Nat.zero_le (Q*Y)]

def H1 : Prop := ∀ m : ℕ, Odd m → ¬ 3 ∣ m → 4 ≤ m.primeFactors.card →
    let T := m.divisors.card*m
    let X := ∑ d ∈ m.divisors, d*d.divisors.card
    let Y := σ 1 m
    12*(∏ p ∈ m.primeFactors, (p-1)) < 7*∏ p ∈ m.primeFactors, p →
    (5 ∣ m ∨ 8 ≤ m.primeFactors.card) →
    (m.primeFactors.card = 4 → 5 ∣ m ∧ 7 ∣ m ∧ 11 ∣ m ∧ 13 ∣ m) →
    4 ∣ X → 7*X+4*Y ≠ 12*T

def H2 : Prop := ∀ m : ℕ, Odd m → ¬ 3 ∣ m → 4 ≤ m.primeFactors.card →
    let T := m.divisors.card*m
    let X := ∑ d ∈ m.divisors, d*d.divisors.card
    let Y := σ 1 m
    27*(∏ p ∈ m.primeFactors, (p-1)) < 17*∏ p ∈ m.primeFactors, p →
    (5 ∣ m ∨ 6 ≤ m.primeFactors.card) →
    (m.primeFactors.card = 4 → 5 ∣ m ∧ 7 ∣ m) →
    2 ∣ Y → 27 ∣ X-2*Y → 34*X+13*Y ≠ 54*T

def H3 : Prop := ∀ m : ℕ, Odd m → ¬ 3 ∣ m → 4 ≤ m.primeFactors.card →
    let T := m.divisors.card*m
    let X := ∑ d ∈ m.divisors, d*d.divisors.card
    let Y := σ 1 m
    let J := X-2*Y
    let D := 3*X-4*T
    let Q := 2*T-3*Y
    let a := Q/D
    let R := 2*(Q%D)-D
    2*Y < X → 4*T < 3*X → 3*Y < 2*T → 3 ≤ a →
    71*X+20*Y ≤ 108*T → 0 < R → 10*R ≤ D → R ∣ J → J/R ≠ 3^a

theorem main : H1 → H2 → H3 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 h3 n ho ht hs _ hn
  obtain ⟨a,m,ha,hom,hf,hk,rfl⟩ := strip_three ho ht hs
  have hb := three_balance hom hf hn
  obtain ⟨hj,hbound⟩ := core_bound hom hk
  obtain ⟨hd,R,hr,he,hl⟩ := balance_data hj hb
  have h := hbound hd
  by_cases hA : a=1
  · subst a
    obtain ⟨hg,hx,hcase⟩ := pressure_one h hb
    have hg' : 27*(∏ p ∈ m.primeFactors, (p-1)) < 17*∏ p ∈ m.primeFactors, p := by
      omega
    refine h1 m hom hf hk hg ?_ ?_ hx hcase
    · by_cases hs' : 8 ≤ m.primeFactors.card
      · exact Or.inr hs'
      · exact Or.inl (need5at7 hom hf (by omega) hg)
    · intro h4
      exact ⟨need5at7 hom hf (by omega) hg, need7at4 hom hf h4.le hg',
        need11at4 hom hf h4.le hg, need13at4 hom hf h4.le hg⟩
  by_cases hB : a=2
  · subst a
    obtain ⟨hg,hy,hj',hcase⟩ := pressure_two h hb
    refine h2 m hom hf hk hg ?_ ?_ hy hj' hcase
    · by_cases hs' : 6 ≤ m.primeFactors.card
      · exact Or.inr hs'
      · exact Or.inl (need5at5 hom hf (by omega) hg)
    · intro h4
      exact ⟨need5at5 hom hf (by omega) hg,need7at4 hom hf h4.le hg⟩
  have ha' : 3 ≤ a := by omega
  obtain ⟨hz,hdv,hrem,hw,hm,hdiv,hpow⟩ := high_data ha' hj hd hr he hl
  have hcase := h3 m hom hf hk hj hd hz
  rw [hdv,hrem] at hcase
  exact hcase ha' hw hr hm hdiv hpow

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1
