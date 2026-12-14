import OMAReductions.R_oeis_a191363_R1_H2_R1_H1_R1_H2_R1

/-!
# Reduction oeis-a191363.R1.H2.R1.H1.R1.H2.R1.H1.R1: one carry or one square

Continue the even-a branch of @k-karthik-pai's parity split, following
@josephabickel's local congruence reduction and @rickmanelius's balance.
Use W=w², T=σ(W), R=T−W, A=2^(a+1), D=T−AR and b=p+1−A (not the
coefficient in the parent). Then (p+1)D=AW+2, bD=A(A−1)R+2,
bW=(A−1)(A+b)R+2. In particular b≡18 mod 24, D≡5 and T≡9 mod 12.

Write L for the largest power of two ≤T/R and E=T−LR.
If E≤L(L−1), then A=L. Indeed A<L would imply b<A and bE≡2 mod R.
For composite w, every prime of w exceeds L, giving bE<L³<R, impossible.
For prime w, use W≡1 mod R instead. In this branch b>R, and only the
exact divisibility E∣LW+2 can give the required p.

If E>L(L−1), then b<R and b is exactly the least residue of 2/W mod R.
Now 4(bW−2)/R+(b+1)² must be the square (2A+b−1)²; its square root
recovers A and p. Here W≢1 mod R excludes prime powers of w without
appeal to the separate two-prime analysis in #251894.

Both tests depend on w alone. Both force a prime q≡1 mod 3 dividing w
with exponent 1 mod 3. The square-plus-one descent adapts the argument
in our odd-number companion #293212.
-/

-- Credit: @WahajAB

namespace OMA.R_oeis_a191363_R1_H2_R1_H1_R1_H2_R1_H1_R1

open ArithmeticFunction Finset

private theorem right_odd {d k : ℕ} (h : (d*k)%2 = 1) : Odd k := by
  apply Nat.odd_iff.mpr
  rw [Nat.mul_mod] at h
  by_contra! e
  rw [show k%2 = 0 by omega,mul_zero] at h
  omega

private theorem tiny {v : ℕ} :
    v^2%8 = 0 ∨ v^2%8 = 1 ∨ v^2%8 = 4 := by
  have hs : ∀ t : Fin 8, t.val^2%8 = 0 ∨ t.val^2%8 = 1 ∨ t.val^2%8 = 4 := by
    decide +kernel
  rw [Nat.pow_mod]
  exact hs ⟨_,Nat.mod_lt v (by decide)⟩

private theorem nearest {d : ℕ} (hd : 1 < d) (u : ℕ) :
    ∃ v : ℕ, 4*v^2 ≤ d*d ∧ v^2%d = u^2%d := by
  let x := u%d
  have he : x^2%d = u^2%d := (Nat.pow_mod _ _ _).symm
  obtain ⟨v,hv,hc⟩ : ∃ v : ℕ, 2*v ≤ d ∧ v^2%d = u^2%d := by
    by_cases ht : 2*x ≤ d
    · exact ⟨x,ht,he⟩
    let v := d-x
    have hl : x < d := Nat.mod_lt _ (by omega)
    have hb : v+x = d := Nat.sub_add_cancel hl.le
    refine ⟨v,by omega,?_⟩
    have eq : v^2+d*(2*x) = x^2+d*d := by rw [←hb];ring
    calc
      _ = (v^2+d*(2*x))%d := (Nat.add_mul_mod_self_left _ _ _).symm
      _ = _ := by rw [eq,Nat.add_mul_mod_self_left,he]
  exact ⟨v,by rw [show 4*v^2 = 2*v*(2*v) by ring]; exact Nat.mul_le_mul hv hv,hc⟩

private theorem plus_descent {d u : ℕ} (ho : Odd d) (h : d ∣ u^2+1) :
    d%4 = 1 := by
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    by_cases hb : d = 1
    · rw [hb]
    have hp := ho.pos
    have hd : 1 < d := by omega
    obtain ⟨v,hv,hc⟩ := nearest hd u
    have hdiv : d ∣ v^2+1 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,hc,←Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd h
    obtain ⟨k,hk⟩ := hdiv
    have hkl : k < d := Nat.lt_of_mul_lt_mul_left
      (show d*k < d*d by have := Nat.mul_le_mul hd hd; omega)
    have hz : (d*k)%4 = 1 ∨ (d*k)%8 = 2 := by
      have := tiny (v:=v)
      omega
    rcases Nat.even_or_odd k with ⟨r,hr⟩|hr
    · rw [hr,mul_add] at hz hk
      have he : (d*r)%4 = 1 := by omega
      have ht := ih r (by omega) (right_odd (d:=d) (by omega)) (u:=v)
        (hk ▸ dvd_add (dvd_mul_left r d) (dvd_mul_left r d))
      rw [Nat.mul_mod,ht,mul_one,Nat.mod_mod] at he
      exact he
    have he : (d*k)%4 = 1 := by
      have := Nat.odd_iff.mp (ho.mul hr)
      omega
    have ht := ih k hkl hr (u:=v) (hk ▸ dvd_mul_left k d)
    rw [Nat.mul_mod,ht,mul_one,Nat.mod_mod] at he
    exact he

private theorem dyadic_mod {k : ℕ} (hk : 0 < k) : (2*4^k)%24 = 8 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ,←mul_assoc,Nat.mul_mod,ih]

private theorem scale_mod {a : ℕ} (ha : 0 < a) (he : a%2 = 0) :
    2^(a+1)%24 = 8 := by
  have hk : 2^(a+1) = 2*4^(a/2) := by
    rw [pow_succ',show (4:ℕ) = 2^2 by rfl,←pow_mul,show 2*(a/2) = a by omega]
  rw [hk]
  exact dyadic_mod (by omega)

private theorem prime_mod {p : ℕ} (hp : p.Prime) (hp8 : p%8 = 1)
    (hdiv : ∀ q, q.Prime → q ∣ (p+1)/2 → q%4 = 1) :
    p%24 = 1 ∧ 73 ≤ p := by
  have h3 : p%3 = 1 := by
    by_contra! hn
    rcases (show p%3 = 0 ∨ p%3 = 2 by omega) with h|h
    · have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    · have := hdiv 3 Nat.prime_three (by omega)
      contradiction
  have h24 : p%24 = 1 := by omega
  refine ⟨h24,?_⟩
  by_contra! h
  rcases (show p = 25 ∨ p = 49 by have := hp.one_lt;omega) with h|h <;> subst p
  · exact (by decide +kernel : ¬ Nat.Prime 25) hp
  · exact (by decide +kernel : ¬ Nat.Prime 49) hp

private theorem odd_square {w : ℕ} (hw : Odd w) (ht : ¬ 3 ∣ w) : w^2%24 = 1 := by
  have hh : ∀ v : Fin 24, v.val%2 = 1 → v.val%3 ≠ 0 → v.val^2%24 = 1 := by decide +kernel
  have := Nat.odd_iff.mp hw
  rw [Nat.pow_mod]
  exact hh ⟨_,Nat.mod_lt _ (by decide)⟩ (by dsimp;omega) (by dsimp;omega)

private theorem filter_mod {A D R W T p : ℕ} (hA : A%24 = 8) (hp : p%24 = 1)
    (hl : A < p) (hW : W%24 = 1) (hT : T = W+R) (hD : D+A*R = T)
    (he : (p+1)*D = A*W+2) :
    D%12 = 5 ∧ T%12 = 9 ∧ R%12 = 8 ∧ (p+1-A)%24 = 18 := by
  have hp1 : (p+1)%24 = 2 := by rw [Nat.add_mod,hp]
  have hA12 : A%12 = 8 := by rw [← Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 24),hA]
  have hW12 : W%12 = 1 := by rw [← Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 24),hW]
  have hh := congrArg (·%24) he
  rw [Nat.mul_mod,hp1,Nat.add_mod (A*W),Nat.mul_mod A W,hA,hW] at hh
  have hd : D%12 = 5 := by
    have re : ∀ k : Fin 24, (2*k.val)%24 = 10 → k.val%12 = 5 := by decide +kernel
    have hh' : D%24%12 = 5 := re ⟨_,Nat.mod_lt _ (by decide)⟩ hh
    rw [Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 24)] at hh'
    exact hh'
  have hb : (p+1-A)%24 = 18 := by
    have hgo : ∀ k : Fin 24, (k.val+8)%24 = 2 → k.val = 18 := by decide +kernel
    have heq : (p+1-A+A)%24 = 2 := by rw [Nat.sub_add_cancel (by exact hl.le.trans (Nat.le_succ _)),hp1]
    rw [Nat.add_mod,hA] at heq
    exact hgo ⟨_,Nat.mod_lt _ (by decide)⟩ heq
  have hv := congrArg (·%12) hD
  rw [Nat.add_mod,Nat.mul_mod A R,hA12] at hv
  have hy := congrArg (·%12) hT
  rw [Nat.add_mod W R,hW12] at hy
  rw [hd,hy] at hv
  have hr : R%12 = 8 := by
    have re : ∀ k : Fin 12, (5+(8*k.val)%12)%12 = (1+k.val)%12 → k.val = 8 := by decide +kernel
    exact re ⟨_,Nat.mod_lt _ (by decide)⟩ hv
  rw [hr] at hy
  exact ⟨hd,hy,hr,hb⟩

private theorem defect_plus {a p w D : ℕ} (ha : a%2 = 0)
    (hp : p%24 = 1) (hd : D%12 = 5)
    (he : (p+1)*D = 2^(a+1)*w^2+2) :
    ∀ d, d ∣ D → d%4 = 1 := by
  have hm : ((p+1)/2)*D = (2^(a/2)*w)^2+1 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [←mul_assoc,show 2*((p+1)/2) = p+1 by omega,he]
    rw [mul_pow,←pow_mul,show a/2*2 = a by omega,pow_succ']
    ring
  intro d h
  have ho : Odd D := Nat.odd_iff.mpr (by omega)
  have hx : D ∣ (2^(a/2)*w)^2+1 := ⟨(p+1)/2,by rw [←hm,mul_comm]⟩
  exact plus_descent (ho.of_dvd_nat h) (h.trans hx)

private theorem geom_class {b p : ℕ} (h : p ≡ 1 [MOD b]) (m : ℕ) :
    (∑ i∈range m,p^i) ≡ m [MOD b] := by
  induction m with
  | zero => rw [range_zero,sum_empty]
  | succ m ih =>
    rw [geom_sum_succ]
    simpa only [one_mul] using (h.mul ih).add_right 1

private theorem index_le {m n : ℕ} (hn : 0 < n) (hd : m ∣ n) :
    n*sigma 1 m ≤ m*sigma 1 n := by
  obtain ⟨t,rfl⟩ := hd
  have ht : 0 < t := Nat.pos_of_mul_pos_left hn
  have hs : m.divisors.image (t*·) ⊆ (m*t).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    rw [mul_comm m t]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left t (Nat.mem_divisors.mp hd).1,
      by rw [mul_comm]; exact hn.ne'⟩
  have hz := sum_le_sum_of_subset (f:=fun x:ℕ => x) hs
  rw [sum_image (by intro a _ b _ hab; exact Nat.mul_left_cancel ht hab),
    ← Finset.mul_sum] at hz
  rw [sigma_one_apply,sigma_one_apply,mul_assoc]
  exact Nat.mul_le_mul_left m hz

private theorem spread {q w R : ℕ} (hw : 1 < w) (hq : q.Prime)
    (hd : q ∣ w) (hR : sigma 1 (w^2) = w^2+R) : w^2 < q*R := by
  have hm := index_le (Nat.pow_pos (by omega : 0 < w) (n:=2)) (pow_dvd_pow_of_dvd hd 2)
  rw [sigma_one_apply_prime_pow hq,hR] at hm
  simp only [sum_range_succ,range_zero,sum_empty] at hm
  have he : 0 < w^2 := Nat.pow_pos (by omega)
  exact Nat.lt_of_mul_lt_mul_right (show w^2*q < q*R*q by linarith only [hm,he])

private theorem three_support {w : ℕ} (hw : 1 < w) (ht : sigma 1 (w^2)%12 = 9) :
    ∃ q : ℕ, q.Prime ∧ q ∣ w ∧ q%3 = 1 ∧ (w.factorization q)%3 = 1 := by
  have hd : 3 ∣ sigma 1 (w^2) := by omega
  rw [sigma_one_apply,Nat.sum_divisors (by exact (Nat.pow_pos (by omega : 0 < w)).ne')] at hd
  obtain ⟨q,hq,hf⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp hd
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqw := hqp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq)
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hf
  let f := w.factorization q
  let V := ∑ i∈range (2*f+1),q^i
  have ht' : q^(2*f+1)%3 = 1 := by
    have hh := geom_sum_mul_add (q-1) (2*f+1)
    rw [Nat.sub_add_cancel hqp.one_lt.le] at hh
    have h0 : 3 ∣ V := hf
    change V*(q-1)+1 = q^(2*f+1) at hh
    rw [←hh,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h0 _)]
  have h3 : q%3 = 1 := by
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (q^2),Nat.pow_mod q 2] at ht'
    rcases (show q%3 = 0 ∨ q%3 = 1 ∨ q%3 = 2 by omega) with h|h|h
    · rw [h,mul_zero] at ht';contradiction
    · exact h
    · rw [h,show (2:ℕ)^2%3 = 1 by rfl,one_pow] at ht';contradiction
  have hu : V%3 = (2*f+1)%3 := geom_class (show q≡1 [MOD 3] from h3) _
  have : V%3 = 0 := Nat.mod_eq_zero_of_dvd hf
  exact ⟨q,hqp,hqw,h3,by change f%3 = 1;omega⟩

private theorem cutoff {w R T A a : ℕ} (hw : 1 < w) (ho : Odd w)
    (hA : A = 2^(a+1)) (hA8 : A%24 = 8)
    (hs : T = sigma 1 (w^2)) (hR : T = w^2+R) (ht : A*R < T) :
    let M := T/R
    let L := 2^Nat.log 2 M
    2 < R ∧ A ≤ L ∧ L ≤ M ∧ (A < L → 2*A ≤ L) ∧ L < R ∧
    (∀ q, q.Prime → q ∣ w → L < q) ∧ (¬w.Prime → L^3 < R) := by
  intro M L
  have hg := hs.symm.trans hR
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hw.ne'
  have hsp := spread hw hq hd hg
  have hp : 0 < w := by omega
  have hwr : w < R := Nat.lt_of_mul_lt_mul_left (show w*w < w*R from
    lt_of_lt_of_le (by rw [←pow_two]; exact hsp) (Nat.mul_le_mul_right R (Nat.le_of_dvd hp hd)))
  have hr : 2 < R := by omega
  have hM : A ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < R)).mpr ht.le
  have hM0 : M ≠ 0 := by omega
  have hlo : a+1 ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by decide) (hA ▸ hM)
  have hl : A ≤ L := hA.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hlo
  have hLM : L ≤ M := Nat.pow_log_le_self 2 hM0
  have hdy : A < L → 2*A ≤ L := by
    intro hu
    have t : a+1 < Nat.log 2 M := by
      by_contra! hn
      have hb : a+1 = Nat.log 2 M := by omega
      have : A = L := by rw [hA,hb]
      omega
    rw [hA,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) t
  have hqs : ∀ z, z.Prime → z ∣ w → L < z := by
    intro z hz hwz
    have hz' : M < z+1 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < R)).mpr (by
        rw [add_mul,one_mul];have := spread hw hz hwz hg;omega)
    have he : 2 ∣ L := dvd_pow_self 2 (by omega)
    have ht' : Odd z := ho.of_dvd_nat hwz
    have := Nat.odd_iff.mp ht'
    omega
  have hlr : L < R := by have := hqs q hq hd;have := Nat.le_of_dvd hp hd;omega
  refine ⟨hr,hl,hLM,hdy,hlr,hqs,?_⟩
  intro hn
  have hqL := hqs q hq hd
  obtain ⟨v,hv⟩ := hd
  have hv1 : v ≠ 1 := by
    intro e
    rw [e,mul_one] at hv
    exact hn (hv.symm ▸ hq)
  obtain ⟨t,htp,htd⟩ := Nat.exists_prime_and_dvd hv1
  have htp' := hqs t htp (htd.trans (by rw [hv];exact dvd_mul_left v q))
  have hlv : L < v := htp'.trans_le (Nat.le_of_dvd (Nat.pos_of_mul_pos_left (hv ▸ hp)) htd)
  have hf : q*v^2 < R := Nat.lt_of_mul_lt_mul_left (show q*(q*v^2) < q*R by
    rw [hv] at hsp;linarith only [hsp])
  rw [pow_succ']
  exact lt_of_le_of_lt (Nat.mul_le_mul hqL.le (Nat.pow_le_pow_left hlv.le 2)) hf

private theorem balance {A p W T R : ℕ} (hA : 0 < A) (hAp : A < p) (hr : T = W+R)
    (he : (A-1)*(p+1)*T+2 = A*p*W) :
    let D := T-A*R
    let b := p+1-A
    A*R < T ∧ (p+1)*D = A*W+2 ∧ b*D = A*(A-1)*R+2 ∧ b*W = (A-1)*(A+b)*R+2 := by
  intro D b
  have hh : A*R < T := by
    by_contra! h
    have hlt : A*W ≤ (A-1)*T := by
      linarith only [h,congrArg (A*·) hr,congrArg (·*T) (Nat.sub_add_cancel hA)]
    linarith only [Nat.mul_le_mul_left (p+1) hlt,he,Nat.zero_le (A*W)]
  have hd : D+A*R = T := Nat.sub_add_cancel hh.le
  have hb : b+A = p+1 := Nat.sub_add_cancel (by omega)
  have h1 : (p+1)*D = A*W+2 := by
    linarith only [he,congrArg ((p+1)*·) hd,congrArg (A*(p+1)*·) hr,
      congrArg (·*((p+1)*T)) (Nat.sub_add_cancel hA)]
  have h2 : b*D = A*(A-1)*R+2 := by
    linarith only [h1,congrArg (·*D) hb,congrArg (A*·) hd,congrArg (A*·) hr,
      congrArg (·*(A*R)) (Nat.sub_add_cancel hA)]
  exact ⟨hh,h1,h2,by
    linarith only [h2,congrArg (b*·) hd,congrArg (b*·) hr,
      congrArg (·*(b*R)) (Nat.sub_add_cancel hA)]⟩

private theorem gain {w : ℕ} (hw : 1 < w) : w^2 < sigma 1 (w^2) := by
  have h2 : 1 < w^2 := one_lt_pow₀ hw (by decide)
  have hs : ({1,w^2} : Finset ℕ) ⊆ (w^2).divisors := by
    intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by omega⟩
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact one_dvd _
    · exact dvd_rfl
  have ht := sum_le_sum_of_subset (f:=fun x:ℕ => x) hs
  rw [sum_insert (by simp;omega),sum_singleton] at ht
  rw [sigma_one_apply]
  omega

private theorem coprime_odd {W R b B : ℕ}
    (ho : Odd W) (he : b*W = B*R+2) : W.Coprime R := by
  have hd := Nat.gcd_dvd_left W R
  have hx : W.gcd R ∣ B*R+2 := he ▸ dvd_mul_of_dvd_right hd b
  have hh : W.gcd R ∣ 2 :=
    (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_right W R) B)).mpr hx
  rcases (Nat.dvd_prime Nat.prime_two).mp hh with h|h
  · exact h
  · exact (ho.not_two_dvd_nat (h ▸ hd)).elim

private theorem no_one {W R b B : ℕ} (hw : 0 < W)
    (hr : 2 < R) (hh : 2 < b) (hb : b < R) (he : b*W = B*R+2) :
    ¬R ∣ W-1 := by
  intro hd
  have hmod : b*W%R = 2 := by
    rw [he,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
  have hW : W%R = 1 := by
    calc
      _ = (W-1+1)%R := by rw [Nat.sub_add_cancel hw]
      _ = _ := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mul_mod,hW,mul_one,Nat.mod_mod,Nat.mod_eq_of_lt hb] at hmod
  omega

private theorem prime_mod_one {w R : ℕ} (hp : w.Prime)
    (hr : sigma 1 (w^2) = w^2+R) : R ∣ w^2-1 := by
  rw [sigma_one_apply_prime_pow hp] at hr
  simp only [sum_range_succ,range_zero,sum_empty,pow_zero,pow_one] at hr
  have hp' := hp.one_lt
  have hR : R = w+1 := by omega
  have hi : w^2 = R*(w-1)+1 := by
    rw [hR]
    linarith only [congrArg (·*(w+1)) (Nat.sub_add_cancel hp'.le)]
  exact ⟨w-1,by rw [hi,Nat.add_sub_cancel]⟩

private theorem inverse {W R b A : ℕ} (ha : 1 < A) (hr : 2 < R)
    (hb : b < R) (ho : Odd W) (he : b*W = (A-1)*(A+b)*R+2) :
    let v := ((2:ZMod R)*(W:ZMod R)⁻¹).val
    let U := (v*W-2)/R
    let F := 4*U+(v+1)^2
    v = b ∧ (Nat.sqrt F+1-v)/2 = A ∧ (Nat.sqrt F)^2 = F := by
  intro v U F
  have hc := coprime_odd ho he
  have hh : (b:ZMod R)*(W:ZMod R) = 2 := by
    rw [←Nat.cast_mul,he]
    simp
  have hv : v = b := by
    unfold v
    rw [←hh,mul_assoc,ZMod.coe_mul_inv_eq_one _ hc,mul_one,ZMod.val_natCast,Nat.mod_eq_of_lt hb]
  have hu : U = (A-1)*(A+b) := by
    unfold U
    rw [hv,he,Nat.add_sub_cancel]
    exact Nat.div_eq_of_eq_mul_left (by omega) rfl
  have hf : F = (2*(A-1)+b+1)^2 := by
    unfold F
    rw [hu,hv]
    have ht : A+b = (A-1)+b+1 := by omega
    rw [ht]
    ring
  rw [hv,hf,Nat.sqrt_eq']
  exact ⟨rfl,by omega,rfl⟩

private theorem no_small {E W R b L B : ℕ}
    (hr : 2 < R) (hb : 2 < b) (he : b*W = B*R+2)
    (ht : E+L*R = W+R) (hl : b ≤ L) (hs : L^3 < R) (hx : E ≤ L*(L-1)) : False := by
  have hz : b*E < R := lt_of_le_of_lt
    (show b*E ≤ L^3 by
      rw [pow_succ',pow_two]
      exact Nat.mul_le_mul hl (hx.trans (Nat.mul_le_mul_left L (Nat.sub_le _ _)))) hs
  have h : b*E%R = 2 := by
    calc
      _ = (b*E+b*L*R)%R := (Nat.add_mul_mod_self_right _ _ _).symm
      _ = (b*W+b*R)%R := by rw [mul_assoc b L,←mul_add,ht,mul_add]
      _ = 2 := by rw [Nat.add_mul_mod_self_right,he,add_comm,
        Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
  rw [Nat.mod_eq_of_lt hz] at h
  have hp : 0 < E := Nat.pos_of_mul_pos_left (by omega : 0 < b*E)
  have hbb : b*1 ≤ b*E := Nat.mul_le_mul_left b hp
  rw [mul_one] at hbb
  omega

private theorem selector {A b p w T R L D : ℕ}
    (hw : 1 < w) (hr : 2 < R) (hA : 2 < A) (ha : A ≤ L)
    (hL : L ≤ T/R) (hdy : A < L → 2*A ≤ L) (hl : L < R)
    (hg : ¬w.Prime → L^3 < R) (hs : sigma 1 (w^2) = T)
    (ht : T = w^2+R) (hd : D+A*R = T) (hb : 2 < b) (hv : b+A = p+1)
    (hp : (p+1)*D = A*w^2+2) (hbD : b*D = A*(A-1)*R+2)
    (hbW : b*w^2 = (A-1)*(A+b)*R+2) :
    let E := T-L*R
    (E ≤ L*(L-1) ∧ A = L ∧ R < b ∧ (T/R = L ∨ w.Prime)) ∨
      (L*(L-1) < E ∧ b < R ∧ ¬R ∣ w^2-1 ∧ L^3 < R) := by
  intro E
  have hEL : E+L*R = T := Nat.sub_add_cancel
    ((Nat.le_div_iff_mul_le (by omega : 0 < R)).mp hL)
  have hw0 : 0 < w^2 := Nat.pow_pos (by omega)
  have hn : b < R → ¬R ∣ w^2-1 := fun h => no_one hw0 hr hb h hbW
  have hs3 : b < R → L^3 < R := fun h =>
    hg (fun hw' => hn h (prime_mod_one hw' (hs.trans ht)))
  rcases le_or_gt E (L*(L-1)) with hc|hc
  · have hAL : A = L := by
      by_contra hne
      have h2 := (Nat.le_div_iff_mul_le (by omega : 0 < R)).mp
        ((hdy (lt_of_le_of_ne ha hne)).trans hL)
      rw [mul_assoc] at h2
      have h3 : T ≤ 2*D := by omega
      have h4 : (p+1)*D < A*T := by
        rw [hp,ht,mul_add]
        have := Nat.mul_le_mul hA.le hr.le
        omega
      have hsmall : p+1 < 2*A := Nat.lt_of_mul_lt_mul_right
        (show (p+1)*D < 2*A*D from h4.trans_le (by
          rw [mul_comm 2 A,mul_assoc]
          exact Nat.mul_le_mul_left A h3))
      have : b < R := by omega
      exact no_small hr hb hbW (hEL.trans ht) (by omega : b ≤ L) (hs3 this) hc
    have hED : E = D := by rw [hAL] at hd; omega
    have hbR : R < b := by
      have hh : R*D ≤ A*(A-1)*R := by
        rw [hAL,←hED,mul_comm R]
        exact Nat.mul_le_mul_right R hc
      exact Nat.lt_of_mul_lt_mul_right (show R*D < b*D by omega)
    refine Or.inl ⟨hc,hAL,hbR,?_⟩
    by_cases hw' : w.Prime
    · exact Or.inr hw'
    have hER : E < R := by
      have h2 : L*(L-1) ≤ L^3 := by
        have hi : L ≤ L^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ (by omega)
        rw [pow_succ']
        exact Nat.mul_le_mul_left L ((Nat.sub_le _ _).trans hi)
      exact hc.trans_lt (h2.trans_lt (hg hw'))
    exact Or.inl (Nat.div_eq_of_lt_le (by omega) (by rw [add_mul,one_mul];omega))
  have hca : A*(A-1) < D :=
    lt_of_le_of_lt (Nat.mul_le_mul ha (Nat.sub_le_sub_right ha 1))
      (hc.trans_le (show E ≤ D by have := Nat.mul_le_mul_right R ha;omega))
  have hu : b < R := by
    apply Nat.lt_of_mul_lt_mul_right (a:=D)
    rw [hbD,mul_comm R]
    have h := Nat.mul_le_mul_right R hca
    rw [Nat.succ_mul] at h
    omega
  exact Or.inr ⟨hc,hu,hn hu,hs3 hu⟩

-- Small remainder E: the scale is the leading power of two in T/R.
def H1 : Prop :=
  ∀ w : ℕ, 1 < w → Odd w →
    let W := w^2
    let T := sigma 1 W
    let R := T - W
    let M := T / R
    let L := 2 ^ Nat.log 2 M
    let E := T - L * R
    let p := (L * W + 2) / E - 1
    E ≤ L * (L-1) → (M = L ∨ w.Prime) → L % 24 = 8 →
    T % 12 = 9 → R % 12 = 8 → E % 12 = 5 → W.Coprime R →
    (∀ d : ℕ, d ∣ E → d % 4 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ w → L < q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ w ∧ q % 3 = 1 ∧ w.factorization q % 3 = 1) →
    p.Prime → 73 ≤ p → p % 24 = 1 → p.Coprime w → L < p → R < p+1-L →
    (∀ q : ℕ, q.Prime → q ∣ (p+1)/2 → q % 4 = 1) →
    ¬ E ∣ L * W + 2

-- Large remainder E: a least residue gives the offset b. The discriminant
-- determines the only possible scale, with a necessary exact-square test.
def H2 : Prop :=
  ∀ w : ℕ, 1 < w → Odd w →
    let W := w^2
    let T := sigma 1 W
    let R := T - W
    let L := 2 ^ Nat.log 2 (T / R)
    let E := T - L * R
    let b := ((2 : ZMod R) * (W : ZMod R)⁻¹).val
    let U := (b * W - 2) / R
    let F := 4 * U + (b+1)^2
    let A := (Nat.sqrt F + 1 - b) / 2
    let D := T - A * R
    let p := A+b-1
    L * (L-1) < E → L^3 < R → (¬ R ∣ W-1) → W.Coprime R →
    A ≤ L → A = 2 ^ Nat.log 2 A → A % 24 = 8 → b % 24 = 18 →
    T % 12 = 9 → R % 12 = 8 → D % 12 = 5 →
    (∀ d : ℕ, d ∣ D → d % 4 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ w → L < q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ w ∧ q % 3 = 1 ∧ w.factorization q % 3 = 1) →
    p.Prime → 73 ≤ p → p % 24 = 1 → p.Coprime w → A < p →
    (∀ q : ℕ, q.Prime → q ∣ (p+1)/2 → q % 4 = 1) →
    (Nat.sqrt F)^2 ≠ F

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ a u c p w ha _ hodd _ _ large rel hp _ cop form _ hae hw _ _ _ hp8 hplus eq
  rw [form] at hodd large rel eq
  have how := (Nat.odd_mul.mp hodd).2
  have ho : Odd w := by rw [pow_two] at how; exact (Nat.odd_mul.mp how).1
  let W := w^2
  let T := sigma 1 W
  let R := T-W
  let A := 2^(a+1)
  let b := p+1-A
  let D := T-A*R
  let L := 2^Nat.log 2 (T/R)
  have hA : A%24 = 8 := scale_mod ha hae
  have h8 : 2 < A := by have h := Nat.mod_le A 24; rw [hA] at h; exact lt_of_lt_of_le (by decide) h
  have hAp : A < p := large p hp (dvd_mul_right _ _)
  have ht : T = W+R := (Nat.add_sub_of_le (gain hw).le).symm
  have hsig : sigma 1 p = p+1 := by
    have h := sigma_one_apply_prime_pow (i:=1) hp
    simpa [sum_range_succ,Nat.add_comm] using h
  rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right 2),hsig] at eq
  change (p+1)*T = p*W+c at eq
  change p*W = (A-1)*c+2 at rel
  have he : (A-1)*(p+1)*T+2 = A*p*W := by
    linarith only [congrArg ((A-1)*·) eq,rel,
      congrArg (·*(p*W)) (Nat.sub_add_cancel (show 1 ≤ A by omega))]
  obtain ⟨hAR,hh,hbD,hbW⟩ := balance (by omega : 0 < A) hAp ht he
  have hd : D+A*R = T := Nat.sub_add_cancel hAR.le
  have hb : b+A = p+1 := Nat.sub_add_cancel (hAp.le.trans (Nat.le_succ _))
  obtain ⟨hp24,h73⟩ := prime_mod hp hp8 hplus
  have hn : ¬ 3 ∣ w := by
    intro h3
    have hx : A < 3 := large 3 Nat.prime_three
      (dvd_mul_of_dvd_right (h3.trans (dvd_pow_self w (by decide : 2 ≠ 0))) _)
    omega
  obtain ⟨hd5,ht9,hr8,hb18⟩ := filter_mod hA hp24 hAp (odd_square ho hn) ht hd hh
  have hbl : 2 < b := by have : b%24 = 18 := hb18; omega
  have hdp := defect_plus hae hp24 hd5 hh
  have hsq := three_support hw ht9
  have hcop := coprime_odd how hbW
  obtain ⟨hr,hAL,hLM,hdy,hLR,hql,hbig⟩ :=
    cutoff hw ho (rfl : A = 2^(a+1)) hA (rfl : T = sigma 1 (w^2)) ht hAR
  rcases selector hw hr h8 hAL hLM hdy hLR hbig (rfl : sigma 1 (w^2) = T)
    ht hd hbl hb hh hbD hbW with ⟨hc,hal,hrb,hm⟩|⟨hc,hbr,hn1,hl3⟩
  · change A = L at hal
    have hD : 0 < D := by omega
    have hx : (L*W+2)/(T-L*R)-1 = p := by
      rw [← hal,Nat.div_eq_of_eq_mul_left hD hh.symm,Nat.add_sub_cancel]
    have h := h₁ w hw ho
    dsimp only at h
    rw [show (L*W+2)/(T-L*R)-1 = p from hx] at h
    have h' := h hc hm (show L%24 = 8 by rw [←hal]; exact hA) ht9 hr8
    dsimp only [L,T,R,W] at hal
    rw [←hal] at h'
    dsimp only [T,R,W] at hql
    rw [←hal] at hql
    exact h' hd5 hcop hdp hql hsq hp h73 hp24 cop hAp hrb hplus
      (show D ∣ A*W+2 by rw [←hh]; exact dvd_mul_left D (p+1))
  · obtain ⟨hv,hu,hf⟩ := inverse (by omega : 1 < A) hr hbr how hbW
    have hy : A = 2^Nat.log 2 A := by unfold A; rw [Nat.log_pow (by decide)]
    have hz : A+b-1 = p := by omega
    have h := h₂ w hw ho
    dsimp only at h
    rw [hv] at h hu hf
    rw [hu,hz] at h
    exact h hc hl3 hn1 hcop hAL hy hA hb18 ht9 hr8 hd5 hdp hql hsq hp h73 hp24 cop hAp hplus hf

end OMA.R_oeis_a191363_R1_H2_R1_H1_R1_H2_R1_H1_R1
