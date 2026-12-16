import OMAReductions.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Reduction oeis-a191363.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1: two logarithmic windows

In the high-power-of-three step of #293212, put P = 3^E and peel
w = b q^a at its least prime q. Write B = b², S = σ(B),
A = (q^(2a) − 1)/(q − 1), L = 4PB − (3P − 1)S and K = 4PB − qL.
The original failure implies L = 4 + KA with 0 < K < L.
Thus if P ≤ q² we can recover q,a by quotient and logarithm
from b and a rank-bounded label E. Otherwise put F = 4B − 3S.
Then 0 < C = 4B − qF < F, so b alone now determines q.
Because CA − F = 3σ(w²) − 4w² is positive, either
  F < CA < 2F, determining 2a by a base-q logarithm, or
  2F ≤ CA, giving qS < PC < 3qS and determining E by a base-3 logarithm.
Each child tests a power on a cofactor with one fewer distinct prime.
None assumes the original quotient on the reconstructed w.

Conversely a failing q-power test gives 4P w² = (3P − 1)σ(w²) + 4
by the geometric sum. The middle child tests the equivalent equation
P(3σ(w²) − 4w²) = σ(w²) − 4 directly. These identities restore the
original quotient and exact exponent. Compare Alekseyev,
arXiv:2601.17832 §3.1, for bounded searches with missing factors.
-/

-- Credit: @WahajAB

namespace OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction Finset

-- The general peeling and Euler estimate through price are reused from
-- @WahajAB, https://github.com/lefttosolve2/open-math-agents/pull/303130
private theorem odd_part {v w : ℕ} (hw : Odd w) (hv : v ∣ w) : Odd v := by
  obtain ⟨d,hd⟩ := hv
  rw [hd] at hw
  exact (Nat.odd_mul.mp hw).1

private theorem peel {w : ℕ} (hw : 1 < w) :
    ∃ q a b : ℕ, q.Prime ∧ 0 < a ∧ w = b*q^a ∧ q.Coprime b ∧
      0 < b ∧ b < w ∧ q ∣ w ∧ q=w.minFac ∧
      (∀ r : ℕ, r.Prime → r ∣ b → q < r) ∧
      w.primeFactors.card = b.primeFactors.card+1 := by
  let q := w.minFac
  let a := w.factorization q
  let b := w / q^a
  have hw0 : w ≠ 0 := by omega
  have hq : q.Prime := Nat.minFac_prime hw.ne'
  have hqw : q ∣ w := Nat.minFac_dvd _
  have ha : 0 < a := hq.factorization_pos_of_dvd hw0 hqw
  have he : w = b*q^a := by
    rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self w q).symm
  have hc : q.Coprime b := Nat.coprime_ordCompl hq hw0
  have hn := hq.coprime_iff_not_dvd.mp hc
  have hb : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro h
    exact hn (by rw [h]; exact dvd_zero q)
  have hqa : 1 < q^a :=
    lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (pow_pos hq.pos _) (dvd_pow_self q ha.ne'))
  refine ⟨q,a,b,hq,ha,he,hc,hb,?_,hqw,rfl,?_,?_⟩
  · calc
      b = b*1 := (mul_one _).symm
      _ < b*q^a := Nat.mul_lt_mul_of_pos_left hqa hb
      _ = w := he.symm
  · intro r hr hd
    have hbw : b ∣ w := by rw [he]; exact dvd_mul_right _ _
    have hl : q ≤ r := Nat.minFac_le_of_dvd hr.two_le (hd.trans hbw)
    exact lt_of_le_of_ne hl (fun h => hn (h.symm ▸ hd))
  · have hn' : q ∉ b.primeFactors := fun h => hn (Nat.dvd_of_mem_primeFactors h)
    have hu : b.primeFactors ∪ ({q} : Finset ℕ) = insert q b.primeFactors := by
      ext x
      simp only [Finset.mem_union,Finset.mem_singleton,Finset.mem_insert,or_comm]
    rw [he,Nat.primeFactors_mul hb.ne' (pow_ne_zero _ hq.ne_zero),
      Nat.primeFactors_prime_pow ha.ne' hq,hu,card_insert_of_notMem hn']

private theorem sigma_ge {v : ℕ} (hv : 0 < v) : v ≤ sigma 1 v := by
  rw [sigma_one_apply]
  exact single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl v,hv.ne'⟩)

private theorem one_price {q k B T Q S : ℕ} (hq : 3 ≤ q)
    (ht : q*T^2 ≤ (q+2*k)*B^2) (hs : (q-1)*S ≤ q*Q) :
    (q-2)*(T*S)^2 ≤ (q-2+2*(k+1))*(B*Q)^2 := by
  have h1 : 0 < (q-1)^2 := pow_pos (by omega) _
  have h2 : (q-2)*q ≤ (q-1)^2 := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 2 ≤ q by omega)
    rw [show q-2=r by omega,show q-1=r+1 by omega,hr]
    nlinarith
  rw [show q-2+2*(k+1)=q+2*k by omega]
  refine Nat.le_of_mul_le_mul_left ?_ h1
  calc
    _ = (q-2)*T^2*((q-1)*S)^2 := by ring
    _ ≤ (q-2)*T^2*(q*Q)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = (q-2)*q*Q^2*(q*T^2) := by ring
    _ ≤ (q-1)^2*Q^2*((q+2*k)*B^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ h2) ht
    _ = _ := by ring

private theorem price (u : ℕ) (hu : 0 < u) (ho : Odd u)
    (f : ℕ) (hf : 3 ≤ f) (hmin : ∀ r : ℕ, r.Prime → r ∣ u → f ≤ r) :
    (f-2)*(sigma 1 (u^2))^2 ≤ (f-2+2*u.primeFactors.card)*(u^2)^2 := by
  induction u using Nat.strong_induction_on generalizing f with
  | h u ih =>
    by_cases hu1 : u = 1
    · subst u; simp
    obtain ⟨q,a,b,hq,ha,hfac,hc,hb,hl,hd,_,ht,hcard⟩ :=
      peel (show 1 < u by omega)
    have hbw : b ∣ u := by rw [hfac]; exact dvd_mul_right _ _
    have hob := odd_part ho hbw
    have hqf := hmin q hq hd
    have hq3 : 3 ≤ q := hf.trans hqf
    have hnext (r : ℕ) (hr : r.Prime) (hd' : r ∣ b) : q+2 ≤ r := by
      have := ht r hr hd'
      have h1 := Nat.odd_iff.mp (odd_part ho hd)
      have h2 := Nat.odd_iff.mp (odd_part hob hd')
      omega
    have hi := ih b hl hb hob (q+2) (by omega) hnext
    rw [show q+2-2=q by omega] at hi
    have hs : (q-1)*sigma 1 (q^(2*a)) ≤ q*q^(2*a) := by
      rw [sigma_one_apply_prime_pow hq,mul_comm (q-1)]
      have hh := geom_sum_mul_add (q-1) (2*a+1)
      rw [Nat.sub_add_cancel hq.one_lt.le,pow_succ'] at hh
      omega
    have hk := one_price hq3 hi hs
    have hu2 : u^2 = b^2*q^(2*a) := by rw [hfac,mul_pow,←pow_mul,mul_comm a]
    rw [←hcard,←isMultiplicative_sigma.map_mul_of_coprime
      (hc.symm.pow 2 (2*a)).gcd_eq_one,←hu2] at hk
    have hm := Nat.mul_le_mul_left (q-f)
      (Nat.pow_le_pow_left (sigma_ge (pow_pos hu 2)) 2)
    have he : q-2=f-2+(q-f) := by omega
    rw [he] at hk
    linarith only [hk,hm]

private theorem rank_cap {w q : ℕ} (hw : 1 < w) (ho : Odd w)
    (hq : 3 ≤ q) (hm : q=w.minFac) (hi : 4*w^2 < 3*sigma 1 (w^2)) :
    q < 2+3*w.primeFactors.card := by
  have hw0 : 0 < w := by omega
  have hm' (r : ℕ) (hr : r.Prime) (h : r ∣ w) : q ≤ r := by
    rw [hm]; exact Nat.minFac_le_of_dvd hr.two_le h
  have hsq : (4*w^2)^2 < (3*sigma 1 (w^2))^2 := by
    rw [sq (4*w^2),sq (3*sigma 1 (w^2))]
    exact Nat.mul_lt_mul_of_lt_of_lt hi hi
  have hsq' := Nat.mul_lt_mul_of_pos_left hsq (show 0 < q-2 by omega)
  have hz : (16*(q-2))*(w^2)^2 < (9*(q-2+2*w.primeFactors.card))*(w^2)^2 := by
    linarith only [hsq',price w hw0 ho q hq hm']
  have hh := Nat.lt_of_mul_lt_mul_right hz
  omega

private theorem common {W T D J P : ℕ} (hd : D+T=2*W)
    (hq : 2*W=3*D+J) (hj : J < D) (hc : J%12=11)
    (hdiv : J ∣ D-2) (hp : P=2*((D-2)/J)+1) :
    0 < J ∧ 4*W < 3*T ∧ 3*T-4*W=J ∧ T=4+P*J ∧
      4*P*W=(3*P-1)*T+4 := by
  have hj0 := Nat.mod_le J 12
  have hh : P*J=2*(D-2)+J := by
    linarith only [congrArg (·*J) hp,Nat.mul_div_cancel' hdiv]
  have hT : T=4+P*J := by omega
  have hu : 3*T=4*W+J := by omega
  refine ⟨by omega,by omega,by omega,hT,?_⟩
  linarith only [congrArg (P*·) hu,hT,
    congrArg (·*T) (Nat.sub_add_cancel (show 1 ≤ 3*P by omega))]

private theorem block {q B S Q A P : ℕ}
    (hq : 5 ≤ q) (hn : ¬q ∣ 4*P*B)
    (hg : Q+A=q*A+1) (ha : q+1 ≤ A)
    (he : 4*P*(B*Q)=(3*P-1)*(S*(Q+A))+4) :
    let L := 4*P*B-(3*P-1)*S
    let K := 4*P*B-q*L
    4 < L ∧ L+(3*P-1)*S=4*P*B ∧ 0 < K ∧ 4*P*B=q*L+K ∧
      L=4+K*A ∧ K ∣ L-4 ∧ (L-4)/K=A ∧ 4*P*B/L=q ∧
      1+(q-1)*A=Q := by
  intro L K
  have ht : (3*P-1)*S < 4*P*B := by
    by_contra! hh
    linarith only [Nat.mul_le_mul hh (show Q ≤ Q+A by omega),he]
  have hL : L+(3*P-1)*S=4*P*B := Nat.sub_add_cancel ht.le
  have hA : L+q*L*A=4*P*B*A+4 := by
    linarith only [congrArg (·*(Q+A)) hL,congrArg (L*·) hg,he]
  have hle : q*L ≤ 4*P*B := by
    by_contra! hh
    linarith only [Nat.mul_le_mul_right A (show 4*P*B+1 ≤ q*L from hh),
      hA,ha,hq,Nat.zero_le L]
  have hk : 4*P*B=q*L+K := (Nat.add_sub_of_le hle).symm
  have hk0 : 0 < K := by
    by_contra! hz
    exact hn ⟨L,by omega⟩
  have hKA : L=4+K*A := by linarith only [congrArg (·*A) hk,hA]
  have hsmall : K < L := by
    have hh := Nat.mul_le_mul_left K (show 1 ≤ A by omega)
    omega
  have hpart : L-4=K*A := by omega
  have hdiv : (L-4)/K=A := Nat.div_eq_of_eq_mul_right hk0 hpart
  have hL4 : 4 < L := by
    have := Nat.mul_pos hk0 (show 0 < A by omega)
    omega
  refine ⟨hL4,hL,hk0,hk,hKA,⟨A,hpart⟩,hdiv,?_,?_⟩
  · exact Nat.div_eq_of_lt_le (by linarith only [hk,hk0])
      (by linarith only [hk,hsmall])
  · have ht' := Nat.mul_le_mul_right A (show 1 ≤ q by omega)
    rw [Nat.sub_mul,one_mul]
    omega

private theorem high {q B S P L K A : ℕ}
    (hq : 5 ≤ q) (hb : 0 < B) (hp : 0 < P) (hh : q^2 < P)
    (ha : q+1 ≤ A) (hL : L+(3*P-1)*S=4*P*B)
    (hk0 : 0 < K) (hk : 4*P*B=q*L+K) (hA : L=4+K*A) :
    let F := 4*B-3*S
    let C := 4*B-q*F
    4*B/F=q ∧ 0 < C ∧ C < F ∧ F+3*S=4*B ∧ 4*B=q*F+C ∧ P*C=q*S+K := by
  intro F C
  have hs : S < 2*B := by
    have h1 := Nat.mul_le_mul_right S (show 2*P ≤ 3*P-1 by omega)
    have h2 : (2*P)*S < (2*P)*(2*B) := by
      linarith only [h1,hL,hA,Nat.zero_le (K*A)]
    exact Nat.lt_of_mul_lt_mul_left h2
  have hi : P*(4*B+3*q*S)=P*(4*q*B)+(q*S+K) := by
    linarith only [hk,congrArg (q*·) hL,
      congrArg (·*(q*S)) (Nat.sub_add_cancel (show 1 ≤ 3*P by omega))]
  have hi' : 4*q*B < 4*B+3*q*S := by
    have h : P*(4*q*B) < P*(4*B+3*q*S) := by omega
    exact Nat.lt_of_mul_lt_mul_left h
  let c := 4*B+3*q*S-4*q*B
  have hc : 0 < c := Nat.sub_pos_of_lt hi'
  have hc' : c+4*q*B=4*B+3*q*S := Nat.sub_add_cancel hi'.le
  have hpc : P*c=q*S+K := by
    linarith only [hi,congrArg (P*·) hc']
  have hK : K*(q+1)<L := by
    have hm := Nat.mul_le_mul_left K ha
    omega
  have ht : q*(q+1)*K < 4*P*B := by
    linarith only [Nat.mul_lt_mul_of_pos_left hK (show 0 < q by omega),hk,hk0]
  have hs' := Nat.mul_lt_mul_of_lt_of_lt hh hs
  have ht' : (q*P)*((q+1)*c)<(q*P)*(4*B) := by
    linarith only [congrArg (q*(q+1)*·) hpc,ht,
      Nat.mul_lt_mul_of_pos_left hs' (show 0 < q+1 by omega),
      Nat.mul_lt_mul_of_pos_right (show 2*(q+1)+4 < 4*q by omega)
        (Nat.mul_pos hp hb)]
  have hu : (q+1)*c < 4*B := Nat.lt_of_mul_lt_mul_left ht'
  have hsf : 3*S < 4*B := by
    have h : q*(3*S) < q*(4*B) := by
      linarith only [hc',hu,Nat.zero_le (q*c)]
    exact Nat.lt_of_mul_lt_mul_left h
  have hf : F+3*S=4*B := Nat.sub_add_cancel hsf.le
  have hrem : 4*B=q*F+c := by
    linarith only [hc',congrArg (q*·) hf]
  have hr : c<F := by
    have h : q*c < q*F := by linarith only [hu,hrem]
    exact Nat.lt_of_mul_lt_mul_left h
  have heq : C=c := by change 4*B-q*F=c; omega
  rw [heq]
  refine ⟨?_,hc,hr,hf,hrem,hpc⟩
  exact Nat.div_eq_of_lt_le (by linarith only [hrem,hc])
    (by linarith only [hrem,hr])

private theorem balance {F S B q A C Q J : ℕ}
    (hf : F+3*S=4*B) (hc : 4*B=q*F+C)
    (hg : Q+A=q*A+1) (hj : 3*(S*(Q+A))=4*(B*Q)+J) :
    C*A=F+J := by
  linarith only [hj,congrArg (·*A) hc,congrArg (·*(Q+A)) hf,
    congrArg (F*·) hg]

private theorem first_log {q n F C A : ℕ} (hq : 5 ≤ q) (hc : 0 < C)
    (hg : 1+(q-1)*A=q^n) (hlo : F<C*A) (hhi : C*A<2*F) :
    Nat.log q (1+(q-1)*((2*F-1)/C))=n := by
  let M := (2*F-1)/C
  have hm : A ≤ M := by
    apply (Nat.le_div_iff_mul_le hc).mpr
    rw [mul_comm]
    omega
  have hm' : M < 2*A := by
    have hd : M*C ≤ 2*F-1 := Nat.div_mul_le_self _ _
    have hl : M*C < 2*A*C := by linarith only [hd,hlo,Nat.sub_le (2*F) 1]
    exact Nat.lt_of_mul_lt_mul_right hl
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [←hg]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left (q-1) hm) _
  · rw [pow_succ',←hg]
    have h1 := Nat.mul_lt_mul_of_pos_left hm' (show 0 < q-1 by omega)
    have h2 := Nat.mul_le_mul_right (1+(q-1)*A) (show 2 ≤ q by omega)
    change 1+(q-1)*M < q*(1+(q-1)*A)
    linarith only [h1,h2]

private theorem last_log {q e F C A S J K : ℕ} (hq : 5 ≤ q) (hc : 0 < C)
    (ha : q+1 ≤ A) (hk : 0 < K) (hpc : 3^e*C=q*S+K)
    (hb : C*A=F+J) (ht : S*(q*A+1)=4+3^e*J) (hhi : 2*F ≤ C*A) :
    Nat.log 3 ((3*q*S-1)/C)=e := by
  have hfj : F ≤ J := by omega
  have hqA : 2 ≤ q*A := by
    have := Nat.mul_le_mul_left q (show 1 ≤ A by omega)
    omega
  have h1 : 3^e*C*A < 3*q*S*A := by
    linarith only [congrArg (3^e*·) hb,ht,Nat.mul_le_mul_left (3^e) hfj,
      Nat.mul_le_mul_left S hqA]
  have h2 : 3^e*C < 3*q*S := Nat.lt_of_mul_lt_mul_right h1
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact (Nat.le_div_iff_mul_le hc).mpr (by omega)
  · have h3 := Nat.div_mul_le_self (3*q*S-1) C
    have h4 : (3*q*S-1)/C*C < 3^(e+1)*C := by
      rw [pow_succ']
      linarith only [h3,hpc,hk,Nat.sub_le (3*q*S) 1]
    exact Nat.lt_of_mul_lt_mul_right h4

def H1 : Prop :=
  ∀ b e : ℕ, 1 < b → 9 ≤ e → e % 8 = 1 →
    let B := b^2
    let S := sigma 1 B
    let P := 3^e
    P < (2+3*(b.primeFactors.card+1))^2 →
    let L := 4*P*B-(3*P-1)*S
    let q := 4*P*B/L
    let K := 4*P*B-q*L
    let Z := 1+(q-1)*((L-4)/K)
    let n := Nat.log q Z
    let w := b*q^(n/2)
    P ≤ q^2 → q.Prime → 5 ≤ q → q < b.minFac →
    4 < L → 0 < K → K ∣ L-4 → 2 ≤ n → Even n →
    1 < w → Odd w → ¬3 ∣ w → 4 ≤ w.primeFactors.card →
    (5 ∣ w → 25 ∣ w ∧ ∀ r, r.Prime → r ∣ w → r ≠ 5 → 13 < r) →
    let T := sigma 1 (w^2)
    (3*T-4*w^2) % 12 = 11 →
    T % 12 = 1 → (∀ d, d ∣ T → d % 12 = 1 ∨ d % 12 = 11) →
    (∀ m, m ∣ (e+1)/2 → m % 4 = 1 ∧ ∀ d, d ∣ (3^m+1)/4 → d % 4 = 1) →
    q^n ≠ Z

def H2 : Prop :=
  ∀ b : ℕ, 1 < b →
    let B := b^2
    let S := sigma 1 B
    let F := 4*B-3*S
    let q := 4*B/F
    let C := 4*B-q*F
    let n := Nat.log q (1+(q-1)*((2*F-1)/C))
    let w := b*q^(n/2)
    q.Prime → 5 ≤ q → q < b.minFac → 0 < C → C < F →
    2 ≤ n → Even n → F < C*((q^n-1)/(q-1)) →
    1 < w → Odd w → ¬3 ∣ w → 4 ≤ w.primeFactors.card →
    (5 ∣ w → 25 ∣ w ∧ ∀ r, r.Prime → r ∣ w → r ≠ 5 → 13 < r) →
    let T := sigma 1 (w^2)
    let J := 3*T-4*w^2
    let P := (T-4)/J
    let e := Nat.log 3 P
    J % 12 = 11 → J ∣ T-4 → q^2 < P →
    T % 12 = 1 → (∀ d, d ∣ T → d % 12 = 1 ∨ d % 12 = 11) →
    9 ≤ e → e % 8 = 1 →
    (∀ m, m ∣ (e+1)/2 → m % 4 = 1 ∧ ∀ d, d ∣ (3^m+1)/4 → d % 4 = 1) →
    3^e ≠ P

def H3 : Prop :=
  ∀ b : ℕ, 1 < b →
    let B := b^2
    let S := sigma 1 B
    let F := 4*B-3*S
    let q := 4*B/F
    let C := 4*B-q*F
    let e := Nat.log 3 ((3*q*S-1)/C)
    let P := 3^e
    let L := 4*P*B-(3*P-1)*S
    let K := 4*P*B-q*L
    let A := (L-4)/K
    let Z := 1+(q-1)*A
    let n := Nat.log q Z
    let w := b*q^(n/2)
    q.Prime → 5 ≤ q → q < b.minFac → 0 < C → C < F →
    q^2 < P → 2*F ≤ C*A → 4 < L → 0 < K → K ∣ L-4 → 2 ≤ n → Even n →
    1 < w → Odd w → ¬3 ∣ w → 4 ≤ w.primeFactors.card →
    (5 ∣ w → 25 ∣ w ∧ ∀ r, r.Prime → r ∣ w → r ≠ 5 → 13 < r) →
    let T := sigma 1 (w^2)
    (3*T-4*w^2) % 12 = 11 →
    T % 12 = 1 → (∀ d, d ∣ T → d % 12 = 1 ∨ d % 12 = 11) →
    9 ≤ e → e % 8 = 1 →
    (∀ m, m ∣ (e+1)/2 → m % 4 = 1 ∧ ∀ d, d ∣ (3^m+1)/4 → d % 4 = 1) →
    q^n ≠ Z

theorem main : H1 → H2 → H3 → OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ w hw ho h3 hr h5 T D J V E hd hquot hj hdiv ht hall he he8 htest hp
  let P := 3^E
  have hp0 : 0 < P := pow_pos (by decide : 0 < 3) _
  have hD : D+T=2*w^2 := by
    have hd' : 0 < 2*w^2-T := hd
    exact Nat.sub_add_cancel (by omega)
  have hjd : J < D := Nat.mod_lt _ hd
  have hquot' : 2*w^2=3*D+J := by
    have hu := Nat.mod_add_div (2*w^2) D
    rw [hquot,mul_comm D 3] at hu
    change 2*w^2=3*D+2*w^2%D
    exact (by rw [add_comm (3*D)]; exact hu.symm)
  obtain ⟨hj0,hi,hj',heq,hlin⟩ :=
    common hD hquot' hjd hj hdiv (show P=2*((D-2)/J)+1 from hp)
  have hmod : (3*T-4*w^2)%12=11 := by rw [hj']; exact hj
  obtain ⟨q,a,b,hq,ha,hfac,hc,hb0,_,hqw,hm,ht',hcard⟩ := peel hw
  have hb : 1 < b := by
    by_contra! hn
    rw [show b=1 by omega] at hcard
    simp at hcard
    omega
  have hmin := ht' b.minFac (Nat.minFac_prime hb.ne') (Nat.minFac_dvd _)
  have hq5 : 5 ≤ q := by
    have ho' := Nat.odd_iff.mp (odd_part ho hqw)
    have hl := hq.two_le
    have hn : q≠3 := fun h => h3 (h ▸ hqw)
    omega
  let B := b^2
  let S := sigma 1 B
  let Q := q^(2*a)
  let A := ∑ i ∈ range (2*a), q^i
  let L := 4*P*B-(3*P-1)*S
  let K := 4*P*B-q*L
  have hQ : w^2=B*Q := by
    change w^2=b^2*q^(2*a)
    rw [hfac,mul_pow,←pow_mul,mul_comm a]
  have hS : sigma 1 Q=Q+A := by
    change sigma 1 (q^(2*a))=q^(2*a)+A
    rw [sigma_one_apply_prime_pow hq,geom_sum_succ']
  have hg : Q+A=q*A+1 := by
    rw [←hS]
    change sigma 1 (q^(2*a))=q*A+1
    rw [sigma_one_apply_prime_pow hq,geom_sum_succ]
  have ha' : q+1 ≤ A := by
    have hh : (∑ i ∈ range 2,q^i) ≤ A :=
      sum_le_sum_of_subset (range_mono (by omega : 2 ≤ 2*a))
    rw [geom_sum_succ,geom_sum_succ] at hh
    simp only [range_zero,sum_empty,mul_zero,zero_add,mul_one] at hh
    exact hh
  have hT : T=S*(Q+A) := by
    change sigma 1 (w^2)=sigma 1 B*(Q+A)
    rw [hQ,isMultiplicative_sigma.map_mul_of_coprime
      (hc.symm.pow 2 (2*a)).gcd_eq_one,hS]
  have hcop : q.Coprime 3 := hq.coprime_iff_not_dvd.mpr (by
    intro hd'
    have := Nat.le_of_dvd (by decide : 0 < 3) hd'
    omega)
  have hnd : ¬q ∣ 4*P*B := by
    intro hd'
    have hpd : q ∣ 4*P := (hc.pow_right 2).dvd_of_dvd_mul_right hd'
    have h4 : q ∣ 4 := (hcop.pow_right E).dvd_of_dvd_mul_right hpd
    have := Nat.le_of_dvd (by decide : 0 < 4) h4
    omega
  have hlin' : 4*P*(B*Q)=(3*P-1)*(S*(Q+A))+4 := by
    rw [←hQ,←hT]; exact hlin
  obtain ⟨hl4,hL,hk0,hk,hka,hkd,hda,hqs,hg'⟩ := block hq5 hnd hg ha' hlin'
  have hz : 1+(q-1)*((L-4)/K)=q^(2*a) := by rw [hda]; exact hg'
  have hn2 : 2 ≤ 2*a := by omega
  have hne : Even (2*a) := ⟨a,by ring⟩
  have hhalf : 2*a/2=a := by omega
  by_cases hs : P ≤ q^2
  · have hcap := rank_cap hw ho (show 3 ≤ q by omega) hm hi
    rw [hcard] at hcap
    have hbnd : P < (2+3*(b.primeFactors.card+1))^2 := by
      apply lt_of_le_of_lt hs
      rw [sq,sq]
      exact Nat.mul_lt_mul_of_lt_of_lt hcap hcap
    have hx := h₁ b E hb he he8 hbnd
    dsimp only at hx
    simp only [P, B, S, L, K] at hqs hz
    rw [hqs] at hx
    specialize hx hs hq hq5 hmin hl4 hk0 hkd
    rw [hz,Nat.log_pow hq.one_lt] at hx
    specialize hx hn2 hne
    rw [hhalf,←hfac] at hx
    exact hx hw ho h3 hr h5 hmod ht hall htest rfl
  have hhi : q^2 < P := lt_of_not_ge hs
  let F := 4*B-3*S
  let C := 4*B-q*F
  obtain ⟨hqh,hc0,hcf,hf,hrm,hpc⟩ :=
    high hq5 (show 0 < B from pow_pos hb0 2) hp0 hhi ha' hL hk0 hk hka
  have hjt : 3*(S*(Q+A))=4*(B*Q)+J := by
    rw [←hT,←hQ]
    omega
  have hbal : C*A=F+J := balance hf hrm hg hjt
  by_cases hnear : C*A < 2*F
  · have hlo : F < C*A := by omega
    have hlog := first_log hq5 hc0 (show 1+(q-1)*A=q^(2*a) from hg') hlo hnear
    have hge : (q^(2*a)-1)/(q-1)=A := by
      apply Nat.div_eq_of_eq_mul_right (by omega : 0 < q-1)
      have hga : 1+(q-1)*A=q^(2*a) := hg'
      omega
    have ht4 : T-4=J*P := by rw [mul_comm J]; omega
    have htestd : 3*T-4*w^2 ∣ T-4 := by rw [hj']; exact ⟨P,ht4⟩
    have hrec : (T-4)/(3*T-4*w^2)=3^E := by
      rw [hj']; exact Nat.div_eq_of_eq_mul_right hj0 ht4
    have hx := h₂ b hb
    dsimp only at hx
    simp only [B, S, F] at hqh hlog
    simp only [T] at hrec
    rw [hqh] at hx
    specialize hx hq hq5 hmin hc0 hcf
    rw [hlog] at hx
    specialize hx hn2 hne (by rw [hge]; exact hlo)
    rw [hhalf,←hfac] at hx
    specialize hx hw ho h3 hr h5 hmod htestd
    rw [hrec,Nat.log_pow (by decide : 1 < 3)] at hx
    exact hx hhi ht hall he he8 htest rfl
  · have hfar : 2*F ≤ C*A := le_of_not_gt hnear
    have htg : S*(q*A+1)=4+3^E*J := by rw [←hg,←hT]; exact heq
    have hlog := last_log hq5 hc0 ha' hk0 (show 3^E*C=q*S+K from hpc) hbal htg hfar
    have hx := h₃ b hb
    dsimp only at hx
    simp only [B, S] at hqh hlog
    simp only [P, B, S, L, K] at hda hz
    rw [hqh] at hx
    specialize hx hq hq5 hmin hc0 hcf
    rw [hlog] at hx
    specialize hx hhi (by rw [hda]; exact hfar) hl4 hk0 hkd
    rw [hz,Nat.log_pow hq.one_lt] at hx
    specialize hx hn2 hne
    rw [hhalf,←hfac] at hx
    exact hx hw ho h3 hr h5 hmod ht hall he he8 htest rfl

end OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
