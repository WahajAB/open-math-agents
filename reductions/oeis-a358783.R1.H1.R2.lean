import OMAReductions.R_oeis_a358783_R1
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# A358783. Six endpoints: lift to a ring and separate the two determinant factors

The three column vectors of pair sums, inverse pair sums, and their products
are denoted x, y, m. Write det(u,v,w) for the determinant of three columns.
Concurrence forces 2 det(m,y,1) det(x,m,1) + W D - 2 D² = 0,
with D=det(x,y,1), W=det(x,y,m). At a prime over two this gives W D=0.
The lift in the first lemma keeps all endpoints distinct modulo that prime
and turns squaring them simultaneously into a ring endomorphism. The next
two lemmas are purely algebraic obstructions, with no polygon or order n
in their hypotheses. They separate ordinary and reciprocal collinearity.
-/
namespace OMA.R_oeis_a358783_R1_H1_R2
open OMA.S_oeis_a358783

def H1 : Prop :=
  ∀ (n : ℕ), Odd n → ∀ a b c d e f : ℂ,
    a^n=1 → b^n=1 → c^n=1 → d^n=1 → e^n=1 → f^n=1 →
    [a,b,c,d,e,f].Nodup →
    let s := a+b
    let u := c+d-s
    let v := e+f-s
    let h := Complex.normSq (c+d)-Complex.normSq s
    let k := Complex.normSq (e+f)-Complex.normSq s
    let z := 2*(u.re*v.im-u.im*v.re)
    let X := h*v.im-k*u.im
    let Y := u.re*k-v.re*h
    (z*s.re-X)^2+(z*s.im-Y)^2+X^2+Y^2=2*z^2 →
    ∃ (A : Type) (r : CommRing A), letI := r; IsDomain A ∧ CharZero A ∧
    ∃ (φ : A →+* AlgebraicClosure (ZMod 2)) (σ : A →+* A) (a b c d : Fin 3 → A),
    (∀ i, a i*c i=1) ∧ (∀ i, b i*d i=1) ∧
    (∀ i, σ (a i)=(a i)^2) ∧ (∀ i, σ (b i)=(b i)^2) ∧
    (∀ i, σ (c i)=(c i)^2) ∧ (∀ i, σ (d i)=(d i)^2) ∧
    (∀ i, φ (a i)≠φ (b i)) ∧
    (∀ i j, i≠j → φ (a i)≠φ (a j) ∧ φ (a i)≠φ (b j) ∧
      φ (b i)≠φ (a j) ∧ φ (b i)≠φ (b j)) ∧
    let x := a+b
    let y := c+d
    let m := x*y
    let det (p q r : Fin 3 → A) :=
      p 0*(q 1*r 2-q 2*r 1)+p 1*(q 2*r 0-q 0*r 2)+p 2*(q 0*r 1-q 1*r 0)
    let D := det x y 1
    let W := det x y m
    2*det m y 1*det x m 1+W*D-2*D^2=0

def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A]
    (φ : A →+* AlgebraicClosure (ZMod 2)) (σ : A →+* A) (a b c d : Fin 3 → A),
    ((∀ i, a i*c i=1) ∧ (∀ i, b i*d i=1) ∧
    (∀ i, σ (a i)=(a i)^2) ∧ (∀ i, σ (b i)=(b i)^2) ∧
    (∀ i, σ (c i)=(c i)^2) ∧ (∀ i, σ (d i)=(d i)^2) ∧
    (∀ i, φ (a i)≠φ (b i)) ∧
    (∀ i j, i≠j → φ (a i)≠φ (a j) ∧ φ (a i)≠φ (b j) ∧
      φ (b i)≠φ (a j) ∧ φ (b i)≠φ (b j)) ∧
    let x := a+b
    let y := c+d
    let m := x*y
    let det (p q r : Fin 3 → A) :=
      p 0*(q 1*r 2-q 2*r 1)+p 1*(q 2*r 0-q 0*r 2)+p 2*(q 0*r 1-q 1*r 0)
    let D := det x y 1
    let W := det x y m
    2*det m y 1*det x m 1+W*D-2*D^2=0) →
    let x := a+b
    let y := c+d
    let det (p q r : Fin 3 → A) :=
      p 0*(q 1*r 2-q 2*r 1)+p 1*(q 2*r 0-q 0*r 2)+p 2*(q 0*r 1-q 1*r 0)
    φ (det x y 1)=0 → φ (det x y (x*y))≠0 → False

def H3 : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A]
    (φ : A →+* AlgebraicClosure (ZMod 2)) (σ : A →+* A) (a b c d : Fin 3 → A),
    ((∀ i, a i*c i=1) ∧ (∀ i, b i*d i=1) ∧
    (∀ i, σ (a i)=(a i)^2) ∧ (∀ i, σ (b i)=(b i)^2) ∧
    (∀ i, σ (c i)=(c i)^2) ∧ (∀ i, σ (d i)=(d i)^2) ∧
    (∀ i, φ (a i)≠φ (b i)) ∧
    (∀ i j, i≠j → φ (a i)≠φ (a j) ∧ φ (a i)≠φ (b j) ∧
      φ (b i)≠φ (a j) ∧ φ (b i)≠φ (b j)) ∧
    let x := a+b
    let y := c+d
    let m := x*y
    let det (p q r : Fin 3 → A) :=
      p 0*(q 1*r 2-q 2*r 1)+p 1*(q 2*r 0-q 0*r 2)+p 2*(q 0*r 1-q 1*r 0)
    let D := det x y 1
    let W := det x y m
    2*det m y 1*det x m 1+W*D-2*D^2=0) →
    let x := a+b
    let y := c+d
    let det (p q r : Fin 3 → A) :=
      p 0*(q 1*r 2-q 2*r 1)+p 1*(q 2*r 0-q 0*r 2)+p 2*(q 0*r 1-q 1*r 0)
    φ (det x y (x*y))≠0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a358783_R1.H1 := by
  intro h1 h2 h3 n hn h3n p q r hp hp' hq hq' hr hr' _ _ _ nodup s a b c u v h k D X Y _ he
  have hv := Complex.isPrimitiveRoot_exp n (by omega)
  have vn (i : ℕ) : vertex n i ^ n = 1 := by
    rw [OMA.R_oeis_a358783_R1.vertex_pow,←pow_mul,Nat.mul_comm,pow_mul,hv.pow_eq_one,one_pow]
  have all_lt (i : ℕ) (hi : i ∈ [p.1,p.2,q.1,q.2,r.1,r.2]) : i<n := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  have nd : ([p.1,p.2,q.1,q.2,r.1,r.2].map (vertex n)).Nodup := by
    apply nodup.map_on
    intro i hi j hj e
    apply hv.pow_inj (all_lt i hi) (all_lt j hj)
    simpa only [OMA.R_oeis_a358783_R1.vertex_pow] using e
  obtain ⟨A,rA,hA,zA,φ,σ,i,j,l,t,g⟩ := h1 n hn (vertex n p.1) (vertex n p.2)
    (vertex n q.1) (vertex n q.2) (vertex n r.1) (vertex n r.2)
    (vn _) (vn _) (vn _) (vn _) (vn _) (vn _) nd he
  let _ := rA
  let _ := hA
  let _ := zA
  let x := i+j
  let y := l+t
  let m := x*y
  let det (p q r : Fin 3 → A) :=
    p 0*(q 1*r 2-q 2*r 1)+p 1*(q 2*r 0-q 0*r 2)+p 2*(q 0*r 1-q 1*r 0)
  let d := det x y 1
  let w := det x y m
  have eq : 2*det m y 1*det x m 1+w*d-2*d^2=0 := g.2.2.2.2.2.2.2.2
  have ht : (2 : AlgebraicClosure (ZMod 2))=0 := by
    simpa using CharP.cast_eq_zero (AlgebraicClosure (ZMod 2)) 2
  have hz : φ w*φ d=0 := by
    simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero,ht,zero_mul,zero_add,sub_zero]
      using congrArg φ eq
  by_cases hw : φ w=0
  · exact h3 A φ σ i j l t g hw
  · exact h2 A φ σ i j l t g ((mul_eq_zero.mp hz).resolve_left hw) hw

end OMA.R_oeis_a358783_R1_H1_R2
