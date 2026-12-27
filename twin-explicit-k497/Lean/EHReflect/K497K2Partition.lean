import EHReflect.K497K2Prefix
namespace EHReflect.Resolution.K497
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def triangleSum (f : ℕ→ℕ→ℕ) (a m : ℕ) :=
  sumNR m (fun i=>sumNR (m-(i+1)) (fun k=>f (a+i) (a+i+1+k)))
def rectangleSum (f : ℕ→ℕ→ℕ) (a m b n : ℕ) :=
  sumNR m (fun i=>sumNR n (fun j=>f (a+i) (b+j)))

theorem sumNR_add_fn (n : ℕ) (f g : ℕ→ℕ) :
  sumNR n (fun i=>f i+g i)=sumNR n f+sumNR n g := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [sumNR,ih];omega

theorem rectSplit (f : ℕ→ℕ→ℕ) (a m b n p : ℕ) :
    rectangleSum f a m b (n+p)=rectangleSum f a m b n+rectangleSum f a m (b+n) p := by
  unfold rectangleSum
  rw [←sumNR_add_fn]
  apply sumNR_congr
  intro i hi
  rw [sumNR_append]
  congr 1
  apply sumNR_congr
  intro j hj
  congr 1
  omega

theorem triangleSplit (f : ℕ→ℕ→ℕ) (a m n : ℕ) :
    triangleSum f a (m+n)=triangleSum f a m+rectangleSum f a m (a+m) n+triangleSum f (a+m) n := by
  unfold triangleSum rectangleSum
  rw [sumNR_append,←sumNR_add_fn]
  congr 1
  · apply sumNR_congr
    intro i hi
    have hh : m+n-(i+1)=m-(i+1)+n := by omega
    rw [hh,sumNR_append]
    congr 1
    apply sumNR_congr
    intro j hj
    congr 1
    omega
  · apply sumNR_congr
    intro i hi
    have hh : m+n-(m+i+1)=n-(i+1) := by omega
    rw [hh]
    apply sumNR_congr
    intro k hk
    rw [show a+(m+i)=(a+m)+i by omega]

def farPair (r : Bool) (i j : ℕ) := (k2Gap r i j)^2*k2FarWeight (j-i-1)

theorem farTriangle_constant (r : Bool) (a m : ℕ) (l h : ℤ)
    (hc : ∀ i<m,k2Lo r (a+i)=l ∧ k2Hi r (a+i)=h) :
    triangleSum (farPair r) a m = (l-h).natAbs^2*k2Q m := by
  unfold triangleSum
  rw [←weight_tri,←sumNR_mul]
  apply sumNR_congr
  intro i hi
  rw [←sumNR_mul]
  apply sumNR_congr
  intro k hk
  have h1 := hc i hi
  have h2 := hc (i+1+k) (by omega)
  unfold farPair k2Gap
  rw [h1.1,h1.2,show a+i+1+k=a+(i+1+k) by omega,h2.1,h2.2]
  rw [show a+(i+1+k)-(a+i)-1=k by omega]
  have he : (h-l).natAbs=(l-h).natAbs := by omega
  rw [he,max_self]

theorem farRect_constant (r : Bool) (a m b n : ℕ) (hab : a+m≤b) (l h L H : ℤ)
    (hc : ∀ i<m,k2Lo r (a+i)=l ∧ k2Hi r (a+i)=h)
    (hd : ∀ j<n,k2Lo r (b+j)=L ∧ k2Hi r (b+j)=H) :
    rectangleSum (farPair r) a m b n =
      (max (l-H).natAbs (h-L).natAbs)^2 *
      ((k2Q (b-a-m+m+n)+k2Q (b-a-m))-(k2Q (b-a-m+m)+k2Q (b-a-m+n))) := by
  unfold rectangleSum
  rw [←prefix_rect (b-a-m) m n,←sumNR_mul]
  apply sumNR_congr
  intro i hi
  rw [←sumNR_mul]
  apply sumNR_congr
  intro j hj
  have h1 := hc i hi
  have h2 := hd j hj
  unfold farPair k2Gap
  rw [h1.1,h1.2,h2.1,h2.2]
  rw [show b+j-(a+i)-1=(b-a-m)+(m-1-i)+j by omega]

#print axioms triangleSplit
#print axioms farTriangle_constant
#print axioms farRect_constant
end EHReflect.Resolution.K497
