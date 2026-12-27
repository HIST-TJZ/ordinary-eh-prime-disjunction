import EHReflect.Triangle224
import EHReflect.PlainCross224

set_option maxRecDepth 2048
noncomputable section
namespace EHReflect.Resolution.Triangle224
open Set MeasureTheory Filter Topology Short Finset Arithmetic
open scoped ContDiff
open MaskCross224 (maskF mask_in mask_out)
open Cell224 (cell_bounds cell_zero)
attribute [local irreducible] I

theorem memI_lt {i : ℕ} (hi : i∈I) : i<1000 := by
  unfold I at hi
  exact Finset.mem_range.mp hi

theorem part_subset_lower {L : ℝ} {S P : Finset ℕ} (hL : 0<L) (hP : Primes P)
    (hS : S⊆P) {p : ℕ} (hp : p∈S) :
    part L p≤part L (Short.val S) := by
  rw [Short.val,part_product L S (primes_mono hP hS)]
  exact single_le_sum (fun n _=>part_nn hL n) hp

theorem sieve_mask_unit_rough {L b : ℝ} {P D : Finset ℕ} {Y : ℕ} {G : ℝ→ℝ}
    (hL : 0<L) (hP : Primes P) (hY : Y.primeFactors⊆P)
    (hg : G 0=1) (hz : ∀ x,b≤x → G x=0)
    (hr : ∀ p∈Y.primeFactors,p∉D → b≤part L p) :
    sieve L (maskF L P D G) Y=1 := by
  rw [sieve_expansion,sum_eq_single ∅]
  · rw [show (∏ p∈(∅:Finset ℕ),p)=Short.val (∅:Finset ℕ) from rfl,
      mask_in (P:=P) (D:=D) (S:=∅) (by simp),Short.val]
    simpa [part_one] using hg
  · intro S hS hn
    have hSP : S⊆P := (mem_powerset.mp hS).trans hY
    change (-1:ℝ)^S.card*maskF L P D G (part L (Short.val S))=0
    by_cases hs : S∈(P\D).powerset
    · obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hn
      have hp' := mem_sdiff.mp (mem_powerset.mp hs hp)
      have he := (hr p (mem_powerset.mp hS hp) hp'.2).trans (part_subset_lower hL hP hSP hp)
      rw [mask_in hs,hz _ he,mul_zero]
    · rw [mask_out hP hL G (mem_powerset.mpr hSP) hs,mul_zero]
  · simp

theorem sieve_prime_unit {L : ℝ} {T : ℕ} {G : ℝ→ℝ}
    (hp : T.Prime) (h0 : G 0=1) (h1 : G (part L T)=0) :
    sieve L G T=1 := by
  unfold sieve parts
  rw [hp.primeFactors]
  simp [Q_single,h0,h1]

def jointPay (X : ℕ) (r : ℝ) (D : Finset ℕ) (T Y : ℕ) :=
  ∑ ij∈I×ˢI,C ij.1 ij.2*sieve (Real.log X) (F r ij.1) T*
    sieve (Real.log X) (maskF (Real.log X) (primes X) D (F r ij.2)) Y

theorem joint_unit {X T Y : ℕ} {r : ℝ} {D : Finset ℕ}
    (hr : 0<r) (hr' : r≤501/1000) (hX : 0<Real.log X)
    (hT : T.Prime) (hT' : r≤part (Real.log X) T)
    (hY : Y.primeFactors⊆primes X)
    (hY' : ∀ p∈Y.primeFactors,p∉D → 49/100≤part (Real.log X) p) :
    jointPay X r D T Y=1 := by
  unfold jointPay
  have he (ij : ℕ×ℕ) (hi : ij∈I×ˢI) :
      sieve (Real.log X) (F r ij.1) T=1 ∧
      sieve (Real.log X) (maskF (Real.log X) (primes X) D (F r ij.2)) Y=1 := by
    obtain ⟨hi,hj⟩ := (mem_product.mp hi : ij.1∈I ∧ ij.2∈I)
    constructor
    · have hwidth : (ij.1:ℝ)*h r+h r≤r := by
        have hi' : (ij.1:ℝ)+1≤1024 := by
          have hh : ij.1<1000 := memI_lt hi
          exact_mod_cast (show ij.1+1≤1024 by omega)
        have hh := mul_le_mul_of_nonneg_right hi' (h_pos hr).le
        unfold h at *
        linarith only [hh]
      exact sieve_prime_unit hT (cell_unit hr _) (cell_zero (h_pos hr) (hwidth.trans hT'))
    · exact sieve_mask_unit_rough hX (prime_large _ _) hY (cell_unit hr _)
        (fun _ hx=>cell_zero (h_pos hr) ((width_cap hr hr' hj).trans hx)) hY'
  rw [show (∑ ij∈I×ˢI,C ij.1 ij.2*sieve (Real.log X) (F r ij.1) T*
      sieve (Real.log X) (maskF (Real.log X) (primes X) D (F r ij.2)) Y)=
      ∑ ij∈I×ˢI,C ij.1 ij.2 from sum_congr rfl fun ij hi=>by rw [(he ij hi).1,(he ij hi).2,mul_one,mul_one]]
  rw [sum_product,coeff_sum]

-- Actual cross terms of the square, with one fixed head width.
def cellBill (X : ℕ) (r : ℝ) (D : Finset ℕ) (f : Parts→ℝ) (ij kl : ℕ×ℕ) :=
  Test224.plain (fun x => C ij.1 ij.2*C kl.1 kl.2*f x)
    (fun _ => Lane224.cross (F r ij.1) (F r kl.1))
    (fun _ => Lane224.cross (maskF (Real.log X) (primes X) D (F r ij.2))
      (maskF (Real.log X) (primes X) D (F r kl.2)))

theorem joint_square_expand (X : ℕ) (r : ℝ) (D : Finset ℕ) (f : Parts→ℝ) (x : Parts) (T Y : ℕ) :
    f x*(jointPay X r D T Y)^2=
      ∑ ij∈I×ˢI,∑ kl∈I×ˢI,C ij.1 ij.2*C kl.1 kl.2*f x*
       (CrossLane224.actual (F r ij.1) (F r kl.1) (Real.log X) T*
        CrossLane224.actual
          (maskF (Real.log X) (primes X) D (F r ij.2))
          (maskF (Real.log X) (primes X) D (F r kl.2)) (Real.log X) Y) := by
  unfold jointPay CrossLane224.actual
  rw [sq,sum_mul_sum]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem cellBill_short {X k : ℕ} {r δ B : ℝ} {D : Finset ℕ} {f : Parts→ℝ} {o : Mode}
    (hr : 0<r) (hr' : r≤501/1000) (hX : 0<Real.log X) (hB : 0≤B)
    (hf : ∀ x : Parts,x.length=k → inBox x → |f x|≤B)
    (hroom : ∀ x : Parts,x.length=k → inBox x → f x≠0 → x.sum+2*r≤1-o.loss-δ)
    {ij kl : ℕ×ℕ} (hi : ij∈I×ˢI) (hk : kl∈I×ˢI) :
    (cellBill X r D f ij kl).ShortTest o X k {1} δ ((|C ij.1 ij.2| * |C kl.1 kl.2|)*B) := by
  apply Test224.Local.short _ hX (singleton_subset_iff.mpr (mem_insert_self _ _)) (by positivity)
  intro x hx hu p hp hn
  obtain rfl := mem_singleton.mp hp
  have hC1 : C ij.1 ij.2≠0 := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hC2 : C kl.1 kl.2≠0 := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hfx : f x≠0 := right_ne_zero_of_mul hn
  let w (i : ℕ) := i*h r+h r
  have hbound (i : ℕ) (t : ℝ) (ht : 0≤t) : |F r i t|≤1 := by
    unfold F
    rw [abs_of_nonneg (cell_bounds _ _ _).1]
    exact (cell_bounds _ _ _).2
  have hzero (i : ℕ) (t : ℝ) (ht : w i<t) : F r i t=0 := cell_zero (h_pos hr) ht.le
  refine ⟨1*1,1*1,w ij.1+w kl.1,w ij.2+w kl.2,?_,?_,?_,?_⟩
  · exact Lane224.cross_ctrl (CrossLane224.cross_ctrl (hbound _) (hbound _) (hzero _) (hzero _))
  · exact Lane224.cross_ctrl (MaskCross224.mask_ctrl (hbound _) (hbound _) (hzero _) (hzero _))
  · change |C ij.1 ij.2*C kl.1 kl.2*f x| *((1*1)*(1*1))≤_
    simp only [abs_mul,one_mul,mul_one]
    exact mul_le_mul_of_nonneg_left (hf x hx hu) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  · rw [coord,part_one,add_zero]
    have h1 := support_pair hr hC1
    have h2 := support_pair hr hC2
    have h3 := hroom x hx hu hfx
    dsimp [w]
    linarith only [h1,h2,h3]

#print axioms joint_unit
#print axioms joint_square_expand
#print axioms cellBill_short
end EHReflect.Resolution.Triangle224
