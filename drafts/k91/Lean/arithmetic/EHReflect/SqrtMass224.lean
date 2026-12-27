import EHReflect.DirectMarkReady224
import EHReflect.LevelPrimeQuadrature
import Mathlib.Analysis.SpecialFunctions.Integrals
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Finset Limit Filter Topology MeasureTheory
open scoped Interval

def invSqrt (a x : ℝ) := (Real.sqrt (max a x))⁻¹

theorem invSqrt_cont {a : ℝ} (ha : 0<a) : Continuous (invSqrt a) := by
  apply Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.max continuous_id))
  intro x
  exact (Real.sqrt_pos.2 (ha.trans_le (le_max_left _ _))).ne'

theorem split_mass {X : ℕ} {a b : ℝ} (hl : 0<Real.log X) (ha : a≤b) (ha0 : 0<a) :
    sqrtMass X b = sqrtMass X a + PrimeBand.integral X a b (invSqrt a) := by
  have hdis : Disjoint (upto X a) (PrimeBand.cut X a b) := disjoint_left.mpr fun p hp hq =>
    not_lt_of_ge (upto_mem.mp hp).2 (PrimeBand.cut_mem.mp hq).2.1
  have he : upto X a ∪ PrimeBand.cut X a b = upto X b := by
    ext p
    simp only [mem_union,upto_mem,PrimeBand.cut_mem,Set.mem_Ioc]
    constructor
    · rintro (⟨hp,hp'⟩|⟨hp,_,hq⟩)
      · exact ⟨hp,hp'.trans ha⟩
      · exact ⟨hp,hq⟩
    · rintro ⟨hp,hp'⟩
      rcases le_or_gt (coord X p) a with h|h
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr ⟨hp,h,hp'⟩
  unfold sqrtMass PrimeBand.integral
  rw [← he,sum_union hdis]
  congr 1
  apply sum_congr rfl
  intro p hp
  obtain ⟨hp',hh,hb'⟩ := PrimeBand.cut_mem.mp hp
  have hz := (coord_range hl hp').1
  have hs := Real.sq_sqrt hz.le
  have ht := Real.sqrt_pos.2 hz
  rw [primeWt,invSqrt,max_eq_right hh.le]
  rw [mul_assoc]
  congr 1
  nth_rw 2 [← hs]
  rw [sq, mul_assoc]
  rw [mul_inv_cancel₀ ht.ne', mul_one]

theorem cut_bound {X : ℕ} {a b : ℝ} (hl : 0<Real.log X) (ha : a≤b) (ha0 : 0<a) :
    PrimeBand.integral X a b (invSqrt a)≤2*b/Real.sqrt a := by
  have hs := Real.sqrt_pos.2 ha0
  unfold PrimeBand.integral
  calc
    _ ≤ ∑ p ∈ PrimeBand.cut X a b,primeWt X p*(Real.sqrt a)⁻¹ := by
      apply sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_left _ (primeWt_nn _ _)
      unfold invSqrt
      exact inv_le_inv₀ (Real.sqrt_pos.2 (ha0.trans_le (le_max_left _ _))) hs |>.mpr (Real.sqrt_le_sqrt (le_max_left _ _))
    _ = PrimeBand.mass X a b*(Real.sqrt a)⁻¹ := by rw [PrimeBand.mass,sum_mul]
    _ ≤ _ := by
      rw [PrimeBand.mass_eq _ ha,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (sub_le_self _ (sum_nonneg (fun _ _=>primeWt_nn _ _))).trans (cum_le hl (ha0.le.trans ha))

theorem shrink {X : ℕ} {a : ℝ} (hl : 0<Real.log X) (ha : 0<a) :
    sqrtMass X a ≤ sqrtMass X (a/4)+4*Real.sqrt a := by
  rw [split_mass hl (show a/4≤a by linarith) (by positivity)]
  have h := cut_bound hl (show a/4≤a by linarith) (show 0<a/4 by positivity)
  have hs : Real.sqrt (a/4)=Real.sqrt a/2 := by rw [Real.sqrt_div ha.le,show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)] ]
  rw [hs] at h
  have hh : 2*a/(Real.sqrt a/2)=4*Real.sqrt a := by
    have hz := Real.sqrt_pos.2 ha
    rw [← Real.sq_sqrt ha.le]
    rw [Real.sqrt_sq hz.le]
    field_simp [hz.ne']
    <;> nlinarith only [Real.sq_sqrt ha.le]
  rw [hh] at h
  linarith

theorem tail_of_empty {X : ℕ} {a : ℝ} (hl : 0<Real.log X) (ha : 0<a) (n : ℕ)
    (he : upto X (a/4^n)=∅) : sqrtMass X a≤8*Real.sqrt a := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero,div_one] at he
    simp only [sqrtMass,he,sum_empty]
    positivity
  | succ n ih =>
    have hh : upto X ((a/4)/4^n)=∅ := by
      rw [show (a/4)/4^n=a/4^(n+1) by rw [pow_succ]; ring]
      exact he
    have h := ih (show 0<a/4 by positivity) hh
    rw [Real.sqrt_div ha.le] at h
    rw [show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)] ] at h
    linarith only [shrink hl ha,h]

theorem tail_bound {X : ℕ} {a : ℝ} (hl : 0<Real.log X) (ha : 0<a) :
    sqrtMass X a≤8*Real.sqrt a := by
  by_cases h : (primes X).Nonempty
  · obtain ⟨p,hp,hmin⟩ := exists_min_image (primes X) (coord X) h
    have hz := (coord_range hl hp).1
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (a/coord X p) (show (1:ℝ)<4 by norm_num)
    have he : a/4^n<coord X p := by
      apply (div_lt_iff₀ (by positivity : 0<(4:ℝ)^n)).mpr
      exact ((div_lt_iff₀ hz).mp hn) |>.trans_eq (mul_comm _ _)
    apply tail_of_empty hl ha n
    apply eq_empty_of_forall_not_mem
    intro q hq
    obtain ⟨hq',hq''⟩ := upto_mem.mp hq
    exact (not_lt_of_ge ((hmin q hq').trans hq'')) he
  · simp [sqrtMass,upto,not_nonempty_iff_eq_empty.mp h]

#print axioms tail_bound
end EHReflect.Arithmetic.DirectMark224
