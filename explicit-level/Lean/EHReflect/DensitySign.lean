import EHReflect.EverySplit

/-! Exact sign and rank normalization for the two completion identities. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set

def signed (M : ℝ) (a : Parts → ℝ) (t : Parts) := (-1:ℝ)^t.length * (a t-M)
def quad (M : ℝ) (a : Parts → ℝ) (t : Parts) :=
  firstVal t * a t + branch 0 a t - 2*firstVal t*M
def cubic (M : ℝ) (a : Parts → ℝ) (t : Parts) :=
  firstVal t ^ 2 * a t + 3/2*firstVal t*branch 0 a t + branch 0 (branch 0 a) t -
    3*firstVal t^2*M

variable {a : Parts → ℝ} {M : ℝ}

theorem signed_all (ha : AllTests a) (M : ℝ) : AllTests (signed M a) := by
  intro k
  have h : STest k (fun t => (-1:ℝ)^t.length) := by
    refine ⟨(measurable_of_countable (fun n : ℕ => (-1:ℝ)^n)).comp length_meas,1,zero_le_one,?_⟩
    intro l _ _
    simp [abs_pow]
  exact h.mul ((ha _).sub (STest.const _ _))

theorem signed_sym (hs : SymmetricTest a) (M : ℝ) : SymmetricTest (signed M a) := by
  intro l t hp
  rw [signed,signed,hp.length_eq,hs _ _ hp]

theorem abs_signed (M : ℝ) (a : Parts → ℝ) (t : Parts) :
    |signed M a t| = |a t - M| := by simp [signed,abs_mul,abs_pow]

theorem signed_single (M : ℝ) (a : Parts → ℝ) :
    signed M a [1] = M-a [1] := by simp [signed]

theorem moment_const (M : ℝ) {w : Word} (hw : 0 < w.length) :
    integralMom (fun _ => M) w = M := by
  have he := unit_moment hw
  simp only [integralMom,raw,unitDensity,mul_one] at he
  rw [integralMom,raw,integral_mul_const,← mul_assoc,he,one_mul]

theorem signed_moment (ha : AllTests a) (M : ℝ) {w : Word} (hw : 0 < w.length) :
    integralMom (signed M a) w = (-1:ℝ)^w.length * (integralMom a w - M) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  have h₁ := raw_int ha hk (s:=1) le_rfl
  have h₂ := raw_int (f:=fun _ => M) (fun i => STest.const i M) hk (s:=1) le_rfl
  have he : raw (signed M a) w = (-1:ℝ)^w.length * (raw a w - raw (fun _ => M) w) := by
    unfold raw
    rw [hk,show k.succ-1=k by omega,← integral_sub h₁ h₂,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [simplex_ae k 1] with t ht
    rw [signed,ht.1,Nat.succ_eq_add_one]
    ring
  have hm := moment_const M hw
  unfold integralMom at hm ⊢
  rw [he]
  linear_combination -((-1:ℝ)^w.length) * hm

theorem odd_moment (ha : AllTests a) (M : ℝ) {w : Word}
    (hw : 0 < w.length) (ho : Odd w.length) :
    |integralMom a w - a [1]| =
      |integralMom (signed M a) w - signed M a [1]| := by
  rw [signed_moment ha M hw,signed_single,ho.neg_one_pow]
  rw [show -(1:ℝ)*(integralMom a w - M)-(M-a [1]) = -(integralMom a w - a [1]) by ring,abs_neg]

theorem even_moment (ha : AllTests a) (M : ℝ) {w : Word}
    (hw : 0 < w.length) (ho : Even w.length) :
    |integralMom a w - (2*M-a [1])| =
      |integralMom (signed M a) w - signed M a [1]| := by
  rw [signed_moment ha M hw,signed_single,ho.neg_one_pow]
  congr 1
  ring

theorem error_signed (ha : AllTests a) (M : ℝ) {y : ℝ} {l : Parts}
    (hy : y ∈ Icc (0:ℝ) 1) (hl : inBox l) :
    error (signed M a) (y::l) = -(-1:ℝ)^(y::l).length * quad M a (y::l) := by
  have hi := ha.slice_test hy hl
  simp only [error_eq,signed,List.length_cons,quad,firstVal,List.getD_cons_zero,branch_zero]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hi
    (intervalIntegral.intervalIntegrable_const M),intervalIntegral.integral_const,smul_eq_mul,
    pow_succ _ (l.length+1)]
  ring

#print axioms signed_moment
#print axioms error_signed
end EHReflect.Moments
