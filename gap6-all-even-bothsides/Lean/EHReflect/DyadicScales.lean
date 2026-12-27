import EHReflect.Dyadic16
import EHReflect.FirstMoment

noncomputable section
namespace EHReflect.Four
open Real Filter Set

def rho : ℝ := Real.exp (-Real.log 2 / 128)
def dy (n : ℕ) : ℝ := (1/2:ℝ)^n
def width (n : ℕ) := dy n / 16
def low (n : ℕ) := dy n / 2

theorem rho_pos : 0 < rho := Real.exp_pos _
theorem rho_lt : rho < 1 := by
  rw [rho,Real.exp_lt_one_iff]
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  linarith

theorem rho_unit : rho^128 = 1/2 := by
  rw [rho,← Real.exp_nat_mul, show ((128:ℕ):ℝ) * (-Real.log 2/128) = -Real.log 2 by
    push_cast; ring,Real.exp_neg,Real.exp_log (by norm_num)]
  ring

theorem dy_pos (n : ℕ) : 0 < dy n := by unfold dy; positivity
theorem dy_le (n : ℕ) : dy n ≤ 1 :=
  pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
theorem dy_succ (n : ℕ) : dy (n+1) = low n := by rw [dy,pow_succ,low,dy]; ring
theorem dy_rho (n : ℕ) : dy n = rho^(128*n) := by rw [pow_mul,rho_unit,dy]
theorem width_pos (n : ℕ) : 0 < width n := by unfold width; exact div_pos (dy_pos n) (by norm_num)
theorem width_le (n : ℕ) : width n ≤ 1/16 := by unfold width; linarith [dy_le n]
theorem width_succ (n : ℕ) : width (n+1) = width n/2 := by rw [width,dy_succ,low,width]; ring
theorem low_pos (n : ℕ) : 0 < low n := (dy_succ n) ▸ dy_pos (n+1)
theorem low_le (n : ℕ) : low n ≤ 1 := (dy_succ n) ▸ dy_le (n+1)
theorem low_dy (n : ℕ) : low n ≤ dy n := by unfold low; linarith [dy_pos n]
theorem dy_zero : Tendsto dy atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

theorem exp_low (a : ℝ) (k : ℕ) (hk : (k:ℝ) = 128*a) (m : ℕ) :
    Real.exp (a * Real.log (1/low m)) = Real.exp (a*Real.log 2) / rho^(k*m) := by
  have h₁ : 1/low m = (2:ℝ)^(m+1) := by
    rw [← dy_succ,dy,one_div,one_div,← inv_pow,inv_inv]
  rw [h₁,Real.log_pow,rho,← Real.exp_nat_mul,← Real.exp_sub]
  congr 1
  push_cast
  rw [hk]
  ring

theorem exp_low_first (m : ℕ) :
    Real.exp (2*(3/4)*Real.log (1/low m)) = Real.exp (3/2*Real.log 2) / rho^(192*m) := by
  rw [show (2:ℝ)*(3/4)=3/2 by norm_num]
  exact exp_low _ _ (by norm_num) _

theorem exp_low_mass (m : ℕ) :
    Real.exp (5/4*Real.log (1/low m)) = Real.exp (5/4*Real.log 2) / rho^(160*m) :=
  exp_low _ _ (by norm_num) _

theorem ratio_square {n m : ℕ} (hn : n ≤ m) :
    (dy m)^2/(dy n) = rho^(128*n + 256*(m-n)) := by
  rw [div_eq_iff (dy_pos n).ne',dy_rho,dy_rho,← pow_add,← pow_mul]
  congr 1
  omega

variable {n : ℕ} {M : ℝ} {F g : ℝ → ℝ}

theorem square_dyadic (h : CenterBump (width n) M F g) (m j : ℕ) :
    bandSq j (low m) (dy m) 1 F ≤ 48*M^2*rho^(128*n+256*(m-n)) := by
  have ht := h.all_square (v:=dy m) (low_pos m) j
  have hη := width_pos n
  rcases le_total m n with hn|hn
  · rw [Nat.sub_eq_zero_of_le hn,mul_zero,add_zero,← dy_rho]
    unfold width at ht
    have hp := mul_nonneg (dy_pos n).le (sq_nonneg M)
    linarith only [ht,hp]
  · rw [← ratio_square hn]
    have he : 48*M^2*(dy m^2/dy n) = 3*M^2/width n * dy m^2 := by
      unfold width
      rw [div_div_eq_mul_div]
      ring
    rw [he]
    rcases le_total (dy m) (width n) with hk|hk
    · exact h.small_square (low_pos m) (low_dy m) hk j
    · apply ht.trans
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hη.le hk 2) (show 0 ≤ 3*M^2 / width n by positivity))
      rw [div_mul_eq_mul_div,le_div_iff₀ hη]
      linarith only [mul_nonneg (sq_nonneg M) (sq_nonneg (width n))]

#print axioms square_dyadic
end EHReflect.Four
