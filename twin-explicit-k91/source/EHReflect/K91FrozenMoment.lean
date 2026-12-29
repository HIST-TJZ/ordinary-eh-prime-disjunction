import EHReflect.K91WeightedCap
import EHReflect.Frozen91
import EHReflect.K91NumericR184Sharp
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter MeasureTheory Finset Limit Moments Moments.Coupled Moments.K497
open Resolution.K91
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def rearS91 : ℝ := b+2*d
def rearC91 : ℝ := ((201/100)*b+2*d)/rearS91
def rearD091 : ℝ := (67*rearS91^2/b)*max (2*rearC91*16) (rearC91*16+2*rearC91^2*(1+((7/10)*39-27/10)))
def rearD191 : ℝ := (67*rearS91^2/b)*(4*16^3*rearS91)
def fineD091 : ℝ := ((27/2)*f^2/f)*max (2*3*26) (3*26+2*3^2*(1+((7/10)*91-3)))
def fineD191 : ℝ := ((27/2)*f^2/f)*(4*26^3*f)

theorem log_cap26_91 {s : ℝ} (hs : 0<s) (hm : 1≤(2:ℝ)^91*s) :
    Real.log (1/(26*s))≤(7/10:ℝ)*91-3 := by
  have hd : 1/s≤(2:ℝ)^91 := (div_le_iff₀ hs).2 hm
  have he := Real.log_le_log (div_pos zero_lt_one hs) hd
  rw [Real.log_pow] at he
  have hlog : Real.log 2 ≤ 7/10 := Real.log_two_lt_d9.le.trans (by norm_num)
  have E : Real.exp (3:ℝ)<26 := by
    rw [show (3:ℝ)=(3:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    have h : Real.exp 1<11/4 := Real.exp_one_lt_d9.trans (by norm_num)
    exact (pow_lt_pow_left₀ h (Real.exp_pos _).le (by decide : 3≠0)).trans (by norm_num)
  have hl : (3:ℝ)≤Real.log 26 := by
    rw [← Real.log_exp 3]; exact (Real.log_le_log (Real.exp_pos _) E.le)
  rw [Real.log_div one_ne_zero (mul_pos (by norm_num) hs).ne',Real.log_mul (by norm_num : (26:ℝ)≠0) hs.ne',Real.log_one]
  rw [Real.log_div one_ne_zero hs.ne',Real.log_one] at he
  norm_num at he
  linarith only [he,hlog,hl]

variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ} {a : Parts→ℝ}

theorem rear_bounded91 {s : Bool}
    (ha : Ready u S (.reverse s d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) a)
    (N : ℕ) : Bounded (integralMom (error (signed (M u S coarse b) a))) N
      ((N:ℝ)*(rearD091+rearD191*N)) 0 := by
  have hh : Real.log (1/(16*rearS91))≤(7/10:ℝ)*39-27/10 :=
    log_cap16 (by norm_num [rearS91,b,d,Resolution.K91.b,Resolution.K91.d]) (m:=39)
      (by norm_num [rearS91,b,d,Resolution.K91.b,Resolution.K91.d])
  have hl : Almost (fun t => 16*rearS91<firstVal t →
      |quad (M u S coarse b) a t|≤67*rearC91*rearS91/b ∧
      |cubic (M u S coarse b) a t|≤67*rearC91^2*rearS91^2/b) := by
    have h1 : 67*rearC91*rearS91/b=67*((201/100)*b+2*d)/b := by norm_num [rearC91,rearS91,b,d,Resolution.K91.b,Resolution.K91.d]
    have h2 : 67*rearC91^2*rearS91^2/b=67*((201/100)*b+2*d)^2/b := by norm_num [rearC91,rearS91,b,d,Resolution.K91.b,Resolution.K91.d]
    rw [h1,h2]
    exact ha.2.2
  exact weighted_cap91 ha.2.1 (by norm_num) (by norm_num [b,Resolution.K91.b])
    (by norm_num [rearS91,b,d,Resolution.K91.b,Resolution.K91.d])
    (by norm_num [rearC91,rearS91,b,d,Resolution.K91.b,Resolution.K91.d])
    (by norm_num) (by norm_num [rearS91,b,d,Resolution.K91.b,Resolution.K91.d])
    (by norm_num [rearC91,rearS91,b,d,Resolution.K91.b,Resolution.K91.d]) hh hl N

theorem fine_bounded91 {s : Bool}
    (ha : Ready u S (.direct s) fine f (27/2) (3*f) (26*f) a) (N : ℕ) :
    Bounded (integralMom (error (signed (M u S fine f) a))) N
      ((N:ℝ)*(fineD091+fineD191*N)) 0 := by
  have hh : Real.log (1/(26*f))≤(7/10:ℝ)*91-3 :=
    log_cap26_91 (by norm_num [f,Resolution.K91.f]) (by norm_num [f,Resolution.K91.f])
  have hl : Almost (fun t => 26*f<firstVal t →
      |quad (M u S fine f) a t|≤(27/2)*3*f/f ∧
      |cubic (M u S fine f) a t|≤(27/2)*3^2*f^2/f) := by
    have h1 : (27/2:ℝ)*3*f/f=(27/2)*(3*f)/f := by ring
    have h2 : (27/2:ℝ)*3^2*f^2/f=(27/2)*(3*f)^2/f := by ring
    rw [h1,h2]
    exact ha.2.2
  exact weighted_cap91 ha.2.1 (by norm_num) (by norm_num [f,Resolution.K91.f])
    (by norm_num [f,Resolution.K91.f]) (by norm_num) (by norm_num)
    (by norm_num [f,Resolution.K91.f]) (by norm_num) hh hl N

#print axioms rear_bounded91
#print axioms fine_bounded91
end EHReflect.Arithmetic.Frozen91
