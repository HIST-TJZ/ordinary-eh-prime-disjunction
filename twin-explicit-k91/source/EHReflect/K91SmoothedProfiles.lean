import EHReflect.K91Mixture
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff

def symLo91 : ℝ := 693/10000
def symHi91 : ℝ := symLo91*(10001/10000)
def symW91 := mixWeight91 symLo91 symHi91

theorem symRange91 : symLo91<symHi91 ∧ symHi91<1/2 := by norm_num [symLo91,symHi91]

def symCoeff091 (a : ℝ) := symW91 a*(79/400)*(1/2-a)
def symCoeff191 (a : ℝ) := symW91 a*(-1/2)
def symCoeff291 (a : ℝ) := symW91 a*(71/200)/(1/2-a)
def symCoeff491 (a : ℝ) := symW91 a*(-21/400)/(1/2-a)^3

theorem smooth_div_mix91 {lo hi c : ℝ} (hc : hi<c) {g : ℝ→ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ContDiff ℝ ∞ (fun x=>mixWeight91 lo hi x*g x/(c-x)^n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x=c
  · subst x
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ=>(0:ℝ)) c).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hc] with y hy
    rw [mixWeight_zero_right91 hy.le,zero_mul,zero_div]
  · apply ((mixWeight_smooth91 lo hi).mul hg).contDiffAt.div
      ((contDiff_const.sub contDiff_id).pow n).contDiffAt
    exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hx))

theorem symCoeff_smooth91 :
    ContDiff ℝ ∞ symCoeff091 ∧ ContDiff ℝ ∞ symCoeff191 ∧
      ContDiff ℝ ∞ symCoeff291 ∧ ContDiff ℝ ∞ symCoeff491 := by
  refine ⟨((mixWeight_smooth91 _ _).mul contDiff_const).mul (contDiff_const.sub contDiff_id),
    (mixWeight_smooth91 _ _).mul contDiff_const,?_,?_⟩
  · simpa only [symCoeff291,symW91,pow_one] using
      (smooth_div_mix91 (lo:=symLo91) symRange91.2 (g:=fun _=>71/200) contDiff_const 1)
  · exact smooth_div_mix91 (lo:=symLo91) symRange91.2 (g:=fun _=>-21/400) contDiff_const 3

def symP91 (t : ℝ) :=
  cumulative91 symHi91 symCoeff091 symLo91 +
  cumulative91 symHi91 symCoeff191 symLo91*(t-1/2) +
  cumulative91 symHi91 symCoeff291 symLo91*(t-1/2)^2 +
  cumulative91 symHi91 symCoeff491 symLo91*(t-1/2)^4

def symE91 (t : ℝ) :=
  cumulative91 symHi91 symCoeff091 t +
  cumulative91 symHi91 symCoeff191 t*(1/2-t) +
  cumulative91 symHi91 symCoeff291 t*(1/2-t)^2 +
  cumulative91 symHi91 symCoeff491 t*(1/2-t)^4

def symMixed91 (t : ℝ) := symP91 t-symE91 t-symE91 (1-t)

theorem symP_smooth91 : ContDiff ℝ ∞ symP91 := by
  unfold symP91
  refine (((contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))).add
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 4)))

theorem symE_smooth91 : ContDiff ℝ ∞ symE91 := by
  unfold symE91
  exact (((cumulative_smooth91 symCoeff_smooth91.1 _).add
    ((cumulative_smooth91 symCoeff_smooth91.2.1 _).mul (contDiff_const.sub contDiff_id))).add
    ((cumulative_smooth91 symCoeff_smooth91.2.2.1 _).mul ((contDiff_const.sub contDiff_id).pow 2))).add
    ((cumulative_smooth91 symCoeff_smooth91.2.2.2 _).mul ((contDiff_const.sub contDiff_id).pow 4))

theorem symMixed_smooth91 : ContDiff ℝ ∞ symMixed91 :=
  (symP_smooth91.sub symE_smooth91).sub (symE_smooth91.comp (contDiff_const.sub contDiff_id))

theorem symCoeff1_mass91 : cumulative91 symHi91 symCoeff191 symLo91= -1/2 := by
  unfold cumulative91 symCoeff191 symW91
  rw [intervalIntegral.integral_mul_const,mixWeight_mass91 symRange91.1]
  ring

theorem symP_reflection91 (t : ℝ) : symP91 t-symP91 (1-t)=1/2-t := by
  unfold symP91
  rw [symCoeff1_mass91]
  ring

theorem symE_zero91 {t : ℝ} (ht : symHi91≤t) : symE91 t=0 := by
  have hz (x : ℝ) (hx : symHi91≤x) : symW91 x=0 := mixWeight_zero_right91 hx
  have c0 : cumulative91 symHi91 symCoeff091 t=0 := cumulative_zero91 ht (fun x hx=>by simp [symCoeff091,hz x hx])
  have c1 : cumulative91 symHi91 symCoeff191 t=0 := cumulative_zero91 ht (fun x hx=>by simp [symCoeff191,hz x hx])
  have c2 : cumulative91 symHi91 symCoeff291 t=0 := cumulative_zero91 ht (fun x hx=>by simp [symCoeff291,hz x hx])
  have c4 : cumulative91 symHi91 symCoeff491 t=0 := cumulative_zero91 ht (fun x hx=>by simp [symCoeff491,hz x hx])
  simp [symE91,c0,c1,c2,c4]

theorem symE_full91 {t : ℝ} (ht : t≤symLo91) : symE91 t=symP91 (1-t) := by
  have hz (x : ℝ) (hx : x≤symLo91) : symW91 x=0 := mixWeight_zero_left91 hx
  have c0 := cumulative_full91 symCoeff_smooth91.1.continuous ht (b:=symHi91) (fun x hx=>by simp [symCoeff091,hz x hx])
  have c1 := cumulative_full91 symCoeff_smooth91.2.1.continuous ht (b:=symHi91) (fun x hx=>by simp [symCoeff191,hz x hx])
  have c2 := cumulative_full91 symCoeff_smooth91.2.2.1.continuous ht (b:=symHi91) (fun x hx=>by simp [symCoeff291,hz x hx])
  have c4 := cumulative_full91 symCoeff_smooth91.2.2.2.continuous ht (b:=symHi91) (fun x hx=>by simp [symCoeff491,hz x hx])
  rw [symE91,symP91,c0,c1,c2,c4]
  ring

theorem symMixed_reflection91 (t : ℝ) : symMixed91 t-symMixed91 (1-t)=1/2-t := by
  unfold symMixed91
  rw [show 1-(1-t)=t by ring]
  linarith only [symP_reflection91 t]

theorem symMixed_affine91 {t : ℝ} (ht : t≤symLo91) : symMixed91 t=1/2-t := by
  unfold symMixed91
  rw [symE_full91 ht,symE_zero91 (by have H:=symRange91.2; linarith only [ht,H,symRange91.1])]
  simpa using symP_reflection91 t

theorem symMixed_zero91 {t : ℝ} (ht : 1-symLo91≤t) : symMixed91 t=0 := by
  unfold symMixed91
  rw [symE_zero91 (by have H:=symRange91.2; linarith only [ht,H,symRange91.1]),
    symE_full91 (by linarith : 1-t≤symLo91),show 1-(1-t)=t by ring]
  ring

def broadLo91 : ℝ := (9/130)*(9999/10000)
def broadHi91 : ℝ := 9/130
def broadW91 := mixWeight91 broadLo91 broadHi91
theorem broadRange91 : 0<broadLo91 ∧ broadLo91<broadHi91 := by norm_num [broadLo91,broadHi91]

def broadCoeff091 (s : ℝ) := broadW91 s * Real.exp (-65*s)*(1+65*s/6)
def broadCoeff691 (s : ℝ) := broadW91 s * (65/6)*Real.exp (-65*s)/s^5

theorem broadCoeff_smooth91 : ContDiff ℝ ∞ broadCoeff091 ∧ ContDiff ℝ ∞ broadCoeff691 := by
  have hex : ContDiff ℝ ∞ (fun s:ℝ=>Real.exp (-65*s)) := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  constructor
  · exact (((mixWeight_smooth91 _ _).mul hex).mul
      (contDiff_const.add ((contDiff_const.mul contDiff_id).div_const _)))
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x=0
    · subst x
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ=>(0:ℝ)) 0).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds broadRange91.1] with y hy
      unfold broadCoeff691 broadW91
      rw [mixWeight_zero_left91 hy.le,zero_mul,zero_mul,zero_div]
    · exact ((((mixWeight_smooth91 _ _).mul contDiff_const).mul hex).contDiffAt.div
        (contDiff_id.pow 5).contDiffAt (pow_ne_zero _ hx))

def broadMixed91 (t : ℝ) :=
  cumulative91 broadHi91 broadW91 t * Real.exp (-65*t) -
  cumulative91 broadHi91 broadCoeff091 t +
  cumulative91 broadHi91 broadCoeff691 t*t^6

theorem broadMixed_smooth91 : ContDiff ℝ ∞ broadMixed91 := by
  unfold broadMixed91
  exact (((cumulative_smooth91 (mixWeight_smooth91 _ _) _).mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).sub
    (cumulative_smooth91 broadCoeff_smooth91.1 _)).add
    ((cumulative_smooth91 broadCoeff_smooth91.2 _).mul (contDiff_id.pow 6))

theorem broadMixed_zero91 {t : ℝ} (ht : broadHi91≤t) : broadMixed91 t=0 := by
  have hz (x : ℝ) (hx : broadHi91≤x) : broadW91 x=0 := mixWeight_zero_right91 hx
  have c0 : cumulative91 broadHi91 broadW91 t=0 := cumulative_zero91 ht hz
  have c1 : cumulative91 broadHi91 broadCoeff091 t=0 := cumulative_zero91 ht (fun x hx=>by simp [broadCoeff091,hz x hx])
  have c6 : cumulative91 broadHi91 broadCoeff691 t=0 := cumulative_zero91 ht (fun x hx=>by simp [broadCoeff691,hz x hx])
  simp [broadMixed91,c0,c1,c6]

theorem broadMixed_nearzero91 {t : ℝ} (ht : t≤broadLo91) :
    broadMixed91 t=Real.exp (-65*t)-
      cumulative91 broadHi91 broadCoeff091 broadLo91+
      cumulative91 broadHi91 broadCoeff691 broadLo91*t^6 := by
  have hz (x : ℝ) (hx : x≤broadLo91) : broadW91 x=0 := mixWeight_zero_left91 hx
  have c := cumulative_full91 (mixWeight_smooth91 _ _).continuous ht (b:=broadHi91) hz
  have c0 := cumulative_full91 broadCoeff_smooth91.1.continuous ht (b:=broadHi91)
    (fun x hx=>by simp [broadCoeff091,hz x hx])
  have c6 := cumulative_full91 broadCoeff_smooth91.2.continuous ht (b:=broadHi91)
    (fun x hx=>by simp [broadCoeff691,hz x hx])
  unfold broadMixed91 broadW91
  rw [c,c0,c6]
  change (∫ x in broadLo91..broadHi91,mixWeight91 broadLo91 broadHi91 x)*_ - _ + _=_
  rw [mixWeight_mass91 broadRange91.2,one_mul] <;> ring

#print axioms symMixed_smooth91
#print axioms symMixed_zero91
#print axioms broadMixed_smooth91
#print axioms broadMixed_nearzero91
end EHReflect
