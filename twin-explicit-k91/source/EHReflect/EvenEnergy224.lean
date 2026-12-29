import EHReflect.EvenContraction224

noncomputable section
namespace EHReflect.Resolution.EvenEnergy224
open Set MeasureTheory Filter Topology Short
open scoped ContDiff
open Base224 (ε ε_pos)
open Even224 (conv conv0_pos conv0_lower profile)
open EvenWeak224 (cv cv_smooth conv_cut conv_d1 conv_d2 conv_d3 q0_cont q1_cont q2_cont q3_cont)
open EvenEnergyRaw224 (q0 q1 q2 q3 energy0 energy1 energy2 energy3)
open EvenContraction224 (cv_half_bound)

def a : ℝ := 1+ε
theorem a_pos : 0<a := by unfold a; linarith [ε_pos]

def scaled (f : ℝ→ℝ) (j : ℕ) (x : ℝ) := a^j*cv f (a*x)/conv 0

theorem profile_scaled : profile=scaled q0 0 := by
  funext x
  unfold profile scaled a
  rw [conv_cut,pow_zero,one_mul]

theorem scaled_deriv {f g : ℝ→ℝ} (hf : Continuous f) (hd : deriv (cv f)=cv g) (j : ℕ) :
    deriv (scaled f j)=scaled g (j+1) := by
  funext x
  have hcv : Differentiable ℝ (cv f) := (cv_smooth hf).differentiable (by simp)
  have he := (((hcv (a*x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul a)).const_mul (a^j)).div_const (conv 0)
  rw [hd] at he
  have hr : deriv (scaled f j) x=a^j*(cv g (a*x)*(a*1))/conv 0 := he.deriv
  rw [hr,scaled,pow_succ]
  ring

theorem profile_d1 : deriv profile=scaled q1 1 := by
  rw [profile_scaled,scaled_deriv (f:=q0) (g:=q1) q0_cont (by rw [← conv_cut,conv_d1])]
theorem profile_d2 : deriv (deriv profile)=scaled q2 2 := by
  rw [profile_d1,scaled_deriv (f:=q1) (g:=q2) q1_cont (by rw [← conv_d1,conv_d2])]
theorem profile_d3 : deriv (deriv (deriv profile))=scaled q3 3 := by
  rw [profile_d2,scaled_deriv (f:=q2) (g:=q3) q2_cont (by rw [← conv_d2,conv_d3])]

theorem scaled_energy {f : ℝ→ℝ} {s : ℝ} (hf : Continuous f)
    (hp : ∀ t,f (-t)=s*f t) (hs : s^2=1) (j : ℕ) :
    (∫ x in (0:ℝ)..1,(scaled f j x)^2)≤
      ((a^j)^2/(conv 0)^2/a)*(∫ x in (0:ℝ)..1,(f x)^2) := by
  have he : (fun x => (scaled f j x)^2)=fun x => ((a^j)^2/(conv 0)^2)*(cv f (a*x))^2 := by
    funext x
    unfold scaled
    ring
  rw [he,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f:=fun x => (cv f x)^2) a_pos.ne']
  simp only [mul_zero,mul_one,smul_eq_mul]
  rw [← mul_assoc,← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by have := a_pos; positivity)
  exact cv_half_bound hf hp hs

theorem q0_parity (x : ℝ) : q0 (-x)=1*q0 x := by unfold q0; ring
theorem q1_parity (x : ℝ) : q1 (-x)=(-1)*q1 x := by unfold q1; ring
theorem q2_parity (x : ℝ) : q2 (-x)=1*q2 x := by unfold q2; ring
theorem q3_parity (x : ℝ) : q3 (-x)=(-1)*q3 x := by unfold q3; ring

theorem denom_lower : (1-ε^2)^6≤(conv 0)^2 := by
  have h : 0≤(1-ε^2)^3 := by norm_num [ε]
  have hh := pow_le_pow_left₀ h conv0_lower 2
  convert hh using 1
  ring

theorem energy_bound0 : (∫ x in (0:ℝ)..1,(profile x)^2)≤35/100 := by
  rw [profile_scaled]
  have h := scaled_energy q0_cont q0_parity (by norm_num) 0
  rw [energy0] at h
  apply h.trans
  simp only [pow_zero,one_pow]
  have he : (1/(conv 0)^2/a)*(1024/3003)≤
      (1024/3003:ℝ)/(a*(1-ε^2)^6) := by
    have hpos : 0<(1-ε^2)^6 := by norm_num [ε]
    have h' := div_le_div_of_nonneg_left (show 0≤(1024/3003:ℝ) by norm_num)
      (mul_pos a_pos hpos) (mul_le_mul_of_nonneg_left denom_lower a_pos.le)
    convert h' using 1
    field_simp [a_pos.ne',conv0_pos.ne']
    ring
  exact he.trans (by norm_num [a,ε])

theorem scaled_energy_budget {f : ℝ→ℝ} {s E B : ℝ} (hf : Continuous f)
    (hp : ∀ t,f (-t)=s*f t) (hs : s^2=1)
    (j : ℕ) (hE : (∫ x in (0:ℝ)..1,(f x)^2)=E) (hE₀ : 0≤E)
    (hB : ((a^j)^2/(1-ε^2)^6/a)*E≤B) :
    (∫ x in (0:ℝ)..1,(scaled f j x)^2)≤B := by
  have h := scaled_energy hf hp hs j
  rw [hE] at h
  apply h.trans
  apply LE.le.trans _ hB
  have hpos : 0<(1-ε^2)^6 := by norm_num [ε]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _) hpos denom_lower) a_pos.le) hE₀

theorem energy_bound1 : (∫ x in (0:ℝ)..1,(deriv profile x)^2)≤134/100 := by
  rw [profile_d1]
  exact scaled_energy_budget q1_cont q1_parity (by norm_num) 1 energy1 (by norm_num) (by norm_num [a,ε])

theorem energy_bound2 : (∫ x in (0:ℝ)..1,(deriv (deriv profile) x)^2)≤147/10 := by
  rw [profile_d2]
  exact scaled_energy_budget q2_cont q2_parity (by norm_num) 2 energy2 (by norm_num) (by norm_num [a,ε])

theorem energy_bound3 : (∫ x in (0:ℝ)..1,(deriv (deriv (deriv profile)) x)^2)≤332 := by
  rw [profile_d3]
  exact scaled_energy_budget q3_cont q3_parity (by norm_num) 3 energy3 (by norm_num) (by norm_num [a,ε])

#print axioms energy_bound0
#print axioms energy_bound1
#print axioms energy_bound2
#print axioms energy_bound3
end EHReflect.Resolution.EvenEnergy224
