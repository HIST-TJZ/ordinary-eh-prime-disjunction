import EHReflect.K497Midpoint
noncomputable section
namespace EHReflect.Resolution.K497
open Leibniz Grid Set MeasureTheory
set_option maxHeartbeats 2000000
theorem D_shift (n j : ℕ) (F : ℝ→ℝ) : D n (D j F)=D (n+j) F := by
  induction n with
  | zero => simp [D]
  | succ n ih => rw [D,ih,show n+1+j=n+j+1 by omega,D]
theorem tower_shift {F : ℝ→ℝ} (hf : HasTower F) (j : ℕ) : HasTower (D j F) := by
  intro n x
  rw [D_shift,D_shift,show n+1+j=n+j+1 by omega]
  exact hf (n+j) x

def fallRatio (d : ℕ) : ℕ→ℝ
| 0 => 1
| j+1 => (1-(j:ℝ)/d)*fallRatio d j
theorem fall_bounds {d j : ℕ} (hd : 0<d) (hj : j≤d) :
    0≤fallRatio d j ∧ fallRatio d j≤1 ∧ 1-fallRatio d j≤(j:ℝ)*(j-1)/(2*d) := by
  induction j with
  | zero => norm_num [fallRatio]
  | succ j ih =>
    obtain ⟨h1,h2,h3⟩ := ih (by omega)
    have h₀ : 0≤(j:ℝ)/d := by positivity
    have h₁ : (j:ℝ)/d≤1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (show j≤d by omega))
    rw [fallRatio,Nat.cast_succ]
    refine ⟨mul_nonneg (sub_nonneg.mpr h₁) h1,mul_le_one₀ (by linarith only [h₀]) h1 h2,?_⟩
    have h := mul_le_mul_of_nonneg_left h2 h₀
    have he : ((j:ℝ)+1)*((j:ℝ)+1-1)/(2*d)=(j:ℝ)*(j-1)/(2*d)+(j:ℝ)/d := by ring
    rw [he]
    linarith only [h,h3]

theorem cascade_mid {F : ℝ→ℝ} (hF : HasTower F) {d j : ℕ}
    (hd : 0<d) (hj : j≤d) {B x : ℝ}
    (hx : 0≤x) (hu : x+(j:ℝ)/d≤1)
    (hB : ∀ z∈Icc (0:ℝ) 1, |D (j+2) F z|≤B) :
    |cascade d j F x-fallRatio d j*D j F (x+(j:ℝ)/(2*d))|≤(j:ℝ)*B/(24*d^2) := by
  induction j generalizing F x with
  | zero => simp [cascade,fallRatio,D]
  | succ j ih =>
    let h : ℝ := 1/d
    let a : ℝ := (j:ℝ)/(2*d)
    have hh : 0<h := by unfold h;positivity
    have ha : 0≤a := by unfold a;positivity
    have hb : x+h+(j:ℝ)/d≤1 := by
      rw [Nat.cast_succ,add_div] at hu
      dsimp [h]
      linarith only [hu]
    have hj' : j≤d := by omega
    have hL : ∀ t∈Icc x (x+h), |cascade d j (deriv F) t-fallRatio d j*D (j+1) F (t+a)|≤(j:ℝ)*B/(24*d^2) := by
      intro t ht
      have h' : t+(j:ℝ)/d≤1 := by linarith only [ht.2,hb]
      have hC : ∀ z∈Icc (0:ℝ) 1, |D (j+2) (deriv F) z|≤B := by
        intro z hz;rw [Dnext];exact hB z hz
      have hi := ih (derivTower hF) hj' (hx.trans ht.1) h' hC
      rwa [Dnext] at hi
    have hc : Continuous (cascade d j (deriv F)) :=
      continuous_iff_continuousAt.mpr fun z=>(cascade_deriv d j (hF 1) z).continuousAt
    have hg : Continuous (fun t=>fallRatio d j*D (j+1) F (t+a)) :=
      continuous_const.mul ((towerCont hF (j+1)).comp (continuous_id.add continuous_const))
    have hI := (intervalIntegral.abs_integral_le_integral_abs (show x≤x+h by linarith)).trans
      (intervalIntegral.integral_mono_on (μ:=volume) (show x≤x+h by linarith)
        ((hc.sub hg).abs.intervalIntegrable x (x+h)) (continuous_const.intervalIntegrable x (x+h)) hL)
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable x (x+h)) (hg.intervalIntegrable x (x+h)),
      intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_right] at hI
    have hFtc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=x) (b:=x+h)
      (fun t _=>cascade_deriv d j (hF 0) t) (hc.intervalIntegrable x (x+h))
    change (∫ t in x..x+h,cascade d j (deriv F) t)=cascade d j F (x+h)-cascade d j F x at hFtc
    rw [hFtc] at hI
    have hB' : ∀ z∈Icc (0:ℝ) 1, |D 2 (D (j+1) F) z|≤B := by
      intro z hz;rw [D_shift,show 2+(j+1)=j+1+2 by omega];exact hB z hz
    have ha2 : (j:ℝ)/d=2*a := by unfold a;ring
    have hM := midpoint_int (tower_shift hF (j+1)) hB' (a:=x+a) (b:=x+h+a)
      (by linarith only [hx,ha]) (by linarith only [hb,ha,ha2])
      (by linarith only [hh])
    have he1 : x+h+a-(x+a)=h := by ring
    have he2 : (x+a+(x+h+a))/2=x+((j:ℝ)+1)/(2*d) := by unfold a h;ring
    rw [he1,he2] at hM
    have hfall := fall_bounds hd hj'
    have hmPay : |fallRatio d j*(∫ t in x+a..x+h+a,D (j+1) F t) - fallRatio d j*(h*D (j+1) F (x+((j:ℝ)+1)/(2*d)))|≤B*h^3/24 := by
      rw [←mul_sub,abs_mul,abs_of_nonneg hfall.1]
      exact (mul_le_mul_of_nonneg_left hM hfall.1).trans (mul_le_of_le_one_left ((abs_nonneg _).trans hM) hfall.2.1)
    have herr := (abs_sub_le (cascade d j F (x+h)-cascade d j F x)
      (fallRatio d j*(∫ t in x+a..x+h+a,D (j+1) F t))
      (fallRatio d j*(h*D (j+1) F (x+((j:ℝ)+1)/(2*d))))).trans
      (add_le_add hI hmPay)
    rw [cascade,fallRatio,Nat.cast_sub hj',Nat.cast_succ]
    change |((d:ℝ)-j)*(cascade d j F (x+h)-cascade d j F x)-
      (1-(j:ℝ)/d)*fallRatio d j*D (j+1) F (x+((j:ℝ)+1)/(2*d))|≤_
    have hscale : (1-(j:ℝ)/d)=((d:ℝ)-j)*h := by unfold h;field_simp
    rw [hscale,show ((d:ℝ)-j)*h*fallRatio d j*D (j+1) F (x+((j:ℝ)+1)/(2*d))=
      ((d:ℝ)-j)*(fallRatio d j*(h*D (j+1) F (x+((j:ℝ)+1)/(2*d)))) by ring,←mul_sub,abs_mul]
    have hnn : 0≤(d:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast hj')
    rw [abs_of_nonneg hnn]
    refine (mul_le_mul_of_nonneg_left herr hnn).trans ?_
    have hBnn : 0≤B := (abs_nonneg _).trans (hB 0 (by norm_num))
    have he : 0≤h*((j:ℝ)*B/(24*d^2))+B*h^3/24 := by positivity
    refine (mul_le_mul_of_nonneg_right (show (d:ℝ)-j≤d from sub_le_self _ (Nat.cast_nonneg _)) he).trans_eq ?_
    unfold h
    field_simp
    ring
#print axioms cascade_mid
end EHReflect.Resolution.K497
