import EHReflect.K497BernsteinTower
noncomputable section
namespace EHReflect.Resolution.K497
open Grid Leibniz Set MeasureTheory
set_option maxHeartbeats 3000000
theorem miss_vector {F : ℝ→ℝ} (hF : HasTower F) {d j : ℕ}
    (hd : 0<d) (hj : j≤d) {B0 B1 B2 x : ℝ}
    (hx : x∈Icc (0:ℝ) 1)
    (h0 : ∀ z∈Icc (0:ℝ) 1,|D j F z|≤B0)
    (h1 : ∀ z∈Icc (0:ℝ) 1,|D (j+1) F z|≤B1)
    (h2 : ∀ z∈Icc (0:ℝ) 1,|D (j+2) F z|≤B2) :
    |D j (miss d F) x|≤((j:ℝ)*(j-1)/2*B0+(j:ℝ)/2*B1+
      (1/8+(j:ℝ)^2/(8*d))*B2)/d := by
  let m := d-j
  let a := fallRatio d j
  let off := fun i : ℕ=>(i:ℝ)/d+(j:ℝ)/(2*d)-x
  let drift := (j:ℝ)*(1/2-x)/d
  have hB0 := (abs_nonneg _).trans (h0 x hx)
  have hB1 := (abs_nonneg _).trans (h1 x hx)
  have hB2 := (abs_nonneg _).trans (h2 x hx)
  have ⟨ha,ha',haLoss⟩ := fall_bounds hd hj
  have hm : (m:ℝ)+(j:ℝ)=d := by dsimp [m];rw [Nat.cast_sub hj];ring
  have he (i : ℕ) (hi : i≤m) :
      |sample d (cascade d j F) i-a*(D j F x+D (j+1) F x*off i)|≤
        (j:ℝ)*B2/(24*d^2)+B2/2*(off i)^2 := by
    have hi1 : (i:ℝ)/d+(j:ℝ)/d≤1 := by
      rw [←add_div,div_le_one (by positivity)]
      have hh : (i:ℝ)≤m := by exact_mod_cast hi
      linarith only [hh,hm]
    have hz : (i:ℝ)/d+(j:ℝ)/(2*d)∈Icc (0:ℝ) 1 := by
      refine ⟨by positivity,?_⟩
      have heq : (j:ℝ)/d=2*((j:ℝ)/(2*d)) := by ring
      linarith only [hi1,heq,show 0≤(j:ℝ)/(2*d) by positivity]
    have hmid := cascade_mid hF hd hj (show 0≤(i:ℝ)/d by positivity) hi1 h2
    have ht := taylor_half (tower_shift hF j)
      (fun z hz=>by rw [D_shift,show 2+j=j+2 by omega];exact h2 z hz) hx hz
    rw [show deriv (D j F)=D (j+1) F from rfl] at ht
    change |D j F ((i:ℝ)/d+(j:ℝ)/(2*d))-(D j F x+D (j+1) F x*off i)|≤B2/2*(off i)^2 at ht
    refine (abs_sub_le _ (a*D j F ((i:ℝ)/d+(j:ℝ)/(2*d))) _).trans (add_le_add hmid ?_)
    rw [←mul_sub,abs_mul,abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left ht ha).trans (mul_le_of_le_one_left (by positivity) ha')
  have hcurve := curve_dom (m:=m) (F:=sample d (cascade d j F))
    (T:=fun i=>a*(D j F x+D (j+1) F x*off i))
    (H:=fun i=>(j:ℝ)*B2/(24*d^2)+B2/2*(off i)^2) hx he
  have hoff : off=fun i : ℕ=>(1/(d:ℝ))*i+((j:ℝ)/(2*d)-x) := by funext i;unfold off;ring
  have hdft : curve m off x=drift := by
    rw [hoff,affine]
    unfold drift
    rw [show (m:ℝ)=d-j by linarith only [hm]]
    field_simp
    ring
  have hvar : curve m (fun i=>(off i)^2) x=drift^2+(1/(d:ℝ))^2*m*x*(1-x) := by
    rw [hoff,quadratic]
    rw [hoff,affine] at hdft
    rw [hdft]
  rw [curve_scale,curve_add,curve_const,curve_scale,hdft,curve_add,curve_const,curve_scale,hvar] at hcurve
  have hsmall : |drift|≤(j:ℝ)/(2*d) := by
    unfold drift
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (by positivity : (0:ℝ)<d)]
    have hh : |1/2-x|≤(1:ℝ)/2 := abs_le.mpr ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq (by ring)
  have hsq : drift^2≤((j:ℝ)/(2*d))^2 := by
    rw [←sq_abs drift];exact pow_le_pow_left₀ (abs_nonneg _) hsmall 2
  have hvarpay : (j:ℝ)*B2/(24*d^2)+B2/2*(drift^2+(1/(d:ℝ))^2*m*x*(1-x))≤
      (1/8+(j:ℝ)^2/(8*d))*B2/d := by
    have hq : x*(1-x)≤1/4 := by nlinarith [sq_nonneg (x-1/2)]
    have hmnn : 0≤(m:ℝ) := Nat.cast_nonneg _
    have hv : (m:ℝ)*x*(1-x)≤m/4 := by nlinarith only [mul_le_mul_of_nonneg_left hq hmnn]
    have heq : (j:ℝ)/12+m/4≤d/4 := by linarith only [hm,Nat.cast_nonneg (α:=ℝ) j]
    have hv' : (1/(d:ℝ))^2*m*x*(1-x)≤(1/(d:ℝ))^2*(m/4) := by
      have hh := mul_le_mul_of_nonneg_left hv (sq_nonneg (1/(d:ℝ)))
      convert hh using 1;ring
    calc
      _ ≤ (j:ℝ)*B2/(24*d^2)+B2/2*(((j:ℝ)/(2*d))^2+(1/(d:ℝ))^2*(m/4)) :=
        add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add hsq hv') (by positivity)) _
      _ = B2/(2*d^2)*((j:ℝ)/12+m/4+(j:ℝ)^2/4) := by ring
      _ ≤ B2/(2*d^2)*((d:ℝ)/4+(j:ℝ)^2/4) :=
        mul_le_mul_of_nonneg_left (add_le_add_right heq _) (by positivity)
      _ = _ := by field_simp;ring
  rw [exact_missD hj hF]
  have hl : |D j F x-a*(D j F x+D (j+1) F x*drift)|≤
      (1-a)*B0+B1*((j:ℝ)/(2*d)) := by
    rw [show D j F x-a*(D j F x+D (j+1) F x*drift)=
      (1-a)*D j F x-a*(D (j+1) F x*drift) by ring]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ha')]
      exact mul_le_mul_of_nonneg_left (h0 x hx) (sub_nonneg.mpr ha')
    · rw [abs_mul,abs_of_nonneg ha,abs_mul]
      exact (mul_le_of_le_one_left (by positivity) ha').trans
        (mul_le_mul (h1 x hx) hsmall (abs_nonneg _) hB1)
  have hcurve' : |a*(D j F x+D (j+1) F x*drift)-curve (d-j) (sample d (cascade d j F)) x|≤(1/8+(j:ℝ)^2/(8*d))*B2/d := by
    rw [abs_sub_comm];exact hcurve.trans hvarpay
  have hfinal := (abs_sub_le (D j F x) (a*(D j F x+D (j+1) F x*drift)) _).trans
    (add_le_add hl hcurve')
  have hLoss := mul_le_mul_of_nonneg_right haLoss hB0
  change 1-a≤_ at haLoss
  change (1-a)*B0≤_ at hLoss
  refine hfinal.trans ?_
  linarith only [hLoss,show (j:ℝ)*(j-1)/(2*d)*B0+B1*((j:ℝ)/(2*d))+(1/8+(j:ℝ)^2/(8*d))*B2/d=
    ((j:ℝ)*(j-1)/2*B0+(j:ℝ)/2*B1+(1/8+(j:ℝ)^2/(8*d))*B2)/d by ring]
#print axioms miss_vector
end EHReflect.Resolution.K497
