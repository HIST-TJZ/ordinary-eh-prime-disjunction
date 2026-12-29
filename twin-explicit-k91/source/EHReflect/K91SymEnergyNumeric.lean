import EHReflect.K91SymEnergyDeriv
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff

def symXref91 : ℝ := 4307/10000
def symRef191 (t : ℝ) := 1/2-(71/100)*(1/2-t)/symXref91+(21/100)*(1/2-t)^3/symXref91^3
def symRef291 (t : ℝ) := (71/100)/symXref91-(63/100)*(1/2-t)^2/symXref91^3
def symRaw191 (a t : ℝ) := 1/2-(71/100)*(1/2-t)/(1/2-a)+(21/100)*(1/2-t)^3/(1/2-a)^3
def symRaw291 (a t : ℝ) := (71/100)/(1/2-a)-(63/100)*(1/2-t)^2/(1/2-a)^3

theorem symRawPerturb91 {a t : ℝ} (ha : a∈Icc symLo91 symHi91) (ht : t∈Icc 0 symHi91) :
    |symRaw191 a t-symRef191 t|≤3/10^6 ∧
    |symRaw291 a t-symRef291 t|≤1/10^4 := by
  let x := (1/2:ℝ)-a
  let z := symXref91
  let y := (1/2:ℝ)-t
  have hx : 430693/10^6≤x ∧ x≤4307/10000 := by
    obtain ⟨h1,h2⟩ := ha
    norm_num [symLo91,symHi91] at h1 h2
    dsimp [x]; constructor <;> linarith
  have hy : 430693/10^6≤y ∧ y≤1/2 := by
    obtain ⟨h1,h2⟩ := ht
    norm_num [symLo91,symHi91] at h2
    dsimp [y]; constructor <;> linarith
  have xp : 0<x := lt_of_lt_of_le (by norm_num : (0:ℝ)<430693/10^6) hx.1
  have zp : 0<z := by norm_num [z,symXref91]
  have xz : x≤z := hx.2
  let D := 1/x-1/z
  let T := 1/x^2+1/(x*z)+1/z^2
  have hD0 : 0≤D := sub_nonneg.mpr (one_div_le_one_div_of_le xp xz)
  have hD1 : D≤4/10^5 := by
    have H := one_div_le_one_div_of_le (show (0:ℝ)<430693/10^6 by norm_num) hx.1
    dsimp [D,z,symXref91] at *
    linarith only [H]
  have hT0 : 16≤T := by
    have H1 : 1/(z^2)≤1/x^2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ xp.le xz 2)
    have H2 : 1/(z^2)≤1/(x*z) := one_div_le_one_div_of_le (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_right xz zp.le])
    dsimp [T]
    have H3 : (16:ℝ)≤1/z^2+1/z^2+1/z^2 := by norm_num [z,symXref91]
    linarith only [H1,H2,H3]
  have hT1 : T≤81/5 := by
    have H1 : 1/x^2≤1/((430693/10^6:ℝ)^2) :=
      one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hx.1 2)
    have H2 : 1/(x*z)≤1/((430693/10^6:ℝ)^2) :=
      one_div_le_one_div_of_le (by norm_num) (by
        have hz : (430693/10^6:ℝ)≤z := by norm_num [z,symXref91]
        simpa only [pow_two] using mul_le_mul hx.1 hz (by norm_num) xp.le)
    have H3 : 1/z^2≤1/((430693/10^6:ℝ)^2) := by norm_num [z,symXref91]
    dsimp [T]
    linarith only [H1,H2,H3]
  have hY0 : (430693/10^6:ℝ)^2≤y^2 := pow_le_pow_left₀ (by norm_num) hy.1 2
  have hY1 : y^2≤1/4 := by exact (pow_le_pow_left₀ (le_trans (by norm_num : (0:ℝ)≤430693/10^6) hy.1) hy.2 2).trans_eq (by norm_num)
  have hYT0 : (430693/10^6:ℝ)^2*16≤y^2*T :=
    mul_le_mul hY0 hT0 (by norm_num) (by positivity)
  have hYT1 : y^2*T≤(1/4:ℝ)*(81/5) :=
    mul_le_mul hY1 hT1 (by linarith only [hT0]) (by norm_num)
  have he : 1/x^3-1/z^3=D*T := by
    dsimp [D,T]
    field_simp [xp.ne',zp.ne'] <;> ring
  have h1 : symRaw191 a t-symRef191 t=y*D*(-(71/100)+(21/100)*y^2*T) := by
    change 1/2-(71/100)*y/x+(21/100)*y^3/x^3-
      (1/2-(71/100)*y/z+(21/100)*y^3/z^3)=_
    calc
      _ = -(71/100)*y*(1/x-1/z)+(21/100)*y^3*(1/x^3-1/z^3) := by ring
      _ = _ := by rw [he,show 1/x-1/z=D from rfl];ring
  have h2 : symRaw291 a t-symRef291 t=D*((71/100)-(63/100)*y^2*T) := by
    change (71/100)/x-(63/100)*y^2/x^3-
      ((71/100)/z-(63/100)*y^2/z^3)=_
    calc
      _ = (71/100)*(1/x-1/z)-(63/100)*y^2*(1/x^3-1/z^3) := by ring
      _ = _ := by rw [he,show 1/x-1/z=D from rfl];ring
  have hp1 : |-(71/100)+(21/100)*y^2*T|≤(15:ℝ)/100 := by
    rw [abs_le]; constructor <;> nlinarith only [hYT0,hYT1]
  have hp2 : |(71/100)-(63/100)*y^2*T|≤2 := by
    rw [abs_le]; constructor <;> nlinarith only [hYT0,hYT1]
  rw [h1,h2,abs_mul,abs_mul,abs_mul,abs_of_nonneg hD0,abs_of_nonneg (le_trans (by norm_num : (0:ℝ)≤430693/10^6) hy.1)]
  constructor
  · exact (mul_le_mul (mul_le_mul hy.2 hD1 hD0 (by norm_num)) hp1 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · exact (mul_le_mul hD1 hp2 (abs_nonneg _) (by norm_num)).trans (by norm_num)

-- Primitive polynomials for reference derivative squares.
def symRefC91 : ℝ := (71/100)/symXref91
def symRefD91 : ℝ := (21/100)/symXref91^3
def symPrimitive191 (y : ℝ) :=
  y/4-symRefC91*y^2/2+symRefC91^2*y^3/3+symRefD91*y^4/4-
    2*symRefC91*symRefD91*y^5/5+symRefD91^2*y^7/7
def symPrimitive291 (y : ℝ) :=
  symRefC91^2*y-2*symRefC91*symRefD91*y^3+9*symRefD91^2*y^5/5

theorem symRefIntegral191 :
    (∫ t in (0:ℝ)..symHi91,(symRef191 t)^2) ≤ 2651/10^10 := by
  have hd (t : ℝ) : HasDerivAt (fun t=>-symPrimitive191 (1/2-t)) ((symRef191 t)^2) t := by
    have h : HasDerivAt (fun x:ℝ=>1/2-x) (-1) t := by
      simpa using (hasDerivAt_const t (1/2:ℝ)).sub (hasDerivAt_id t)
    have H := ((((((h.div_const 4).sub (((h.pow 2).const_mul symRefC91).div_const 2)).add
      (((h.pow 3).const_mul (symRefC91^2)).div_const 3)).add
      (((h.pow 4).const_mul symRefD91).div_const 4)).sub
      (((h.pow 5).const_mul (2*symRefC91*symRefD91)).div_const 5)).add
      (((h.pow 7).const_mul (symRefD91^2)).div_const 7)).neg
    convert H using 1
    unfold symRef191 symRefC91 symRefD91
    ring
  have hc : Continuous (fun t=>(symRef191 t)^2) := by unfold symRef191; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t) (hc.intervalIntegrable _ _)]
  norm_num [symPrimitive191,symRefC91,symRefD91,symXref91,symHi91,symLo91]

theorem symRefIntegral291 :
    (∫ t in (0:ℝ)..symHi91,(symRef291 t)^2) ≤ 1764/10^6 := by
  have hd (t : ℝ) : HasDerivAt (fun t=>-symPrimitive291 (1/2-t)) ((symRef291 t)^2) t := by
    have h : HasDerivAt (fun x:ℝ=>1/2-x) (-1) t := by
      simpa using (hasDerivAt_const t (1/2:ℝ)).sub (hasDerivAt_id t)
    have H := (((h.const_mul (symRefC91^2)).sub ((h.pow 3).const_mul (2*symRefC91*symRefD91))).add
      (((h.pow 5).const_mul (9*symRefD91^2)).div_const 5)).neg
    convert H using 1
    unfold symRef291 symRefC91 symRefD91
    ring
  have hc : Continuous (fun t=>(symRef291 t)^2) := by unfold symRef291; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t) (hc.intervalIntegrable _ _)]
  norm_num [symPrimitive291,symRefC91,symRefD91,symXref91,symHi91,symLo91]
#print axioms symRawPerturb91
#print axioms symRefIntegral191
#print axioms symRefIntegral291
end EHReflect
