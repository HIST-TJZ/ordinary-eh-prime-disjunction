import EHReflect.HybridProfile91
noncomputable section
namespace EHReflect.Arithmetic.Hybrid91
open Set MeasureTheory Filter Topology
open scoped ContDiff Convolution
open Resolution.Base224 (ε ε_pos)
open Resolution.BaseBump224 (κ κ_int κ_mass κ_zero κ_compact κ_smooth)

def posPow (n : ℕ) (x : ℝ) := (max 0 x)^n

theorem posPow_deriv {n : ℕ} (hn : 2≤n) (x : ℝ) :
    HasDerivAt (posPow n) ((n:ℝ)*posPow (n-1) x) x := by
  by_cases hx : x<0
  · have hh : posPow n x=0 := by rw [posPow,max_eq_left hx.le,zero_pow (by omega)]
    have hd : posPow (n-1) x=0 := by rw [posPow,max_eq_left hx.le,zero_pow (by omega)]
    rw [hd,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [posPow,max_eq_left hy.le,zero_pow (by omega)]
  rcases eq_or_lt_of_le (le_of_not_gt hx) with rfl|hx'
  · have hd : posPow (n-1) 0=0 := by rw [posPow,max_self,zero_pow (by omega)]
    rw [hd,mul_zero]
    have h₁ : HasDerivWithinAt (posPow n) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · intro y hy
        rw [posPow,max_eq_left hy,zero_pow (by omega)]
      · rw [posPow,max_self,zero_pow (by omega)]
    have h₂ : HasDerivWithinAt (posPow n) 0 (Ici 0) 0 := by
      have h := (hasDerivAt_id (0:ℝ)).pow n
      have he : (n:ℝ)*0^(n-1)*1=0 := by rw [zero_pow (by omega),mul_zero,zero_mul]
      simp only [id_eq] at h
      rw [he] at h
      apply h.hasDerivWithinAt.congr
      · intro y hy
        rw [posPow,max_eq_right hy]
      · simp [posPow]
    apply (h₁.union h₂).hasDerivAt
    rw [Iic_union_Ici]
    exact univ_mem
  · have hd : posPow (n-1) x=x^(n-1) := by rw [posPow,max_eq_right hx'.le]
    rw [hd]
    have h := (hasDerivAt_id x).pow n
    simp only [id_eq,mul_one] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx'] with y hy
    rw [posPow,max_eq_right hy.le]

theorem posPow_cont (n : ℕ) : Continuous (posPow n) := (continuous_const.max continuous_id).pow _

def q (x : ℝ) := (x-left)/span
def ppos (x : ℝ) := 10*posPow 3 x-15*posPow 4 x+6*posPow 5 x
def pneg (x : ℝ) := 10*posPow 3 (x-1)+15*posPow 4 (x-1)+6*posPow 5 (x-1)

theorem raw_pp (x : ℝ) : taperRaw x=1-ppos (q x)+pneg (q x) := by
  unfold taperRaw clipU q ppos pneg posPow
  let z := (x-left)/span
  change 1-poly (min 1 (max 0 z))=1-(10*(max 0 z)^3-15*(max 0 z)^4+6*(max 0 z)^5)+(10*(max 0 (z-1))^3+15*(max 0 (z-1))^4+6*(max 0 (z-1))^5)
  rcases le_or_gt z 0 with h|h
  · rw [max_eq_left h,max_eq_left (by linarith : z-1≤0),min_eq_right zero_le_one,poly_zero]
    norm_num
  rcases le_or_gt z 1 with h'|h'
  · rw [max_eq_right h.le,max_eq_left (sub_nonpos.mpr h'),min_eq_right h']
    unfold poly;ring
  · rw [max_eq_right h.le,max_eq_right (sub_nonneg.mpr h'.le),min_eq_left h'.le,poly_one];ring

def rawD (x : ℝ) :=
  (-(30*posPow 2 (q x)-60*posPow 3 (q x)+30*posPow 4 (q x))+
    (30*posPow 2 (q x-1)+60*posPow 3 (q x-1)+30*posPow 4 (q x-1)))/span
def rawDD (x : ℝ) :=
  (-(60*posPow 1 (q x)-180*posPow 2 (q x)+120*posPow 3 (q x))+
    (60*posPow 1 (q x-1)+180*posPow 2 (q x-1)+120*posPow 3 (q x-1)))/span^2

theorem rawD_deriv (x : ℝ) : HasDerivAt taperRaw (rawD x) x := by
  rw [show taperRaw=fun t=>1-ppos (q t)+pneg (q t) from funext raw_pp]
  have h (n : ℕ) (hn : 2≤n) := (posPow_deriv hn (q x)).comp x (((hasDerivAt_id x).sub_const left).div_const span)
  have h' (n : ℕ) (hn : 2≤n) := (posPow_deriv hn (q x-1)).comp x ((((hasDerivAt_id x).sub_const left).div_const span).sub_const 1)
  convert ((hasDerivAt_const x (1:ℝ)).sub ((((h 3 (by decide)).const_mul 10).sub ((h 4 (by decide)).const_mul 15)).add ((h 5 (by decide)).const_mul 6))).add
    ((((h' 3 (by decide)).const_mul 10).add ((h' 4 (by decide)).const_mul 15)).add ((h' 5 (by decide)).const_mul 6)) using 1 <;>
    simp [rawD,q,ppos,pneg,Function.comp_def] <;> ring

theorem rawDD_deriv (x : ℝ) : HasDerivAt rawD (rawDD x) x := by
  have h (n : ℕ) (hn : 2≤n) := (posPow_deriv hn (q x)).comp x (((hasDerivAt_id x).sub_const left).div_const span)
  have h' (n : ℕ) (hn : 2≤n) := (posPow_deriv hn (q x-1)).comp x ((((hasDerivAt_id x).sub_const left).div_const span).sub_const 1)
  convert ((((((h 2 (by decide)).const_mul 30).sub ((h 3 (by decide)).const_mul 60)).add ((h 4 (by decide)).const_mul 30)).neg).add
    ((((h' 2 (by decide)).const_mul 30).add ((h' 3 (by decide)).const_mul 60)).add ((h' 4 (by decide)).const_mul 30))).div_const span using 1 <;>
    simp [rawD,rawDD,q,Function.comp_def,div_eq_mul_inv] <;> ring

theorem rawD_cont : Continuous rawD := continuous_iff_continuousAt.mpr fun x=>(rawDD_deriv x).continuousAt
theorem rawDD_cont : Continuous rawDD := by
  have hq : Continuous q := (continuous_id.sub continuous_const).div_const _
  have hq' : Continuous (fun x=>q x-1) := hq.sub continuous_const
  unfold rawDD
  exact (((((continuous_const.mul ((posPow_cont 1).comp hq)).sub (continuous_const.mul ((posPow_cont 2).comp hq))).add
    (continuous_const.mul ((posPow_cont 3).comp hq))).neg).add
    (((continuous_const.mul ((posPow_cont 1).comp hq')).add (continuous_const.mul ((posPow_cont 2).comp hq'))).add
    (continuous_const.mul ((posPow_cont 3).comp hq')))).div_const _

#print axioms rawDD_deriv
end EHReflect.Arithmetic.Hybrid91
