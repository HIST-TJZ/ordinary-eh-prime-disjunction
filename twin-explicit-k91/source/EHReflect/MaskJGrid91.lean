import EHReflect.MaskJCore91
noncomputable section
namespace EHReflect.MaskFourier91
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def aPolyQ (x : ℚ) := ∑ k∈range 50,(-1:ℚ)^k*x^(2*k+2)/(((2*k+2:ℕ):ℚ)*((2*k+2).factorial:ℚ))
def aErrQ (T : ℚ) := 2*T^102/(102*((102:ℕ).factorial:ℚ))
def jPolyQ (T : ℚ) := 8*aPolyQ T-2*aPolyQ (2*T)+8*aErrQ T+2*aErrQ (2*T)
def gridY (i : ℕ) : ℚ := 1+(i/4:ℚ)^2
def gridPow (i : ℕ) : ℕ := if 64≤gridY i then 6 else if 32≤gridY i then 5 else if 16≤gridY i then 4 else if 8≤gridY i then 3 else if 4≤gridY i then 2 else if 2≤gridY i then 1 else 0
def gridZ (i : ℕ) := gridY i/(2:ℚ)^gridPow i
def gridLog (i : ℕ) : ℚ := 69/100*gridPow i+1-1/gridZ i

theorem cast_aPoly (x : ℚ) : (aPolyQ x:ℝ)=aPoly (x:ℝ) := by simp [aPolyQ,aPoly]
theorem cast_aErr (x : ℚ) : (aErrQ x:ℝ)=aErr (x:ℝ) := by simp [aErrQ,aErr]
theorem cast_jPoly (T : ℚ) : (jPolyQ T:ℝ)=8*aPoly (T:ℝ)-2*aPoly (2*(T:ℝ))+8*aErr (T:ℝ)+2*aErr (2*(T:ℝ)) := by
  simp [jPolyQ,cast_aPoly,cast_aErr]

theorem exact_grid : ∀ i:Fin 40,1≤gridZ i.val ∧
    jPolyQ (((i.val+1:ℕ):ℚ)/4)≤3*gridLog i.val+5 := by decide +kernel

theorem tail_poly : jPolyQ 10-6*(69/100*3+1-1/(10/8:ℚ))+18/10≤5 := by decide +kernel

theorem log_lower_piece {n : ℕ} {z : ℝ} (hz : 1≤z) :
    (69/100:ℝ)*n+1-1/z≤Real.log ((2:ℝ)^n*z) := by
  have hz0 : 0<z := zero_lt_one.trans_le hz
  rw [Real.log_mul (by positivity) hz0.ne',Real.log_pow]
  have h1 := mul_le_mul_of_nonneg_right (show (69/100:ℝ)≤Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg n)
  have h2 := Real.log_le_sub_one_of_pos (show 0<1/z by positivity)
  rw [one_div,Real.log_inv] at h2
  rw [one_div]
  linarith

theorem grid_log_lower (i : Fin 40) : (gridLog i.val:ℝ)≤Real.log (1+(i.val/4:ℝ)^2) := by
  have hz : 1<(gridZ i.val:ℝ)+1 := by exact_mod_cast (show (1:ℚ)<gridZ i.val+1 from by linarith [(exact_grid i).1])
  have hz' : 1≤(gridZ i.val:ℝ) := by exact_mod_cast (exact_grid i).1
  have h := log_lower_piece (n:=gridPow i.val) hz'
  have hy : (2:ℝ)^gridPow i.val*(gridZ i.val:ℝ)=1+(i.val/4:ℝ)^2 := by
    simp [gridZ,gridY];field_simp;ring
  rw [hy] at h
  simpa [gridLog] using h

theorem J_small {T : ℝ} (hT : 0≤T) (hT' : T≤10) :
    J T≤3*Real.log (1+T^2)+5 := by
  let k:=⌊4*T⌋₊
  let i : Fin 40 := ⟨min k 39,by omega⟩
  have hk : (k:ℝ)≤4*T := Nat.floor_le (by positivity)
  have hk' : 4*T<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have hi1 : (i.val:ℝ)/4≤T := by
    have hi : i.val≤k := min_le_left _ _
    have hh : (i.val:ℝ)≤k := by exact_mod_cast hi
    linarith
  have hi2 : T≤((i.val+1:ℕ):ℝ)/4 := by
    by_cases hh : k≤39
    · have he : i.val=k := min_eq_left hh
      rw [he]
      push_cast
      linarith
    · have he : i.val=39 := min_eq_right (by omega)
      rw [he];norm_num;exact hT'
  have h10 : ((i.val+1:ℕ):ℝ)/4≤10 := by
    have h:=i.isLt
    have hh : ((i.val+1:ℕ):ℝ)≤40 := by exact_mod_cast (show i.val+1≤40 by omega)
    linarith
  have h1 := J_mono hT hi2
  have h2 := J_upper_poly (T:=((i.val+1:ℕ):ℝ)/4) (by positivity) h10
  have h3 : (jPolyQ (((i.val+1:ℕ):ℚ)/4):ℝ)≤3*(gridLog i.val:ℝ)+5 := by exact_mod_cast (exact_grid i).2
  rw [cast_jPoly] at h3
  push_cast at h3
  have h4 := grid_log_lower i
  have hm := Real.log_le_log (show 0<1+(i.val/4:ℝ)^2 by positivity) (add_le_add_left (pow_le_pow_left₀ (by positivity) hi1 2) 1)
  push_cast at h1 h2
  exact (h1.trans (h2.trans h3)).trans (by linarith [h4,hm])
#print axioms J_small
end EHReflect.MaskFourier91
