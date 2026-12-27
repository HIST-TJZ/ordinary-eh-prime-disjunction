import EHReflect.K91HybridComponentL2
noncomputable section
namespace EHReflect.Resolution.K91
open MeasureTheory
set_option maxHeartbeats 0
def h20cap (j : ℕ) : ℚ := if j=0 then 259/10^20 else if j=1 then 768/10^18 else if j=2 then 9777/10^16 else 461/10^11
def h40cap (j : ℕ) : ℚ := if j=0 then 304/10^36 else if j=1 then 1884/10^34 else if j=2 then 5254/10^31 else 6626/10^27
def s20 (j : ℕ) : ℚ := (if j=0 then 160934769395 else if j=1 then 2771281292111 else if j=2 then 98878713583865 else 6789698078707183 : ℚ)/10^20
def s40 (j : ℕ) : ℚ := (if j=0 then 1744 else if j=1 then 43406 else if j=2 then 2292161 else 257410179 : ℚ)/10^20
def hBound (j : ℕ) : ℚ := (2*(10203/10000)*s20 j+(10409/10000)*s40 j)^2
def sumH : ℚ := 2*(hBound 0+3*hBound 1+3*hBound 2+hBound 3)
def CH : ℚ := (11/4)^5*(sumH/3)^2
def CH1 : ℚ := (11/4)^5*(sumH*(10/6))^2
def c0Bound : ℚ := 8*(12/5)*CH+8*81*2412*20*(2/10^35)
def c1Bound : ℚ := 8*((5664/5)*CH+16*CH1)

theorem s20_nn (j : ℕ) (hj : j≤3) : 0≤s20 j := by interval_cases j <;> decide +kernel
theorem s40_nn (j : ℕ) (hj : j≤3) : 0≤s40 j := by interval_cases j <;> decide +kernel
theorem s20_sq (j : ℕ) (hj : j≤3) : h20cap j≤(s20 j)^2 := by interval_cases j <;> decide +kernel
theorem s40_sq (j : ℕ) (hj : j≤3) : h40cap j≤(s40 j)^2 := by interval_cases j <;> decide +kernel
theorem sqrt_raw20 (j : ℕ) (hj : j≤3) :
    Real.sqrt (∫ x:ℝ,(rawComp 20 j x)^2)≤(s20 j:ℝ) := by
  have h := rawComp_L2_20 j hj
  have he : (∫ x:ℝ,(rawComp 20 j x)^2)≤(h20cap j:ℝ) := by
    interval_cases j <;> norm_num [h20cap] at h ⊢ <;> exact h
  have hs : (h20cap j:ℝ)≤(s20 j:ℝ)^2 := by exact_mod_cast s20_sq j hj
  exact (Real.sqrt_le_iff.mpr ⟨by exact_mod_cast s20_nn j hj,he.trans hs⟩)
theorem sqrt_raw40 (j : ℕ) (hj : j≤3) :
    Real.sqrt (∫ x:ℝ,(rawComp 40 j x)^2)≤(s40 j:ℝ) := by
  have h := rawComp_L2_40 j hj
  have he : (∫ x:ℝ,(rawComp 40 j x)^2)≤(h40cap j:ℝ) := by
    interval_cases j <;> norm_num [h40cap] at h ⊢ <;> exact h
  have hs : (h40cap j:ℝ)≤(s40 j:ℝ)^2 := by exact_mod_cast s40_sq j hj
  exact (Real.sqrt_le_iff.mpr ⟨by exact_mod_cast s40_nn j hj,he.trans hs⟩)

theorem exp20eps : Real.exp (20/1024:ℝ)≤10203/10000 := by
  have h := (exp_bounds2 (x:=1/50) (by norm_num) (by norm_num)).2
  have hh : ((expSum (1/50) 200+expTail2 (1/50):ℚ):ℝ)≤10203/10000 := by
    have he : expSum (1/50) 200+expTail2 (1/50)≤10203/10000 := by decide +kernel
    have hh := (Rat.cast_le (K:=ℝ)).mpr he; push_cast at hh ⊢; exact hh
  exact (Real.exp_le_exp.mpr (by norm_num)).trans (h.trans hh)
theorem exp40eps : Real.exp (40/1024:ℝ)≤10409/10000 := by
  have h := (exp_bounds2 (x:=1/25) (by norm_num) (by norm_num)).2
  have hh : ((expSum (1/25) 200+expTail2 (1/25):ℚ):ℝ)≤10409/10000 := by
    have he : expSum (1/25) 200+expTail2 (1/25)≤10409/10000 := by decide +kernel
    have hh := (Rat.cast_le (K:=ℝ)).mpr he; push_cast at hh ⊢; exact hh
  exact (Real.exp_le_exp.mpr (by norm_num)).trans (h.trans hh)
theorem expNeg80_real : Real.exp (-80:ℝ)≤2/10^35 := by
  have h := (eneg_bounds2 (x:=80) (by norm_num) (by norm_num)).2
  have hh : (enegHi 80:ℝ)≤2/10^35 := by have hh := (Rat.cast_le (K:=ℝ)).mpr expNeg80; push_cast at hh ⊢; exact hh
  exact h.trans hh

theorem hBound_real (j : ℕ) (hj : j≤3) (Z : ℝ) (hZ : 0≤Z)
    (h : Real.sqrt Z≤2*Real.exp (20/1024)*Real.sqrt (∫ x:ℝ,(rawComp 20 j x)^2)+
      Real.exp (40/1024)*Real.sqrt (∫ x:ℝ,(rawComp 40 j x)^2)) :
    Z≤(hBound j:ℝ) := by
  have h20 := sqrt_raw20 j hj
  have h40 := sqrt_raw40 j hj
  have hn20 : 0≤(s20 j:ℝ) := by exact_mod_cast s20_nn j hj
  have hn40 : 0≤(s40 j:ℝ) := by exact_mod_cast s40_nn j hj
  have hh : Real.sqrt Z≤2*(10203/10000)*(s20 j:ℝ)+(10409/10000)*(s40 j:ℝ) := h.trans (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left exp20eps (by norm_num)) h20 (Real.sqrt_nonneg _) (by norm_num))
    (mul_le_mul exp40eps h40 (Real.sqrt_nonneg _) (by norm_num)))
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  rw [Real.sq_sqrt hZ] at hp
  unfold hBound
  push_cast
  exact hp

theorem c0_cap : c0Bound≤5/10^13 := by decide +kernel
theorem c1_cap : c1Bound≤32/10^11 := by decide +kernel
theorem E1_cap : ((258198889747161125679:ℚ)/10^20+5655076649864/10^20)^2≤67/10 := by decide +kernel
theorem E2_cap : ((7302967433402214846093:ℚ)/10^20+201771905325146/10^20)^2≤5334 := by decide +kernel
theorem sqrtG1 : Real.sqrt ((20:ℝ)/3)≤258198889747161125679/10^20 := by
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
theorem sqrtG2 : Real.sqrt ((2:ℝ)/3*20^3)≤7302967433402214846093/10^20 := by
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
theorem sqrtH1 : Real.sqrt (hBound 1:ℝ)≤5655076649864/10^20 := by
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num [hBound,s20,s40]⟩
theorem sqrtH2 : Real.sqrt (hBound 2:ℝ)≤201771905325146/10^20 := by
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num [hBound,s20,s40]⟩

#print axioms hBound_real
#print axioms c0_cap
#print axioms c1_cap
end EHReflect.Resolution.K91
