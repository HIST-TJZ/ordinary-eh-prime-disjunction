import EHReflect.K497TiltGrowth
noncomputable section
namespace EHReflect.Resolution.K497Tilt
open Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff
open ABudget.Interval
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def ex (d : ℕ) := 4*d-3
def tailBound (d n : ℕ) : ℝ := (tailC d:ℝ)/(grid n)^ex d

theorem tailBound_nn (d n : ℕ) : 0≤tailBound d n := by
  unfold tailBound
  apply div_nonneg _ (pow_nonneg (grid_pos _).le _)
  exact (Rat.cast_nonneg (K:=ℝ)).mpr (by unfold tailC; positivity)

theorem ex_step {d : ℕ} (hd : 1≤d) : ex (d+1)=ex d+4 := by unfold ex; omega

theorem tail_step_real {d : ℕ} (hd : 1≤d) (hd' : d<5) :
    a*(7/6)^4*(tailC (d+1):ℝ) ≤ (tailC d:ℝ)*(1-(6/7:ℝ)^ex d) := by
  have hr := tail_step ⟨d-1,by omega⟩
  have h1 : d-1+1=d := by omega
  have h2 : d-1+2=d+1 := by omega
  simp only [h1,h2] at hr
  have hh := (Rat.cast_le (K:=ℝ)).mpr hr
  push_cast at hh
  rw [a_eq]
  exact hh

theorem tail_bound_step {d n : ℕ} (hd : 1≤d) (hd' : d<5) :
    tailBound d n+a*tailBound (d+1) (n+1)*(grid n)^4≤tailBound d (n+1) := by
  have he : grid n=(7/6)*grid (n+1) := by rw [grid_succ];ring
  unfold tailBound
  rw [ex_step hd,he]
  have hp := (grid_pos (n+1)).ne'
  apply (le_div_iff₀ (pow_pos (grid_pos _) _)).mpr
  have hEq : ((tailC d:ℝ)/((7/6:ℝ)*grid (n+1))^ex d +
        a*((tailC (d+1):ℝ)/(grid (n+1))^(ex d+4))*((7/6:ℝ)*grid (n+1))^4)*(grid (n+1))^ex d =
      (tailC d:ℝ)*(6/7:ℝ)^ex d + a*(7/6:ℝ)^4*(tailC (d+1):ℝ) := by
    rw [pow_add,mul_pow,mul_pow]
    field_simp [hp]
    ring
  rw [hEq]
  linarith only [tail_step_real hd hd']

theorem good_tail (n : ℕ) (hn : 60≤n) :
    ∀ d, 1≤d → d≤5 → Good d n (tailBound d n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    intro d hd hd'
    apply (good_finite 60 le_rfl d hd').mono
    have hr := tail_base ⟨d-1,by omega⟩
    have he : d-1+1=d := by omega
    simp only [he] at hr
    have hh := (Rat.cast_le (K:=ℝ)).mpr hr
    push_cast at hh
    unfold tailBound
    rw [← grid_eq] at hh
    exact (le_div_iff₀ (pow_pos (grid_pos 60) _)).mpr hh
  | succ k ih =>
    have h5 : Good 5 (60+(k+1)) (tailBound 5 (60+(k+1))) := by
      apply (good_rough le_rfl).mono
      unfold tailBound
      have hh := (Rat.cast_le (K:=ℝ)).mpr tail_last
      push_cast at hh
      refine (div_le_div_of_nonneg_right hh (pow_nonneg (by norm_num : (0:ℝ)≤6/7) _)).trans ?_
      norm_num [ex]
      unfold grid
      rw [← pow_mul]
      apply div_le_div_of_nonneg_left (by exact_mod_cast (show 0≤tailC 5 by unfold tailC; positivity)) (pow_pos (by norm_num : (0:ℝ)<6/7) _)
      exact pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤6/7) (by norm_num) (by have := e_le (60+(k+1));omega)
    have hstep (d : ℕ) (hd : 1≤d) (hd' : d<5) (hnext : Good (d+1) (60+k+1) (tailBound (d+1) (60+k+1))) :
        Good d (60+k+1) (tailBound d (60+k+1)) :=
      (good_step hd' (tailBound_nn _ _) (ih (by omega) d hd hd'.le) hnext).mono (tail_bound_step hd hd')
    have h4 := hstep 4 (by decide) (by decide) h5
    have h3 := hstep 3 (by decide) (by decide) h4
    have h2 := hstep 2 (by decide) (by decide) h3
    have h1 := hstep 1 (by decide) (by decide) h2
    intro d hd hd'
    interval_cases d <;> assumption

def headK : ℝ := a*(7/6)^4*(tailC 1:ℝ)
def headBound (n : ℕ) : ℝ := (costTable 60 0:ℝ)+headK*((grid 61 )^3-(grid (n+1) )^3)/(1-(6/7:ℝ )^3)

theorem head_bound_step (n : ℕ) :
    headBound n+a*tailBound 1 (n+1)*(grid n)^4 = headBound (n+1) := by
  unfold headBound headK tailBound
  have he : grid n=(7/6)*grid (n+1) := by rw [grid_succ];ring
  have hf := (grid_pos (n+1)).ne'
  rw [he,grid_succ (n+1)]
  norm_num [ex]
  field_simp [hf]
  ring

theorem good_head_tail (n : ℕ) (hn : 60≤n) : Good 0 n (headBound n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    have he : headBound 60 = (costTable 60 0:ℝ) := by unfold headBound; ring
    simpa [he] using good_finite 60 le_rfl 0 (by decide)
  | succ k ih =>
    exact (good_step (d:=0) (by decide) (tailBound_nn _ _) (ih (by omega))
      (good_tail (60+k+1) (by omega) 1 le_rfl (by decide))).mono (le_of_eq (head_bound_step _))

theorem head_bound (n : ℕ) : headBound n≤2^68/5000 := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr tail_head
  push_cast at hh
  unfold headBound headK
  have hC : 0≤(tailC 1:ℝ) := (Rat.cast_nonneg (K:=ℝ)).mpr (by unfold tailC; positivity)
  have he : 0≤a*(7/6)^4*(tailC 1:ℝ)*(grid (n+1) )^3/(1-(6/7:ℝ )^3) := by exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg a_nn (by norm_num)) hC) (pow_nonneg (grid_pos _).le _)) (by norm_num)
  rw [grid_eq,grid_eq,a_eq] at *
  have hEq : (costTable 60 0:ℝ)+a*(7/6)^4*(tailC 1:ℝ)*((halfGrid 61:ℝ )^3-(halfGrid (n+1):ℝ )^3)/(1-(6/7:ℝ )^3) =
      (costTable 60 0:ℝ)+a*(7/6)^4*(tailC 1:ℝ)*(halfGrid 61:ℝ )^3/(1-(6/7:ℝ )^3) - a*(7/6)^4*(tailC 1:ℝ)*(halfGrid (n+1):ℝ )^3/(1-(6/7:ℝ )^3) := by ring
  rw [a_eq] at hEq
  rw [hEq]
  linarith only [hh,he]

theorem good_all (n : ℕ) : Good 0 n (2^68/5000) := by
  by_cases hn : n≤60
  · apply (good_finite n hn 0 (by decide)).mono
    have hh := (Rat.cast_le (K:=ℝ)).mpr (table_head ⟨n,by omega⟩)
    push_cast at hh
    exact hh
  · exact (good_head_tail n (by omega)).mono (head_bound n)

#print axioms good_all
end EHReflect.Resolution.K497Tilt
