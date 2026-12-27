import EHReflect.ABudgetHeteroGrowth
noncomputable section
namespace EHReflect.Resolution.Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff
open ABudget.Interval
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def ex (d : ℕ) := 4*d-2
def tailBound (d n : ℕ) : ℝ := (tailC d:ℝ)/(grid n)^ex d

theorem tailBound_nn (d n : ℕ) : 0≤tailBound d n := by
  unfold tailBound
  apply div_nonneg _ (pow_nonneg (grid_pos _).le _)
  exact (Rat.cast_nonneg (K:=ℝ)).mpr (by unfold tailC; positivity)

theorem ex_step {d : ℕ} (hd : 1≤d) : ex (d+1)=ex d+4 := by unfold ex; omega

theorem tail_step_real {d : ℕ} (hd : 1≤d) (hd' : d<5) :
    (9/8:ℝ)*(7/6)^4*(tailC (d+1):ℝ) ≤ (tailC d:ℝ)*(1-(6/7:ℝ)^ex d) := by
  have hr := tail_step ⟨d-1,by omega⟩
  have h1 : d-1+1=d := by omega
  have h2 : d-1+2=d+1 := by omega
  simp only [h1,h2] at hr
  have hh := (Rat.cast_le (K:=ℝ)).mpr hr
  push_cast at hh
  exact hh

theorem tail_bound_step {d n : ℕ} (hd : 1≤d) (hd' : d<5) :
    tailBound d n+(9/8)*tailBound (d+1) (n+1)*(grid n)^4≤tailBound d (n+1) := by
  have he : grid n=(7/6)*grid (n+1) := by rw [grid_succ];ring
  unfold tailBound
  rw [ex_step hd,he]
  have hp := (grid_pos (n+1)).ne'
  apply (le_div_iff₀ (pow_pos (grid_pos _) _)).mpr
  have hEq : ((tailC d:ℝ)/((7/6:ℝ)*grid (n+1))^ex d +
        (9/8)*((tailC (d+1):ℝ)/(grid (n+1))^(ex d+4))*((7/6:ℝ)*grid (n+1))^4)*(grid (n+1))^ex d =
      (tailC d:ℝ)*(6/7:ℝ)^ex d + (9/8)*(7/6:ℝ)^4*(tailC (d+1):ℝ) := by
    rw [pow_add,mul_pow,mul_pow]
    field_simp [hp]
    ring
  rw [hEq]
  linarith only [tail_step_real hd hd']

theorem good_tail {f : ℝ} (hf : 0<f) (hf8 : f≤1/8) (n : ℕ) (hn : 60≤n) :
    ∀ d, 1≤d → d≤5 → Good f d n (tailBound d n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    intro d hd hd'
    apply (good_finite hf hf8 60 le_rfl d hd').mono
    have hr := tail_base ⟨d-1,by omega⟩
    have he : d-1+1=d := by omega
    simp only [he] at hr
    have hh := (Rat.cast_le (K:=ℝ)).mpr hr
    push_cast at hh
    unfold tailBound grid
    exact (le_div_iff₀ (pow_pos (grid_pos 60) _)).mpr hh
  | succ k ih =>
    have h5 : Good f 5 (60+(k+1)) (tailBound 5 (60+(k+1))) := by
      apply (good_rough hf hf8 le_rfl).mono
      unfold tailBound
      have hh := (Rat.cast_le (K:=ℝ)).mpr tail_last
      push_cast at hh
      exact div_le_div_of_nonneg_right hh (pow_nonneg (grid_pos _).le _)
    have hstep (d : ℕ) (hd : 1≤d) (hd' : d<5) (hnext : Good f (d+1) (60+k+1) (tailBound (d+1) (60+k+1))) :
        Good f d (60+k+1) (tailBound d (60+k+1)) :=
      (good_step hf hf8 hd' (tailBound_nn _ _) (ih (by omega) d hd hd'.le) hnext).mono (tail_bound_step hd hd')
    have h4 := hstep 4 (by decide) (by decide) h5
    have h3 := hstep 3 (by decide) (by decide) h4
    have h2 := hstep 2 (by decide) (by decide) h3
    have h1 := hstep 1 (by decide) (by decide) h2
    intro d hd hd'
    interval_cases d <;> assumption

def headK : ℝ := (9/8)*(7/6)^4*(tailC 1:ℝ)
def headBound (n : ℕ) : ℝ := (costTable 60 0:ℝ)+headK*((grid 61)^2-(grid (n+1))^2)/(1-(6/7:ℝ)^2)

theorem head_bound_step (n : ℕ) :
    headBound n+(9/8)*tailBound 1 (n+1)*(grid n)^4 = headBound (n+1) := by
  unfold headBound headK tailBound
  have he : grid n=(7/6)*grid (n+1) := by rw [grid_succ];ring
  have hf := (grid_pos (n+1)).ne'
  rw [he,grid_succ (n+1)]
  norm_num [ex]
  field_simp [hf]
  ring

theorem good_head_tail {f : ℝ} (hf : 0<f) (hf8 : f≤1/8) (n : ℕ) (hn : 60≤n) : Good f 0 n (headBound n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    have he : headBound 60 = (costTable 60 0:ℝ) := by unfold headBound; ring
    simpa [he] using good_finite hf hf8 60 le_rfl 0 (by decide)
  | succ k ih =>
    exact (good_step hf hf8 (d:=0) (by decide) (tailBound_nn _ _) (ih (by omega))
      (good_tail hf hf8 (60+k+1) (by omega) 1 le_rfl (by decide))).mono (le_of_eq (head_bound_step _))

theorem head_bound (n : ℕ) : headBound n≤2^82 := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr tail_head
  push_cast at hh
  unfold headBound headK
  have hC : 0≤(tailC 1:ℝ) := (Rat.cast_nonneg (K:=ℝ)).mpr (by unfold tailC; positivity)
  have he : 0≤(9/8:ℝ)*(7/6)^4*(tailC 1:ℝ)*(grid (n+1))^2/(1-(6/7:ℝ)^2) := by positivity
  unfold grid at *
  have hEq : (costTable 60 0:ℝ)+9/8*(7/6)^4*(tailC 1:ℝ)*((halfGrid 61:ℝ)^2-(halfGrid (n+1):ℝ)^2)/(1-(6/7:ℝ)^2) =
      (costTable 60 0:ℝ)+9/8*(7/6)^4*(tailC 1:ℝ)*(halfGrid 61:ℝ)^2/(1-(6/7:ℝ)^2) - 9/8*(7/6)^4*(tailC 1:ℝ)*(halfGrid (n+1):ℝ)^2/(1-(6/7:ℝ)^2) := by ring
  rw [hEq]
  linarith only [hh,he]

theorem good_all {f : ℝ} (hf : 0<f) (hf8 : f≤1/8) (n : ℕ) : Good f 0 n (2^82) := by
  by_cases hn : n≤60
  · apply (good_finite hf hf8 n hn 0 (by decide)).mono
    have hh := (Rat.cast_le (K:=ℝ)).mpr (table_head ⟨n,by omega⟩)
    push_cast at hh
    exact hh
  · exact (good_head_tail hf hf8 n (by omega)).mono (head_bound n)

#print axioms good_all
end EHReflect.Resolution.Support
