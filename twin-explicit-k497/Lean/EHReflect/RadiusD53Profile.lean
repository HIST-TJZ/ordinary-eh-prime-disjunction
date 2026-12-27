import EHReflect.RadiusFastProfile
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Set Grid Four Mirror Moments
open scoped ContDiff
def fastD53 : ℕ := 2^53
def rightA53 : ℕ := 13*2^48
def rightB53 : ℕ := 15*2^48
def leftA53 : ℕ := 61*2^46
def leftB53 : ℕ := 63*2^46
def leftC53 : ℕ := 65*2^46
def leftE53 : ℕ := 67*2^46

theorem right_support53 (i j : ℕ) (hj : j ∈ range (fastD53-i))
    (h : j ∉ activeBand fastD53 i rightA53 rightB53) :
    (fastD53:ℝ)*step (step (sample fastD53 (approximant 0)) i) 1 j = 0 := by
  have hh : ¬(j≤rightB53 ∧ rightA53≤j+i+1) := fun he => h (mem_filter.mpr ⟨hj,he⟩)
  have hd : 0 < fastD53 := by decide
  by_cases hB : j≤rightB53
  · have hA : j+i+1<rightA53 := by omega
    apply sampled_affine_pair hd (a:=-1) (b:=1/2)
    intro x hx
    have h₁ : x ≤ (rightA53:ℝ)/fastD53 := hx.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hA.le) (by positivity))
    have h₂ : (rightA53:ℝ)/fastD53=1/2-3*width 0/2 := by norm_num [rightA53,fastD53,width,dy]
    rw [h₂] at h₁
    rw [approx_piece_linear h₁]
    ring
  · have hB' : rightB53≤j := by omega
    apply sampled_affine_pair hd (a:=0) (b:=0)
    intro x hx
    have h₁ : (rightB53:ℝ)/fastD53≤x :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hB') (by positivity)).trans hx.1
    have h₂ : (rightB53:ℝ)/fastD53=1/2-width 0/2 := by norm_num [rightB53,fastD53,width,dy]
    rw [h₂] at h₁
    simp [approx_piece_zero h₁]

theorem left_support53 (i j : ℕ) (hj : j ∈ range (fastD53-i))
    (h : j ∉ (activeBand fastD53 i leftA53 leftB53 ∪ activeBand fastD53 i leftC53 leftE53)) :
    (fastD53:ℝ)*step (step (sample fastD53 (sym 2)) i) 1 j = 0 := by
  have h1 : ¬(j≤leftB53 ∧ leftA53≤j+i+1) := fun he => h (mem_union_left _ (mem_filter.mpr ⟨hj,he⟩))
  have h2 : ¬(j≤leftE53 ∧ leftC53≤j+i+1) := fun he => h (mem_union_right _ (mem_filter.mpr ⟨hj,he⟩))
  have hd : 0 < fastD53 := by decide
  by_cases hB : j≤leftB53
  · have hA : j+i+1<leftA53 := by omega
    apply sampled_affine_pair hd (a:=-1) (b:=1/2)
    intro x hx
    have h₁ : x ≤ (leftA53:ℝ)/fastD53 := hx.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hA.le) (by positivity))
    have h₂ : (leftA53:ℝ)/fastD53=1/2-3*width 2/2 := by norm_num [leftA53,fastD53,width,dy]
    rw [h₂] at h₁
    rw [sym_piece_left h₁]
    ring
  by_cases hE : j≤leftE53
  · have hC : j+i+1<leftC53 := by omega
    have hB' : leftB53≤j := by omega
    apply sampled_affine_pair hd (a:=-1/2) (b:=1/4)
    intro x hx
    have h₁ : (leftB53:ℝ)/fastD53≤x :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hB') (by positivity)).trans hx.1
    have h₂ : x≤(leftC53:ℝ)/fastD53 := hx.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hC.le) (by positivity))
    rw [show (leftB53:ℝ)/fastD53=1/2-width 2/2 by norm_num [leftB53,fastD53,width,dy]] at h₁
    rw [show (leftC53:ℝ)/fastD53=1/2+width 2/2 by norm_num [leftC53,fastD53,width,dy]] at h₂
    rw [sym_piece_mid h₁ h₂]
    ring
  · have hE' : leftE53≤j := by omega
    apply sampled_affine_pair hd (a:=0) (b:=0)
    intro x hx
    have h₁ : (leftE53:ℝ)/fastD53≤x :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hE') (by positivity)).trans hx.1
    rw [show (leftE53:ℝ)/fastD53=1/2+3*width 2/2 by norm_num [leftE53,fastD53,width,dy]] at h₁
    simp [sym_piece_right h₁]

#print axioms right_support53
#print axioms left_support53
end EHReflect.Resolution.Radius
