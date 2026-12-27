import EHReflect.RadiusFastProfile
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Set Grid Four Mirror Moments
open scoped ContDiff
def fastD45 : ℕ := 2^45
def rightA45 : ℕ := 13*2^40
def rightB45 : ℕ := 15*2^40
def leftA45 : ℕ := 61*2^38
def leftB45 : ℕ := 63*2^38
def leftC45 : ℕ := 65*2^38
def leftE45 : ℕ := 67*2^38

theorem right_support45 (i j : ℕ) (hj : j ∈ range (fastD45-i))
    (h : j ∉ activeBand fastD45 i rightA45 rightB45) :
    (fastD45:ℝ)*step (step (sample fastD45 (approximant 0)) i) 1 j = 0 := by
  have hh : ¬(j≤rightB45 ∧ rightA45≤j+i+1) := fun he => h (mem_filter.mpr ⟨hj,he⟩)
  have hd : 0 < fastD45 := by decide
  by_cases hB : j≤rightB45
  · have hA : j+i+1<rightA45 := by omega
    apply sampled_affine_pair hd (a:=-1) (b:=1/2)
    intro x hx
    have h₁ : x ≤ (rightA45:ℝ)/fastD45 := hx.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hA.le) (by positivity))
    have h₂ : (rightA45:ℝ)/fastD45=1/2-3*width 0/2 := by norm_num [rightA45,fastD45,width,dy]
    rw [h₂] at h₁
    rw [approx_piece_linear h₁]
    ring
  · have hB' : rightB45≤j := by omega
    apply sampled_affine_pair hd (a:=0) (b:=0)
    intro x hx
    have h₁ : (rightB45:ℝ)/fastD45≤x :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hB') (by positivity)).trans hx.1
    have h₂ : (rightB45:ℝ)/fastD45=1/2-width 0/2 := by norm_num [rightB45,fastD45,width,dy]
    rw [h₂] at h₁
    simp [approx_piece_zero h₁]

theorem left_support45 (i j : ℕ) (hj : j ∈ range (fastD45-i))
    (h : j ∉ (activeBand fastD45 i leftA45 leftB45 ∪ activeBand fastD45 i leftC45 leftE45)) :
    (fastD45:ℝ)*step (step (sample fastD45 (sym 2)) i) 1 j = 0 := by
  have h1 : ¬(j≤leftB45 ∧ leftA45≤j+i+1) := fun he => h (mem_union_left _ (mem_filter.mpr ⟨hj,he⟩))
  have h2 : ¬(j≤leftE45 ∧ leftC45≤j+i+1) := fun he => h (mem_union_right _ (mem_filter.mpr ⟨hj,he⟩))
  have hd : 0 < fastD45 := by decide
  by_cases hB : j≤leftB45
  · have hA : j+i+1<leftA45 := by omega
    apply sampled_affine_pair hd (a:=-1) (b:=1/2)
    intro x hx
    have h₁ : x ≤ (leftA45:ℝ)/fastD45 := hx.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hA.le) (by positivity))
    have h₂ : (leftA45:ℝ)/fastD45=1/2-3*width 2/2 := by norm_num [leftA45,fastD45,width,dy]
    rw [h₂] at h₁
    rw [sym_piece_left h₁]
    ring
  by_cases hE : j≤leftE45
  · have hC : j+i+1<leftC45 := by omega
    have hB' : leftB45≤j := by omega
    apply sampled_affine_pair hd (a:=-1/2) (b:=1/4)
    intro x hx
    have h₁ : (leftB45:ℝ)/fastD45≤x :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hB') (by positivity)).trans hx.1
    have h₂ : x≤(leftC45:ℝ)/fastD45 := hx.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hC.le) (by positivity))
    rw [show (leftB45:ℝ)/fastD45=1/2-width 2/2 by norm_num [leftB45,fastD45,width,dy]] at h₁
    rw [show (leftC45:ℝ)/fastD45=1/2+width 2/2 by norm_num [leftC45,fastD45,width,dy]] at h₂
    rw [sym_piece_mid h₁ h₂]
    ring
  · have hE' : leftE45≤j := by omega
    apply sampled_affine_pair hd (a:=0) (b:=0)
    intro x hx
    have h₁ : (leftE45:ℝ)/fastD45≤x :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hE') (by positivity)).trans hx.1
    rw [show (leftE45:ℝ)/fastD45=1/2+3*width 2/2 by norm_num [leftE45,fastD45,width,dy]] at h₁
    simp [sym_piece_right h₁]

#print axioms right_support45
#print axioms left_support45
end EHReflect.Resolution.Radius
