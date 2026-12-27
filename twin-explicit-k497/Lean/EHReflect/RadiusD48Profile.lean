import EHReflect.RadiusFastProfile
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Set Grid Four Mirror Moments
open scoped ContDiff
def fastD48 : ℕ := 2^48
def rightA48 : ℕ := 13*2^43
def rightB48 : ℕ := 15*2^43
def leftA48 : ℕ := 61*2^41
def leftB48 : ℕ := 63*2^41
def leftC48 : ℕ := 65*2^41
def leftE48 : ℕ := 67*2^41

theorem right_support48 (i j : ℕ) (hj : j ∈ range (fastD48-i))
    (h : j ∉ activeBand fastD48 i rightA48 rightB48) :
    (fastD48:ℝ)*step (step (sample fastD48 (approximant 0)) i) 1 j = 0 := by
  have hh : ¬(j≤rightB48 ∧ rightA48≤j+i+1) := fun he => h (mem_filter.mpr ⟨hj,he⟩)
  have hd : 0 < fastD48 := by decide
  by_cases hB : j≤rightB48
  · have hA : j+i+1<rightA48 := by omega
    apply sampled_affine_pair hd (a:=-1) (b:=1/2)
    intro x hx
    have h₁ : x ≤ (rightA48:ℝ)/fastD48 := hx.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hA.le) (by positivity))
    have h₂ : (rightA48:ℝ)/fastD48=1/2-3*width 0/2 := by norm_num [rightA48,fastD48,width,dy]
    rw [h₂] at h₁
    rw [approx_piece_linear h₁]
    ring
  · have hB' : rightB48≤j := by omega
    apply sampled_affine_pair hd (a:=0) (b:=0)
    intro x hx
    have h₁ : (rightB48:ℝ)/fastD48≤x :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hB') (by positivity)).trans hx.1
    have h₂ : (rightB48:ℝ)/fastD48=1/2-width 0/2 := by norm_num [rightB48,fastD48,width,dy]
    rw [h₂] at h₁
    simp [approx_piece_zero h₁]

theorem left_support48 (i j : ℕ) (hj : j ∈ range (fastD48-i))
    (h : j ∉ (activeBand fastD48 i leftA48 leftB48 ∪ activeBand fastD48 i leftC48 leftE48)) :
    (fastD48:ℝ)*step (step (sample fastD48 (sym 2)) i) 1 j = 0 := by
  have h1 : ¬(j≤leftB48 ∧ leftA48≤j+i+1) := fun he => h (mem_union_left _ (mem_filter.mpr ⟨hj,he⟩))
  have h2 : ¬(j≤leftE48 ∧ leftC48≤j+i+1) := fun he => h (mem_union_right _ (mem_filter.mpr ⟨hj,he⟩))
  have hd : 0 < fastD48 := by decide
  by_cases hB : j≤leftB48
  · have hA : j+i+1<leftA48 := by omega
    apply sampled_affine_pair hd (a:=-1) (b:=1/2)
    intro x hx
    have h₁ : x ≤ (leftA48:ℝ)/fastD48 := hx.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hA.le) (by positivity))
    have h₂ : (leftA48:ℝ)/fastD48=1/2-3*width 2/2 := by norm_num [leftA48,fastD48,width,dy]
    rw [h₂] at h₁
    rw [sym_piece_left h₁]
    ring
  by_cases hE : j≤leftE48
  · have hC : j+i+1<leftC48 := by omega
    have hB' : leftB48≤j := by omega
    apply sampled_affine_pair hd (a:=-1/2) (b:=1/4)
    intro x hx
    have h₁ : (leftB48:ℝ)/fastD48≤x :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hB') (by positivity)).trans hx.1
    have h₂ : x≤(leftC48:ℝ)/fastD48 := hx.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hC.le) (by positivity))
    rw [show (leftB48:ℝ)/fastD48=1/2-width 2/2 by norm_num [leftB48,fastD48,width,dy]] at h₁
    rw [show (leftC48:ℝ)/fastD48=1/2+width 2/2 by norm_num [leftC48,fastD48,width,dy]] at h₂
    rw [sym_piece_mid h₁ h₂]
    ring
  · have hE' : leftE48≤j := by omega
    apply sampled_affine_pair hd (a:=0) (b:=0)
    intro x hx
    have h₁ : (leftE48:ℝ)/fastD48≤x :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hE') (by positivity)).trans hx.1
    rw [show (leftE48:ℝ)/fastD48=1/2+3*width 2/2 by norm_num [leftE48,fastD48,width,dy]] at h₁
    simp [sym_piece_right h₁]

#print axioms right_support48
#print axioms left_support48
end EHReflect.Resolution.Radius
