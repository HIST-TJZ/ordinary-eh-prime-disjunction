import EHReflect.GridPay

/-! One count-vector test is paid by a positive moment and two geometric tensors, with the degree visible. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution.Geo Limit MeasureTheory Filter Set

variable {D M n N : ℕ} {w : Word} {c : Parts → ℝ} {B : ℝ}

def cost (n M D : ℕ) := (D+(n+1)+(n+1))+(n+1)*M+(n+1)*M

theorem mono_compare (hc : AllTests c)
    (hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ N → integralMom c w ≤ B)
    (hn : cost n M D ≤ N) (hw : w ∈ counts (n+1) D) :
    (∫ t, mon w t*probe M t*c t ∂simplex n 1) ≤ B*(∫ t, mon w t*probe M t ∂simplex n 1) := by
  obtain ⟨hl,hs⟩ := mem.mp hw
  have h₀ := (oneDom hm).down hn
  have h₁ := h₀.byTensor (M:=M) hc
  have h₂ := h₁.byTensor (M:=M) hc
  have hg : grade (higher w) ≤ D+(n+1)+(n+1) := by
    rw [grade,higher_len,higher_sum,grade]
    omega
  have hh := h₂.bound (higher w) ((higher_len _).trans hl) (higher_pos _) hg
  let C := ((higher w).prod:ℝ)
  have he : ∀ᵐ t ∂simplex n 1, mon w t*probe M t =
      C*(mon (higher w) t*(tensor M t*(tensor M t*1))) := by
    filter_upwards [simplex_ae n 1] with t ht
    rw [probe,← mul_assoc,raise_prod w _ (ht.1.trans hl.symm)]
    unfold C
    ring
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (higher_prod w).le).trans_eq ?_)
  · rw [← integral_const_mul]
    exact (integral_congr_ae (he.mono fun t ht => by rw [ht,mul_assoc C])).le
  · rw [mul_left_comm _ B,← integral_const_mul]
    exact congrArg (fun x => B*x) (integral_congr_ae he).symm

theorem atom_compare (hc : AllTests c)
    (hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ N → integralMom c w ≤ B)
    (hn : cost n M D ≤ N) (hw : w ∈ counts (n+1) D)
    (hD : 0 < D) (hB : 0 ≤ B) (F : ℕ → ℝ) :
    (∫ t, (D.factorial*(fd w F)^2)*(mon w t*probe M t*c t) ∂simplex n 1) ≤
        B*(D*sq F w) := by
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mono_compare hc hm hn hw) (by positivity)).trans ?_
  rw [mul_left_comm _ B]
  exact mul_le_mul_of_nonneg_left (pay M hD F hw) hB

#print axioms mono_compare
#print axioms atom_compare
end EHReflect.Grid
