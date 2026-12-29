import EHReflect.FractionMean
import EHReflect.FractionFold

/-! Bilinear averages in the two independent compact parameters. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

def joint (H : ℝ → ℝ → ℝ) := mean (fun r => mean (H r))

variable {H G : ℝ → ℝ → ℝ}

theorem sectionCont (h : Continuous (Function.uncurry H)) (r : ℝ) : Continuous (H r) :=
  h.comp (continuous_const.prodMk continuous_id')

theorem joint_add (hh : Continuous (Function.uncurry H)) (hg : Continuous (Function.uncurry G)) :
    joint (fun r t => H r t+G r t) = joint H + joint G := by
  unfold joint
  have h₁ := mean_param hh
  have h₂ := mean_param hg
  simp_rw [mean_add (sectionCont hh _) (sectionCont hg _)]
  exact mean_add h₁ h₂

theorem joint_mul (a : ℝ) (H : ℝ → ℝ → ℝ) :
    joint (fun r t => a*H r t) = a*joint H := by
  unfold joint
  simp_rw [mean_mul]

theorem joint_fold (n : ℕ) (F : ℕ → ℕ → ℝ → ℝ → ℝ)
    (hF : ∀ i j, Continuous (Function.uncurry (F i j))) :
    joint (fun r t => fold n (fun i j => F i j r t)) =
      fold n (fun i j => joint (F i j)) := by
  have he (r : ℝ) : mean (fun t => fold n (fun i j => F i j r t)) =
      fold n (fun i j => mean (F i j r)) :=
    mean_sum (t:=range (n+1)) (F:=fun i => F i (n-i) r)
      (fun _ _ => sectionCont (hF _ _) r)
  unfold joint
  simp_rw [he]
  exact mean_sum (t:=range (n+1)) (F:=fun i r => mean (F i (n-i) r))
    (fun _ _ => mean_param (hF _ _))

theorem joint_product (f g : ℝ → ℝ) :
    joint (fun r t => f r*g t) = mean f * mean g := by
  unfold joint mean
  simp_rw [mul_left_comm (pdf _) (f _),intervalIntegral.integral_const_mul,
    ← mul_assoc,intervalIntegral.integral_mul_const]

theorem joint_param {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    [LocallyCompactSpace α] {F : α → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : (α × ℝ) × ℝ => F p.1.1 p.1.2 p.2)) :
    Continuous (fun x => joint (F x)) := by
  apply mean_param
  exact mean_param (F:=fun (p : α × ℝ) t => F p.1 p.2 t) hf

theorem joint_le {c : ℝ} (hh : Continuous (Function.uncurry H))
    (h : ∀ r ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, H r t ≤ c) : joint H ≤ c := by
  have aux {f : ℝ → ℝ} (hf : Continuous f) (hu : ∀ r ∈ Icc (0:ℝ) 1, f r ≤ c) :
      mean f ≤ c := by
    conv_rhs => rw [← mean_const c]
    exact intervalIntegral.integral_mono_on zero_le_one ((pdfCont.mul hf).intervalIntegrable _ _)
      ((pdfCont.mul continuous_const).intervalIntegrable _ _)
      (fun r hr => mul_le_mul_of_nonneg_left (hu r hr) (pdfNN r))
  exact aux (mean_param hh) (fun r hr => aux (sectionCont hh r) (h r hr))

#print axioms sectionCont
#print axioms joint_add
#print axioms joint_product
#print axioms joint_fold
#print axioms joint_param
#print axioms joint_le
end EHReflect.Fractional
