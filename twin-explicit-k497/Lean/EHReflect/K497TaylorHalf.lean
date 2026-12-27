import EHReflect.K497ProfileTower
import EHReflect.RadiusCorrectionTriangle
noncomputable section
namespace EHReflect.Resolution.K497
open Grid Leibniz Set MeasureTheory
set_option maxHeartbeats 2000000

theorem derivTower {F : ℝ→ℝ} (hF : HasTower F) : HasTower (deriv F) := by
  intro n x
  rw [Dnext,Dnext]
  exact hF (n+1) x

theorem towerCont {F : ℝ→ℝ} (hF : HasTower F) (n : ℕ) : Continuous (D n F) :=
  continuous_iff_continuousAt.mpr (fun x=>(hF n x).continuousAt)

theorem taylor_half {F : ℝ→ℝ} (hF : HasTower F) {B x y : ℝ}
    (hB : ∀ z∈Icc (0:ℝ) 1, |D 2 F z|≤B)
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    |F y-(F x+deriv F x*(y-x))|≤B/2*(y-x)^2 := by
  have hg (z : ℝ) (hz : z∈Icc (0:ℝ) 1) :
      |deriv F z-deriv F x|≤B*|z-x| := lipschitz (hF 1) hB hx hz
  let E := fun z=>F z-(F x+deriv F x*(z-x))
  have hDE (z : ℝ) : HasDerivAt E (deriv F z-deriv F x) z := by
    unfold E
    simpa only [one_mul,mul_one] using ((hF 0 z).sub
      ((((hasDerivAt_id' z).sub_const x).const_mul (deriv F x)).const_add (F x)))
  have hPE (s : ℝ) (z : ℝ) :
      HasDerivAt (fun t=>B/2*(t-x)^2+s*E t)
        (B*(z-x)+s*(deriv F z-deriv F x)) z := by
    convert ((((hasDerivAt_id' z).sub_const x).pow 2).const_mul (B/2)).add ((hDE z).const_mul s) using 1
    ring
  have hex (s : ℝ) (hs : s=1∨s= -1) : 0≤B/2*(y-x)^2+s*E y := by
    let P := fun z=>B/2*(z-x)^2+s*E z
    have h0 : P x=0 := by simp [P,E]
    have hP : Continuous P := continuous_iff_continuousAt.mpr fun z=>(hPE s z).continuousAt
    rcases le_total x y with hxy|hyx
    · have hm : MonotoneOn P (Icc x y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hP.continuousOn
          (fun z _=>(hPE s z).differentiableAt.differentiableWithinAt)
        intro z hz
        have hz' := interior_subset hz
        have h := abs_le.mp (hg z ⟨hx.1.trans hz'.1,hz'.2.trans hy.2⟩)
        rw [abs_of_nonneg (sub_nonneg.mpr hz'.1)] at h
        rw [(hPE s z).deriv]
        rcases hs with rfl|rfl <;> linarith only [h.1,h.2]
      exact h0.symm.le.trans (hm ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy)
    · have hm : AntitoneOn P (Icc y x) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hP.continuousOn
          (fun z _=>(hPE s z).differentiableAt.differentiableWithinAt)
        intro z hz
        have hz' := interior_subset hz
        have h := abs_le.mp (hg z ⟨hy.1.trans hz'.1,hz'.2.trans hx.2⟩)
        rw [abs_of_nonpos (sub_nonpos.mpr hz'.2)] at h
        rw [(hPE s z).deriv]
        rcases hs with rfl|rfl <;> linarith only [h.1,h.2]
      exact h0.symm.le.trans (hm ⟨le_rfl,hyx⟩ ⟨hyx,le_rfl⟩ hyx)
  exact abs_le.mpr ⟨by linarith only [hex 1 (Or.inl rfl)],by linarith only [hex (-1) (Or.inr rfl)]⟩
#print axioms taylor_half
end EHReflect.Resolution.K497
