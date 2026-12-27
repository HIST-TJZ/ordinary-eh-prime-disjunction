import EHReflect.YoungConclusion

/-! At each fixed physical width the high derivative norm only sets the starting point of the estimate. -/
noncomputable section
namespace EHReflect.Resolution.ShortShift
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit Leibniz

def curvature (j : ℕ) :=
  productPrice 2 (powerPrice 2 2 j) (quotCap 2*4^2)

theorem reverse_low (j : ℕ) : SmoothCost 2 (curvature j) (reversePower j) := by
  have hf : Jet (Icc 0 1) 2 2 (fun x => 2*x) := by
    have h := Jet.affine (c:=0) (Icc 0 1) 2 (by norm_num : |(2:ℝ)| ≤ 2)
      (fun x hx => by rw [add_zero,abs_of_nonneg (mul_nonneg (by norm_num) hx.1)]; linarith [hx.2])
    simpa only [add_zero] using h
  have hg : Jet (Icc 0 1) 2 (quotCap 2*4^2) (fun x => clipTail (2*x)) := by
    have h := (precise 2 (by decide)).affine_global (by norm_num : (1:ℝ) ≤ 4)
      (by norm_num : |(-4:ℝ)| ≤ 4) 3 (Icc 0 1)
    rw [show (fun x => clipTail (2*x)) = (fun x => Real.smoothTransition (-4*x+3))
      from funext fun x => congrArg Real.smoothTransition (by ring : 3-2*(2*x) = -4*x+3)]
    exact h
  exact ((hf.pow j).mul hg).smooth (fun x hx => reverse_zero j x (by linarith))


def scale : ℝ := 2^26
def shieldRate : ℝ := 101/50
def leadingRate (D : ℝ) :=
  (scale⁻¹*(3*SizedLimit.cap D) + scale*(4*shieldRate))*shieldRate

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem lead_nn (D : ℝ) : 0 ≤ leadingRate D := by
  have := scale_pos
  unfold leadingRate SizedLimit.cap shieldRate
  positivity

def fraction (B : ℝ) := 1/(1+envelopeRate B shieldCost)
def totalRate (D B : ℝ) := leadingRate D + fraction B * envelopeRate B shieldCost
def amount : ℝ := 2^33

theorem part_pos (B : ℝ) : 0 < fraction B := by
  have := envelopeRate_nn shieldBound B
  unfold fraction
  positivity

theorem part_paid (B : ℝ) : fraction B * envelopeRate B shieldCost ≤ 1 := by
  have h := envelopeRate_nn shieldBound B
  rw [fraction,one_div,inv_mul_le_iff₀ (by linarith : 0 < 1 + envelopeRate B shieldCost)]
  linarith

theorem paid (j : ℕ) (hj : j = 2 ∨ j = 3) (B : ℝ) :
    2*totalRate (curvature j) B ≤ amount := by
  have h : 2*(leadingRate (curvature j)+1) ≤ amount := by
    rcases hj with rfl|rfl <;>
      norm_num [leadingRate,curvature,amount,shieldRate,scale,SizedLimit.cap,
        quotCap,productPrice,powerPrice]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left (part_paid B) _)
    (by norm_num : (0:ℝ) ≤ 2)).trans h

#print axioms reverse_low
#print axioms scale_pos
#print axioms lead_nn
#print axioms part_pos
#print axioms part_paid
#print axioms paid

end EHReflect.Resolution.ShortShift
