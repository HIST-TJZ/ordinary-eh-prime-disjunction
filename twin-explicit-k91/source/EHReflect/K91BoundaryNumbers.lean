import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
def rhoX91 : ℝ := 1/2^15
def rhoY91 : ℝ := 1/2^35
def boundWidthX91 (r : ℕ) : ℝ := if r=2 then 267/1625 else 511/13000
def boundWidthY91 (r : ℕ) : ℝ := if r=2 then 20074677136629/111669149696000 else 6116033424629/111669149696000
def boundGamma91 (r : ℕ) : ℝ := if r=2 then 4/3 else 1578/100
def boundT91 (r : ℕ) : ℝ := ((r:ℝ)-1)/r

theorem boundaryPriceX91 (r : ℕ) (hr : r=2∨r=4) {rateVal : ℝ} (hRate : rateVal≤133417/1000) :
    boundGamma91 r * (((r-1:ℕ):ℝ)*rhoX91*(boundT91 r)^(r-2)/((r-1).factorial:ℝ)*
      ((101/100)/boundWidthX91 r*rateVal)+1/10^7)
      ≤ (if r=2 then 335/10000 else 46435/100000) := by
  rcases hr with rfl|rfl
  · have H := mul_le_mul_of_nonneg_left hRate (show (0:ℝ)≤4/3*(1/2^15)*((101/100)/(267/1625)) by norm_num)
    norm_num [boundGamma91,rhoX91,boundT91,boundWidthX91]
    linarith only [H]
  · have H := mul_le_mul_of_nonneg_left hRate (show (0:ℝ)≤(1578/100)*3*(1/2^15)*(3/4)^2/6*((101/100)/(511/13000)) by norm_num)
    norm_num [boundGamma91,rhoX91,boundT91,boundWidthX91]
    linarith only [H]

theorem boundaryPriceY91 (r : ℕ) (hr : r=2∨r=4) :
    boundGamma91 r * ((boundT91 r)^(r-1)/((r-1).factorial:ℝ)*
      ((101/100)/boundWidthY91 r*((142000/(2*(374959/1000))+(101/100)*(374959/1000)/2)*(2*Real.sqrt rhoY91)))+1/10^7)
      ≤ (if r=2 then 154/10000 else 8364/100000) := by
  have h : Real.sqrt rhoY91≤5394800/10^12 := Real.sqrt_le_iff.mpr (by norm_num [rhoY91])
  rcases hr with rfl|rfl <;> norm_num [boundGamma91,boundT91,boundWidthY91] <;> linarith only [h]

#print axioms boundaryPriceX91
#print axioms boundaryPriceY91
end EHReflect.Arithmetic.Frozen91
