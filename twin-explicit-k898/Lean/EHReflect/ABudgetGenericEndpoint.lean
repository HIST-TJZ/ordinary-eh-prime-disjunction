import EHReflect.ABudgetExactEndpoint
noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology MeasureTheory Set Path Moments Margin

theorem exactEndpointGeneral {b d C : ℝ} {n k : ℕ} {f : Parts → ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1/256)
    (hn : 1 ≤ 2^n*b) (hk : d ≤ 2^k*b)
    (hf : AllTests f) (hs : SymmetricTest f) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (h₂ : Almost (fun t => |error (error f) t| ≤ C*b)) :
    |(∫ x in d..2*d,error f [x,1-x]-error f [1-x,x])/switchWindow d| ≤
      (8+8*(k:ℝ))*(2+8*(n:ℝ))*(256/253)*C*(b/d) := by
  have h₀ := Balanced.initial hf hs hb hC he h₂ hn
  have hu := local_window h₀ hf.error_all (error_tail hs) hb hb1 hC hd.le
    (by linarith only [hd1]) hk
  have hh : (8+8*(k:ℝ))*Balanced.cap C b (n+n) =
      (8+8*(k:ℝ))*(2+8*(n:ℝ))*C*b := by
    unfold Balanced.cap
    push_cast
    ring
  rw [hh] at hu
  have hJ := (switchWindow_bounds hd (by linarith only [hd1])).1
  have hJlower : (253/256:ℝ)*d ≤ switchWindow d := by
    unfold switchWindow
    nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  rw [abs_div,abs_of_pos hJ,div_le_iff₀ hJ]
  refine hu.trans ?_
  have hnn : 0 ≤ (8+8*(k:ℝ))*(2+8*(n:ℝ))*(256/253)*C*(b/d) := by positivity
  calc
    _ = ((8+8*(k:ℝ))*(2+8*(n:ℝ))*(256/253)*C*(b/d))*((253/256:ℝ)*d) := by
      field_simp [hd.ne'];
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hJlower hnn

#print axioms exactEndpointGeneral
end EHReflect.Resolution.ABudget
