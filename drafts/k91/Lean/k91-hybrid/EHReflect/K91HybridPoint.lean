import EHReflect.YoungProduct
import Mathlib.Analysis.SpecialFunctions.Exp
noncomputable section
namespace EHReflect.Resolution.K91Hybrid
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments

def ExpP (lam x : ℝ) : ℝ := Real.exp (-lam*x)
def baseG (lam x : ℝ) : ℝ := 2*ExpP lam x-ExpP (2*lam) x

theorem diff_exp (lam x : ℝ) (l : List ℝ) :
    diff l (ExpP lam) x=Real.exp (-lam*x)*(l.map (fun a=>1-Real.exp (-lam*a))).prod := by
  induction l generalizing x with
  | nil => simp [ExpP]
  | cons a l ih =>
    simp only [diff_cons,ih,List.map_cons,List.prod_cons]
    rw [show -lam*(x+a)=(-lam*x)+(-lam*a) by ring,Real.exp_add]
    ring

theorem Q_exp (lam : ℝ) (l : List ℝ) :
    Q (ExpP lam) l=(l.map (fun a=>1-Real.exp (-lam*a))).prod := by
  simp [Q,diff_exp]

theorem exp_prod_order {lam : ℝ} (hlam : 0≤lam) (l : List ℝ)
    (hl : ∀ a∈l, 0≤a) :
    0≤Q (ExpP lam) l ∧ Q (ExpP lam) l≤Q (ExpP (2*lam)) l ∧ Q (ExpP (2*lam)) l≤1 := by
  simp only [Q_exp]
  induction l with
  | nil => norm_num
  | cons a l ih =>
    have ha := hl a (by simp)
    have htail : ∀ x∈l,0≤x := fun x hx=>hl x (by simp [hx])
    obtain ⟨h0,h1,h2⟩ := ih htail
    have hn : 0≤1-Real.exp (-lam*a) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hlam ha]))
    have hle : 1-Real.exp (-lam*a)≤1-Real.exp (-(2*lam)*a) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hlam ha])) _
    have hab : 1-Real.exp (-(2*lam)*a)≤1 := sub_le_self _ (Real.exp_pos _).le
    simp only [List.map_cons,List.prod_cons]
    refine ⟨mul_nonneg hn h0, mul_le_mul hle h1 h0 (hn.trans hle),?_⟩
    have hh : 0≤(l.map (fun a=>1-Real.exp (-(2*lam)*a))).prod := h0.trans h1
    exact (mul_le_mul hab h2 hh zero_le_one).trans_eq (by ring)

theorem Q_G_bound {lam : ℝ} (hlam : 0≤lam) (l : List ℝ) (hl : ∀ a∈l,0≤a) :
    |Q (baseG lam) l|≤1 := by
  obtain ⟨h0,h1,h2⟩ := exp_prod_order hlam l hl
  have h : Q (baseG lam) l=2*Q (ExpP lam) l-Q (ExpP (2*lam)) l := by
    unfold Q baseG
    rw [diff_sub,diff_mul]
  rw [h,abs_le]
  constructor <;> linarith only [h0,h1,h2]

theorem hybrid_point {x g h W : ℝ} (hx : 0≤x) (hg : |g|≤1) (hW : 0<W) :
    6*x*(g+h)^2 ≤ (3/2)*(6*x)+3*(W*(6*x*x)+(2/W)*h^4) := by
  have hg2 : g^2≤1 := by
    have hh := abs_le.mp hg
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh.2) (by linarith only [hh.1] : 0≤1+g)]
  have hy : (g+h)^2≤(3/2:ℝ)+3*h^2 := by
    nlinarith only [sq_nonneg (g-2*h),hg2]
  have hp := Quadratic.product_square (x:=x) (y:=h^2) hW
  have hp' := mul_le_mul_of_nonneg_left hy (show 0≤6*x by positivity)
  have hy' := mul_le_mul_of_nonneg_left hp (show (0:ℝ)≤3 by norm_num)
  nlinarith only [hp',hy']

-- Same row and same selected labels: no separate averages or estimates
-- are multiplied. A fixed rational W is admissible.
theorem hybrid_sum {β : Type*} {R : Row β Pair}
    (hR : R.Pos) {χ P g h : Pair→ℝ} {W : ℝ} (hW : 0<W)
    (hχ : ∀ w,0≤χ w) (hP : ∀ w,0≤P w) (hg : ∀ w,|g w|≤1) :
    R.eval (fun w=>χ w*(6*P w*(g w+h w)^2))≤
      (3/2)*R.eval (fun w=>χ w*(6*P w))+
      3*W*R.eval (fun w=>χ w*(6*P w*P w))+
      (6/W)*R.eval (fun w=>χ w*(h w)^4) := by
  unfold Row.eval
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hp := mul_le_mul_of_nonneg_left
    (hybrid_point (h:=h (R.point i)) (hP (R.point i)) (hg (R.point i)) hW) (hχ (R.point i))
  have hr := mul_le_mul_of_nonneg_left hp (hR i hi)
  exact hr.trans_eq (by ring)

#print axioms Q_G_bound
#print axioms hybrid_point
#print axioms hybrid_sum
end EHReflect.Resolution.K91Hybrid
