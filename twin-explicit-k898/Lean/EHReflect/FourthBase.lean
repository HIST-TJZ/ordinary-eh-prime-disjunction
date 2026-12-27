import EHReflect.Cutoff
import EHReflect.SmoothCosts

/-! Real dyadic descent for fourth moments. Each application of a marked
difference removes four powers of the cutoff at the cost of one derivative. -/
noncomputable section
namespace EHReflect
open Set Finset

def testFour (F : ℝ → ℝ) (l : Parts) := (Q F l)^4
def costFour (m : ℕ) (u s : ℝ) (F : ℝ → ℝ) :=
  rankTotal m u s (rankTilt (9/8)) (testFour F)
def bandFour (m : ℕ) (u v s : ℝ) (F : ℝ → ℝ) :=
  bandTotal m u v s (rankTilt (9/8)) (testFour F)

theorem testFour_nn (F : ℝ → ℝ) (l : Parts) : 0 ≤ testFour F l := by
  unfold testFour
  positivity

theorem tilt_four_nn (i : ℕ) : 0 ≤ rankTilt (9/8) i := by unfold rankTilt; positivity

theorem ProfileTest.four {F : ℝ → ℝ} (h : ProfileTest F) (k : ℕ) : STest k (testFour F) :=
  (h.Qtest k).pow 4

theorem testFour_cons (F : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (l : Parts) :
    testFour F (x::l) = x^4 * testFour (quotientStep F x) l := by
  rw [testFour,testFour,Q_quotient F hx,mul_pow]

variable {k m : ℕ} {B u v s : ℝ} {F : ℝ → ℝ}

theorem SmoothCost.trivial_four (h : SmoothCost k B F) (hu : 0 < u) (hu' : u ≤ 1)
    (hs : 1/8 ≤ s) (hs' : s ≤ 1) (m : ℕ) :
    costFour m u s F ≤ 144*B^4*(1/u)^18 := by
  have hs0 : 0 < s := by linarith
  have hb := h.nn
  have he : costFour m u s F ≤ rankTotal m u s (rankTilt 18) (fun _ => B^4 * 1) := by
    apply rankTotal_mono hu hs' h.profile.four (fun i => STest.const i _)
    intro l hl hsum
    have hn : 1 ≤ l.length := by
      cases l with
      | nil => simp at hsum; linarith
      | cons => simp
    have hb' : inBox l :=
      fun x hx => ⟨(hl x hx).le,(List.single_le_sum (fun y hy => (hl y hy).le) x hx).trans
        (hsum.trans_le hs')⟩
    have hh := pow_le_pow_left₀ (abs_nonneg _) (diff_box_bound h.bound hb' le_rfl) 4
    rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ (diff l F 0)^4)] at hh
    rw [rankTilt,rankTilt,Nat.sub_add_cancel hn,testFour,Q,mul_one]
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ((9:ℝ)/8)^l.length)).trans ?_
    rw [mul_pow,pow_right_comm (2:ℝ) l.length 4,← mul_assoc,← mul_pow]
    norm_num
  have hscale : rankTotal m u s (rankTilt 18) (fun _ => B^4*1) =
      B^4 * refMass m u s 18 := by
    simpa only [one_mul,refMass] using
      rankTotal_scale m u s 1 (B^4) (rankTilt 18) (fun _ => 1)
  rw [hscale] at he
  refine he.trans ?_
  have hm : s * refMass m u s 18 ≤ 18*(1/u)^18 := by
    simpa using mass_nat_bound hu hu' hs0.le hs' 18 m
  have hh : refMass m u s 18 ≤ 144*(1/u)^18 := by
    apply le_of_mul_le_mul_left _ hs0
    have h₁ := mul_le_mul_of_nonneg_right hs (show 0 ≤ 144*(1/u)^18 by positivity)
    linarith only [hm,h₁]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ B^4)).trans_eq (by ring)

theorem bandFour_le (hF : ProfileTest F)
    (hu : 0 < u) (huv : u ≤ v) (hvs : v < s) (hs' : s ≤ 1)
    {D : ℝ} (hD : 0 ≤ D)
    (hnext : ∀ x ∈ Ioc u v, ∀ j, costFour j u (s-x) (quotientStep F x) ≤ D)
    (m : ℕ) : bandFour m u v s F ≤ 9/8 * D * v^4 := by
  have hv := hu.trans_le huv
  cases m with
  | zero =>
    simp only [bandFour,bandTotal,rankTotal,range_zero,sum_empty]
    positivity
  | succ m =>
    rw [show 9/8*D*v^4=v*(9/8*D*v^3) by ring]
    apply band_bound hu huv hvs hs' hF.four (testFour_nn _) (Q_pow_symm _ _) tilt_four_nn m
      (by positivity)
    intro x hx
    have hxp := hu.trans hx.1
    have h₁ : (fun i => rankTilt (9/8) (i+1)) = fun i => 9/8 * rankTilt (9/8) i := by
      funext i
      rw [rankTilt,rankTilt,pow_succ']
    have h₂ : (fun l => testFour F (x::l)) = fun l => x^4*testFour (quotientStep F x) l :=
      funext (testFour_cons _ hxp)
    rw [h₁,h₂,rankTotal_scale]
    refine (mul_le_mul_of_nonneg_left (hnext x hx m) (by positivity :
      0 ≤ (9:ℝ)/8*x^4)).trans ?_
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxp.le hx.2 3)
      (show 0 ≤ (9:ℝ)/8*D*x by positivity)
    linarith only [hp]

theorem costFour_cut (hF : ProfileTest F)
    (hu : 0 < u) (huv : u ≤ v) (hs : s ≤ 1) (m : ℕ) :
    costFour m u s F = costFour m v s F + bandFour m u v s F :=
  rankTotal_cut hu huv hs hF.four _ _

#print axioms SmoothCost.trivial_four
#print axioms bandFour_le
end EHReflect
