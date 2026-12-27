import EHReflect.LeibnizPrice
import EHReflect.BetaConclusion

/-! The estimates for the actual arithmetic profiles use the bounded factorial jet in the three places where its size matters. -/
noncomputable section
namespace EHReflect.Resolution.Leibniz
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Arithmetic Short Limit Path

theorem base (n : ℕ) (hn : n ≤ 6) : SmoothCost n (quotCap n) baseSieve := by
  have h : Jet (Icc 0 1) n (quotCap n) baseSieve := by
    have hx := (precise n hn).affine_global (le_refl 1) (by norm_num : |(-1:ℝ)| ≤ 1)
      1 (Icc 0 1)
    rw [show baseSieve = (fun x => Real.smoothTransition (1-x)) from rfl]
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hx
  exact h.smooth (fun x hx => Short.base_ends x hx.le)

def revPrice (j : ℕ) :=
  productPrice 6 (powerPrice 6 2 j) (quotCap 6*4^6)

theorem revBound (j : ℕ) : SmoothCost 6 (revPrice j) (reversePower j) := by
  have hf : Jet (Icc 0 1) 6 2 (fun x => 2*x) := by
    have h := Jet.affine (c:=0) (Icc 0 1) 6 (by norm_num : |(2:ℝ)| ≤ 2)
      (fun x hx => by rw [add_zero,abs_of_nonneg (mul_nonneg (by norm_num) hx.1)]; linarith [hx.2])
    simpa only [add_zero] using h
  have hg : Jet (Icc 0 1) 6 (quotCap 6*4^6) (fun x => clipTail (2*x)) := by
    have h := (precise 6 le_rfl).affine_global (by norm_num : (1:ℝ) ≤ 4)
      (by norm_num : |(-4:ℝ)| ≤ 4) 3 (Icc 0 1)
    rw [show (fun x => clipTail (2*x)) = (fun x => Real.smoothTransition (-4*x+3))
      from funext fun x => congrArg Real.smoothTransition (by ring : 3-2*(2*x) = -4*x+3)]
    exact h
  exact ((hf.pow j).mul hg).smooth (fun x hx => reverse_zero j x (by linarith))

theorem reverseBound (j : ℕ) : ReverseCost j (revPrice j) := by
  have hz := Four.zero_deriv_tail (reverse_zero j)
  have hp {F : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hg : Ends F)
      (hc : SmoothCost 5 (revPrice j) F) : ShortProfile (revPrice j) s s F :=
    ⟨hs,hg,hc,fun _ hx => hg _ ((one_le_div hs).mpr hx.le)⟩
  intro s hs
  refine ⟨hp hs (fun x hx => reverse_zero j _ (by linarith)) (lower_cost (revBound j)),
    fun t ht => ?_⟩
  exact hp hs (fun x hx => hz (x+t) (by linarith))
    (slide_cost (derivative_cost (revBound j)) ht)

def shieldCost := max 1 (sqConst (quotCap 4))

theorem shieldBound : ShieldBound shieldCost := by
  refine ⟨le_max_left _ _,?_⟩
  intro X b hw hb
  rw [shield_norm]
  obtain ⟨h₀,h₁⟩ := paired_bounds (k:=0) hw hb.pos hb.le hb.large hb.pre_le base_ends
    (base 4 (by decide))
  exact ⟨h₀,h₁.trans (div_le_div_of_nonneg_right (le_max_right _ _) hb.pos.le)⟩

def planCosts : Costs where
  cap := shieldCost
  base := quotCap 5
  two := revPrice 2
  three := revPrice 3
  half := approxPrice
  hcap := shieldBound
  hbase := fun _ hb => ⟨hb,base_ends,base 5 (by decide),fun _ hx => profile_vanish hb hx.le⟩
  htwo := reverseBound 2
  hthree := reverseBound 3
  hhalf := approx_explicit


def newRates := planCosts.rates

#print axioms base
#print axioms revBound
#print axioms reverseBound
#print axioms shieldBound

end EHReflect.Resolution.Leibniz
