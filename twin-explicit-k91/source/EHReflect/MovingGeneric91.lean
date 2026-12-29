import EHReflect.DirectMove224
import EHReflect.UniformBoardGeneric91
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Finset Limit Filter Topology MeasureTheory
open scoped ContDiff

def absPayGeneric (F : ℝ→ℝ) (X : ℕ) (b : ℝ) (f : Parts→ℝ) (H : ℝ→ℝ) : Payoff :=
  fun x T Z=>f x*(|sieve (Real.log X) H T| * GenericShield224.shieldAt F X b Z)
def movePayGeneric (F : ℝ→ℝ) (X : ℕ) (b : ℝ) (f : Parts→ℝ) (H : ℝ→ℝ) : Payoff :=
  fun x T Z=>absPayGeneric F X b f (slide H (1-x.sum-part (Real.log X) T)) x T Z

def upperGeneric (o : Mode) (X k : ℕ) (δ b w l0 l1 E1 E2 eps D B C : ℝ) (f : Parts→ℝ) : ℝ :=
  o.ratio X*(rateEps w l0 l1 E1 E2 eps*(C/b*probe X k f))+D*costM w l0 l1 B*Test.totalError224 δ k X

theorem moving_upper_generic {o : Mode} {δ b B r w l0 l1 E1 E2 eps D C : ℝ}
    {k : ℕ} {f : Parts→ℝ} {F H : ℝ→ℝ}
    (hF : GenericShield224.Profile F) (hC : energy497 F<C) (he : EHAt (stride224 δ)) (ho : o.Allowed) (hδ : 0<δ)
    (hc : ContDiff ℝ ∞ H) (hcost : SmoothCost 8 B H) (hends : Ends H)
    (hs : ∀ x,r<x → H x=0) (hE1 : energy497 H≤E1)
    (hE2 : cumulative (deriv (deriv H)) 1≤E2)
    (hr : 0<r) (hw : 0<w) (hw1 : w≤r) (hw2 : w≤1)
    (hb : 0<b) (hb' : b≤1) (hl0 : 0<l0) (hl1 : 0<l1) (heps : 0<eps)
    (hf : PrefixBound f k D)
    (hroom : ∀ x : Parts,x.length=k → inBox x → f x≠0 →
      x.sum+(w+2*r)+2*b≤1-o.loss-δ) :
    ∀ᶠ X : ℕ in atTop, GoodBase X →
      o.charge X k (movePayGeneric F X b f H)≤upperGeneric o X k δ b w l0 l1 E1 E2 eps D B C f+
      (Real.log 3/Real.log X)*upperGeneric o X k δ b w l0 l1 (B^2) (B^2) eps D B C f := by
  filter_upwards [window_eventual,
    board_uniform_generic (E1:=E1) (E2:=E2) he ho hδ hF hC hcost.nn hr hw hw1 hw2 hb hb' hl0 hl1 heps hf hroom,
    board_uniform_generic (E1:=B^2) (E2:=B^2) he ho hδ hF hC hcost.nn hr hw hw1 hw2 hb hb' hl0 hl1 heps hf hroom]
    with X hX hU hV
  intro hg
  let γ := Real.log 3/Real.log X
  have hγ : 0<γ := div_pos (Real.log_pos (by norm_num)) hX.log_pos
  let G := fun t=>absPayGeneric F X b f (slide (deriv H) (t*γ))
  have hbase : o.charge X k (absPayGeneric F X b f H)≤upperGeneric o X k δ b w l0 l1 E1 E2 eps D B C f :=
    hU hg H hcost.shorten hends hs hE1 hE2
  have hV' : ∀ t : ℝ,0≤t → t≤1 →
      o.charge X k (G t)≤upperGeneric o X k δ b w l0 l1 (B^2) (B^2) eps D B C f := by
    intro t ht _
    let F := slide (deriv H) (t*γ)
    have hpos := mul_nonneg ht hγ.le
    have hct := slide_cost7 hcost hpos
    have hde : ∀ x,r<x→deriv H x=0 := by
      intro x hx
      apply HasDerivAt.deriv
      apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hx] with y hy
      exact hs _ hy
    have hfs : ∀ x,r<x→F x=0 := by
      intro x hx
      exact hde _ (hx.trans_le (le_add_of_nonneg_right hpos))
    have hfe : Ends F := by
      intro x hx
      exact hends.down hcost _ (hx.trans (le_add_of_nonneg_right hpos))
    exact hV hg F hct hfe hfs (energy_bound_smooth hct).1 (energy_bound_smooth hct).2
  have hi := o.charge_integral X k (F:=G) (fun x T Z=>
    continuous_const.mul ((physical_slide_cont (contDiff_infty_iff_deriv.mp hc).2 X T γ).abs.mul continuous_const))
  have hvar := hi.bound hV'
  have hp := ho.charge_mono (X:=X) (k:=k)
    (F:=movePayGeneric F X b f H)
    (G:=fun x T Z=>absPayGeneric F X b f H x T Z+γ*(∫ t in (0:ℝ)..1,G t x T Z))
    (fun x T Z hx _ _=>by
      have hh := drift_point hc X T hγ (sub_nonneg.mpr hx.lower) hx.gap
      unfold movePayGeneric absPayGeneric
      simp only [G,absPayGeneric,intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
      have hp := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (GenericShield224.nn F b (Real.log X) Z)) (hf.nonneg x)
      exact hp.trans_eq (by unfold GenericShield224.shieldAt; ring))
  rw [Mode.charge_add,Mode.charge_mul] at hp
  exact hp.trans (add_le_add hbase (mul_le_mul_of_nonneg_left hvar hγ.le))

#print axioms moving_upper_generic
end EHReflect.Arithmetic.DirectMark224
