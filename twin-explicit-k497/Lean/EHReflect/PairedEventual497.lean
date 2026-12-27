import EHReflect.PairedEnergy497
set_option linter.unusedVariables false
noncomputable section
namespace EHReflect.Short
open Filter Topology

theorem paired_eventual497 {b B ε : ℝ} (hb : 0<b) (hb' : b≤1) (hB : 0≤B) (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ F : ℝ→ℝ, Ends F → SmoothCost 6 B F →
      b * paired X b F ≤ energy497 F + ε := by
  let f := fun X : ℕ => 1/(b*Real.log X)
  let g := fun X : ℕ => Real.log (pre X)/(b*Real.log X)
  let h := fun X : ℕ => Real.log X/pre X
  let e := fun X => 22*B*(66*f X+5*g X+h X)
  have hf : Tendsto f atTop (𝓝 0) := by simpa only [f,one_div,Pi.inv_apply] using (log_top.const_mul_atTop hb).inv_tendsto_atTop
  have hg : Tendsto g atTop (𝓝 0) := by
    have he := pre_ratio.const_mul (1/b)
    rw [mul_zero] at he
    convert he using 1
    funext X
    unfold g
    rw [mul_comm b,div_mul_eq_div_div,div_eq_mul_inv,one_div,mul_comm]
  have hh : Tendsto h atTop (𝓝 0) := by
    simpa only [h,pow_one] using pre_saves 1
  have he : Tendsto e atTop (𝓝 0) := by
    have he := ((hf.const_mul 66).add (hg.const_mul 5)).add hh
    simpa only [e,mul_zero,add_zero] using he.const_mul (22*B)
  have ht : Tendsto (fun X => 6*B^2*f X+576*B^2*g X + 72*e X*(2*B+e X)) atTop (𝓝 0) := by
    have ht := ((hf.const_mul (6*B^2)).add (hg.const_mul (576*B^2))).add
      ((he.const_mul 72).mul (he.const_add (2*B)))
    simpa only [mul_zero,add_zero,zero_mul,zero_add] using ht
  filter_upwards [window_eventual,scaled_eventual hb,ht.eventually (gt_mem_nhds hε)] with X hw hv hX F hF hc
  have hp : 0<b*Real.log X := by linarith [hv.1]
  have hbound := hw.paired_energy_bound497 (k:=0) hv.1 (mul_le_of_le_one_left hw.log_pos.le hb') hv.2 hF hc
  have hD := hw.D_pos
  have heq : 22*B*((66+5*Real.log (pre X))/(b*Real.log X)+Real.log X/pre X) = e X := by
    dsimp [e,f,g,h]
    rw [add_div]
    ring
  dsimp only at hbound
  rw [heq] at hbound
  have hmass : (6*B^2+32*B^2*D X (pre X))/(b*Real.log X)≤6*B^2*f X+576*B^2*g X := by
    have hh := div_le_div_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_left hw.D_le (show 0≤32*B^2 by positivity)) (6*B^2)) hp.le
    convert hh using 1
    dsimp [f,g]
    rw [add_div]
    ring
  unfold paired factor
  have hrewrite : b*(Real.log X/D X (pre X)*squareKernel (b*Real.log X) (large X (pre X)) F) =
      b*Real.log X/D X (pre X)*squareKernel (b*Real.log X) (large X (pre X)) F := by ring
  rw [hrewrite]
  linarith

#print axioms paired_eventual497
end EHReflect.Short
