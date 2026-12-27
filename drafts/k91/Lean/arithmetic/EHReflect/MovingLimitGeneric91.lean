import EHReflect.MovingGeneric91
import EHReflect.OneProbe
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Finset Limit Filter Topology MeasureTheory
open scoped ContDiff

theorem upper_limit_generic {o : Mode} {δ b B w l0 l1 E1 E2 eps D P C : ℝ} {k : ℕ} {f : Parts→ℝ}
    {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hS : Tendsto S u atTop)
    (hP : Tendsto (fun i=>probe (S i) k f) u (𝓝 P)) :
    Tendsto (fun i=>upperGeneric o (S i) k δ b w l0 l1 E1 E2 eps D B C f) u
      (𝓝 (rateEps w l0 l1 E1 E2 eps*(C/b*P))) := by
  unfold upperGeneric
  have hratio := (ho.ratio_limit_at_level he).comp hS
  have herror := ((Test.totalRapid224_at_level he k).to_zero.comp hS).const_mul (D*costM w l0 l1 B)
  have hh := (hratio.mul ((hP.const_mul (C/b)).const_mul (rateEps w l0 l1 E1 E2 eps))).add herror
  simpa only [one_mul,mul_zero,add_zero] using hh

theorem moving_limit_upper_generic {o : Mode} {δ b B r w l0 l1 E1 E2 D P T C : ℝ}
    {k : ℕ} {f : Parts→ℝ} {H F : ℝ→ℝ} {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (hF : GenericShield224.Profile F) (hC : energy497 F<C) (he : EHAt (stride224 δ)) (ho : o.Allowed) (hδ : 0<δ)
    (hc : ContDiff ℝ ∞ H) (hcost : SmoothCost 8 B H) (hends : Ends H)
    (hs : ∀ x,r<x → H x=0) (hE1 : energy497 H≤E1) (hE2 : cumulative (deriv (deriv H)) 1≤E2)
    (hr : 0<r) (hw : 0<w) (hw1 : w≤r) (hw2 : w≤1)
    (hb : 0<b) (hb' : b≤1) (hl0 : 0<l0) (hl1 : 0<l1)
    (hf : PrefixBound f k D)
    (hroom : ∀ x : Parts,x.length=k → inBox x → f x≠0 →
      x.sum+(w+2*r)+2*b≤1-o.loss-δ)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i))
    (hP : Tendsto (fun i=>probe (S i) k f) u (𝓝 P))
    (hT : rate w l0 l1 E1 E2*(C/b*P)<T) :
    ∀ᶠ i in (u : Filter ι),o.charge (S i) k (movePayGeneric F (S i) b f H)≤T := by
  have hcont : Continuous (fun eps=>rateEps w l0 l1 E1 E2 eps*(C/b*P)) := by unfold rateEps; fun_prop
  have hzero : rateEps w l0 l1 E1 E2 0=rate w l0 l1 E1 E2 := by simp [rateEps,rate]
  have hlt : ∀ᶠ eps in 𝓝 (0:ℝ),rateEps w l0 l1 E1 E2 eps*(C/b*P)<T :=
    hcont.continuousAt.eventually (gt_mem_nhds (by dsimp only;rw [hzero];exact hT))
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp hlt
  let eps := a/2
  have heps : 0<eps := half_pos ha
  have heps' : rateEps w l0 l1 E1 E2 eps*(C/b*P)<T :=
    ha' (by rw [Real.dist_eq,sub_zero,abs_of_pos heps];exact half_lt_self ha)
  have h₁ := upper_limit_generic (E1:=E1) (E2:=E2) (eps:=eps) (B:=B) (w:=w) (l0:=l0) (l1:=l1) (b:=b) (D:=D) (C:=C) he ho hS hP
  have h₂ := upper_limit_generic (E1:=B^2) (E2:=B^2) (eps:=eps) (B:=B) (w:=w) (l0:=l0) (l1:=l1) (b:=b) (D:=D) (C:=C) he ho hS hP
  have hh := h₁.add ((log_gap_zero.comp hS).mul h₂)
  rw [zero_mul,add_zero] at hh
  filter_upwards [hX,hS.eventually (moving_upper_generic hF hC he ho hδ hc hcost hends hs hE1 hE2 hr hw hw1 hw2 hb hb' hl0 hl1 heps hf hroom),
    hh.eventually (gt_mem_nhds heps')] with i hi hu hh
  exact (hu hi).trans hh.le

#print axioms moving_limit_upper_generic
end EHReflect.Arithmetic.DirectMark224
