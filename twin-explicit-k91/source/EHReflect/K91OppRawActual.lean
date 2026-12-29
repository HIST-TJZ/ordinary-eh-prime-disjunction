import EHReflect.K91OppRawPoint
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Set Moments Filter Topology Resolution.Aux224
open DirectMark224
open Resolution.Sharp (aux_guard224)

theorem oppPayBound91 {d : ℝ} (hd : 0<d) (x : Parts) : |oppPay91 d x|≤1/d := by
  unfold oppPay91
  split
  · have h := hd.trans (show d<firstVal x from ‹firstVal x∈Set.Ioc d (2*d)›.1)
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) hd (show d≤firstVal x from ‹firstVal x∈Set.Ioc d (2*d)›.1.le)
  · rw [abs_zero]; positivity

theorem oppRaw_short91 {X : ℕ} {d rho δ : ℝ}
    (hd : 0<d) (hr : 0<rho) (hroom : 2*d+4/5+2*rho≤1-δ)
    (hl : 0<Real.log X) :
    (oppTest91 d rho).ShortTest (.direct false) X 1 {1} δ (1/d) := by
  apply Test.Local.short _ hl (singleton_subset_iff.mpr (mem_insert_self _ _)) (by positivity)
  intro x hx hx' p hp hpay
  have hp' := mem_singleton.mp hp
  subst p
  obtain ⟨u,rfl⟩ := List.length_eq_one.mp hx
  have hu : u∈Set.Ioc d (2*d) := by
    by_contra hn
    apply hpay
    change oppPay91 d [u]=0
    change (if u∈Set.Ioc d (2*d) then 1/u else 0)=0
    rw [if_neg hn]
  refine ⟨1,1,4/5,2*rho,?_,?_,?_,?_⟩
  · change (auxLane (2/5)).Controls 1 (4/5)
    rw [show (4/5:ℝ)=2*(2/5) by ring]
    exact aux_ctrl (show (0:ℝ)<2/5 by norm_num)
  · exact aux_ctrl hr
  · simpa [oppTest91,Test.plain] using oppPayBound91 hd [u]
  · simp only [coord,part,Nat.cast_one,Real.log_one,zero_div,List.sum_singleton,Mode.loss]
    linarith only [hu.2,hroom]

theorem oppRaw_probe91 {X : ℕ} {d : ℝ} (hd : 0<d) (hX : 0<Real.log X) :
    probe X 1 (oppPay91 d)≤PrimeBand.mass X d (2*d)/d := by
  rw [Batch.probeOne91 hX,PrimeBand.mass,sum_div,PrimeBand.cut,sum_filter]
  apply sum_le_sum
  intro p hp
  by_cases h : coord X p∈Set.Ioc d (2*d)
  · rw [oppPay91,firstVal,List.getD_cons_zero,if_pos h,if_pos h]
    have H := div_le_div_of_nonneg_left (show (0:ℝ)≤1 by norm_num) hd h.1.le
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left H (primeWt_nn X p)
  · simp [oppPay91,firstVal,h]

theorem oppRaw_event91 {ι : Type*} {u : Filter ι} {S : ι→ℕ}
    {d rho δ : ℝ} (hd : 0<d) (hd' : d≤1/100) (hr : 0<rho) (hr' : rho≤1)
    (hδ : 0<δ) (hroom : 2*d+4/5+2*rho≤1-δ)
    (he : EHAt (stride224 δ)) (hS : Tendsto S u atTop)
    (hgood : ∀ᶠ i in u,GoodBase (S i)) :
    ∀ᶠ i in u,((board (S i)).front false).eval (oppRaw91 d rho)≤4/rho := by
  let o := Mode.direct false
  let H : ι→ℝ := fun i=>((101/100)/(2/5)*((101/100)/rho))*(PrimeBand.mass (S i) d (2*d)/d)
  have h2d : 2*d≤1 := by linarith only [hd']
  have hH : Tendsto H u (𝓝 (((101/100)/(2/5)*((101/100)/rho)))) := by
    have hh := (PrimeBand.mass_limit_at_level he hd.le h2d (by linarith only [hd])).comp hS
    have hh' := (hh.div_const d).const_mul ((101/100)/(2/5)*((101/100)/rho))
    simpa only [show (2*d-d)/d=1 by field_simp;ring,mul_one] using hh'
  have hshort : ∀ᶠ i in u,(oppTest91 d rho).ShortTest o (S i) 1 {1} δ (1/d) :=
    (hS.eventually window_eventual).mono fun _ hw=>oppRaw_short91 hd hr hroom hw.log_pos
  have hvalue : ∀ᶠ i in u,(oppTest91 d rho).value (S i) 1 {1}≤H i := by
    filter_upwards [hS.eventually window_eventual,hS.eventually aux_guard224,
      hS.eventually (sized_eventual (show (0:ℝ)<2/5 by norm_num) (show (2/5:ℝ)≤1 by norm_num)),
      hS.eventually (sized_eventual hr hr')] with i hw hG hA hB
    obtain ⟨hA0,hA1⟩ := hG _ hA
    obtain ⟨hB0,hB1⟩ := hG _ hB
    rw [oppTest91,Test.plain_value]
    have hEq : probe (S i) 1 (fun x=>oppPay91 d x*(Test.norm (S i) (auxLane (2/5))*Test.norm (S i) (auxLane rho))) =
      (Test.norm (S i) (auxLane (2/5))*Test.norm (S i) (auxLane rho))*probe (S i) 1 (oppPay91 d) := by
      unfold probe
      rw [mul_sum]
      apply sum_congr rfl;intro p _;ring
    rw [hEq]
    apply mul_le_mul
    · exact mul_le_mul hA1 hB1 hB0 (by norm_num)
    · exact oppRaw_probe91 hd hw.log_pos
    · exact probe_nn (oppPay_nn91 hd) _ _
    · positivity
  have hgap := hS.eventually (log_gap_zero.eventually (gt_mem_nhds (show (0:ℝ)<1/10 by norm_num)))
  have hupper := Test.observe_upper224_at_level (J:=fun _=>oppTest91 d rho)
    (K:=fun _=>{1}) (ε:=1/rho) he (show o.Allowed from trivial) hδ hS hgood hshort hvalue hH (by positivity)
  filter_upwards [hgap,hupper] with i hi hj
  refine (oppRaw_charge91 hd hd' hr hr' hi.le).trans (hj.trans ?_)
  apply (mul_le_mul_right hr).mp
  calc
    _ = (14201:ℝ)/4000 := by field_simp [hr.ne'] <;> ring
    _ ≤ (4/rho)*rho := by rw [div_mul_cancel₀ _ hr.ne']; norm_num
#print axioms oppRaw_event91
end EHReflect.Arithmetic
