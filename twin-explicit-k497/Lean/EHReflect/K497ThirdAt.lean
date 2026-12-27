import EHReflect.ABudgetSized10Boost
import EHReflect.YoungTail
import EHReflect.ABudgetHeteroBase
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit
namespace Batch
variable {X k : ℕ} {δ M w E D b C : ℝ} {J : Batch} {o : Mode} {f : Parts → ℝ}
theorem Ready.income_local (h : J.Ready X M w E) (hr : Stage o X δ)
    (hC : Resolution.SizedLimit.Guard X C) (hb : Sized X b) (hf : PrefixBound f k D)
    (hw : ∀ x : Parts, x.length = k → inBox x → f x ≠ 0 →
      x.sum+w+2*b ≤ 1-o.loss-δ) (s : Bool) :
    J.income s f b o X k ≤ o.ratio X * (E * (C/b * probe X k f)) +
      D*M * Test.totalError δ k X := by
  let R := fun _ : Parts => shield b
  have hh := hr.base.window
  have ht : (J.pairedTest s f R).ShortTest o X k J.K δ (D*M) :=
    h.pair hh.log_pos hf.pos (fun x hx hx' he =>
      ⟨2*b,shield_ctrl hb.pos,hf.bound x hx hx',hw x hx hx' he⟩) s
  have he := sub_le_iff_le_add'.mp (abs_le.mp (ht.estimate hr)).2
  rw [paired_observed,paired_value] at he
  refine he.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left ?_ (hr.allowed.ratio_nn _)) _)
  obtain ⟨h₀,h₁⟩ := hC.bound hb
  have hp : probe X k (fun x => f x * Test.norm X (R x)) ≤ C/b * probe X k f := by
    apply probe_upper hh.log_pos
    intro x _ _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h₁ (hf.nonneg _)
  exact mul_le_mul h.upper hp (probe_nn (fun x => mul_nonneg (hf.nonneg x) h₀) _ _)
    h.amount_nn


#print axioms Ready.income_local
end Batch
end EHReflect.Arithmetic
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology Resolution SizedLimit
variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {b ρ C B K : ℝ} {X : ℕ} {s : Bool}

theorem third_major10 (hC : SizedLimit.Guard X C) (hf : ShortProfile B b b baseSieve)
    (hh : SmoothCost 7 K baseSieve) (hv : 132*K≤Real.log (pre X))
    (hb : b<1/12) (hr : 0<ρ) (hr' : ρ≤1/64) (ht : Stage (.direct s) X (1/64))
    (hz : Sized X b) (hu : Sized X (1/64)) :
    thirdMajor X s b ρ ≤ 3*(cap10 13/b)*(C/(1/64)*4)+B^2*Test.totalError (1/64) 2 X := by
  have hlow : SmoothCost 2 13 baseSieve := by
    have h := ABudget.heteroBase 2 (by decide)
    norm_num [ABudget.Interval.heteroCap] at h
    exact h
  have hready := ready10 hf ht.base.window hz hr hh hlow hv
  have he : ∀ x : Parts, x.length = 2 → inBox x → thirdGate x ≠ 0 →
      x.sum+(ρ+2*b)+2*(1/64) ≤ 1-(Mode.direct s).loss-1/64 := by
    intro x _ _ hx
    have hl : x.sum ≤ 3/4 := by by_contra hn; exact hx (if_neg hn)
    rw [Mode.loss]
    linarith
  have hd := hready.income_local ht hC hu thirdGate_bound he false
  rw [Mode.direct_ratio,one_mul,one_mul] at hd
  have hp := thirdGate_bound.probe_le ht.base.window.log_pos
  norm_num at hp
  have hc := hC.pos
  exact hd.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (by positivity)) hready.amount_nn) _)

#print axioms third_major10
end EHReflect.Arithmetic
namespace EHReflect.Resolution.Quadratic
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff
open Path Short Moments Opposite SizedLimit Leibniz

variable {u : Ultrafilter ℕ} {S : ℕ → ℕ}

def thirdCapAt (b : ℝ) : ℝ := 3*(cap10 13/b)*((101/50:ℝ)/(1/64)*4)+1

theorem wide_chargeAt (he : EHAt (stride (1/64))) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i)) (s : Bool) {b : ℝ} (hb : 0<b) (hb1 : b≤1) (hb2 : b<1/12)
    {ρ : ℝ} (hp : 0 < ρ) (h₁ : ρ ≤ 1/64) :
    ∀ᶠ i in (u : Filter ℕ), ((board (S i)).front s).eval
      ((tiny ρ).indicator (Opposite.wide (b))) ≤ 6*(ρ/b)^2*thirdCapAt b := by
  have ho : (Mode.direct s).Allowed := trivial
  have hu : ρ<1 := by linarith
  let B : ℝ := quotCap 5
  have hf : ShortProfile B (b) (b) baseSieve := planCosts.hbase _ hb
  obtain ⟨K,hK⟩ := Four.smooth_cost baseSieve_smooth (fun x hx => base_ends x hx.le) 7
  have hr := (Test.totalRapid_at_level he 2).to_zero.const_mul (B^2)
  rw [mul_zero] at hr
  filter_upwards [hX,hS.eventually (ho.stage (by norm_num : (0:ℝ)<1/64)),
    hS.eventually (sized_eventual hb hb1),
    hS.eventually (sized_eventual (by norm_num : (0:ℝ)<1/64) (by norm_num)),
    hS.eventually (hr.eventually (gt_mem_nhds zero_lt_one)),
    hS.eventually (log_gap_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))),
    hS.eventually Sharp.guardEventually,
    hS.eventually (pre_log_top.eventually (eventually_ge_atTop (132*K)))]
    with i hi hs hz hv hw hx hc hk
  have hm' : thirdMajor (S i) s (b) ρ ≤ thirdCapAt b :=
    (third_major10 hc hf hK hk hb2 hp h₁ (hs hi) hz hv).trans (add_le_add_left hw.le _)
  exact (wide_dominated s hb hp hu hx).trans (mul_le_mul_of_nonneg_left hm' (by positivity))

theorem thirdCap_boundAt {b : ℝ} (hb : 0<b) (hb1 : b≤1) : thirdCapAt b≤(2^27:ℝ)/b := by
  rw [le_div_iff₀ hb]
  have he : thirdCapAt b*b = (6081331200/50:ℝ)+b := by unfold thirdCapAt cap10;field_simp [hb.ne'];ring
  rw [he]
  norm_num
  linarith

#print axioms thirdCap_boundAt
#print axioms wide_chargeAt
end EHReflect.Resolution.Quadratic
