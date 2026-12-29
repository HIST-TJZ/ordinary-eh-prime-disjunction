import EHReflect.OneEstimate

/-! Fixed-level power estimates in either orientation. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology Moments MeasureTheory
variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {o : Mode} {b D : ℝ} {k : ℕ} {g : Parts → ℝ}
namespace PowerDomain
variable (p : PowerDomain o b k D g)
include p

theorem core_limit_at_level {L : ℕ} (he : EHAt L) (j : ℕ) :
    Tendsto (fun X => probe X k (powerCore X j (cutoff b o.loss) g)) atTop
      (𝓝 (∫ t, leading j g t ∂simplex k 1)) := by
  obtain ⟨B,hB⟩ := short_cost j p.span
  have hc : Continuous (leading j g) :=
    p.cont.mul ((slope_cont j).comp firstVal_cont)
  have hf : OnFace (leading j g) := by
    intro t ht
    rw [leading,p.face t ht,zero_mul]
  have ht := top_limit_at_level he k hc hf
  have hh := ((pre_ratio.const_mul (70*B)).const_mul D).const_mul ((2:ℝ)^k)
  simp only [mul_zero] at hh
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [window_eventual,hh.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp ht _ (half_pos hε)] with X hw hl hu
  rw [Real.dist_eq] at hu ⊢
  exact (abs_sub_le _ (probe X k (leading j g ∘ topUp)) _).trans_lt
    ((add_lt_add ((p.core_distance hB hw).trans_lt hl) hu).trans_eq (add_halves ε))

theorem signed_limit_at_level (he : EHAt (stride (b+o.loss))) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i)) (j : ℕ) :
    Tendsto (fun i => (powerTest j (cutoff b o.loss) b g).observed o (S i) k {1}) u
      (𝓝 (dual k (mainPower j (common u S b)) g)) := by
  obtain ⟨B,hB⟩ := short_cost j p.span
  obtain ⟨_,_,hm⟩ := common_limit u S hS
  have hv := ((p.core_limit_at_level he j).comp hS).mul (hm b p.pos p.le).2
  rw [integral_leading] at hv
  let J := powerTest j (cutoff b o.loss) b g
  have ht : ∀ᶠ i in (u : Filter ι), J.ShortTest o (S i) k {1} (b+o.loss) (D*B) :=
    (hS.eventually window_eventual).mono fun _ hw => p.short hB hw.log_pos
  refine Test.observe_limit_at_level (J:=fun _ => J) (K:=fun _ => {1}) he p.mode p.slack hS hX ht ?_
  simp only [J,power_value]
  exact hv

#print axioms signed_limit_at_level
end PowerDomain
end EHReflect.Arithmetic

namespace EHReflect.Arithmetic
open Short Limit Filter Topology Moments MeasureTheory
variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {o : Mode} {b D B C : ℝ} {X k j : ℕ} {g : Parts → ℝ}
namespace PowerDomain
variable (p : PowerDomain o b k D g)
include p

theorem error_limit_at_level (he : EHAt (stride (b+o.loss))) (B C : ℝ) (hj : 1 ≤ j) :
    Tendsto (errorPower o k j b D B C g) atTop (𝓝 (2*envelopeRate B C *
      (cutoff b o.loss)^(j-1)/b * (∫ t, g t ∂simplex k 1))) := by
  let h := cutoff b o.loss
  have ht := (p.mode.ratio_limit_at_level he).mul
    ((top_limit_at_level he k p.cont p.face).const_mul (envelopeRate B C / (2*h) / b))
  have hu := (Test.totalRapid_at_level he k).to_zero.const_mul (D*(B^2+1))
  have hv := ((ht.add hu).const_mul 4).const_mul (h^j)
  rw [mul_zero,add_zero,one_mul,error_rate (h:=h) p.span p.pos hj] at hv
  exact hv

theorem margin_at_level (he : EHAt (stride (b+o.loss))) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (hC : ShieldBound C) (hf : ReverseCost j B) (hj : j = 2 ∨ j = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in (u : Filter ι),
      |o.moment (board (S i)) b k j g - dual k (mainPower j (common u S b)) g| ≤
      2*envelopeRate B C * (cutoff b o.loss)^(j-1)/b * (∫ t, g t ∂simplex k 1) + ε := by
  let h := cutoff b o.loss
  let c := dual k (mainPower j (common u S b)) g
  have h₁ := (p.error_limit_at_level he B C (show 1 ≤ j by omega)).comp hS
  have h₂ := ((p.signed_limit_at_level he hS hX j).sub_const c).abs
  have h₃ := ((drift_limit h).comp hS).mul_const |c|
  have ht := (h₁.add h₂).add h₃
  rw [show dual k (mainPower j (common u S b)) g - c = 0 from sub_self _,abs_zero,
    add_zero,zero_mul,add_zero] at ht
  filter_upwards [hX,hS.eventually p.room,hS.eventually window_eventual,
    hS.eventually (log_gap_zero.eventually (gt_mem_nhds p.span)),
    ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))]
    with i hi hr hw hg hl
  have hc := p.clamp hj hw.log_pos hg.le
  have hd := p.completion hC hf (hr hi) hg.le
  have hu := (abs_sub_le _ ((powerTest j h b g).observed o (S i) k {1}) c).trans
    (add_le_add_right hd _)
  exact (hc.distance (drift_nn p.span _) c).trans ((add_le_add_right hu _).trans hl.le)

#print axioms margin_at_level
end PowerDomain
end EHReflect.Arithmetic

namespace EHReflect.Arithmetic
open Short Limit Filter Topology Moments MeasureTheory
variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {o : Mode} {b B D C A : ℝ}

theorem powers_at_level (he : EHAt (stride (b+o.loss))) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (hC : ShieldBound C) (hB : ReverseCost 2 B) (hD : ReverseCost 3 D)
    (hb' : 2*envelopeRate B C ≤ A) (hd' : 2*envelopeRate D C ≤ A)
    (ho : o.Allowed) (hb : 0 < b) (hl : b+o.loss < 1/12) :
    PolynomialRows u (fun i => o.row (board (S i))) o.a o.c b o.loss
      (common u S b) A := by
  intro k g hc hn hg ε hε
  obtain ⟨_,p⟩ := domain_exists ho hb hl k hc hn hg
  have hm := p.margin_at_level he hS hX hC hB (Or.inl rfl) ε hε
  have ht := p.margin_at_level he hS hX hC hD (Or.inr rfl) ε hε
  have hi : 0 ≤ ∫ t, g t ∂simplex k 1 := integral_nonneg hn
  filter_upwards [hm,ht] with i hm' ht'
  rw [Mode.count_quad ho,Mode.count_cube ho]
  rw [quad_power,show 2-1 = (1:ℕ) by decide,pow_one] at hm'
  rw [cube_power,show 3-1 = (2:ℕ) by decide] at ht'
  exact ⟨hm'.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb' p.span.le) hb.le) hi) _),
    ht'.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)) hb.le) hi) _)⟩

#print axioms powers_at_level
end EHReflect.Arithmetic
