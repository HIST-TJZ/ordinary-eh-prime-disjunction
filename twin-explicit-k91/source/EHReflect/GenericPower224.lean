import EHReflect.WidePower224
import EHReflect.GenericShield224
noncomputable section
namespace EHReflect.Arithmetic.WidePower224
open Short Limit Filter Topology Moments MeasureTheory Finset

def lane (χ : ℝ→ℝ) (j : ℕ) (h : ℝ) (x : Parts) := Lane.linear (short j h (1-x.sum) χ)
def test (χ F : ℝ→ℝ) (j : ℕ) (h b : ℝ) (g : Parts→ℝ) :=
  Test.plain (g ∘ topUp) (lane χ j h) (fun _=>GenericShield224.shield F b)
def core (χ : ℝ→ℝ) (X j : ℕ) (h : ℝ) (g : Parts→ℝ) (x : Parts) :=
  g (topUp x)*Test.norm X (lane χ j h x)

structure Domain (L : ℝ) (o : Mode) (b δ h : ℝ) (k : ℕ) (D : ℝ) (g : Parts→ℝ) : Prop where
  mode : o.Allowed
  hp : 0<b
  hb : b≤1
  δpos : 0<δ
  hpos : 0<h
  width : 2*b+o.loss+δ≤h
  cont : Continuous g
  nn : ∀ t,0≤g t
  face : OnFace g
  high : ∀ x : Parts,(g ∘ topUp) x≠0 → L*h<1-x.sum
  bounded : PrefixBound (g ∘ topUp) k D

theorem domain_exists {o : Mode} {L b δ h : ℝ} (hL : 0<L) (ho : o.Allowed) (hb : 0<b) (hb' : b≤1)
    (hδ : 0<δ) (hh : 0<h) (hwidth : 2*b+o.loss+δ≤h) (k : ℕ) {g : Parts→ℝ}
    (hc : Continuous g) (hn : ∀ t,0≤g t)
    (hs : ∀ t,firstVal t≤L*h → g t=0) :
    ∃ D,Domain L o b δ h k D g := by
  obtain ⟨D,hD,hd⟩ := (continuous_STest (hc.comp topUp_cont) k).bd
  refine ⟨D,ho,hb,hb',hδ,hh,hwidth,hc,hn,?_,?_,fun _=>hn _,hD,hd⟩
  · intro t ht; exact hs _ (ht.trans (by positivity))
  · intro x hx
    rw [Function.comp_apply] at hx
    have h := lt_of_not_ge (mt (hs (topUp x)) hx)
    rwa [top_first] at h

variable {o : Mode} {L b δ h D B : ℝ} {χ F : ℝ→ℝ} {X k j : ℕ} {g : Parts→ℝ}

theorem value (χ F : ℝ→ℝ) (X k j : ℕ) (b h : ℝ) (g : Parts→ℝ) :
    (test χ F j h b g).value X k {1} =
      probe X k (core χ X j h g) * paired X b F := by
  rw [test,Test.plain_value,mul_comm _ (paired _ _ _),← probe_mul]
  apply congrArg (probe X k)
  funext x
  rw [core,GenericShield224.norm_eq,Function.comp_apply]
  ring

namespace Domain
variable (p : Domain L o b δ h k D g)
include p

theorem linear_width (x : Parts) :
    x.sum+(1-x.sum-h)+2*b≤1-o.loss-δ := by linarith only [p.width]

theorem signed_short (c : Clip L χ) (q : GenericShield224.Profile F) (hc : ∀ y,y≤1 → SmoothCost 6 B (short j h y χ)) (hl : 0<Real.log X) :
    (test χ F j h b g).ShortTest o X k {1} δ (D*B) := by
  apply Test.Local.short _ hl (singleton_subset_iff.mpr (mem_insert_self _ _))
    (mul_nonneg p.bounded.pos (hc 1 le_rfl).nn)
  intro x hx hu q hq _
  obtain rfl := mem_singleton.mp hq
  have hh := hc (1-x.sum) (sub_le_self _ (box_sum_nonneg hu))
  refine ⟨B,1,1-x.sum-h,2*b,Lane.linear_ctrl hh.bound (fun _ ht=>short_zero c j p.hpos ht.le),
    GenericShield224.ctrl q p.hp,?_,?_⟩
  · rw [mul_one]
    exact mul_le_mul_of_nonneg_right (p.bounded.bound x hx hu) hh.nn
  · rw [coord,part_one,add_zero]
    exact p.linear_width x

theorem core_distance (c : Clip L χ) (hc : ∀ y,y≤1 → SmoothCost 6 B (short j h y χ)) (hw : Window X (pre X)) :
    |probe X k (core χ X j h g)-probe X k (leading j g ∘ topUp)|≤
      2^k*(D*(70*B*(Real.log (pre X)/Real.log X))) := by
  have hn : 0≤D*(70*B*(Real.log (pre X)/Real.log X)) :=
    mul_nonneg p.bounded.pos (mul_nonneg (mul_nonneg (by norm_num) (hc 1 le_rfl).nn)
      (floor_size hw).pos.le)
  apply probe_distance hw.log_pos hn
  intro x hx hu
  simp only [core,Function.comp_apply,leading,top_first,lane,← mul_sub,abs_mul]
  by_cases he : (g ∘ topUp) x=0
  · change g (topUp x)=0 at he
    rw [he,abs_zero,zero_mul]
    exact hn
  have hy : L*h<1-x.sum := p.high x he
  have hz := sub_le_self (1:ℝ) (box_sum_nonneg hu)
  have hh := hw.single_error (k:=0) (short_ends c j p.hpos hz) (hc _ hz) (x:=0) le_rfl
  rw [slope_deriv c j p.hpos hy,← sub_eq_add_neg,mul_div_assoc] at hh
  exact mul_le_mul (p.bounded.bound x hx hu) hh (abs_nonneg _) p.bounded.pos

theorem core_limit_at_level (c : Clip L χ) {level : ℕ} (he : EHAt level) (j : ℕ) :
    Tendsto (fun X=>probe X k (core χ X j h g)) atTop
      (𝓝 (∫ t,leading j g t ∂simplex k 1)) := by
  obtain ⟨B,hB⟩ := short_cost c j p.hpos
  have hc : Continuous (leading j g) := p.cont.mul ((slope_cont j).comp firstVal_cont)
  have hf : OnFace (leading j g) := by intro t ht; rw [leading,p.face t ht,zero_mul]
  have ht := top_limit_at_level he k hc hf
  have hh := ((pre_ratio.const_mul (70*B)).const_mul D).const_mul ((2:ℝ)^k)
  simp only [mul_zero] at hh
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [window_eventual,hh.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp ht _ (half_pos hε)] with X hw hl hu
  rw [Real.dist_eq] at hu ⊢
  exact (abs_sub_le _ (probe X k (leading j g ∘ topUp)) _).trans_lt
    ((add_lt_add ((p.core_distance c hB hw).trans_lt hl) hu).trans_eq (add_halves ε))

variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
theorem signed_limit_at_level (c : Clip L χ) (q : GenericShield224.Profile F) (he : EHAt (stride224 δ)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i)) (j : ℕ) :
    Tendsto (fun i=>(test χ F j h b g).observed o (S i) k {1}) u
      (𝓝 (dual k (mainPower j (GenericShield224.common u S F b)) g)) := by
  obtain ⟨B,hB⟩ := short_cost c j p.hpos
  have hm := GenericShield224.common_limit hS q p.hp p.hb
  have hv := ((p.core_limit_at_level c he j).comp hS).mul hm
  rw [integral_leading] at hv
  let J := test χ F j h b g
  have ht : ∀ᶠ i in (u : Filter ι), J.ShortTest o (S i) k {1} δ (D*B) :=
    (hS.eventually window_eventual).mono fun _ hw => p.signed_short c q hB hw.log_pos
  refine Test.observe_limit224_at_level (J:=fun _=>J) (K:=fun _=>{1}) he p.mode p.δpos hS hX ht ?_
  simp only [J,value]
  exact hv

end Domain


#print axioms Domain.signed_limit_at_level
end EHReflect.Arithmetic.WidePower224
