import EHReflect.Shield224
import EHReflect.OneMoment

noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology Moments MeasureTheory Finset

def powerTest224 (j : ℕ) (h b : ℝ) (g : Parts→ℝ) :=
  Test.plain (g ∘ topUp) (powerLane j h) (fun _=>shield224 b)

structure PowerDomain224 (o : Mode) (b δ h : ℝ) (k : ℕ) (D : ℝ) (g : Parts→ℝ) : Prop where
  mode : o.Allowed
  hp : 0<b
  hb : b≤1
  δpos : 0<δ
  hpos : 0<h
  width : 2*b+o.loss+δ≤h
  cont : Continuous g
  nn : ∀ t,0≤g t
  face : OnFace g
  high : ∀ x : Parts,(g ∘ topUp) x≠0 → 2*h<1-x.sum
  bounded : PrefixBound (g ∘ topUp) k D

theorem domain224_exists {o : Mode} {b δ h : ℝ} (ho : o.Allowed) (hb : 0<b) (hb' : b≤1)
    (hδ : 0<δ) (hh : 0<h) (hwidth : 2*b+o.loss+δ≤h) (k : ℕ) {g : Parts→ℝ}
    (hc : Continuous g) (hn : ∀ t,0≤g t)
    (hs : ∀ t,firstVal t≤2*h → g t=0) :
    ∃ D,PowerDomain224 o b δ h k D g := by
  obtain ⟨D,hD,hd⟩ := (continuous_STest (hc.comp topUp_cont) k).bd
  refine ⟨D,ho,hb,hb',hδ,hh,hwidth,hc,hn,?_,?_,fun _=>hn _,hD,hd⟩
  · intro t ht; exact hs _ (ht.trans (by positivity))
  · intro x hx
    rw [Function.comp_apply] at hx
    have h := lt_of_not_ge (mt (hs (topUp x)) hx)
    rwa [top_first] at h

variable {o : Mode} {b δ h D B : ℝ} {X k j : ℕ} {g : Parts→ℝ}

theorem power_value224 (X k j : ℕ) (b h : ℝ) (g : Parts→ℝ) :
    (powerTest224 j h b g).value X k {1} =
      probe X k (powerCore X j h g) * paired X b Resolution.Even224.profile := by
  rw [powerTest224,Test.plain_value,mul_comm _ (paired _ _ _),← probe_mul]
  apply congrArg (probe X k)
  funext x
  rw [powerCore,shield224_norm,Function.comp_apply]
  ring

namespace PowerDomain224
variable (p : PowerDomain224 o b δ h k D g)
include p

theorem linear_width (x : Parts) :
    x.sum+(1-x.sum-h)+2*b≤1-o.loss-δ := by linarith only [p.width]

theorem short (hc : ∀ y,y≤1 → SmoothCost 6 B (shortPower j y h)) (hl : 0<Real.log X) :
    (powerTest224 j h b g).ShortTest o X k {1} δ (D*B) := by
  apply Test.Local.short _ hl (singleton_subset_iff.mpr (mem_insert_self _ _))
    (mul_nonneg p.bounded.pos (hc 1 le_rfl).nn)
  intro x hx hu q hq _
  obtain rfl := mem_singleton.mp hq
  have hh := hc (1-x.sum) (sub_le_self _ (box_sum_nonneg hu))
  refine ⟨B,1,1-x.sum-h,2*b,Lane.linear_ctrl hh.bound (fun _ ht=>short_zero j p.hpos ht.le),
    shield224_ctrl p.hp,?_,?_⟩
  · rw [mul_one]
    exact mul_le_mul_of_nonneg_right (p.bounded.bound x hx hu) hh.nn
  · rw [coord,part_one,add_zero]
    exact p.linear_width x

theorem core_distance (hc : ∀ y,y≤1 → SmoothCost 6 B (shortPower j y h)) (hw : Window X (pre X)) :
    |probe X k (powerCore X j h g)-probe X k (leading j g ∘ topUp)|≤
      2^k*(D*(70*B*(Real.log (pre X)/Real.log X))) := by
  have hn : 0≤D*(70*B*(Real.log (pre X)/Real.log X)) :=
    mul_nonneg p.bounded.pos (mul_nonneg (mul_nonneg (by norm_num) (hc 1 le_rfl).nn)
      (floor_size hw).pos.le)
  apply probe_distance hw.log_pos hn
  intro x hx hu
  simp only [powerCore,Function.comp_apply,leading,top_first,powerLane,← mul_sub,abs_mul]
  by_cases he : (g ∘ topUp) x=0
  · change g (topUp x)=0 at he
    rw [he,abs_zero,zero_mul]
    exact hn
  have hy : 2*h<1-x.sum := p.high x he
  have hz := sub_le_self (1:ℝ) (box_sum_nonneg hu)
  exact mul_le_mul (p.bounded.bound x hx hu) (slope_error hw p.hpos hy hz (hc _ hz))
    (abs_nonneg _) p.bounded.pos

theorem core_limit_at_level {L : ℕ} (he : EHAt L) (j : ℕ) :
    Tendsto (fun X=>probe X k (powerCore X j h g)) atTop
      (𝓝 (∫ t,leading j g t ∂simplex k 1)) := by
  obtain ⟨B,hB⟩ := short_cost j p.hpos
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
    ((add_lt_add ((p.core_distance hB hw).trans_lt hl) hu).trans_eq (add_halves ε))

variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
theorem signed_limit_at_level (he : EHAt (stride224 δ)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i)) (j : ℕ) :
    Tendsto (fun i=>(powerTest224 j h b g).observed o (S i) k {1}) u
      (𝓝 (dual k (mainPower j (common224 u S b)) g)) := by
  obtain ⟨B,hB⟩ := short_cost j p.hpos
  have hm := common224_limit hS p.hp p.hb
  have hv := ((p.core_limit_at_level he j).comp hS).mul hm.2
  rw [integral_leading] at hv
  let J := powerTest224 j h b g
  have ht : ∀ᶠ i in (u : Filter ι), J.ShortTest o (S i) k {1} δ (D*B) :=
    (hS.eventually window_eventual).mono fun _ hw => p.short hB hw.log_pos
  refine Test.observe_limit224_at_level (J:=fun _=>J) (K:=fun _=>{1}) he p.mode p.δpos hS hX ht ?_
  simp only [J,power_value224]
  exact hv

end PowerDomain224

theorem compare_point224 {j X k T : ℕ} {h : ℝ} {x : Parts}
    (hj : j=2∨j=3) (hl : 0<Real.log X) (hh : 0<h)
    (hg : Real.log 3/Real.log X≤h) (hs : 2*h<1-x.sum)
    (ht : PrefixRoom X k x T) (hT : ResidualInt X T) :
    Clamped (drift h X) (completed (Real.log X) j T)
      (sieve (Real.log X) (complete j (1-x.sum)) T) := by
  let l := parts (Real.log X) T
  let a := (Real.log 3/Real.log X)/h
  let e := 1-x.sum-l.sum
  have he : l.sum=part (Real.log X) T := parts_sum _ hT.sq
  have hp : posList l := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact (coord_range hl (hT.primes_mem (Finset.mem_toList.mp hp))).1
  have ha : 0≤a := div_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hl.le) hh.le
  have h₁ : 0≤e := sub_nonneg.mpr (by rw [he];exact ht.lower)
  have h₂ : e≤Real.log 3/Real.log X := by unfold e;rw [he];exact ht.gap
  have h₃ : h≤l.sum := by unfold e at h₂;linarith
  have h₄ : e≤a*l.sum := h₂.trans ((div_mul_cancel₀ _ hh.ne').ge.trans (mul_le_mul_of_nonneg_left h₃ ha))
  have h₅ := hh.trans_le h₃
  have h₆ := h₂.trans (hg.trans h₃)
  change Clamped (6*a) (Q (complete j (part (Real.log X) T)) l) (Q (complete j (1-x.sum)) l)
  rw [← he,show 1-x.sum=l.sum+e by unfold e;ring]
  rcases hj with rfl|rfl
  · exact comparison_quad hp ha h₁ h₄ h₅
  · exact comparison_cube hp ha h₁ h₄ h₅ h₆

#print axioms PowerDomain224.signed_limit_at_level
#print axioms compare_point224
end EHReflect.Arithmetic
