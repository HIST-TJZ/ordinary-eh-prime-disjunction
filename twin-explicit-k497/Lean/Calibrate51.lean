import PositiveBridge
noncomputable section
namespace EHReflect.Limit
open MeasureTheory Filter Set Topology Moments
variable {ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β Pair}
    {a c : Pair → Parts} {d : Parts → ℝ} {b τ M A : ℝ}

def Moments51 (a : Parts → ℝ) (M b τ A : ℝ) : Prop := Almost (fun t => 51*cutoff b τ≤firstVal t →
    |quad M a t|≤A*cutoff b τ/b ∧ |cubic M a t|≤A*(cutoff b τ)^2/b)

theorem Family.moments51 (h : Family u (samples R a c b (b+τ)) (A/b) d)
    (hs : unitRows u R a) (hδ : 0 < b+τ) (hh : PolynomialRows u R a c b τ M A) : Moments51 d M b τ A := by
  intro n
  have h₁ : ∀ᵐ t ∂simplex n 1, 200*(b+τ) < firstVal t →
      |quad M d t| ≤ A*cutoff b τ / b := by
    apply abs_local (quad_test h.tests M n) firstVal_cont
    intro k hk hp hz
    apply tendsto_upper (h.quadratic hs hδ n hk hz M).abs
    exact fun ε he => (hh n k hk hp hz ε he).mono fun _ hi => hi.1
  have h₂ : ∀ᵐ t ∂simplex n 1, 200*(b+τ) < firstVal t →
      |cubic M d t| ≤ A*(cutoff b τ)^2 / b := by
    apply abs_local (cubic_test h.tests M n) firstVal_cont
    intro k hk hp hz
    apply tendsto_upper (h.cubical hs hδ n hk hz M).abs
    exact fun ε he => (hh n k hk hp hz ε he).mono fun _ hi => hi.2
  filter_upwards [h₁,h₂] with t ht hu
  intro h₀
  have hy : 200*(b+τ) < firstVal t := by unfold cutoff at h₀; linarith
  exact ⟨ht hy,hu hy⟩

#print axioms Family.moments51
end EHReflect.Limit
namespace EHReflect.Resolution.ABudgetCalibration
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt
open scoped ContDiff
open Weighted Separate Path Moments Moments.Completion ABudget

theorem weighted_twice {f : Parts → ℝ} {C : ℝ} (hf : AllTests f) (_hC : 0≤C)
    (h : Almost (fun t => |f t|≤C)) : Almost (fun t => |error (error f) t|≤3*C*(firstVal t)^2) := by
  have he := h.error_bound
  intro n
  filter_upwards [he n,simplex_box n (s:=1) le_rfl,ae_fork (Nat.zero_le n) zero_le_one le_rfl (he (n+1))] with t ht hb hsplit
  let y := firstVal t
  let g := fun u : ℝ => error f (fork 0 u t)
  have hy : y∈Icc (0:ℝ) 1 := hb.2.coord 0
  have hi : IntervalIntegrable g volume 0 y :=
    (hf.error_all (n+2)).fork_int (Nat.zero_le n) hb.1 hb.2
  have hbranch : |branch 0 (error f) t|≤C*y^2 := by
    change |∫ u in (0:ℝ)..y,g u|≤C*y^2
    refine (intervalIntegral.abs_integral_le_integral_abs hy.1).trans ?_
    have hI : IntervalIntegrable (fun u : ℝ => 2*C*u) volume 0 y :=
      (continuous_const.mul continuous_id').intervalIntegrable _ _
    have hB : (∫ u in (0:ℝ)..y,|g u|)≤∫ u in (0:ℝ)..y,2*C*u := by
      apply integral_mono_Ioc hy.1 hi.abs hI
      filter_upwards [hsplit] with u hu
      change |g u|≤2*C*firstVal (fork 0 u t) at hu
      have hl : 0<t.length := by omega
      have heq : firstVal (fork 0 u t)=u := by
        cases t with
        | nil => simp at hl
        | cons x l => simp [fork_zero,firstVal]
      rwa [heq] at hu
    rw [intervalIntegral.integral_const_mul,integral_id] at hB
    exact hB.trans_eq (by ring)
  have hmark : |mark 0 (error f) t|≤2*C*y^2 := by
    rw [mark,abs_mul]
    change |y| * |error f t| ≤2*C*y^2
    rw [abs_of_nonneg hy.1]
    exact (mul_le_mul_of_nonneg_left ht hy.1).trans_eq (by unfold y;ring)
  change |branch 0 (error f) t-mark 0 (error f) t|≤3*C*y^2
  exact (abs_sub _ _).trans ((add_le_add hbranch hmark).trans_eq (by ring))

variable {a : Parts → ℝ} {M A b τ : ℝ}
theorem signed51 (h : Completion a M b τ A) (hm : Moments51 a M b τ A) :
    Almost (fun t => 51*Moments.cutoff b τ≤firstVal t→
      |error (signed M a) t|≤A*Moments.cutoff b τ/b ∧ |error (error (signed M a)) t|≤A*Moments.cutoff b τ^2/b) := by
  intro n
  filter_upwards [hm n,simplex_box n (s:=1) le_rfl] with t ht hb
  cases t with
  | nil => simp at hb
  | cons x l =>
    obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp hb.2
    intro he
    rw [error_twice h.basic h.symm M hx hl,error_signed h.basic M hx hl]
    simpa only [abs_mul,abs_neg,abs_pow,abs_one,one_pow,one_mul] using ht he

theorem small51 (h : Completion a M b τ A) (hm : Moments51 a M b τ A)
    (hb : 0<b) (hτ : 0≤τ) (hA : 0≤A) :
    Almost (fun t => |error (signed M a) t|≤102*A*Moments.cutoff b τ/b) ∧
      Almost (fun t => |error (error (signed M a)) t|≤7803*A*Moments.cutoff b τ^2/b) := by
  have hcut : 0<Moments.cutoff b τ := by unfold Moments.cutoff;positivity
  constructor
  · intro n
    filter_upwards [signed51 h hm n,h.signed_size.error_bound n] with t ht he
    rcases le_total (51*Moments.cutoff b τ) (firstVal t) with h₀|h₀
    · exact (ht h₀).1.trans (div_le_div_of_nonneg_right (by linarith [mul_nonneg hA hcut.le]) hb.le)
    · exact he.trans ((mul_le_mul_of_nonneg_left h₀ (show 0≤2*(A/b) by positivity)).trans_eq (by ring))
  · intro n
    filter_upwards [signed51 h hm n,weighted_twice (signed_all h.basic M) (div_nonneg hA hb.le) h.signed_size n,
      simplex_box n (s:=1) le_rfl] with t ht he hbox
    rcases le_total (51*Moments.cutoff b τ) (firstVal t) with h₀|h₀
    · exact (ht h₀).2.trans (div_le_div_of_nonneg_right (by linarith [mul_nonneg hA (sq_nonneg (Moments.cutoff b τ))]) hb.le)
    · have hpow := pow_le_pow_left₀ (hbox.2.coord 0).1 h₀ 2
      exact he.trans ((mul_le_mul_of_nonneg_left hpow (show 0≤3*(A/b) by positivity)).trans_eq (by ring))

def shiftedBudget51 (A : ℝ) := 520000*A

theorem calibrated51 {a : Parts → ℝ} {M A b d : ℝ} (ha : Completion a M b (2*d) A)
    (hm : Moments51 a M b (2*d) A) (hA : 0≤A) (hb : 0<b) (hd : 32*b≤d) :
    Almost (fun t => |error (signed M a) t|≤shiftedBudget51 A*(d/b)) ∧
    Almost (fun t => |error (error (signed M a)) t|≤shiftedBudget51 A*(d/b)*d) := by
  have hp : 0<d := by linarith
  have hc : Moments.cutoff b (2*d)≤(65/8:ℝ)*d := by unfold Moments.cutoff;linarith
  have hcut : 0<Moments.cutoff b (2*d) := by unfold Moments.cutoff;positivity
  obtain ⟨hs,ht⟩ := small51 ha hm hb (by positivity) hA
  constructor
  · intro k
    filter_upwards [hs k] with t h
    refine h.trans ?_
    unfold shiftedBudget51
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hb.le
    linarith only [mul_le_mul_of_nonneg_left hc hA,mul_nonneg hA hp.le]
  · intro k
    filter_upwards [ht k] with t h
    refine h.trans ?_
    unfold shiftedBudget51
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hb.le
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcut.le hc 2) hA
    linarith only [h₂,mul_nonneg hA (sq_nonneg d)]

#print axioms weighted_twice
#print axioms small51
#print axioms calibrated51
end EHReflect.Resolution.ABudgetCalibration
namespace EHReflect.Resolution.ABudget
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt Path Moments Moments.Completion
open scoped ContDiff
open ABudgetCalibration Tower
theorem joinedPositive51 {a c : Parts → ℝ} {M A b d : ℝ} {D G l : ℕ}
    (hb : 0 < b) (hb1 : b ≤ 1/2) (hd : 0 < d) (hd1 : d ≤ 1/256)
    (hbd : 32*b ≤ d)
    (hD : 1 ≤ 2^D*d) (hA : 0 ≤ A)
    (ha : Completion a M b 0 A)
    (hs : c [1]*switchWindow d = switchMoment a d)
    (hc : Completion c M b (2*d) A) (hmore : Moments51 c M b (2*d) A)
    {w : Word} (hlen : 0 < w.length) (hpos : 0 ∉ w) (ho : Even w.length)
    (hu : Up 2 (grade w:ℝ) G) (hr : w.length ≤ 2^l) (hg : G ≤ 2^l) :
    integralMom c w ≤ 64*(grade w:ℝ)^2*(2^l)^2*shiftedBudget51 A*(2+8*(D:ℝ))*(d^2/b) +
      (256/253)*forwardBudget A*b*(2+Real.log (1/b)) +
      2*(∫ t,a t ∂simplex 2 1)/switchWindow d := by
  obtain ⟨h₁,h₂⟩ := calibrated51 hc hmore hA hb hbd
  have hf := signed_all hc.basic M
  have ht := signed_sym hc.symm M
  have hC := mul_nonneg ((show 0 ≤ shiftedBudget51 A by unfold shiftedBudget51; positivity)) (div_nonneg hd.le hb.le)
  have hd' := Balanced.all hf ht hd hC h₁ h₂ hD
  have hx : (grade w:ℝ) ≤ 2^G := by simpa only [zpow_natCast] using hu.hi
  have ht' := scale_cap_exact (C := shiftedBudget51 A*(d/b)) (b := d) D
  have hh := Coupled.ranked hf ht
    ((mul_nonneg hC hd.le).trans ((show shiftedBudget51 A*(d/b)*d ≤ 2*(shiftedBudget51 A*(d/b))*d by
        linarith only [mul_nonneg hC hd.le]).trans (Balanced.increase hC hd _))) hd' hlen hpos hx hr hg
  rw [← even_moment hc.basic M hlen ho] at hh
  have hcost := (abs_le.mp hh).2.trans (mul_le_mul_of_nonneg_left ht'.le (by positivity))
  have he := bridgePositive hb hb1 hd hd1 hA ha hs
  refine (show integralMom c w ≤ _ from le_trans (le_of_eq (by ring : integralMom c w =
    (integralMom c w - (2*M-c [1])) + (2*M-c [1]))) (add_le_add hcost he)).trans_eq ?_
  ring




#print axioms joinedPositive51
end EHReflect.Resolution.ABudget
