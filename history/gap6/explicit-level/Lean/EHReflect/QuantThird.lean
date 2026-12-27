import EHReflect.QuantFace

/-! A two-width upper bound for the three-part forward mass. The finer
width is chosen only after the rank-three tail has been fixed. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Topology MeasureTheory Limit Moments Set Path Arithmetic

variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {δ : ℝ} {r : Rates}
    {m p : ℕ} {a c : Parts → ℝ} {t τ : ℝ} {s : Bool}

theorem width_tiny (hm : 2 ≤ m) : width m ≤ 1/256 := by
  have h : width m ≤ rad m ^ 8 :=
    pow_le_pow_of_le_one (rad_pos hm).le (rad_one hm) (show 8 ≤ 64 by decide)
  exact h.trans ((pow_le_pow_left₀ (rad_pos hm).le (rad_half hm) 8).trans (by norm_num))

theorem band_tiny (hm : 2 ≤ m) : band m ≤ 1/256 := by
  have h : band m ≤ rad m ^ 8 :=
    pow_le_pow_of_le_one (rad_pos hm).le (rad_one hm) (show 8 ≤ 50 by decide)
  exact h.trans ((pow_le_pow_left₀ (rad_pos hm).le (rad_half hm) 8).trans (by norm_num))

theorem at_step (hm : 2 ≤ m) : Step m := by
  refine ⟨hm,?_⟩
  rw [changeWidth]
  linarith only [width_tiny hm,band_tiny hm]

theorem at_three (hm : 2 ≤ m) : 50*width m*Four.rankFactor 2 ≤ 1 := by
  norm_num [Four.rankFactor]
  linarith only [width_tiny hm]

structure FrontData (u : Ultrafilter ℕ) (T : Tables β) (r : Rates)
    (s : Bool) (m : ℕ) (a : Parts → ℝ) : Prop where
  family : Family u (samples (T.forward s) first last (width m) (width m)) (r.A/width m) a
  done : Completion a (T.mean m) (width m) 0 r.A
  missing : a [1] = 0

theorem front_exists (he : Evidence u r δ T) (s : Bool)
    (hm : 2 ≤ m) (hd : δ ≤ width m) : ∃ a, FrontData u T r s m a := by
  have hh := he.forward_fixed s m (at_step hm) hd
  have hp := he.front s
  obtain ⟨a,hf,ha⟩ := fixed_density (show 0 < width m + 0 by simpa using width_pos hm)
    hh.main forwardFacing hp.pos hp.unit hp.ordered hh.upper hh.poly
  rw [add_zero] at hf
  exact ⟨a,hf,ha,hf.noFirst (he.absent s)⟩

theorem weighted_mass_le {f : Parts → ℝ} {n : ℕ} (hf : Almost (fun l => 0 ≤ f l)) :
    productMass f n ≤ integralMom f (ones (n+1)) := by
  rw [product_moment]
  apply le_mul_of_one_le_left (product_nonneg hf n)
  unfold weight
  exact_mod_cast Nat.factorial_pos _

def oddCost (A : ℝ) := 16*(6:ℝ)^4*Completion.budget A

theorem fine_third (hp : 2 ≤ p) (hc : FrontData u T r s p c) :
    productMass c 2 ≤ oddCost r.A * rad p := by
  have h := forward_odd hp r.nn hc.done hc.missing (w:=ones 3)
    (by simp) (ones_pos 3) (by simp [show Odd 3 from ⟨1,rfl⟩])
  apply (weighted_mass_le hc.done.positive).trans
  refine (le_abs_self _).trans (h.trans_eq ?_)
  rw [ones_grade]
  norm_num [oddCost]

def thirdBill (r : Rates) (m p : ℕ) (τ : ℝ) :=
  6*(τ/width m)^2*r.thirdCost m + coarse τ * (oddCost r.A * rad p)

theorem pay_third (he : Evidence u r δ T) (hm : 2 ≤ m) (hp : 2 ≤ p)
    (hd : δ ≤ width p) (hτ : 0 < τ) (hτ' : τ ≤ 1/64) (hw : width p ≤ τ)
    (ha : FrontData u T r s m a) : productMass a 2 ≤ thirdBill r m p τ := by
  obtain ⟨c,hc⟩ := front_exists he s hp hd
  have hq := he.front s
  have h₁ := ha.family.product hq.unit (width_pos hm) (at_three hm)
  have h₂ := hc.family.product hq.unit (width_pos hp) (at_three hp)
  have h₃ := (h₂.const_mul (coarse τ)).const_add (6*(τ/width m)^2*r.thirdCost m)
  refine le_trans (le_of_tendsto_of_tendsto h₁ h₃ ?_)
    (add_le_add_left (mul_le_mul_of_nonneg_left (fine_third hp hc) (coarse_nn τ)) _)
  filter_upwards [hq.pos,he.other s 1 one_pos,he.smallThird (hd.trans (hw.trans hτ'))
    s m (at_step hm) τ hτ hτ'] with i hi hu ht
  exact (compare_rows hi hu hτ (by linarith) (width_pos hp) hw (width m)).trans
    (add_le_add_right ht _)

def plainBill (r : Rates) (m p : ℕ) (t τ : ℝ) :=
  r.A/width m*(3*t) + (t^3)⁻¹ * thirdBill r m p τ

theorem pay_plain (he : Evidence u r δ T) (hm : 2 ≤ m) (hp : 2 ≤ p)
    (hd : δ ≤ width p) (hτ : 0 < τ) (hτ' : τ ≤ 1/64) (hw : width p ≤ τ)
    (ht : 0 < t) (ht' : t ≤ 1)
    (ha : FrontData u T r s m a) : (∫ l, a l ∂simplex 2 1) ≤ plainBill r m p t τ := by
  exact (third_unweight ha.done.basic ha.done.positive
    (Eventually.of_forall fun l => (ha.family.bounds l).2)
    (div_nonneg r.nn (width_pos hm).le) ht ht').trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (pay_third he hm hp hd hτ hτ' hw ha)
      (by positivity)) _)

#print axioms fine_third
#print axioms pay_plain
end EHReflect.Resolution
