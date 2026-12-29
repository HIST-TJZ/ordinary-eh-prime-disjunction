import EHReflect.PreScale

/-! Errors smaller than every fixed logarithmic power, always in the
outer variable X. This convention has no uniformity in the exponent. -/
noncomputable section
namespace EHReflect.Short
open Filter Topology

abbrev Scale := ℕ → ℝ

def Rapid (f : Scale) := ∀ k : ℕ, ∀ᶠ X : ℕ in atTop, |f X| * (logOne X)^k ≤ 1
def Slow (f : Scale) := ∃ k : ℕ, ∀ᶠ X : ℕ in atTop, |f X| ≤ (logOne X)^k

variable {f g : Scale}

theorem logOne_top : Tendsto logOne atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) log_top

theorem logOne_pos (X : ℕ) : 0 < logOne X := zero_lt_one.trans_le (logOne_ge X)

theorem Slow.mono (h : Slow g) (hh : ∀ᶠ X in atTop, |f X| ≤ |g X|) : Slow f := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, (hh.and hk).mono fun _ h => h.1.trans h.2⟩

theorem Slow.constant (a : ℝ) : Slow (fun _ => a) :=
  ⟨1, (logOne_top.eventually (eventually_ge_atTop |a|)).mono fun _ h => by simpa using h⟩

theorem Slow.log : Slow logOne :=
  ⟨1,Eventually.of_forall fun X => by rw [pow_one,abs_of_pos (logOne_pos X)]⟩

theorem Slow.mul (h : Slow f) (h' : Slow g) : Slow (fun X => f X * g X) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  refine ⟨k+l,?_⟩
  filter_upwards [hk,hl] with X ha hb
  rw [abs_mul,pow_add]
  exact mul_le_mul ha hb (abs_nonneg _) (pow_nonneg (logOne_pos X).le _)

theorem Slow.pow (h : Slow f) (n : ℕ) : Slow (fun X => f X ^ n) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k*n,?_⟩
  filter_upwards [hk] with X ha
  rw [abs_pow,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) ha _

theorem Slow.plus (h : Slow f) (h' : Slow g) : Slow (fun X => f X + g X) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  refine ⟨max k l+1,?_⟩
  filter_upwards [hk,hl,logOne_top.eventually (eventually_ge_atTop 2)] with X ha hb ht
  have h₁ := ha.trans (pow_le_pow_right₀ (logOne_ge X) (le_max_left k l))
  have h₂ := hb.trans (pow_le_pow_right₀ (logOne_ge X) (le_max_right k l))
  rw [pow_succ]
  have hn := pow_nonneg (logOne_pos X).le (max k l)
  exact (abs_add_le _ _).trans (by nlinarith)

theorem Rapid.mono (h : Rapid g) (hh : ∀ᶠ X in atTop, |f X| ≤ |g X|) : Rapid f := by
  intro k
  filter_upwards [h k,hh] with X ha hb
  exact (mul_le_mul_of_nonneg_right hb (pow_nonneg (logOne_pos X).le _)).trans ha

theorem Rapid.to_zero (h : Rapid f) : Tendsto f atTop (𝓝 0) := by
  have ht : Tendsto (fun X => 1/logOne X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logOne_top
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h 1,ht.eventually (gt_mem_nhds hε)] with X ha hb
  rw [Real.dist_eq,sub_zero]
  rw [pow_one] at ha
  exact ((le_div_iff₀ (logOne_pos X)).mpr ha).trans_lt hb

theorem Rapid.slow (h : Rapid f) : Slow f :=
  ⟨0,(h 0).mono fun X hx => by simpa only [pow_zero,mul_one] using hx⟩

theorem Rapid.mul (h : Rapid f) (h' : Slow g) : Rapid (fun X => f X * g X) := by
  obtain ⟨l,hl⟩ := h'
  intro k
  filter_upwards [h (l+k),hl] with X ha hb
  rw [abs_mul,mul_assoc]
  rw [pow_add] at ha
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb
    (pow_nonneg (logOne_pos X).le _)) (abs_nonneg _)).trans ha

theorem Slow.times (h : Slow f) (h' : Rapid g) : Rapid (fun X => f X * g X) := by
  simpa only [mul_comm] using h'.mul h

theorem Rapid.plus (h : Rapid f) (h' : Rapid g) : Rapid (fun X => f X + g X) := by
  intro k
  filter_upwards [h (k+1),h' (k+1),logOne_top.eventually (eventually_ge_atTop 2)] with X ha hb ht
  have hp := logOne_pos X
  rw [pow_succ,← mul_assoc] at ha hb
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hp.le _)).trans ?_
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul,add_mul,one_mul]
  linarith

theorem Rapid.sqrt (h : Rapid f) : Rapid (fun X => Real.sqrt (f X)) := by
  intro k
  filter_upwards [h (k*2)] with X ha
  rw [pow_mul] at ha
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le_one
  rw [mul_pow,sq_abs,one_pow]
  rcases le_total 0 (f X) with h₁ | h₁
  · rw [Real.sq_sqrt h₁]
    rwa [abs_of_nonneg h₁] at ha
  · simp only [Real.sqrt_eq_zero_of_nonpos h₁,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_le_one]

theorem Rapid.preInv : Rapid (fun X => 1/(pre X:ℝ)) := by
  intro k
  have he : Tendsto (fun X : ℕ => (2:ℝ)^k * ((Real.log X)^k / pre X)) atTop (𝓝 0) :=
    by simpa only [mul_zero] using (pre_saves k).const_mul ((2:ℝ)^k)
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),
    log_top.eventually (eventually_ge_atTop 1)] with X ha hl
  have hp : (0:ℝ) < pre X := by exact_mod_cast pre_pos X
  rw [abs_of_pos (by positivity : 0 < 1/(pre X:ℝ)),one_div,inv_mul_eq_div]
  rw [← mul_div_assoc,← mul_pow] at ha
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (logOne_pos X).le
    (show logOne X ≤ 2*Real.log X by unfold logOne; linarith) _) hp.le).trans ha.le

theorem Rapid.sizeInv : Rapid (fun X : ℕ => 1/(X:ℝ)) := by
  apply Rapid.preInv.mono
  filter_upwards [window_eventual] with X h
  rw [abs_of_pos (one_div_pos.mpr h.pos),abs_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg X))]
  exact one_div_le_one_div_of_le h.pos (by exact_mod_cast h.le)

#print axioms Rapid.preInv
#print axioms Rapid.to_zero
end EHReflect.Short
