import EHReflect.MarkWeight

/-! The first derivative controls the unmarked square. Each remaining square keeps its factor of r². -/
noncomputable section
namespace EHReflect.Resolution.Marked
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Four SizedLimit

variable {X p : ℕ} {B D H K a r w : ℝ} {F : ℝ → ℝ}

theorem cap_le (hr : 0 < r) (hs : r ≤ 1) (hh : 0 ≤ H) (hd : r*H ≤ D) :
    r^2 * SizedLimit.cap H ≤ SizedLimit.cap D := by
  have ht := mul_nonneg hr.le hh
  have hv : r * (22*(1+H)) ≤ 22*(1+D) := by linarith only [hs,hd]
  have hx := pow_le_pow_left₀ (show 0 ≤ r*(22*(1+H)) by positivity) hv 2
  rw [SizedLimit.cap,SizedLimit.cap,show r^2 * (4*(22*(1+H))^2) = 4*(r*(22*(1+H)))^2 by ring]
  exact mul_le_mul_of_nonneg_left hx (by norm_num)

theorem estimate (h : ShortProfile B 1 w F) (hb : BandRoom X r) (hs : Sized X 1)
    (hh : SmoothCost 7 K F) (hc : SmoothCost 1 D F) (ht : SmoothCost 2 H F)
    (hd : r*H ≤ D) (hv : 132*K ≤ Real.log (pre X)) (hp : p ∈ points X a) :
    factorAt r p * Test.norm X ((boost X a 1 F).slot p) ≤ SizedLimit.cap D := by
  by_cases he : p = 1
  · subst p
    simp only [factorAt,boost,tilted,if_true,one_mul]
    exact (scaled hb.window hs h.ends hh.shorten hc hv).trans_eq (div_one _)
  rw [factorAt,if_neg he]
  have hu := SizedLimit.estimate h hb.window hs hh ht hv hp
  rw [div_one] at hu
  exact (mul_le_mul_of_nonneg_left hu (sq_nonneg r)).trans
    (cap_le hb.pos hb.small.le ht.nn hd)

theorem ready (h : ShortProfile B 1 w F) (hb : BandRoom X r) (hs : Sized X 1)
    (ha : 0 < a) (hh : SmoothCost 7 K F) (hc : SmoothCost 1 D F) (ht : SmoothCost 2 H F)
    (hd : r*H ≤ D) (hv : 132*K ≤ Real.log (pre X)) :
    (batch X a r F).Ready X (B^2) (a+2*w) (3*SizedLimit.cap D) := by
  have hw := hb.window
  refine ⟨points_subset X a,sq_nonneg _,?_,?_,?_⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := pulse_coords hw.log_pos ha (show p ∈ points X a from hp)
    refine ⟨B^2,2*w,(tilt_info h hw hs hp).1,?_,add_le_add_right h₂ _⟩
    change |factorAt r p * pulse X a p| * _ ≤ _
    rw [abs_of_nonneg (mul_nonneg (factor_nn _ _) (pulse_nn _ _ _))]
    apply mul_le_of_le_one_left (sq_nonneg _)
    have hf : factorAt r p ≤ 1 := by
      unfold factorAt
      split
      · exact le_rfl
      · exact pow_le_one₀ hb.pos.le hb.small.le
    exact (mul_le_of_le_one_left (pulse_nn _ _ _) hf).trans h₁
  · exact sum_nonneg fun p hp => mul_nonneg
      (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg p))
        (mul_nonneg (factor_nn _ _) (pulse_nn _ _ _))) (tilt_info h hw hs hp).2.1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (point_mass hw.log_pos ha)
      (by unfold SizedLimit.cap; positivity : 0 ≤ SizedLimit.cap D))
    rw [sum_mul]
    refine sum_le_sum (s:=points X a) ?_
    intro p hp
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (Marked.estimate h hb hs hh hc ht hd hv hp)
      (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg p)) (pulse_nn X a p)))
    simp only [batch]
    ring

#print axioms cap_le
#print axioms estimate
#print axioms ready

end EHReflect.Resolution.Marked
