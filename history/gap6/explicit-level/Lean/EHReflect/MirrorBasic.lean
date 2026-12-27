import EHReflect.SpeedConclusion

/-! A smooth test extending just beyond one half. On odd unit lists it agrees exactly with the rank-one test. -/
noncomputable section
namespace EHReflect.Resolution.Mirror
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

def dual (j : ℕ) (x : ℝ) := 1/2-x + approximant j (1-x)
def sym (j : ℕ) (x : ℝ) := (1/2:ℝ) * (approximant j x + dual j x)
def wide (j : ℕ) := 1/2 + 3*Four.width j/2

theorem dualZero (j : ℕ) {x : ℝ} (h : wide j ≤ x) : dual j x = 0 := by
  unfold wide at h
  rw [dual,approximant,Four.profile_linear (Four.width_pos _) (by linarith only [h])]
  ring

theorem symZero (j : ℕ) {x : ℝ} (h : wide j ≤ x) : sym j x = 0 := by
  have hx : 1/2-Four.width j/2 ≤ x := by
    unfold wide at h
    linarith only [h,Four.width_pos j]
  rw [sym,dualZero j h,approximant,Four.profile_zero (Four.width_pos _) hx,add_zero,mul_zero]

theorem symEnds (j : ℕ) : Short.Ends (sym j) := by
  intro x hx
  apply symZero
  unfold wide
  linarith only [hx,Four.width_le j]

theorem dualBound (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : |dual j x| ≤ 1 := by
  by_cases hw : wide j ≤ x
  · rw [dualZero j hw,abs_zero];exact zero_le_one
  have hv : x ≤ 1 := by unfold wide at hw;linarith only [hw,Four.width_le j]
  have hp := Four.width_pos j
  have he : Four.width j * location (Four.width j) (1-x) = x-1/2 := by
    rw [location,mul_div_cancel₀ _ hp.ne']
    ring
  let t := location (Four.width j) (1-x)-1/2
  have hf : dual j x = (1/2-x)*(1-Real.smoothTransition t) := by
    rw [dual,approximant,Four.profile,turn,← mul_assoc,he]
    unfold t
    ring
  rw [hf,abs_mul]
  have hj := Real.smoothTransition.le_one t
  rw [abs_of_nonneg (sub_nonneg.mpr hj)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (Real.smoothTransition.nonneg _))).trans
    (abs_le.mpr ⟨by linarith only [hv],by linarith only [hx]⟩)

theorem symBound (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : |sym j x| ≤ 1 := by
  rw [sym,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add (approximant_le j hx) (dualBound j hx))) (by norm_num)).trans
      (by norm_num)

theorem symQ (n : ℕ) {l : Parts} (hl : posList l) {x : ℝ} (hx : 0 ≤ x) :
    |diff l (sym n) x| ≤ 2^l.length := by
  induction l generalizing x with
  | nil => simpa using symBound n hx
  | cons t l ih =>
    obtain ⟨ht,hl'⟩ := List.forall_mem_cons.mp hl
    rw [diff_cons,List.length_cons,pow_succ,mul_two]
    exact (abs_sub _ _).trans (add_le_add (ih hl' hx) (ih hl' (add_nonneg hx ht.le)))

theorem symReflect (j : ℕ) (x : ℝ) : sym j x - sym j (1-x) = 1/2-x := by
  simp only [sym,dual,sub_sub_cancel]
  ring

theorem symOdd (j : ℕ) (l : Parts) (h : l.sum = 1) (ho : Odd l.length) :
    Q (sym j) l = Four.single l := by
  have hr := Q_reflect l (sym j)
  rw [h, ho.neg_one_pow] at hr
  have hd := diff_sub l (sym j) (fun v => sym j (1-v)) 0
  have hf : (fun v => sym j v - sym j (1-v)) = fun v : ℝ => 1/2-v :=
    funext (symReflect j)
  rw [hf] at hd
  have ht := diff_sub l half (fun v => half (1-v)) 0
  rw [show (fun v => half v - half (1-v)) = fun v : ℝ => 1/2-v from funext half_reflection] at ht
  have hz := Q_reflect l half
  rw [h,ho.neg_one_pow] at hz
  unfold Q at hr hz
  rw [hr] at hd
  rw [hz] at ht
  rw [Four.single,← Q_half_rankOne h ho]
  unfold Q
  linarith only [hd,ht]

#print axioms symEnds
#print axioms symBound
#print axioms symQ
#print axioms symOdd

end EHReflect.Resolution.Mirror
