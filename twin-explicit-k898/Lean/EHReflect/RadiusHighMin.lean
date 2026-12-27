import EHReflect.RadiusFastProfile
import EHReflect.TiltHigh
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology Set Finset Grid Four Mirror Moments Tilt Limit

theorem diff_global_bound {F : ℝ→ℝ} {B : ℝ} (h : ∀ x, |F x|≤B)
    (l : Parts) (x : ℝ) : |diff l F x|≤2^l.length*B := by
  induction l generalizing x with
  | nil => simpa using h x
  | cons a l ih =>
    rw [diff_cons,List.length_cons,pow_succ']
    exact (abs_sub _ _).trans (by linarith only [ih x,ih (x+a)])

theorem least_lt_one_mem {l : Parts} (h : least l<1) : least l∈l := by
  induction l with
  | nil => simp [least] at h
  | cons a l ih =>
    rw [least] at h ⊢
    rcases le_total a (least l) with hh|hh
    · rw [min_eq_left hh];exact List.mem_cons_self
    · rw [min_eq_right hh] at h ⊢
      exact List.mem_cons_of_mem a (ih h)

theorem step_lip_global {F : ℝ→ℝ} {B a : ℝ} (hF : ∀ x, HasDerivAt F (deriv F x) x)
    (hB : ∀ x, |deriv F x|≤B) (ha : 0≤a) (x : ℝ) : |stepDiff F a x|≤B*a := by
  have hh : |F (x+a)-F x|≤B*|(x+a)-x| := by
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => (hF t).differentiableAt)
        (fun t _ => by rw [Real.norm_eq_abs];exact hB t)
        (mem_univ x) (mem_univ (x+a))
  rw [show x+a-x=a by ring,abs_of_nonneg ha] at hh
  simpa [stepDiff,abs_sub_comm] using hh

theorem Q_least_global {F : ℝ→ℝ} {l : Parts} (hF : ∀ x, HasDerivAt F (deriv F x) x)
    (hB : ∀ x, |deriv F x|≤4) (hl : posList l) (h : least l<1) :
    |Q F l|≤(2:ℝ)^l.length*(2*least l) := by
  classical
  have hm := least_lt_one_mem h
  have hp : l.Perm (least l :: l.erase (least l)) := List.perm_cons_erase hm
  have he := hp.length_eq
  rw [List.length_cons] at he
  rw [Q_perm hp F,Q_cons_diff]
  have hh := diff_global_bound (step_lip_global hF hB (hl _ hm).le) (l.erase (least l)) 0
  change |Q (stepDiff F (least l)) (l.erase (least l))|≤_ at hh
  rw [he,pow_succ]
  exact hh.trans_eq (by ring)

theorem Q_sym_least {l : Parts} (hl : posList l) (h : least l<1) (j : ℕ) :
    |Q (sym j) l|≤(2:ℝ)^l.length*(2*least l) := by
  apply Q_least_global (sym_bend_small j).first _ hl h
  intro x
  obtain ⟨h1,h2⟩ := sym_range j x
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Q_approx_least {l : Parts} (hl : posList l) (h : least l<1) (j : ℕ) :
    |Q (approximant j) l|≤(2:ℝ)^l.length*(2*least l) := by
  apply Q_least_global (approx_bend j).first _ hl h
  intro x
  obtain ⟨h1,h2⟩ := approx_range j x
  exact abs_le.mpr ⟨by linarith,by linarith⟩
#print axioms Q_sym_least
#print axioms Q_approx_least
end EHReflect.Resolution.Radius
