import EHReflect.Strong

/-! Rescaled moment estimates are independent of the dimension of the frozen prefix. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set

variable {f : Parts → ℝ} {b C s : ℝ} {z : Parts}

theorem error_scaled (t : Parts) (ht : 0 < t.length) :
    s * error (scaled f s z) t = error f (dilate s t++z) := by
  cases t with
  | nil => simp at ht
  | cons y l =>
    have hh := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=y)
      (fun u => f (u::(s*y-u)::(dilate s l++z))) s
    simp only [smul_eq_mul,mul_zero,← mul_sub] at hh
    simp only [scaled,dilate_cons,List.cons_append,error_eq,mul_sub]
    simp only [mul_sub] at hh
    rw [hh,mul_assoc]

theorem side_scaled (t : Parts) (ht : 2 ≤ t.length) :
    s * side (scaled f s z) t = side f (dilate s t++z) := by
  cases t with
  | nil => simp at ht
  | cons y l =>
    cases l with
    | nil => simp at ht
    | cons x l =>
      have hh := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=x)
        (fun u => f (s*y::u::(s*x-u)::(dilate s l++z))) s
      simp only [smul_eq_mul,mul_zero] at hh
      simp only [scaled,dilate_cons,List.cons_append,side_eq,mul_sub]
      rw [hh,mul_assoc]

theorem Strong.scaled_head (h : Strong f b C s z) :
    Almost (fun t => |error (scaled f s z) t| ≤ C*(b/s)) := by
  intro n
  have hp := h.pos
  filter_upwards [scale_ae (P:=fun t => |error f (t++z)| ≤ C*b) hp h.le (h.head n),
    simplex_ae n 1] with t ht hh
  rw [← error_scaled t (by omega),abs_mul,abs_of_pos hp] at ht
  rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm]
  exact ht

theorem Strong.scaled_side (h : Strong f b C s z) (hb : 0 < b) (hC : 0 ≤ C) :
    AlmostTwo (fun t => |side (scaled f s z) t| ≤ 4*C*√(b/s)) := by
  intro n
  have hp := h.pos
  filter_upwards [scale_ae (P:=fun t => |side f (t++z)| ≤ 4*(C*secondVal (t++z))*√(b/secondVal (t++z)))
      hp h.le (h.other n),first_pair_good n] with t ht hh
  have hv : secondVal (dilate s t++z) = s*secondVal t := by
    apply pair_ind hh.1 hh.2.1
    intro y _ x _ l _
    simp [secondVal]
  rw [← side_scaled t hh.1,abs_mul,abs_of_pos hp,hv,div_mul_eq_div_div] at ht
  have hx := hh.2.2.2
  have he := side_bound_sqrt (div_pos hb hp) hC hx (hh.2.1.coord 1).2
  apply le_of_mul_le_mul_left _ hp
  refine ht.trans ?_
  have hr := mul_le_mul_of_nonneg_left he hp.le
  linarith only [hr]

theorem Strong.scaled_split (h : Strong f b C s z) (hs : TailSym f)
    (hb : 0 < b) (hb' : b ≤ s) (hC : 0 ≤ C) : Pointwise (scaled f s z) (4*C*√(b/s)) := by
  intro k i hi
  cases i with
  | zero =>
    filter_upwards [h.scaled_head k] with t ht
    have h₁ := div_pos hb h.pos
    have h₂ := (div_le_one h.pos).mpr hb'
    have hp : b/s ≤ √(b/s) := by nlinarith [Real.sqrt_pos.mpr h₁,Real.sq_sqrt h₁.le]
    exact ht.trans (by nlinarith [mul_le_mul_of_nonneg_left hp hC])
  | succ i =>
    cases k with
    | zero => omega
    | succ n =>
      filter_upwards [ae_hold (show i ≤ n by omega) zero_le_one le_rfl (h.scaled_side hb hC n),
        simplex_ae (n+1) 1] with t ht h'
      rw [held_side (scaled_tail hs s z) (show i+1 < t.length by omega)] at ht
      exact ht

theorem Strong.scaled_moment (h : Strong f b C s z) (hf : AllTests f) (hs : TailSym f)
    (hb : 0 < b) (hb' : b ≤ s) (hC : 0 ≤ C) {w : Word} (hw : 0 < w.length) :
    |integralMom (scaled f s z) w - scaled f s z [1]| ≤ 8*(grade w:ℝ)^2*C*√(b/s) := by
  have hp := h.pos
  have he := (h.scaled_split hs hb hb' hC).control (h.all hf) (by positivity) (grade w)
  have hg := uniform_stability (by positivity) he w hw le_rfl
  rw [value_single] at hg
  exact hg.trans_eq (by ring)

#print axioms Strong.scaled_moment
end EHReflect.Moments
