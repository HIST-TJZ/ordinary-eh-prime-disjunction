import EHReflect.CutsInsert

/-! Keep the square root of the split coordinate when summing the unmarked errors. -/
noncomputable section
namespace EHReflect.Moments.Cuts
open Filter Topology MeasureTheory Set Finset


variable {n : ℕ} {f : Parts → ℝ} {C b s : ℝ} {z : Parts}

theorem scaled_side (h : Strong f b C s z) (hb : 0 < b) :
    AlmostTwo (fun t => |side (scaled f s z) t| ≤ 4*C*√(b/s)*√(secondVal t)) := by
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
  have hr := Real.sqrt_pos.mpr hx
  apply le_of_mul_le_mul_left _ hp
  apply ht.trans_eq
  rw [Real.sqrt_div (div_pos hb hp).le,← mul_div_assoc,div_eq_iff hr.ne']
  calc
    _ = s * (4 * C * √(b / s)) * secondVal t := by ring
    _ = s * (4 * C * √(b / s)) * (√(secondVal t))^2 := by rw [Real.sq_sqrt hx.le]
    _ = _ := by ring

theorem other_bound (h : Strong f b C s z) (ht : TailSym f) (hb : 0 < b)
    {i : ℕ} (hi : i ≤ n) :
    ∀ᵐ t ∂simplex (n+1) 1, |defect (i+1) (scaled f s z) t| ≤
      4*C*√(b/s)*√(t.getD (i+1) 0) := by
  filter_upwards [ae_hold hi zero_le_one le_rfl (scaled_side h hb n),simplex_ae (n+1) 1] with t hx hl
  rw [held_side (scaled_tail ht s z) (show i+1 < t.length by omega)] at hx
  have hv : secondVal (hold i t) = t.getD (i+1) 0 := by
    cases t with
    | nil => simp at hl
    | cons y l => rw [hold_cons]; rfl
  rwa [hv] at hx

theorem roots {t : Parts} (ht : inBox t) (hl : t.length = n+1) (hs : t.sum = 1) :
    (∑ i ∈ range (n+1), √(t.getD i 0)) ≤ √((n:ℝ)+1) := by
  have h := Real.sum_sqrt_mul_sqrt_le (f:=fun i => t.getD i 0) (g:=fun _ => (1:ℝ))
    (range (n+1)) (fun i => (ht.coord i).1) (fun _ => zero_le_one)
  have he := coord_sum t
  rw [hl,hs] at he
  rw [he] at h
  simpa using h

#print axioms scaled_side
#print axioms other_bound
#print axioms roots

end EHReflect.Moments.Cuts
