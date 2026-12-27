import EHReflect.BatchEstimate

/-! All dyadic levels are permitted, even below the presieve cutoff.
There the opposite roughness condition can use the cutoff itself. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology Four

def floorWidth (X : ℕ) := Real.log (pre X)/Real.log X
def bandTop (r : ℝ) (i : ℕ) := r * (dy i)^2
def bandFloor (X : ℕ) (r : ℝ) (i : ℕ) := max (floorWidth X) (bandTop r i/4)

structure BandRoom (X : ℕ) (r : ℝ) : Prop where
  window : Window X (pre X)
  cut : floorWidth X ≤ r
  small : r < 1

variable {X T : ℕ} {r : ℝ} {i j : ℕ}

theorem floor_size (hw : Window X (pre X)) : Sized X (floorWidth X) := by
  have h₁ : 0 < Real.log (pre X) := zero_lt_one.trans_le hw.lower
  have he : floorWidth X * Real.log X = Real.log (pre X) :=
    div_mul_cancel₀ _ hw.log_pos.ne'
  exact ⟨div_pos h₁ hw.log_pos,(div_le_one hw.log_pos).mpr
    (Real.log_le_log hw.pos (by exact_mod_cast hw.le)),hw.lower.trans he.ge,by linarith⟩

theorem bandTop_pos (hr : 0 < r) (i : ℕ) : 0 < bandTop r i :=
  mul_pos hr (pow_pos (dy_pos _) _)

theorem bandTop_le (hr : 0 < r) (i : ℕ) : bandTop r i ≤ r :=
  mul_le_of_le_one_right hr.le (pow_le_one₀ (dy_pos i).le (dy_le i))

theorem bandTop_mono (hr : 0 < r) (h : i ≤ j) : bandTop r j ≤ bandTop r i :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dy_pos _).le (dy_mono h) _) hr.le

theorem bandTop_next (r : ℝ) (i : ℕ) : bandTop r (i+1) = bandTop r i/4 := by
  rw [bandTop,bandTop,dy_succ,low]
  ring

theorem bandTop_limit (r : ℝ) : Tendsto (bandTop r) atTop (𝓝 0) := by
  simpa only [bandTop,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero] using
    (dy_zero.pow 2).const_mul r

theorem room_eventual (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ X in atTop, BandRoom X r :=
  (window_eventual.and (pre_ratio.eventually (gt_mem_nhds hr))).mono fun _ h =>
    ⟨h.1,h.2.le,hr'⟩

theorem BandRoom.pos (h : BandRoom X r) : 0 < r := (floor_size h.window).pos.trans_le h.cut
theorem BandRoom.le (h : BandRoom X r) (i : ℕ) : bandFloor X r i ≤ r :=
  max_le h.cut (by linarith only [bandTop_le h.pos i,h.pos])
theorem BandRoom.size (h : BandRoom X r) (i : ℕ) : Sized X (bandFloor X r i) :=
  (floor_size h.window).up (le_max_left _ _) ((h.le i).trans h.small.le)

theorem bottom_lower (hw : Window X (pre X)) (ht : ResidualInt X T) :
    floorWidth X ≤ bottom X T := by
  apply (least_ge (floor_size hw).le).mpr
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have hh := (large_mem.mp (ht.primes_mem (mem_toList.mp hp))).2.2
  exact div_le_div_of_nonneg_right
    (Real.log_le_log hw.pos (by exact_mod_cast hh.le)) hw.log_pos.le

theorem bandFloor_one (h : BandRoom X r) (ht : ResidualInt X T)
    (hl : bandTop r i/4 ≤ bottom X T) :
    shieldAt X (bandFloor X r i) T = 1 :=
  square_rough (h.size i).pos (h.size i).le (max_le (bottom_lower h.window ht) hl)

theorem bandFloor_ratio (h : BandRoom X r) {C : ℝ} (hC : 0 ≤ C) (i : ℕ) :
    (dy i)^2 * (C / bandFloor X r i) ≤ 4*C/r := by
  have hh : r * (dy i)^2/4 ≤ bandFloor X r i := le_max_right _ _
  rw [← mul_div_assoc,div_le_div_iff₀ (h.size i).pos h.pos]
  nlinarith only [mul_le_mul_of_nonneg_right hh hC]

#print axioms bandFloor_one
#print axioms bandFloor_ratio
end EHReflect.Arithmetic
