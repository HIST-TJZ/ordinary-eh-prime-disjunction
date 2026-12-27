import EHReflect.FloorWidth

/-! At fixed X one and the same finite range covers all real
residual integers, including the residual 1. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit Filter Topology Four

structure InScale (X : ℕ) (r : ℝ) (T i : ℕ) : Prop where
  bottom_le : i = 0 ∨ bottom X T ≤ bandTop r i
  lower : bandTop r i / 4 ≤ bottom X T

variable {X T i j : ℕ} {r s : ℝ}

theorem BandRoom.cover (h : BandRoom X r) :
    ∃ N : ℕ, ∀ T, ResidualInt X T → ∃ i ∈ range N, InScale X r T i := by
  have hp := (floor_size h.window).pos
  obtain ⟨n,hn⟩ := ((bandTop_limit r).eventually (gt_mem_nhds hp)).exists
  refine ⟨n+1,fun T ht => ?_⟩
  have he : ∃ i, bandTop r i/4 ≤ bottom X T := by
    refine ⟨n,le_trans ?_ (bottom_lower h.window ht)⟩
    change bandTop r n < floorWidth X at hn
    linarith
  have hl : Nat.find he ≤ n := Nat.find_min' he (by
    change bandTop r n < floorWidth X at hn
    linarith only [bottom_lower h.window ht,hp,hn])
  refine ⟨Nat.find he,mem_range.mpr (Nat.lt_succ_of_le hl),?_,Nat.find_spec he⟩
  rcases eq_or_ne (Nat.find he) 0 with h₀|h₀
  · exact Or.inl h₀
  right
  have hi : Nat.find he - 1 < Nat.find he := by omega
  have hh := lt_of_not_ge (Nat.find_min he hi)
  rw [← bandTop_next,Nat.sub_add_cancel (by omega)] at hh
  exact hh.le

theorem InScale.small (hi : InScale X r T i) (hr : 0 < r)
    (ht : bottom X T < bandTop r j/4) : j ≤ i := by
  by_contra! hh
  exact (not_le.mpr ht) ((div_le_div_of_nonneg_right (bandTop_mono hr hh.le)
    (by norm_num)).trans hi.lower)

theorem InScale.square (hi : InScale X r T i) (hr : BandRoom X r)
    (ht : ResidualInt X T) (hs : r ≤ s) (F : ℝ → ℝ) :
    (weightAt X s F T)^2 ≤ (dy i)^4 * boostAt X (bandTop r i) s F T := by
  rcases hi.bottom_le with h|h
  · subst i
    simpa only [dy,pow_zero,one_pow,one_mul] using boost_plain X T (bandTop r 0) s F
  have hu := bandTop_pos hr.pos i
  have hv := hr.pos.trans_le hs
  refine (boost_gain hr.window.log_pos hv hu ((bandTop_le hr.pos i).trans_lt hr.small)
    ht h F).trans (mul_le_mul_of_nonneg_right ?_ (boost_nonneg _ _ _ _ _))
  rw [show 4 = 2*2 by decide, pow_mul]
  apply pow_le_pow_left₀ (div_nonneg hu.le hv.le)
  rw [div_le_iff₀ hv,bandTop,mul_comm (_^2)]
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

theorem InScale.rough (hi : InScale X r T i) (hr : BandRoom X r) (ht : ResidualInt X T) :
    shieldAt X (bandFloor X r i) T = 1 := bandFloor_one hr ht hi.lower

#print axioms BandRoom.cover
#print axioms InScale.square
end EHReflect.Arithmetic
