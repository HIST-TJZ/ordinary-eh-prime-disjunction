import EHReflect.ShortProfile

/-! Smooth truncation at width h and a complementary profile of
scale 2h. The latter has support strictly inside the unit interval. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology
open scoped ContDiff

def clipTail (x : ℝ) := Real.smoothTransition (3-2*x)
def shortPower (j : ℕ) (y h : ℝ) := shortPart j y h clipTail
def reversePower (j : ℕ) (x : ℝ) := (2*x)^j * clipTail (2*x)
def slide (G : ℝ → ℝ) (t x : ℝ) := G (x+t)

variable {j k : ℕ} {B s h y t : ℝ} {F : ℝ → ℝ}

theorem slide_cost (hf : SmoothCost k B F) (ht : 0 ≤ t) : SmoothCost k B (slide F t) := by
  induction k generalizing F with
  | zero =>
    exact ⟨hf.cont.comp (continuous_id.add continuous_const),
      fun x hx => hf.bound _ (add_nonneg hx ht)⟩
  | succ k ih =>
    obtain ⟨g,hg,hc⟩ := hf.2
    refine ⟨fun x hx => hf.bound _ (add_nonneg hx ht),slide g t,fun x => ?_,ih hc⟩
    have hn := (hg (x+t)).comp x ((hasDerivAt_id' x).add_const t)
    simpa only [mul_one,slide,Function.comp_def] using hn

theorem clipTail_smooth : ContDiff ℝ ∞ clipTail :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem clipTail_zero (ht : 3/2 ≤ t) : clipTail t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem clipTail_one (ht : t ≤ 1) : clipTail t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem reverse_smooth (j : ℕ) : ContDiff ℝ ∞ (reversePower j) :=
  ((contDiff_const.mul contDiff_id).pow j).mul
    (clipTail_smooth.comp (contDiff_const.mul contDiff_id))

theorem reverse_zero (j : ℕ) (x : ℝ) (hx : 3/4 < x) : reversePower j x = 0 := by
  rw [reversePower,clipTail_zero (by linarith : 3/2 ≤ 2*x),mul_zero]

theorem short_smooth (j : ℕ) (y h : ℝ) : ContDiff ℝ ∞ (shortPower j y h) :=
  ((contDiff_const.sub contDiff_id).pow j).mul
    (contDiff_const.sub (clipTail_smooth.comp ((contDiff_const.sub contDiff_id).div_const _)))

theorem short_zero (j : ℕ) (hh : 0 < h) {x : ℝ} (hx : y-h ≤ x) :
    shortPower j y h x = 0 := by
  rw [shortPower,shortPart,clipTail_one ((div_le_one hh).mpr (by linarith : y-x ≤ h)),
    sub_self,mul_zero]

theorem short_ends (j : ℕ) (hh : 0 < h) (hy : y ≤ 1) : Ends (shortPower j y h) :=
  fun _ hx => short_zero j hh (by linarith)

theorem short_cost (j : ℕ) (hh : 0 < h) :
    ∃ B, ∀ y, y ≤ 1 → SmoothCost 6 B (shortPower j y h) := by
  obtain ⟨B,hB⟩ := Four.smooth_cost (short_smooth j 1 h)
    (fun x hx => short_zero j hh hx.le) 6
  refine ⟨B,fun y hy => ?_⟩
  have he : shortPower j y h = slide (shortPower j 1 h) (1-y) := by
    funext x
    simp only [slide,shortPower,shortPart,show 1-(x+(1-y)) = y-x by ring]
  rw [he]
  exact slide_cost hB (sub_nonneg.mpr hy)

theorem reverse_cost (j : ℕ) : ∃ B, ∀ s : ℝ, 0 < s →
    ShortProfile B s s (reversePower j) ∧
    ∀ t : ℝ, 0 ≤ t → ShortProfile B s s (slide (deriv (reversePower j)) t) := by
  obtain ⟨B,hB⟩ := Four.smooth_cost (reverse_smooth j) (reverse_zero j) 5
  have hd := (contDiff_infty_iff_deriv.mp (reverse_smooth j)).2
  have hz := Four.zero_deriv_tail (reverse_zero j)
  obtain ⟨C,hC⟩ := Four.smooth_cost hd hz 5
  have hp {G : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (hg : Ends G)
      (hc : SmoothCost 5 (max B C) G) : ShortProfile (max B C) s s G :=
    ⟨hs,hg,hc,fun _ hx => hg _ ((one_le_div hs).mpr hx.le)⟩
  refine ⟨max B C,fun s hs => ⟨hp hs (fun x hx => reverse_zero j _ (by linarith))
    (hB.mono (le_max_left _ _)),fun t ht => ?_⟩⟩
  exact hp hs (fun x hx => hz (x+t) (by linarith))
    ((slide_cost hC ht).mono (le_max_right _ _))

#print axioms reverse_cost
#print axioms short_cost
end EHReflect.Arithmetic
