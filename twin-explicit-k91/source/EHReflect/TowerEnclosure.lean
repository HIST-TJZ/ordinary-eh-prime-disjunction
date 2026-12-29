import EHReflect.QuantConclusion

/-! Signed power envelopes for real numbers. Keeping the exponent
separate avoids evaluating any large integer powers during elaboration. -/
noncomputable section
namespace EHReflect.Resolution.Tower
open Path Arithmetic Limit Short

structure Up (B x : ℝ) (a : ℤ) : Prop where
  base : 2 ≤ B
  nn : 0 ≤ x
  hi : x ≤ B ^ a

structure Down (B x : ℝ) (a : ℤ) : Prop where
  base : 2 ≤ B
  lo : B ^ a ≤ x

variable {B x y : ℝ} {a b c : ℤ}

theorem baseOne (h : 2 ≤ B) : 1 ≤ B := le_trans (by norm_num) h
theorem basePos (h : 2 ≤ B) : 0 < B := lt_of_lt_of_le zero_lt_one (baseOne h)

theorem Up.raise (u : Up B x a) (h : a ≤ b) : Up B x b :=
  ⟨u.base,u.nn,u.hi.trans (zpow_le_zpow_right₀ (baseOne u.base) h)⟩

theorem Down.lower (u : Down B x a) (h : b ≤ a) : Down B x b :=
  ⟨u.base,(zpow_le_zpow_right₀ (baseOne u.base) h).trans u.lo⟩

theorem Down.pos (u : Down B x a) : 0 < x := (zpow_pos (basePos u.base) a).trans_le u.lo

theorem Up.le (u : Up B x a) (v : Down B y b) (h : a ≤ b) : x ≤ y :=
  (u.raise h).hi.trans v.lo

theorem Up.leOne (u : Up B x a) (h : a ≤ 0) : x ≤ 1 := by
  simpa only [zpow_zero] using (u.raise h).hi

theorem Up.mul (u : Up B x a) (v : Up B y b) : Up B (x*y) (a+b) :=
  ⟨u.base,mul_nonneg u.nn v.nn,by
    rw [zpow_add₀ (basePos u.base).ne']
    exact mul_le_mul u.hi v.hi v.nn (zpow_nonneg (basePos u.base).le a)⟩

theorem Down.mul (u : Down B x a) (v : Down B y b) : Down B (x*y) (a+b) :=
  ⟨u.base,by
    rw [zpow_add₀ (basePos u.base).ne']
    exact mul_le_mul u.lo v.lo (zpow_nonneg (basePos u.base).le b) u.pos.le⟩

theorem Up.peak (u : Up B x a) (v : Up B y b) : Up B (max x y) (max a b) :=
  ⟨u.base,u.nn.trans (le_max_left _ _),
    max_le (u.raise (le_max_left _ _)).hi (v.raise (le_max_right _ _)).hi⟩

theorem Up.add (u : Up B x a) (v : Up B y b) : Up B (x+y) (max a b + 1) := by
  refine ⟨u.base,add_nonneg u.nn v.nn,?_⟩
  rw [zpow_add₀ (basePos u.base).ne',zpow_one]
  have h := (u.peak v).hi
  calc
    _ ≤ B ^ max a b + B ^ max a b :=
      add_le_add ((le_max_left _ _).trans h) ((le_max_right _ _).trans h)
    _ = B ^ max a b * 2 := (mul_two _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left u.base (zpow_nonneg (basePos u.base).le _)

theorem Up.pow (u : Up B x a) (n : ℕ) : Up B (x^n) (a*n) := by
  refine ⟨u.base,pow_nonneg u.nn n,?_⟩
  rw [zpow_mul,zpow_natCast]
  exact pow_le_pow_left₀ u.nn u.hi n

theorem Down.pow (u : Down B x a) (n : ℕ) : Down B (x^n) (a*n) := by
  refine ⟨u.base,?_⟩
  rw [zpow_mul,zpow_natCast]
  exact pow_le_pow_left₀ (zpow_nonneg (basePos u.base).le a) u.lo n

theorem Up.inv (u : Up B x a) (h : 0 < x) : Down B x⁻¹ (-a) := by
  refine ⟨u.base,?_⟩
  rw [zpow_neg]
  exact (inv_le_inv₀ (zpow_pos (basePos u.base) a) h).mpr u.hi

theorem Down.inv (u : Down B x a) : Up B x⁻¹ (-a) := by
  refine ⟨u.base,inv_nonneg.mpr u.pos.le,?_⟩
  rw [zpow_neg]
  exact (inv_le_inv₀ u.pos (zpow_pos (basePos u.base) a)).mpr u.lo

theorem Up.div (u : Up B x a) (v : Down B y b) : Up B (x/y) (a-b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact u.mul v.inv

theorem Down.div (u : Down B x a) (v : Up B y b) (h : 0 < y) : Down B (x/y) (a-b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact u.mul (v.inv h)

theorem Up.abs (u : Up B x a) : Up B |x| a := by rw [abs_of_nonneg u.nn]; exact u

theorem upBase (h : 2 ≤ B) : Up B B 1 :=
  ⟨h,(basePos h).le,by rw [zpow_one]⟩

theorem downBase (h : 2 ≤ B) : Down B B 1 :=
  ⟨h,by rw [zpow_one]⟩

theorem upOne (h : 2 ≤ B) : Up B 1 0 := ⟨h,zero_le_one,by rw [zpow_zero]⟩
theorem downOne (h : 2 ≤ B) : Down B 1 0 := ⟨h,by rw [zpow_zero]⟩

theorem upConst (h : 2 ≤ B) (hn : 0 ≤ x) (hu : x ≤ B) : Up B x 1 :=
  ⟨h,hn,by rw [zpow_one]; exact hu⟩

theorem up2 (x : ℝ) (n : ℕ) (hn : 0 ≤ x) (hu : x ≤ 2^n) : Up 2 x (n:ℤ) :=
  ⟨le_rfl,hn,by rw [zpow_natCast]; exact hu⟩

theorem down2 (x : ℝ) (n : ℕ) (hl : 2^n ≤ x) : Down 2 x (n:ℤ) :=
  ⟨le_rfl,by rw [zpow_natCast]; exact hl⟩

theorem up2Pow (n : ℕ) : Up 2 (2^n) (n:ℤ) :=
  up2 _ n (by positivity) le_rfl
theorem down2Pow (n : ℕ) : Down 2 (2^n) (n:ℤ) :=
  down2 _ n le_rfl

theorem upDy (n : ℕ) : Up 2 (Four.dy n) (-(n:ℤ)) := by
  rw [Four.dy,one_div,inv_pow]
  exact (down2Pow n).inv
theorem downDy (n : ℕ) : Down 2 (Four.dy n) (-(n:ℤ)) := by
  rw [Four.dy,one_div,inv_pow]
  exact (up2Pow n).inv (by positivity)

theorem Up.eighth (u : Up 2 x a) (h : a ≤ -3) : x ≤ 1/8 := by
  exact (u.raise h).hi.trans (by norm_num)

#print axioms Up.eighth

end EHReflect.Resolution.Tower
