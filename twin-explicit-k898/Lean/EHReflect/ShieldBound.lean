import EHReflect.HeadMajor

/-! A single constant controls the normalized response at every
admissible scale. This includes scales varying on each prefix. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit Filter Topology

structure Sized (X : ℕ) (b : ℝ) : Prop where
  pos : 0 < b
  le : b ≤ 1
  large : 1 ≤ b*Real.log X
  pre_le : Real.log (pre X) ≤ 2*(b*Real.log X)

structure ShieldBound (C : ℝ) : Prop where
  one : 1 ≤ C
  bound : ∀ {X b}, Window X (pre X) → Sized X b →
    0 ≤ Test.norm X (shield b) ∧ Test.norm X (shield b) ≤ C / b

variable {b c C : ℝ} {X : ℕ}

theorem Sized.up (h : Sized X b) (hl : b ≤ c) (hu : c ≤ 1) : Sized X c := by
  have hh := mul_le_mul_of_nonneg_right hl (Real.log_natCast_nonneg X)
  exact ⟨h.pos.trans_le hl,hu,h.large.trans hh,h.pre_le.trans
    (mul_le_mul_of_nonneg_left hh (by norm_num))⟩

theorem sized_eventual (hb : 0 < b) (hb' : b ≤ 1) :
    ∀ᶠ X in atTop, Sized X b :=
  (scaled_eventual hb).mono fun _ h => ⟨hb,hb',h.1,h.2⟩

theorem shield_ctrl (hb : 0 < b) : (shield b).Controls 1 (2*b) := by
  have hh : ∀ x, 0 ≤ x → |sieveProfile b x| ≤ 1 := by
    intro x _
    rw [abs_of_nonneg (profile_bounded _ _).1]
    exact (profile_bounded _ _).2
  simpa only [one_pow] using Lane.square_ctrl hh (fun _ h => profile_vanish hb h.le)

theorem shield_norm (X : ℕ) (b : ℝ) :
    Test.norm X (shield b) = paired X b baseSieve :=
  Lane.squared_scaled X b baseSieve

theorem shield_exists : ∃ C, ShieldBound C := by
  obtain ⟨B,h⟩ := base_cost 4
  refine ⟨max 1 (sqConst B),le_max_left _ _,?_⟩
  intro X b hw hb
  rw [shield_norm]
  obtain ⟨h₀,h₁⟩ := paired_bounds (k:=0) hw hb.pos hb.le hb.large hb.pre_le base_ends h
  exact ⟨h₀,h₁.trans (div_le_div_of_nonneg_right (le_max_right _ _) hb.pos.le)⟩

theorem ShieldBound.pos (h : ShieldBound C) : 0 < C := zero_lt_one.trans_le h.one

theorem shield_nn (b L : ℝ) (Y : ℕ) : 0 ≤ (shield b).actual L Y := sq_nonneg _

#print axioms shield_exists
end EHReflect.Arithmetic
