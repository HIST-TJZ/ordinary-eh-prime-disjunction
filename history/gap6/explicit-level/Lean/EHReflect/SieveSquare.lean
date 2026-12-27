import EHReflect.RoughCompact
import EHReflect.SmoothHalf

/-! Fix the actual smooth one-column sieve square. Its value is exactly
one whenever all parts exceed the cut, without asymptotic estimates. -/
noncomputable section
namespace EHReflect.Limit
open Set Filter Topology
open scoped ContDiff

def baseSieve (x : ℝ) := Real.smoothTransition (1-x)
def sieveProfile (b t : ℝ) := baseSieve (t/b)
def square (b : ℝ) (l : Parts) := (Q (sieveProfile b) l)^2

theorem baseSieve_smooth : ContDiff ℝ ∞ baseSieve :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem profile_smooth (b : ℝ) : ContDiff ℝ ∞ (sieveProfile b) :=
  baseSieve_smooth.comp (contDiff_id.div_const b)

theorem square_cont (b : ℝ) : Continuous (square b) :=
  (Q_cont (profile_smooth b).continuous).pow 2

theorem square_nn (b : ℝ) (l : Parts) : 0 ≤ square b l := sq_nonneg _

theorem profile_bounded (b x : ℝ) : 0 ≤ sieveProfile b x ∧ sieveProfile b x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem profile_vanish {b x : ℝ} (hb : 0 < b) (hx : b ≤ x) : sieveProfile b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((one_le_div hb).mpr hx))

theorem profile_unit (b : ℝ) : sieveProfile b 0 = 1 :=
  Real.smoothTransition.one_of_one_le (by simp)

theorem diff_tail {F : ℝ → ℝ} {b : ℝ} (h : ∀ x, b ≤ x → F x = 0)
    {l : Parts} (hl : posList l) {x : ℝ} (hx : b ≤ x) : diff l F x = 0 := by
  induction l generalizing x with
  | nil => exact h _ hx
  | cons a l ih =>
    obtain ⟨ha,hl'⟩ := List.forall_mem_cons.mp hl
    rw [diff_cons,ih hl' hx,ih hl' (hx.trans (le_add_of_nonneg_right ha.le)),sub_zero]

theorem Q_rough {F : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (h : ∀ x, b ≤ x → F x = 0) {l : Parts} (hl : ∀ x ∈ l, b ≤ x) : Q F l = F 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha,hl'⟩ := List.forall_mem_cons.mp hl
    rw [Q,diff_cons,zero_add,diff_tail h (fun x hx => hb.trans_le (hl' x hx)) ha,sub_zero]
    exact ih hl'

theorem square_rough {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) {l : Parts}
    (hl : b ≤ least l) : square b l = 1 := by
  rw [square,Q_rough hb (fun _ hx => profile_vanish hb hx) ((least_ge hb').mp hl),
    profile_unit,one_pow]

theorem square_bound {l : Parts} {b : ℝ} : square b l ≤ ((2:ℝ)^l.length)^2 := by
  have h (x : ℝ) : |diff l (sieveProfile b) x| ≤ (2:ℝ)^l.length := by
    induction l generalizing x with
    | nil =>
      rw [diff_nil,abs_of_nonneg (profile_bounded b _).1,List.length_nil,pow_zero]
      exact (profile_bounded b x).2
    | cons a l ih =>
      rw [diff_cons,List.length_cons,pow_succ]
      exact (abs_sub _ _).trans ((add_le_add (ih x) (ih (x+a))).trans
        (by rw [mul_two]))
  rw [square,Q,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h 0) _

#print axioms square_rough
#print axioms square_bound
end EHReflect.Limit
