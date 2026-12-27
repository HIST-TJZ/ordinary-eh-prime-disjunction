import EHReflect.GridCascade

/-! The error in the order-j derivative coefficients is at most j squared times the jet bound over the degree. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution Set

variable {f : ℝ → ℝ} {d m j n : ℕ} {B : ℝ}

theorem cascade_bound (hd : 0 < d) (hj : j ≤ d)
    (hf : Jet (Icc 0 1) (j+2) B f) {x : ℝ} (hx : 0 ≤ x)
    (hu : x+(j:ℝ)/d ≤ 1) :
    |cascade d j f x-Leibniz.D j f x| ≤ (j:ℝ)^2*B/d := by
  induction j generalizing f x with
  | zero => simp [cascade,Leibniz.D]
  | succ j ih =>
    have hj' : j ≤ d := by omega
    have ht : Jet (Icc 0 1) (j+2) B (deriv f) := hf.next.2
    obtain ⟨z,hz,he⟩ := cascade_step (j:=j) (x:=x) hd hj' hf.next.1
    rw [Nat.cast_succ,add_div] at hu
    have h₀ : 0 ≤ (j:ℝ)/d := by positivity
    have hl : z+(j:ℝ)/d ≤ 1 := by linarith only [hz.2,hu]
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx,by linarith only [hl,hz.1,h₀]⟩
    have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hx.trans hz.1.le,by linarith only [hl,h₀]⟩
    have hg := derivative_jet j 2 ht
    have hh := lipschitz hg.next.1 hg.next.2.bound hx' hz'
    rw [abs_of_pos (sub_pos.mpr hz.1)] at hh
    rw [he,← Leibniz.Dnext,Nat.cast_succ]
    apply partial_error (by positivity) (Nat.cast_nonneg _) (by exact_mod_cast hj') hf.nn
      (ih hj' ht hz'.1 hl) _ (hg.bound _ hx')
    exact hh.trans ((mul_le_mul_of_nonneg_left (show z-x ≤ 1/d by linarith only [hz.2])
      hf.nn).trans_eq (by ring))

theorem jet_cut (h : n ≤ j) (hf : Jet (Icc 0 1) j B f) : Jet (Icc 0 1) n B f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih hf.lower

theorem cascade_approx (hd : 0 < d) (hj : m+j=d) (h : j ≤ 8)
    (hf : Jet (Icc 0 1) (j+2) B f) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |Leibniz.D j f x-curve m (sample d (cascade d j f)) x| ≤ 128*B/d := by
  apply sample_near hd hj h hx (derivative_jet j 2 hf)
  intro i hi
  have hu : (i:ℝ)/d+(j:ℝ)/d ≤ 1 := by
    rw [← add_div,div_le_one (by positivity)]
    exact_mod_cast (by omega : i+j ≤ d)
  have he := cascade_bound hd (by omega : j ≤ d) hf (by positivity) hu
  have hh : (j:ℝ)^2 ≤ 64 := (pow_le_pow_left₀ (Nat.cast_nonneg j)
    (by exact_mod_cast h : (j:ℝ) ≤ 8) 2).trans (by norm_num)
  exact he.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hf.nn)
    (Nat.cast_nonneg _))

#print axioms cascade_bound
#print axioms jet_cut
#print axioms cascade_approx
end EHReflect.Grid
