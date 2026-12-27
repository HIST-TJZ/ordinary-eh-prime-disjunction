import EHReflect.NaturalMeasure
import EHReflect.ProfileTest

/-! A finite-rank, positive-cutoff form of the reference square estimate,
proved on the actual simplex measure. Uniform in the cutoff and the number of ranks. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Finset

def rankSq (F : ℝ → ℝ) (l : Parts) := (Q F l)^2
def refSq (m : ℕ) (u s : ℝ) (F : ℝ → ℝ) :=
  ∑ n ∈ range m, natInt n u s (rankSq F)
def nextSq (m : ℕ) (u s : ℝ) (F : ℝ → ℝ) (h : ℝ) :=
  sieveGate u h (refSq m u (s-h) (stepDiff F h))

theorem rankSq_test {F : ℝ → ℝ} (hF : ProfileTest F) (k : ℕ) : STest k (rankSq F) :=
  (hF.Qtest k).pow 2

theorem nextSq_eq (m : ℕ) (u s : ℝ) (F : ℝ → ℝ) :
    nextSq m u s F = fun h => ∑ n ∈ range m, gateSlice n u s (rankSq F) h := by
  funext h
  by_cases hh : u < h <;> simp [nextSq,refSq,gateSlice,rankSq,Q_step,sieveGate,hh]
  rfl

theorem nextSq_int {u s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) (hs' : s ≤ 1)
    {F : ℝ → ℝ} (hF : ProfileTest F) (m : ℕ) :
    IntervalIntegrable (nextSq m u s F) volume 0 s := by
  rw [nextSq_eq]
  have hi := IntervalIntegrable.sum (range m) (f:=fun i => gateSlice i u s (rankSq F))
    (fun i _ => gateSlice_int (n:=i) hu hs hs' (rankSq_test hF (i+2)))
  convert hi using 1
  funext h
  rw [Finset.sum_apply]

theorem refSq_eq {u s : ℝ} (hu : 0 < u) (hs : 0 < s) (hs' : s ≤ 1)
    {F : ℝ → ℝ} (hF : ProfileTest F) (m : ℕ) :
    s * refSq (m+1) u s F =
      sieveGate u s ((F 0 - F s)^2) + ∫ h in (0:ℝ)..s, nextSq m u s F h := by
  rw [refSq,sum_range_succ',mul_add,add_comm,natInt_atom hs,nextSq_eq,
    intervalIntegral.integral_finset_sum (s:=range m) (f:=fun i => gateSlice i u s (rankSq F)) (fun i _ => gateSlice_int (n:=i) hu hs.le hs'
      (rankSq_test hF (i+2))),mul_sum]
  congr 1
  · rw [rankSq,Q_single]
  · exact sum_congr rfl fun i _ => natInt_split hu hs.le hs' (rankSq_test hF _) (Q_pow_symm _ _)

theorem energy_nonneg {s : ℝ} (hs : 0 ≤ s) (g : ℝ → ℝ) : 0 ≤ energy s g :=
  intervalIntegral.integral_nonneg_of_forall hs (fun _ => sq_nonneg _)

theorem refSq_nonneg {u : ℝ} (hu : 0 < u) (m : ℕ) (s : ℝ) (F : ℝ → ℝ) :
    0 ≤ refSq m u s F :=
  sum_nonneg fun n _ => natInt_pos hu n s (fun _ => sq_nonneg _)

theorem refSq_bound {u s : ℝ} (hu : 0 < u) (hs : 0 < s) (hs' : s ≤ 1)
    {F g : ℝ → ℝ} (hF : ProfileTest F) (hd : ∀ x, HasDerivAt F (g x) x)
    (hg : Continuous g) (m : ℕ) : refSq m u s F ≤ energy s g := by
  induction m generalizing s F g with
  | zero => simpa [refSq] using energy_nonneg hs.le g
  | succ m ih =>
    apply le_of_mul_le_mul_left _ hs
    rw [refSq_eq hu hs hs' hF,← variance_step hs.le hd hg]
    apply add_le_add
    · unfold sieveGate
      split
      · exact le_rfl
      · exact sq_nonneg _
    apply intervalIntegral.integral_mono_on_of_le_Ioo hs.le (nextSq_int hu hs.le hs' hF m)
      (triangular_variance hs.le hg).1
    intro h hh
    have hs₀ := sub_pos.mpr hh.2
    unfold nextSq sieveGate
    split
    · exact ih hs₀ (by linarith [hh.1]) (hF.step hh.1.le)
        (stepDiff_deriv hd h) (stepDiff_continuous hg h)
    · exact energy_nonneg hs₀.le _

#print axioms refSq_eq
#print axioms refSq_bound
end EHReflect
