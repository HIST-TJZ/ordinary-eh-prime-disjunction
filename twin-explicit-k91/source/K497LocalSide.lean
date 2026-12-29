import EHReflect.BalanceMixed
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set Topology

theorem fork_one_first {t : Parts} (ht : 2 ≤ t.length) (u : ℝ) :
    firstVal (fork 1 u t) = firstVal t := by
  cases t with
  | nil => simp at ht
  | cons y t =>
    cases t with
    | nil => simp at ht
    | cons x l => simp [fork,firstVal]

theorem Almost.side_bound_local {f : Parts → ℝ} {C h : ℝ}
    (he : Almost (fun t => h < firstVal t → |f t| ≤ C)) :
    AlmostTwo (fun t => h < firstVal t → |side f t| ≤ 2*C*secondVal t) := by
  intro n
  filter_upwards [he (n+1), first_pair_good n,
    ae_fork (show 1 ≤ n+1 by omega) zero_le_one le_rfl (he (n+2))] with t ht hp ha
  intro hh
  have ha' : ∀ᵐ u ∂volume.restrict (Ioc 0 (secondVal t)), |f (fork 1 u t)| ≤ C := by
    filter_upwards [ha] with u hu
    apply hu
    rwa [fork_one_first hp.1]
  have hbranch : |branch 1 f t| ≤ C * secondVal t := integral_limit_ae hp.2.2.2.le ha'
  have hmark : |mark 1 f t| ≤ secondVal t * C := by
    rw [mark,abs_mul,abs_of_pos (show 0 < t.getD 1 0 from hp.2.2.2)]
    exact mul_le_mul_of_nonneg_left (ht hh) hp.2.2.2.le
  exact (abs_sub _ _).trans (by linarith only [hbranch,hmark])

theorem local_cross {f : Parts → ℝ} {C h : ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (he : Almost (fun t => h < firstVal t → |error (error f) t| ≤ C)) :
    AlmostTwo (fun t => h < firstVal t → |cross (side (error f)) t| ≤ 2*C*secondVal t) := by
  intro n
  filter_upwards [first_pair_good n,he.side_bound_local n] with t hg ht
  intro hh
  have heq : side (error (error f)) t = cross (side (error f)) t := by
    apply pair_ind hg.1 hg.2.1
    intro y hy x hx l hl
    exact side_commute hf.error_all (error_tail hs) hy hx hl
  rw [← heq]
  exact ht hh 
#print axioms Almost.side_bound_local
#print axioms local_cross
end EHReflect.Moments
