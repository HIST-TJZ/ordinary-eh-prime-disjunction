import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
noncomputable section
namespace EHReflect.K91Mixed
open Filter Finset
open scoped Topology
set_option maxHeartbeats 0

variable {E : Type*} [NormedAddCommGroup E]

theorem dyadic_large {v : ℕ→E} {L : ℕ} {A C δ : ℝ} (hδ : 0≤δ) (hA : 0≤A)
    (h : ∀ j<L, ‖v j-v (j+1)‖≤A*δ) (he : ‖v L‖≤C*δ) :
    ‖v 0‖ ≤ ((L:ℝ)*A+C)*δ := by
  have aux : ∀ k≤L, ‖v (L-k)‖≤((k:ℝ)*A+C)*δ := by
    intro k
    induction k with
    | zero =>
      intro hk
      simpa using he
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have heq : L-(k+1)+1=L-k := by omega
      have h2 := h (L-(k+1)) (by omega)
      rw [heq] at h2
      have hnorm : ‖v (L-(k+1))‖≤‖v (L-(k+1))-v (L-k)‖+‖v (L-k)‖ := by
        simpa using (norm_add_le (v (L-(k+1))-v (L-k)) (v (L-k)))
      refine hnorm.trans ((add_le_add h2 h1).trans_eq ?_)
      push_cast
      ring
  simpa using aux L le_rfl

theorem dyadic_small {v : ℕ→E} {w : E} {A δ : ℝ} (hδ : 0≤δ) (hA : 0≤A)
    (h : ∀ j, ‖v (j+1)-v j‖≤A*δ/(8:ℝ)^(j+1))
    (ht : Tendsto v atTop (𝓝 w)) :
    ‖w-v 0‖≤ A*δ/7 := by
  have hbd (n : ℕ) : ‖v n-v 0‖≤A*δ/7*(1-1/(8:ℝ)^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hnorm : ‖v (n+1)-v 0‖≤‖v (n+1)-v n‖+‖v n-v 0‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (v (n+1)-v n) (v n-v 0)
      refine hnorm.trans ((add_le_add (h n) ih).trans_eq ?_)
      rw [pow_succ]
      field_simp
      ring
  have ht' : Tendsto (fun j=>‖v j-v 0‖) atTop (𝓝 ‖w-v 0‖) := (ht.sub tendsto_const_nhds).norm
  apply le_of_tendsto ht'
  filter_upwards [] with n
  refine (hbd n).trans ?_
  have hp : 0≤1/(8:ℝ)^n := by positivity
  exact mul_le_of_le_one_right (by positivity) (by linarith)

theorem mixed3_telescope {v u : ℕ→E} {w : E} {δ : ℝ} (hδ : 0≤δ) (L : ℕ)
    (hjoin : u 0=v 0)
    (hlarge : ∀ j<L, ‖v j-v (j+1)‖≤(1617/4:ℝ)*δ)
    (hend : ‖v L‖≤343*δ)
    (hsmall : ∀ j, ‖u (j+1)-u j‖≤(1323/2:ℝ)*δ/(8:ℝ)^(j+1))
    (hlim : Tendsto u atTop (𝓝 w)) :
    ‖w‖≤512*((L:ℝ)+1)*δ := by
  have h1 := dyadic_large hδ (by norm_num : (0:ℝ)≤1617/4) hlarge hend
  have h2 := dyadic_small hδ (by norm_num : (0:ℝ)≤1323/2) hsmall hlim
  rw [hjoin] at h2
  have hnorm : ‖w‖≤‖w-v 0‖+‖v 0‖ := by simpa using norm_add_le (w-v 0) (v 0)
  refine hnorm.trans ((add_le_add h2 h1).trans ?_)
  have hn : 0≤(L:ℝ) := Nat.cast_nonneg _
  nlinarith only [hδ,mul_nonneg hn hδ]

theorem mixed21_telescope {v u : ℕ→E} {w : E} {δ : ℝ} (hδ : 0≤δ) (L : ℕ)
    (hjoin : u 0=v 0)
    (hlarge : ∀ j<L, ‖v j-v (j+1)‖≤(523/4:ℝ)*δ)
    (hend : ‖v L‖≤119*δ)
    (hsmall : ∀ j, ‖u (j+1)-u j‖≤756*δ/(8:ℝ)^(j+1))
    (hlim : Tendsto u atTop (𝓝 w)) :
    ‖w‖≤256*((L:ℝ)+1)*δ := by
  have h1 := dyadic_large hδ (by norm_num : (0:ℝ)≤523/4) hlarge hend
  have h2 := dyadic_small hδ (by norm_num : (0:ℝ)≤756) hsmall hlim
  rw [hjoin] at h2
  have hnorm : ‖w‖≤‖w-v 0‖+‖v 0‖ := by simpa using norm_add_le (w-v 0) (v 0)
  refine hnorm.trans ((add_le_add h2 h1).trans ?_)
  have hn : 0≤(L:ℝ) := Nat.cast_nonneg _
  nlinarith only [hδ,mul_nonneg hn hδ]

#print axioms mixed3_telescope
#print axioms mixed21_telescope
end EHReflect.K91Mixed
