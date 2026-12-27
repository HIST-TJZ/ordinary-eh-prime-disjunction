import EHReflect.Cubic
import EHReflect.PathEnd

/-! Extract explicit error constants from the two density estimates at the
large marked coordinates. The missing small coordinates only use boundedness. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set

def cutoff (b τ : ℝ) := 4*(b+τ)

structure Completion (a : Parts → ℝ) (M b τ A : ℝ) : Prop where
  basic : AllTests a
  symm : SymmetricTest a
  positive : Almost (fun t => 0 ≤ a t)
  size : Almost (fun t => |a t - M| ≤ A/b)
  moments : Almost (fun t => 100*cutoff b τ ≤ firstVal t →
    |quad M a t| ≤ A*cutoff b τ / b ∧ |cubic M a t| ≤ A*(cutoff b τ)^2/b)

theorem Almost.error_bound {f : Parts → ℝ} {C : ℝ} (h : Almost (fun t => |f t| ≤ C)) :
    Almost (fun t => |error f t| ≤ 2*C*firstVal t) := by
  intro n
  filter_upwards [h n,simplex_box n (s:=1) le_rfl,
    ae_fork (Nat.zero_le n) zero_le_one le_rfl (h (n+1))] with t ht hp ha
  have hh : |branch 0 f t| ≤ C * firstVal t := integral_limit_ae (hp.2.coord 0).1 ha
  have hm : |mark 0 f t| ≤ firstVal t * C := by
    rw [mark,abs_mul,abs_of_nonneg (hp.2.coord 0).1]
    exact mul_le_mul_of_nonneg_left ht (hp.2.coord 0).1
  exact (abs_sub _ _).trans (by linarith only [hh,hm])

namespace Completion
variable {a : Parts → ℝ} {M b τ A K : ℝ} (h : Completion a M b τ A)
include h

theorem large_signed :
    Almost (fun t => 100*cutoff b τ ≤ firstVal t →
      |error (signed M a) t| ≤ A*cutoff b τ/b ∧
      |error (error (signed M a)) t| ≤ A*cutoff b τ^2/b) := by
  intro n
  filter_upwards [h.moments n,simplex_box n (s:=1) le_rfl] with t ht hb
  cases t with
  | nil => simp at hb
  | cons x l =>
    obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp hb.2
    intro he
    rw [error_twice h.basic h.symm M hx hl,error_signed h.basic M hx hl]
    simpa only [abs_mul,abs_neg,abs_pow,abs_one,one_pow,one_mul] using ht he

theorem signed_size : Almost (fun t => |signed M a t| ≤ A/b) := by
  intro n
  simpa only [abs_signed] using h.size n

theorem small_signed (hb : 0 < b) (hτ : 0 ≤ τ) (hA : 0 ≤ A) :
    Almost (fun t => |error (signed M a) t| ≤ 200*A*cutoff b τ/b) := by
  have hp : 0 < cutoff b τ := by unfold cutoff; positivity
  intro n
  filter_upwards [h.large_signed n,h.signed_size.error_bound n] with t ht he
  rcases le_total (100*cutoff b τ) (firstVal t) with h₀|h₀
  · exact (ht h₀).1.trans (div_le_div_of_nonneg_right
      (by linarith [mul_nonneg hA hp.le]) hb.le)
  · refine he.trans ((mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 2*(A/b) by positivity)).trans_eq ?_)
    ring

theorem small_twice (hb : 0 < b) (hτ : 0 ≤ τ) (hA : 0 ≤ A) :
    Almost (fun t => |error (error (signed M a)) t| ≤ 40000*A*cutoff b τ^2/b) := by
  have hp : 0 < cutoff b τ := by unfold cutoff; positivity
  intro n
  filter_upwards [h.large_signed n,(h.small_signed hb hτ hA).error_bound n] with t ht he
  rcases le_total (100*cutoff b τ) (firstVal t) with h₀|h₀
  · exact (ht h₀).2.trans (div_le_div_of_nonneg_right
      (by linarith [mul_nonneg hA (sq_nonneg (cutoff b τ))]) hb.le)
  · refine he.trans ((mul_le_mul_of_nonneg_left h₀
      (show 0 ≤ 2*(200*A*cutoff b τ/b) by positivity)).trans_eq ?_)
    ring

def budget (A : ℝ) := 5760000*A

theorem budget_kernel (hb : 0 < b) (hτ : 0 ≤ τ) (hA : 0 ≤ A)
    (hK : 1 ≤ K) (hlevel : τ ≤ 2*(b*K)) :
    Almost (fun t => |error (signed M a) t| ≤ budget A*K^2) ∧
    Almost (fun t => |error (error (signed M a)) t| ≤ budget A*K^2*b) := by
  have hK' : 0 < K := by linarith
  have hp : 0 < cutoff b τ := by unfold cutoff; positivity
  have h₀ : cutoff b τ ≤ 12*(b*K) := by
    unfold cutoff
    linarith [mul_le_mul_of_nonneg_left hK hb.le]
  constructor
  · intro n
    filter_upwards [h.small_signed hb hτ hA n] with t ht
    apply ht.trans
    rw [div_le_iff₀ hb,budget]
    have h₁ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 200*A by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (show K ≤ K^2 by nlinarith)
      (show 0 ≤ A*b by positivity)
    linarith only [h₁,h₂,show 0 ≤ A*b*K by positivity]
  · intro n
    filter_upwards [h.small_twice hb hτ hA n] with t ht
    apply ht.trans
    rw [div_le_iff₀ hb,budget]
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h₀ 2)
      (show 0 ≤ 40000*A by positivity)
    linarith only [h₁]

end Completion
#print axioms Completion.budget_kernel
end EHReflect.Moments
