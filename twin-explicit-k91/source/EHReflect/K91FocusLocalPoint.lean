import EHReflect.K91RowCS
import EHReflect.K91OppFocus
import EHReflect.K91HRawSplit
import EHReflect.K91PFEventSmall
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set

def localFocusEven91 (w : Pair) : ℝ :=
  if (first w).length=1 ∧ rho91≤least (last w) ∧ Even (last w).length
  then |Q (exp91 65) (last w)| else 0

def localFocusH91 (w : Pair) : ℝ :=
  if (first w).length=1 ∧ rho91≤least (last w)
  then |Q broadH91 (last w)| else 0

theorem pf_sq91 (w : Pair) : (localPF91 (first w) (last w))^2=localPF91 (first w) (last w) := by
  unfold localPF91
  split <;> norm_num

theorem focusEven_gate91 (w : Pair) :
    localPF91 (first w) (last w)*localFocusEven91 w=localFocusEven91 w := by
  unfold localFocusEven91
  split
  · rename_i h
    have h' : (first w).length=1 ∧ (3/3250:ℝ)≤least (last w) := ⟨h.1,by simpa [rho91,Resolution.K91.rho] using h.2.1⟩
    simp [localPF91,h']
  · simp

theorem focusH_gate91 (w : Pair) :
    localPF91 (first w) (last w)*localFocusH91 w=localFocusH91 w := by
  unfold localFocusH91
  split
  · rename_i h
    have h' : (first w).length=1 ∧ (3/3250:ℝ)≤least (last w) := ⟨h.1,by simpa [rho91,Resolution.K91.rho] using h.2⟩
    simp [localPF91,h']
  · simp

theorem focusH_sq91 (w : Pair) : localFocusH91 w^2=hRaw91 broadH91 w := by
  unfold localFocusH91 hRaw91 rankSq
  have heq : hRho91=rho91 := by norm_num [hRho91,rho91,Resolution.K91.rho]
  rw [heq]
  split <;> simp_all [sq_abs]

theorem focusEven_sq91 (w : Pair) (hx : |(first w).sum-1|≤1/2) (hy : |(last w).sum-1|≤1/1000) :
    localFocusEven91 w^2≤parityRank91 last first b (rho91/2) 1085 false (rankSq (exp91 65)) w := by
  unfold localFocusEven91
  split
  · rename_i h
    rw [sq_abs]
    have hG : ∀ l,0≤rankSq (exp91 65) l := fun _=>sq_nonneg _
    have hn : (last w).length≤1085 := rough_rank_small91 (by simpa [hRho91,rho91,Resolution.K91.rho] using h.2.1) (by linarith only [(abs_le.mp hy).2])
    have hpos : 0<(last w).length := by
      by_contra! hn
      have hnil : last w=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)
      rw [hnil,List.sum_nil] at hy
      norm_num at hy
    obtain ⟨x,hx'⟩ := List.length_eq_one.mp h.1
    have hmin : b≤least (first w) := by
      rw [hx'] at hx ⊢
      simp only [List.sum_singleton] at hx
      simp only [least]
      apply le_min
      · exact (show b≤1/2 by norm_num [b,Resolution.K91.b]).trans (show (1/2:ℝ)≤x by linarith only [(abs_le.mp hx).1])
      · norm_num [b,Resolution.K91.b]
    have hpar : decide ((last w).length%2=1)=false := by
      obtain ⟨k,hk⟩ := h.2.2
      have hne : (last w).length%2≠1 := by omega
      simp [hne]
    exact parityRank_dominates91 hG last first b (rho91/2) 1085 false w hpos hn hpar
      (by rw [show 2*(rho91/2)=rho91 by ring]; exact h.2.1) hmin
  · simp only [zero_pow (by decide : 2≠0)]
    exact parityRank_nn91 (fun _=>sq_nonneg _) _ _ _ _ _ _ _

theorem focus_cs91 {β : Type*} (R : Row β Pair) (hR : R.Pos) (F : Pair→ℝ)
    (hgate : ∀ w,localPF91 (first w) (last w)*F w=F w)
    {P A : ℝ} (hP : 0≤P) (hA : 0≤A)
    (hp : R.eval (fun w=>localPF91 (first w) (last w))≤P)
    (ha : R.eval (fun w=>F w^2)≤A) :
    (R.eval F)^2≤P*A := by
  have H := row_weighted_cs91 R hR (fun w=>localPF91 (first w) (last w)) F
  simp_rw [hgate,pf_sq91] at H
  exact H.trans (mul_le_mul hp ha (Row.nonneg hR (fun _=>sq_nonneg _)) hP)

#print axioms focusEven_gate91
#print axioms focusH_gate91
#print axioms focusH_sq91
#print axioms focusEven_sq91
#print axioms focus_cs91
end EHReflect.Arithmetic.Frozen91
