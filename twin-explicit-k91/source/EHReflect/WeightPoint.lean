import EHReflect.WeightProfile

/-! Pull out the smallest part before bounding all remaining differences. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

variable {B : ℝ} {F : ℝ → ℝ} {l : Parts} {n i L : ℕ}

theorem difference (h : ∀ x, 0 ≤ x → |F x| ≤ B) (hl : posList l)
    {x : ℝ} (hx : 0 ≤ x) :
    |diff l F x| ≤ 2^l.length*B := by
  induction l generalizing x with
  | nil => simpa using h x hx
  | cons y l ih =>
    obtain ⟨hy,hL⟩ := List.forall_mem_cons.mp hl
    rw [diff_cons,List.length_cons,pow_succ,mul_two,add_mul]
    exact (abs_sub _ _).trans (add_le_add (ih hL hx) (ih hL (add_nonneg hx hy.le)))

theorem perm_head {x : ℝ} (h : x ∈ l) : ∃ t, l.Perm (x::t) := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨l,List.Perm.refl _⟩
    obtain ⟨t,ht⟩ := ih h
    exact ⟨y::t,(ht.cons y).trans (List.Perm.swap _ _ _)⟩

theorem Regular.part (h : Regular F) (hl : posList l) (hn : l.length=n+1)
    (hd : least l ≤ 2*Four.dy i) :
    |Q F l| ≤ 16 * Four.dy i * 2^n := by
  rcases le_or_gt 1 (2*Four.dy i) with ha|ha
  · have hb : |Q F l| ≤ 2^l.length*1 := difference h.bound hl le_rfl
    rw [hn,pow_succ] at hb
    linarith only [hb,mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ 2^n),
      pow_pos (by norm_num : (0:ℝ)<2) n]
  have hm := mt (least_gt (l:=l) ha).mpr (not_lt.mpr hd)
  push_neg at hm
  obtain ⟨x,hx,hx'⟩ := hm
  obtain ⟨t,ht⟩ := perm_head hx
  have hp := hl x hx
  have hu : posList t := fun y hy => hl _ (ht.mem_iff.mpr (List.mem_cons_of_mem _ hy))
  have hs : t.length = n := by have := ht.length_eq;simp only [List.length_cons] at this;omega
  rw [Q_perm ht,Q_quotient F hp,abs_mul,abs_of_pos hp]
  have he : |Q (quotientStep F x) t| ≤ 2^t.length*8 :=
    difference (h.cost.quotient_bound hp) hu le_rfl
  rw [hs] at he
  exact (mul_le_mul hx' he (abs_nonneg _) (by have := Four.dy_pos i;positivity)).trans_eq (by ring)

theorem Regular.cellSq (h : Regular F) (hl : posList l) (hn : l.length=n+1)
    (hd : least l ≤ 2*Four.dy i) :
    rankSq F l ≤ 256*Four.dy i ^ 2 * 4^n := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (h.part hl hn hd) 2
  rw [sq_abs,mul_pow,← pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2=4 by norm_num] at he
  exact he.trans_eq (by ring)

theorem bandIndex (hr : Four.dy L ≤ B) (hb : B ≤ 1) :
    ∃ i, i ≤ L ∧ Four.dy i ≤ B ∧ B ≤ 2*Four.dy i := by
  induction L with
  | zero => exact ⟨0,le_rfl,hr,by norm_num [Four.dy];linarith⟩
  | succ L ih =>
    rcases le_total (Four.dy L) B with h|h
    · obtain ⟨i,hi,hi'⟩ := ih h
      exact ⟨i,hi.trans (Nat.le_succ _),hi'⟩
    · exact ⟨L+1,le_rfl,hr,by rw [Four.dy_succ,Four.low];linarith only [h]⟩

#print axioms difference
#print axioms perm_head
#print axioms Regular.part
#print axioms Regular.cellSq
#print axioms bandIndex
end EHReflect.Resolution.Weighted
