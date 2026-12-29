import EHReflect.K91BoundaryCoreMerged
import EHReflect.K91RankBoundaryPoint
import EHReflect.K91MajorBatch
import EHReflect.K91OneColumn
import EHReflect.FiniteCharges
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology
open DirectMark224 Resolution.Aux224
open Resolution.Sharp (aux_guard224)
open Lower91

theorem boundaryPay_bound91 (T rho : ℝ) (s : Bool) (k : ℕ) : PrefixBound (boundaryPay91 T rho s) k 1 := by
  refine ⟨boundaryPay_nn91 _ _ _,zero_le_one,?_⟩
  intro x _ _
  cases s <;> simp only [boundaryPay91,Bool.false_eq_true,if_false,if_true,and_true] <;> split <;> norm_num

theorem boundaryPay_room91 {o : Mode} {T rho W w δ : ℝ} (s : Bool) (k : ℕ)
    (hroom : T+W+2*w≤1-o.loss-δ) :
    ∀ x : Parts,x.length=k→inBox x→boundaryPay91 T rho s x≠0→x.sum+W+2*w≤1-o.loss-δ := by
  intro x _ _ hx
  have H : x.sum≤T ∧ (if s then least x<rho else True) := by
    by_contra h
    exact hx (if_neg h)
  linarith only [H.1,hroom]

theorem boundary_charge91 {X r : ℕ} {rho w : ℝ} {o : Mode} (ho : o.Allowed) (s : Bool) (G : ℝ→ℝ)
    (hr : 2≤r) (hrho : 0<rho) (hrho' : rho≤1)
    (hw : 0<w) (hhead : (r:ℝ)*w≤9/10) (hsmall : (r:ℝ)*rho<9/10)
    (hgap : Real.log 3/Real.log X≤1/10) :
    ((r-1).factorial:ℝ)*(o.row (board X)).eval (fun z=>rankBoundary91 r rho s G (o.a z) (o.c z))≤
      o.charge X (r-1) (fun x T Z=>boundaryPay91 (((r:ℝ)-1)/r) rho s x*
        ((auxLane w).actual (Real.log X) T*boundaryTarget91 rho s G X Z)) := by
  rw [Mode.count_sym (o:=o) ho _ _ (fun _ _ _ _ h h'=>by simp [rankBoundary91,h.length_eq,least_perm h,least_perm h',h.prod_eq,Q_perm h']),board_L]
  rw [Mode.charge]
  have hmul : ((r-1).factorial:ℝ)*o.count (board X) (fun Y Z=>rankBoundary91 r rho s G (parts (Real.log X) Y) (parts (Real.log X) Z)) =
      o.count (board X) (fun Y Z=>((r-1).factorial:ℝ)*rankBoundary91 r rho s G (parts (Real.log X) Y) (parts (Real.log X) Z)) := by
    unfold Mode.count
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro n _
    ring
  rw [hmul]
  exact ho.count_mono (fun Y Z hY _=>boundaryPoint91 s G hY hr hrho hrho' hw hhead hsmall hgap)

theorem boundary_major91 {X r : ℕ} {rho w v l0 l1 : ℝ} {o : Mode} (ho : o.Allowed) (G : ℝ→ℝ)
    (hr : 2≤r) (hrho : 0<rho) (hrho' : rho≤1) (hw : 0<w) (hhead : (r:ℝ)*w≤9/10)
    (hsmall : (r:ℝ)*rho<9/10) (hgap : Real.log 3/Real.log X≤1/10)
    (hv : 0<v) (hl0 : 0<l0) (hl1 : 0<l1) :
    ((r-1).factorial:ℝ)*(o.row (board X)).eval (fun z=>rankBoundary91 r rho true G (o.a z) (o.c z))≤
      ∑ j:Fin 4,Batch.incomeGeneric aux (absBatch91 X v l0 l1 G j) false
        (boundaryPay91 (((r:ℝ)-1)/r) rho true) w o X (r-1) := by
  refine (boundary_charge91 ho true G hr hrho hrho' hw hhead hsmall hgap).trans ?_
  have H := ho.charge_mono (k:=r-1)
    (F:=fun x T Z=>boundaryPay91 (((r:ℝ)-1)/r) rho true x*((auxLane w).actual (Real.log X) T*|sieve (Real.log X) G Z|))
    (G:=fun x T Z=>boundaryPay91 (((r:ℝ)-1)/r) rho true x*((auxLane w).actual (Real.log X) T*major X v l0 l1 G Z))
    (fun x T Z hx hT hZ=>mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (point hv hl0 hl1 hZ.log_pos hZ.residual G) (sq_nonneg _)) (boundaryPay_nn91 _ _ _ _))
  refine H.trans_eq ?_
  simp_rw [Batch.weighted_lastGeneric,absMajor_sum91,mul_sum]
  rw [Mode.charge_sum]
  rfl

theorem boundary_small_major91 {X r : ℕ} {rho w l1 : ℝ} {o : Mode} (ho : o.Allowed) (G : ℝ→ℝ)
    (hr : 2≤r) (hrho : 0<rho) (hrho' : rho≤1) (hw : 0<w) (hhead : (r:ℝ)*w≤9/10)
    (hsmall : (r:ℝ)*rho<9/10) (hgap : Real.log 3/Real.log X≤1/10) (hl1 : 0<l1) :
    ((r-1).factorial:ℝ)*(o.row (board X)).eval (fun z=>rankBoundary91 r rho false G (o.a z) (o.c z))≤
      Batch.incomeGeneric aux (markedQ X rho l1 G) false (boundaryPay91 (((r:ℝ)-1)/r) rho false) w o X (r-1)+
      Batch.incomeGeneric aux (markedR X rho l1) false (boundaryPay91 (((r:ℝ)-1)/r) rho false) w o X (r-1) := by
  refine (boundary_charge91 ho false G hr hrho hrho' hw hhead hsmall hgap).trans ?_
  rw [Batch.weighted_lastGeneric,Batch.weighted_lastGeneric,←Mode.charge_add]
  apply ho.charge_mono
  intro x T Z hx hT hZ
  simp only [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (boundaryPay_nn91 _ _ _ _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold boundaryTarget91
  simp only [Bool.false_eq_true,if_false]
  split
  · rename_i H
    apply point_small91 hl1 hZ.log_pos hZ.residual G
    by_contra! h
    have hh : rho≤least (parts (Real.log X) Z) := by
      apply (least_ge hrho').mpr
      intro t ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      exact h p (mem_toList.mp hp)
    exact (not_lt_of_ge hh) H
  · exact add_nonneg (batchQ_nn hl1 hZ.log_pos G) (batchR_nn hl1 hZ.log_pos)

#print axioms boundary_charge91
#print axioms boundary_major91
#print axioms boundary_small_major91
end EHReflect.Arithmetic
