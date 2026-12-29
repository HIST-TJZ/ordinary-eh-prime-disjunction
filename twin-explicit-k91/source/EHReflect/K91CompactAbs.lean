import EHReflect.K91MajorBatch
noncomputable section
set_option maxHeartbeats 3000000
namespace EHReflect.Arithmetic.DirectMark224
open Short Limit Finset Set Filter Topology Resolution.Aux224
def absRate91 (E1 E2 w l0 l1 eta : ℝ) :=
  (E1+eta)/(2*l0)+l0/2*((101/100)/w)+((E2+eta)/(2*l1)+(101/100)*l1/2)*(2*Real.sqrt w+eta)

theorem absRate_cont91 (E1 E2 w l0 l1 : ℝ) :
    Continuous (absRate91 E1 E2 w l0 l1) := by unfold absRate91;fun_prop

theorem absRate_zero91 (E1 E2 w l0 l1 : ℝ) :
    absRate91 E1 E2 w l0 l1 0=rate w l0 l1 E1 E2 := by unfold absRate91 rate;ring

theorem absMajor_nn91 {X Y : ℕ} {w l0 l1 : ℝ} (hl : 0<Real.log X) (hl0 : 0<l0) (hl1 : 0<l1) (F : ℝ→ℝ) :
    0≤major X w l0 l1 F Y := by
  unfold major
  rw [singleton_read,singleton_read]
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (mul_nonneg (by positivity) (sq_nonneg _)))
    (batchQ_nn hl1 hl _)) (batchR_nn hl1 hl)

theorem compact_abs_event91 {ι : Type*} {u : Filter ι} {S : ι→ℕ} {o : Mode}
    {δ eps : ℝ} (he : EHAt (stride224 δ)) (ho : o.Allowed) (hd : 0<δ)
    (hS : Tendsto S u atTop) (hgood : ∀ᶠ i in u,GoodBase (S i))
    {F G : ℝ→ℝ} {B C r s w v l0 l1 m0 m1 E1 E2 D1 D2 : ℝ}
    (hF : SmoothCost 7 B F) (hG : SmoothCost 7 C G)
    (hFe : Ends F) (hGe : Ends G)
    (hFs : ∀ x,r<x→F x=0) (hGs : ∀ x,s<x→G x=0)
    (hF1 : energy497 F≤E1) (hF2 : cumulative (deriv (deriv F)) 1≤E2)
    (hG1 : energy497 G≤D1) (hG2 : cumulative (deriv (deriv G)) 1≤D2)
    (hr : 0<r) (hs : 0<s) (hw : 0<w) (hv : 0<v) (hwr : w≤r) (hvs : v≤s)
    (hw1 : w≤1) (hv1 : v≤1) (hl0 : 0<l0) (hl1 : 0<l1) (hm0 : 0<m0) (hm1 : 0<m1)
    (hroom : w+2*r+(v+2*s)≤1-o.loss-δ) (heps : 0<eps) :
    ∀ᶠ i in u,(o.row (Arithmetic.board (S i))).eval (fun z=>|Q F (o.a z)*Q G (o.c z)|)≤
      rate w l0 l1 E1 E2 * rate v m0 m1 D1 D2+eps := by
  let f := fun eta => absRate91 E1 E2 w l0 l1 eta * absRate91 D1 D2 v m0 m1 eta
  have hf : Continuous f := (absRate_cont91 _ _ _ _ _).mul (absRate_cont91 _ _ _ _ _)
  have h0 : f 0=rate w l0 l1 E1 E2*rate v m0 m1 D1 D2 := by simp [f,absRate_zero91]
  obtain ⟨eta,heta,hsmall⟩ : ∃ eta : ℝ,0<eta ∧ f eta<f 0+eps/2 := by
    have H := hf.continuousAt.eventually (gt_mem_nhds (show f 0<f 0+eps/2 by linarith))
    obtain ⟨d,hd',hδ⟩ := Metric.mem_nhds_iff.mp H
    exact ⟨d/2,half_pos hd',hδ (show d/2∈Metric.ball 0 d by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hd')];linarith)⟩
  let J := fun X j=>absBatch91 X w l0 l1 F j
  let K := fun X j=>absBatch91 X v m0 m1 G j
  let a := fun j=>absE91 E1 E2 w l0 l1 eta j
  let b := fun j=>absE91 D1 D2 v m0 m1 eta j
  have hpair : ∀ᶠ i in u,∀ j∈(Finset.univ : Finset (Fin 4)), ∀ k∈(Finset.univ : Finset (Fin 4)),
      o.count (Arithmetic.board (S i)) (fun Y Z=> (J (S i) j).read (Real.log (S i)) Y*(K (S i) k).read (Real.log (S i)) Z)≤a j*b k+eps/32 := by
    apply (eventually_all_finset (Finset.univ : Finset (Fin 4))).mpr
    intro j _
    apply (eventually_all_finset (Finset.univ : Finset (Fin 4))).mpr
    intro k _
    exact Batch.batch_pair_event91 (J:=fun X=>absBatch91 X w l0 l1 F j) (K:=fun X=>absBatch91 X v m0 m1 G k) he ho hd hS hgood
      (absBatch_ready91 he hF hFe hFs hF1 hF2 hr hw hwr hw1 hl0 hl1 heta j)
      (absBatch_ready91 he hG hGe hGs hG1 hG2 hs hv hvs hv1 hm0 hm1 heta k)
      (absBatch_type91 hF hFe hF1 hw hw1 hl0 heta j) hroom
      (by positivity) (mul_nonneg (absM_nn91 hw hl0 hl1 j) (absM_nn91 hv hm0 hm1 k))
  filter_upwards [hpair,hS.eventually window_eventual] with i hp hwX
  rw [Mode.count_sym (o:=o) ho _ (fun x y=>|Q F x*Q G y|)
    (fun _ _ _ _ h h'=>by dsimp; rw [Q_perm h,Q_perm h']),board_L]
  have hle := ho.count_mono (X:=S i) (f:=fun Y Z=>|sieve (Real.log (S i)) F Y*sieve (Real.log (S i)) G Z|)
    (g:=fun Y Z=>major (S i) w l0 l1 F Y*major (S i) v m0 m1 G Z)
    (fun Y Z hY hZ=>by
      dsimp only []
      rw [abs_mul]
      exact mul_le_mul (point hw hl0 hl1 hwX.log_pos hY.residual F)
        (point hv hm0 hm1 hwX.log_pos hZ.residual G) (abs_nonneg _)
        (absMajor_nn91 hwX.log_pos hl0 hl1 F))
  refine hle.trans ?_
  have hsum : o.count (Arithmetic.board (S i)) (fun Y Z=>major (S i) w l0 l1 F Y*major (S i) v m0 m1 G Z)=
      ∑ j:Fin 4,∑ k:Fin 4,o.count (Arithmetic.board (S i)) (fun Y Z=>(J (S i) j).read (Real.log (S i)) Y*(K (S i) k).read (Real.log (S i)) Z) := by
    simp_rw [absMajor_sum91, sum_mul_sum]
    unfold Mode.count
    dsimp only [J,K]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
  rw [hsum]
  have H := sum_le_sum (fun j (_:j∈(Finset.univ : Finset (Fin 4)))=>sum_le_sum
    (fun k (_:k∈(Finset.univ : Finset (Fin 4)))=>hp j (mem_univ j) k (mem_univ k)))
  refine H.trans ?_
  simp_rw [sum_add_distrib,←mul_sum]
  norm_num
  have ha : ∑ j:Fin 4,a j=absRate91 E1 E2 w l0 l1 eta := absE_sum91 _ _ _ _ _ _
  have hb : ∑ j:Fin 4,b j=absRate91 D1 D2 v m0 m1 eta := absE_sum91 _ _ _ _ _ _
  rw [←sum_mul,ha,hb]
  change f eta+4*(4*(eps/32))≤_
  rw [h0] at hsmall
  linarith only [hsmall]

#print axioms compact_abs_event91
end EHReflect.Arithmetic.DirectMark224
