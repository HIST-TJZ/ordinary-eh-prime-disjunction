import EHReflect.MaskHeadWeights91
noncomputable section
namespace EHReflect.Arithmetic.Mask91
open Short Finset Limit Filter Topology MeasureTheory Set Moments

def invMaxPay (tau : ℝ) (k : ℕ) (q : Parts  →  ℝ) (l : Parts) :=
  refPay tau k q l/max (tau/2) (greatest l)
def coordPay (tau : ℝ) (k i j : ℕ) (q : Parts  →  ℝ) (l : Parts) :=
  l.getD i 0*piece tau k i j q l

theorem invMaxPay_cont {tau : ℝ} (ht : 0<tau) (k : ℕ) {q : Parts  →  ℝ} (hq : Continuous q) :
    Continuous (invMaxPay tau k q) :=
  (refPay_cont ht k hq).div (continuous_const.max greatest_cont) (fun _=>((by positivity : 0<tau/2).trans_le (le_max_left _ _)).ne')
theorem coordPay_cont {tau : ℝ} (ht : 0<tau) (k i j : ℕ) {q : Parts  →  ℝ} (hq : Continuous q) :
    Continuous (coordPay tau k i j q) := (parts_coord i).mul (piece_cont ht k i j hq)

theorem inserted_exact (l : Parts) (i : ℕ) (x : ℝ) (hi : i ≤ l.length) :
    (l.insertIdx i x).getD i 0=x := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons a l =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at hi
      simp only [List.insertIdx_succ_cons,List.getD_cons_succ,ih l hi]
theorem back_coord {l : Parts} {i : ℕ} (hi : i<l.length) : (back i l).getD i 0=firstVal l := by
  unfold back firstVal
  apply inserted_exact
  cases l with
  | nil => simp at hi
  | cons x l => simp only [List.length_cons] at hi;simpa using Nat.le_of_lt_succ hi

theorem piece_support {tau : ℝ} (ht : 0<tau) (ht' : tau ≤ 1) {k i j : ℕ} {q : Parts  →  ℝ} {l : Parts}
    (hn : piece tau k i j q l ≠ 0) :
    tau/2 ≤ l.getD i 0 ∧ (999/1000)*greatest l<l.getD i 0 ∧ base tau j<l.getD i 0 := by
  have hq : refPay tau k q l ≠ 0 := by intro h;exact hn (by simp [piece,h])
  have hi : headWeight tau k i l ≠ 0 := by intro h;exact hn (by simp [piece,h])
  have hj : bin tau j (l.getD i 0) ≠ 0 := by intro h;exact hn (by unfold piece; rw [h,mul_zero])
  have hnear := headWeight_support ht hi
  have hlen : i<l.length := by
    by_contra h
    have hzero : l.getD i 0=0 := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h),Option.getD_none]
    rw [hzero] at hnear
    linarith [greatest_nn l]
  have hrough := coord_rough ht ht' hlen (refPay_rough ht hq).le
  exact ⟨hrough,hnear,(bin_support ht hrough hj).1⟩

theorem away {tau : ℝ} (ht : 0<tau) (ht' : tau ≤ 1) (k i j : ℕ) (q : Parts → ℝ) :
    ∀ l,firstVal l ≤ base tau j  →  (piece tau k i j q∘back i) l=0 := by
  intro l hl
  by_contra! h
  have hs := (piece_support ht ht' h).2.2
  have hn : 0 ≤ base tau j := (by positivity : 0 ≤ tau/4).trans (le_max_left _ _)
  have hh : (back i l).getD i 0 ≤ base tau j := inserted_small l.tail i hl hn
  exact not_lt_of_ge hh hs

theorem total {tau : ℝ} (ht : 0<tau) (ht' : tau ≤ 1) {k : ℕ} {l : Parts} (hl : l.length=k+1)
    (hbox : ∀ x∈l,x ≤ 1) (q : Parts → ℝ) :
    (∑ i∈range (k+1),∑ j∈grid tau,piece tau k i j q l)=refPay tau k q l := by
  by_cases hz : refPay tau k q l=0
  · simp [piece,hz]
  have hrough := (refPay_rough ht hz).le
  have hm : tau/2 ≤ greatest l := (coord_rough ht ht' (i:=0) (by omega) hrough).trans (coord_max _ _)
  have hi (i : ℕ) (hi : i∈range (k+1)) : (∑ j∈grid tau,piece tau k i j q l)=
      refPay tau k q l*headWeight tau k i l := by
    have hlen : i<l.length := by rw [hl];exact mem_range.mp hi
    have hy0 : 0 ≤ l.getD i 0 := (by positivity : 0 ≤ tau/2).trans (coord_rough ht ht' hlen hrough)
    have hy1 : l.getD i 0 ≤ 1 := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen,Option.getD_some]
      exact hbox _ (List.getElem_mem hlen)
    simp only [piece,←mul_sum,bin_total ht hy0 hy1,mul_one]
  rw [sum_congr rfl hi,←mul_sum,headWeight_total ht hl hm,mul_one]

theorem sum_le {tau : ℝ} (ht : 0<tau) (k : ℕ) {q : Parts → ℝ} (hq : ∀ l,0 ≤ q l) (l : Parts) :
    (∑ i∈range (k+1),∑ j∈grid tau,piece tau k i j q l) ≤ refPay tau k q l := by
  refine le_trans (b:=∑ i∈range (k+1),refPay tau k q l*headWeight tau k i l) ?_ ?_
  · apply sum_le_sum
    intro i hi
    simp only [piece,←mul_sum]
    exact mul_le_of_le_one_right (mul_nonneg (refPay_nn ht k hq l) (headWeight_nn ht k i l)) (bin_sum_le _ _)
  · rw [←mul_sum]
    exact mul_le_of_le_one_right (refPay_nn ht k hq l) (headWeight_sum_le ht k l)

theorem price_le {tau : ℝ} (ht : 0<tau) (ht' : tau ≤ 1) (k : ℕ) {q : Parts → ℝ} (hq : ∀ l,0 ≤ q l) (l : Parts) :
    (∑ i∈range (k+1),∑ j∈grid tau,(21/10)/rad tau j^2*coordPay tau k i j q l) ≤ 
      (85/10)*invMaxPay tau k q l := by
  refine le_trans (b:=∑ i∈range (k+1),∑ j∈grid tau,(85/10)/max (tau/2) (greatest l)*piece tau k i j q l) ?_ ?_
  · apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    by_cases hzero : piece tau k i j q l=0
    · simp [coordPay,hzero]
    have hs := piece_support ht ht' hzero
    have hm : tau/2 ≤ greatest l := hs.1.trans (coord_max _ _)
    have hm' : 0<greatest l := (by positivity : 0<tau/2).trans_le hm
    have hj' : bin tau j (l.getD i 0) ≠ 0 := by intro h;exact hzero (by unfold piece; rw [h,mul_zero])
    rw [coordPay,←mul_assoc,max_eq_right hm]
    exact mul_le_mul_of_nonneg_right (price_point ht hs.1 hm' hs.2.1.le hj') (piece_nn ht k i j hq l)
  · simp_rw [← mul_sum]
    unfold invMaxPay
    have hP : 0 ≤ (85/10)/max (tau/2) (greatest l) := by positivity
    exact (mul_le_mul_of_nonneg_left (sum_le ht k hq l) hP).trans_eq (by ring)

theorem weighted_back {tau : ℝ} (ht : 0<tau) {k i j : ℕ} (hi : i ≤ k) {q : Parts → ℝ} (hq : Continuous q) :
    (∫ l,weight (piece tau k i j q∘back i) l ∂simplex k 1)=
      ∫ l,coordPay tau k i j q l ∂simplex k 1 := by
  rw [← back_simplex hi (coordPay_cont ht k i j hq)]
  apply integral_congr_ae
  filter_upwards [simplex_ae k 1] with l hl
  unfold weight coordPay
  simp only [Function.comp_apply,back_coord (show i<l.length by have:=hl.1;omega)]

theorem price_integral {tau : ℝ} (ht : 0<tau) (ht' : tau ≤ 1) (k : ℕ) {q : Parts → ℝ}
    (hq : Continuous q) (hq0 : ∀ l,0 ≤ q l) :
    (∑ i∈range (k+1),∑ j∈grid tau,(21/10)/rad tau j^2*
      (∫ l,weight (piece tau k i j q∘back i) l ∂simplex k 1)) ≤ 
      (85/10)*(∫ l,invMaxPay tau k q l ∂simplex k 1) := by
  have hcon : ∀ i j,Continuous (fun l=>((21/10)/rad tau j^2)*coordPay tau k i j q l) :=
    fun i j=>continuous_const.mul (coordPay_cont ht k i j hq)
  have hm : ∀ i∈range (k+1), (∑ j∈grid tau,(21/10)/rad tau j^2*
      (∫ l,weight (piece tau k i j q∘back i) l ∂simplex k 1))=
      ∫ l,∑ j∈grid tau,(21/10)/rad tau j^2*coordPay tau k i j q l ∂simplex k 1 := by
    intro i hi
    rw [integral_finset_sum]
    · apply sum_congr rfl
      intro j hj
      rw [weighted_back ht (Nat.le_of_lt_succ (mem_range.mp hi)) hq,integral_const_mul]
    · intro j hj
      exact (continuous_STest (hcon i j) _).integrable le_rfl
  rw [sum_congr rfl hm,← integral_finset_sum,← integral_const_mul]
  · exact integral_mono
      ((continuous_STest (continuous_finset_sum _ fun i _=>continuous_finset_sum _ fun j _=>hcon i j) _).integrable le_rfl)
      ((continuous_STest (continuous_const.mul (invMaxPay_cont ht k hq)) _).integrable le_rfl)
      (price_le ht ht' k hq0)
  · intro i hi
    exact (continuous_STest (continuous_finset_sum _ fun j _=>hcon i j) _).integrable le_rfl

#print axioms total
#print axioms away
#print axioms price_integral
end EHReflect.Arithmetic.Mask91
