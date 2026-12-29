import EHReflect.MaskGrid91
noncomputable section
namespace EHReflect.Arithmetic.Mask91
open Short Finset Limit Filter Topology MeasureTheory Set Moments

def gain (i : ℕ) (l : Parts) := max 0 (l.getD i 0-(999/1000)*greatest l)
def gainSum (k : ℕ) (l : Parts) := ∑ i∈range (k+1),gain i l
def headWeight (tau : ℝ) (k i : ℕ) (l : Parts) := gain i l/max (tau/10000) (gainSum k l)

theorem gain_cont (i : ℕ) : Continuous (gain i) :=
  continuous_const.max ((parts_coord i).sub (continuous_const.mul greatest_cont))
theorem headWeight_cont {tau : ℝ} (ht : 0<tau) (k i : ℕ) : Continuous (headWeight tau k i) :=
  (gain_cont i).div (continuous_const.max (continuous_finset_sum _ fun j _=>gain_cont j))
    (fun _=>((by positivity : 0<tau/10000).trans_le (le_max_left _ _)).ne')
theorem headWeight_nn {tau : ℝ} (ht : 0<tau) (k i : ℕ) (l : Parts) :
    0  ≤  headWeight tau k i l :=
  div_nonneg (le_max_left _ _) ((by positivity : 0 ≤ tau/10000).trans (le_max_left _ _))
theorem headWeight_support {tau : ℝ} (ht : 0<tau) {k i : ℕ} {l : Parts}
    (hn : headWeight tau k i l ≠ 0) : (999/1000)*greatest l<l.getD i 0 := by
  by_contra! he
  exact hn (by unfold headWeight gain;rw [max_eq_left (sub_nonpos.mpr he),zero_div])

theorem gains_ge {tau : ℝ} (ht : 0<tau) {k : ℕ} {l : Parts}
    (hl : l.length=k+1) (hm : tau/2 ≤ greatest l) : tau/10000 ≤ gainSum k l := by
  by_contra! h
  have hu : ∀ x∈l,x ≤ (999/1000)*greatest l+tau/10000 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have hmem : i∈range (k+1) := mem_range.mpr (by omega)
    have hh := (single_le_sum (f:=fun j=>gain j l) (fun _ _=>le_max_left _ _) hmem).trans_lt h
    have hv := le_max_right (0:ℝ) (l.getD i 0-(999/1000)*greatest l)
    rw [← show gain i l=max 0 (l.getD i 0-(999/1000)*greatest l) from rfl] at hv
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] at hv
    linarith
  have hv := (greatest_le (show 0 ≤ (999/1000)*greatest l+tau/10000 by have:=greatest_nn l;positivity)).mpr hu
  linarith

theorem headWeight_total {tau : ℝ} (ht : 0<tau) {k : ℕ} {l : Parts}
    (hl : l.length=k+1) (hm : tau/2 ≤ greatest l) :
    ∑ i∈range (k+1),headWeight tau k i l=1 := by
  simp only [headWeight,←sum_div]
  change gainSum k l/max (tau/10000) (gainSum k l)=1
  have h := gains_ge ht hl hm
  rw [max_eq_right h,div_self ((by positivity : 0<tau/10000).trans_le h).ne']
theorem headWeight_sum_le {tau : ℝ} (ht : 0<tau) (k : ℕ) (l : Parts) :
    ∑ i∈range (k+1),headWeight tau k i l ≤ 1 := by
  simp only [headWeight,←sum_div]
  change gainSum k l/max (tau/10000) (gainSum k l)≤1
  exact (div_le_one ((by positivity : 0<tau/10000).trans_le (le_max_left _ _))).mpr (le_max_right _ _)

def roughClip (tau : ℝ) (l : Parts) := clamp ((least l-tau/2)/(tau/2))
def denom (tau : ℝ) (k : ℕ) (l : Parts) := ∏ i∈range (k+1),max (tau/2) (l.getD i 0)
def refPay (tau : ℝ) (k : ℕ) (q : Parts → ℝ) (l : Parts) :=
  roughClip tau l*q l/(((k+1).factorial:ℝ)*denom tau k l)
def piece (tau : ℝ) (k i j : ℕ) (q : Parts → ℝ) (l : Parts) :=
  refPay tau k q l*headWeight tau k i l*bin tau j (l.getD i 0)

theorem roughClip_cont (tau : ℝ) : Continuous (roughClip tau) :=
  continuous_const.max (continuous_const.min ((least_cont.sub continuous_const).div_const _))
theorem roughClip_nn (tau : ℝ) (l : Parts) : 0 ≤ roughClip tau l := clamp_nn _
theorem roughClip_le (tau : ℝ) (l : Parts) : roughClip tau l ≤ 1 := clamp_le _
theorem roughClip_zero {tau : ℝ} (ht : 0<tau) {l : Parts} (hl : least l ≤ tau/2) : roughClip tau l=0 :=
  clamp_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (by positivity))
theorem roughClip_one {tau : ℝ} (ht : 0<tau) {l : Parts} (hl : tau ≤ least l) : roughClip tau l=1 :=
  clamp_one ((one_le_div (by positivity)).mpr (by linarith))
theorem denom_pos {tau : ℝ} (ht : 0<tau) (k : ℕ) (l : Parts) : 0<denom tau k l :=
  Finset.prod_pos (fun _ _=>(by positivity : 0<tau/2).trans_le (le_max_left _ _))
theorem denom_cont (tau : ℝ) (k : ℕ) : Continuous (denom tau k) :=
  continuous_finset_prod _ fun i _=>continuous_const.max (parts_coord i)
theorem refPay_cont {tau : ℝ} (ht : 0<tau) (k : ℕ) {q : Parts → ℝ} (hq : Continuous q) :
    Continuous (refPay tau k q) :=
  ((roughClip_cont tau).mul hq).div (continuous_const.mul (denom_cont tau k))
    (fun l=>(mul_pos (by positivity) (denom_pos ht k l)).ne')
theorem refPay_nn {tau : ℝ} (ht : 0<tau) (k : ℕ) {q : Parts → ℝ} (hq : ∀ l,0 ≤ q l) (l : Parts) :
    0 ≤ refPay tau k q l :=
  div_nonneg (mul_nonneg (roughClip_nn _ _) (hq _)) (mul_nonneg (by positivity) (denom_pos ht _ _).le)
theorem piece_cont {tau : ℝ} (ht : 0<tau) (k i j : ℕ) {q : Parts → ℝ} (hq : Continuous q) :
    Continuous (piece tau k i j q) :=
  ((refPay_cont ht k hq).mul (headWeight_cont ht k i)).mul ((bin_cont tau j).comp (parts_coord i))
theorem piece_nn {tau : ℝ} (ht : 0<tau) (k i j : ℕ) {q : Parts → ℝ} (hq : ∀ l,0 ≤ q l) (l : Parts) :
    0 ≤ piece tau k i j q l :=
  mul_nonneg (mul_nonneg (refPay_nn ht k hq l) (headWeight_nn ht k i l)) (bin_nn _ _ _)

theorem refPay_rough {tau : ℝ} (ht : 0<tau) {k : ℕ} {q : Parts → ℝ} {l : Parts}
    (h : refPay tau k q l ≠ 0) : tau/2<least l := by
  by_contra! hn
  exact h (by simp [refPay,roughClip_zero ht hn])

theorem coord_rough {tau : ℝ} (ht : 0<tau) (ht' : tau ≤ 1) {l : Parts} {i : ℕ}
    (hi : i<l.length) (hl : tau/2 ≤ least l) : tau/2 ≤ l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact (least_ge (by linarith : tau/2 ≤ 1)).mp hl _ (List.getElem_mem hi)

theorem prod_coords (l : Parts) : (∏ i∈range l.length,l.getD i 0)=l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,prod_range_succ',List.prod_cons]
    simp only [List.getD_cons_zero,List.getD_cons_succ]
    rw [ih,mul_comm]

theorem denom_exact {tau : ℝ} (ht : 0<tau) (ht' : tau ≤ 1) {k : ℕ} {l : Parts}
    (hl : l.length=k+1) (hr : tau/2 ≤ least l) : denom tau k l=l.prod := by
  unfold denom
  rw [←hl,←prod_coords l]
  apply prod_congr rfl
  intro i hi
  exact max_eq_right (coord_rough ht ht' (mem_range.mp hi) hr)

theorem refPay_exact {tau : ℝ} (ht : 0<tau) (ht' : tau ≤ 1) {k : ℕ} {q : Parts → ℝ} {l : Parts}
    (hl : l.length=k+1) (hr : tau ≤ least l) :
    ((k+1).factorial:ℝ)*l.prod*refPay tau k q l=q l := by
  have hh : tau/2 ≤ least l := (by linarith : tau/2 ≤ tau).trans hr
  rw [refPay,roughClip_one ht hr,one_mul,denom_exact ht ht' hl hh]
  have hpos : 0<((k+1).factorial:ℝ)*l.prod := by
    rw [←denom_exact ht ht' hl hh]
    exact mul_pos (by positivity) (denom_pos ht _ _)
  rw [mul_div_cancel₀ _ hpos.ne']

#print axioms headWeight_total
#print axioms refPay_exact
end EHReflect.Arithmetic.Mask91
