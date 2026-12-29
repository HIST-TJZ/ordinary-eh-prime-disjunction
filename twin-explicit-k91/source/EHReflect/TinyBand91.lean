import EHReflect.TinyLimit91
import EHReflect.K91HybridPartition
noncomputable section
namespace EHReflect.Arithmetic.Tiny91
open Finset Limit Filter Topology MeasureTheory Set Moments
open Resolution.K91Hybrid

def tent (d x : ℝ) := max 0 (min 1 (min ((x-(99/100)*d)/(d/100)) (((201/100)*d-x)/(d/100))))
def bandSum (d : ℝ) (l : Parts) := ∑ j∈range 3,tent d (l.getD j 0)
def headGain (i : ℕ) (l : Parts) := max 0 (l.getD i 0-1/4)
def headSum (l : Parts) := ∑ i∈range 3,headGain i l
def headPiece (d : ℝ) (i : ℕ) (l : Parts) :=
  bandSum d l*(headGain i l/max (1/100) (headSum l))

theorem tent_cont (d : ℝ) : Continuous (tent d) :=
  continuous_const.max (continuous_const.min (((continuous_id.sub continuous_const).div_const _).min
    ((continuous_const.sub continuous_id).div_const _)))
theorem tent_nn (d x : ℝ) : 0≤tent d x := le_max_left _ _
theorem tent_le (d x : ℝ) : tent d x≤1 := max_le zero_le_one (min_le_left _ _)
theorem tent_one {d x : ℝ} (hd : 0<d) (hx : d≤x) (hx' : x≤2*d) : tent d x=1 := by
  unfold tent
  rw [min_eq_left (le_min ((le_div_iff₀ (by positivity)).mpr (by linarith))
    ((le_div_iff₀ (by positivity)).mpr (by linarith))),max_eq_right zero_le_one]
theorem tent_zero_left {d x : ℝ} (hd : 0<d) (hx : x≤(99/100)*d) : tent d x=0 := by
  unfold tent
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity))))
theorem tent_zero_right {d x : ℝ} (hd : 0<d) (hx : (201/100)*d≤x) : tent d x=0 := by
  unfold tent
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity))))
theorem bandSum_cont (d : ℝ) : Continuous (bandSum d) :=
  continuous_finset_sum _ fun j _=>(tent_cont d).comp (parts_coord j)
theorem bandSum_nn (d : ℝ) (l : Parts) : 0≤bandSum d l :=
  sum_nonneg (fun _ _=>tent_nn _ _)
theorem bandSum_one_le {d : ℝ} (hd : 0<d) {l : Parts} (hl : l.length=3)
    (h : ∃ x∈l,d≤x ∧ x≤2*d) : 1≤bandSum d l := by
  obtain ⟨x,hx,h1,h2⟩ := h
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  have hm : i∈range 3 := mem_range.mpr (by omega)
  have he : tent d (l.getD i 0)=1 := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact tent_one hd h1 h2
  rw [←he]
  exact single_le_sum (fun j _=>tent_nn d (l.getD j 0)) hm

theorem gain_cont (i : ℕ) : Continuous (headGain i) :=
  continuous_const.max ((parts_coord i).sub continuous_const)
theorem sum_cont : Continuous headSum := continuous_finset_sum _ fun i _=>gain_cont i
theorem headPiece_cont (d : ℝ) (i : ℕ) : Continuous (headPiece d i) :=
  (bandSum_cont d).mul ((gain_cont i).div (continuous_const.max sum_cont)
    (fun _=>((by norm_num : (0:ℝ)<1/100).trans_le (le_max_left _ _)).ne'))
theorem headPiece_nn (d : ℝ) (i : ℕ) (l : Parts) : 0≤headPiece d i l :=
  mul_nonneg (bandSum_nn _ _) (div_nonneg (le_max_left _ _) ((by norm_num : (0:ℝ)≤1/100).trans (le_max_left _ _)))
theorem headPiece_away (d : ℝ) (i : ℕ) : ∀ t,firstVal t≤1/4→(headPiece d i∘back i) t=0 := by
  intro t ht
  have hh : (back i t).getD i 0≤1/4 := inserted_small t.tail i ht (by norm_num)
  simp only [Function.comp_apply,headPiece,headGain,max_eq_left (sub_nonpos.mpr hh),zero_div,mul_zero]

theorem sum_lower {l : Parts} (hl : l.length=3) (hs : 99/100≤l.sum) : (1/100:ℝ)≤headSum l := by
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨e,t⟩⟩⟩⟩ <;> simp at hl
  simp only [headSum,Finset.sum_range_succ,headGain,List.getD_cons_zero,List.getD_cons_succ,Finset.sum_range_zero,zero_add]
  simp only [List.sum_cons,List.sum_nil,add_zero] at hs
  linarith only [hs,le_max_right (0:ℝ) (a-1/4),le_max_right (0:ℝ) (b-1/4),le_max_right (0:ℝ) (c-1/4)]

theorem pieces_total {l : Parts} (hl : l.length=3) (hs : 99/100≤l.sum) (d : ℝ) :
    ∑ i∈range 3,headPiece d i l=bandSum d l := by
  simp only [headPiece,← mul_sum,← sum_div]
  have hh := sum_lower hl hs
  rw [max_eq_right hh,← headSum,div_self ((by norm_num : (0:ℝ)<1/100).trans_le hh).ne',mul_one]

theorem pieces_le (d : ℝ) (l : Parts) : ∑ i∈range 3,headPiece d i l≤bandSum d l := by
  simp only [headPiece,← mul_sum,← sum_div]
  rw [← headSum]
  exact mul_le_of_le_one_right (bandSum_nn _ _) ((div_le_one ((by norm_num : (0:ℝ)<1/100).trans_le (le_max_left _ _))).mpr
    (le_max_right _ _))

theorem tent_int {d : ℝ} (hd : 0<d) (hd' : (201/100)*d≤1) :
    (∫ x in (0:ℝ)..1,tent d x)≤(102/100)*d := by
  let a := (99/100)*d
  let b := (201/100)*d
  have ha : 0≤a := by unfold a;positivity
  have hab : a≤b := by unfold a b;linarith
  have hc := tent_cont d
  have h0 : (∫ x in (0:ℝ)..a,tent d x)=0 := by
    rw [intervalIntegral.integral_of_le ha]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact tent_zero_left hd hx.2
  have h1 : (∫ x in b..1,tent d x)=0 := by
    rw [intervalIntegral.integral_of_le hd']
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact tent_zero_right hd hx.1.le
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ:=volume) 0 a) (hc.intervalIntegrable (μ:=volume) a b)
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ:=volume) 0 b) (hc.intervalIntegrable (μ:=volume) b 1)
  have hm := intervalIntegral.integral_mono_on hab (hc.intervalIntegrable (μ:=volume) a b)
    ((continuous_const (y:=(1:ℝ))).intervalIntegrable (μ:=volume) a b) (fun x _=>tent_le d x)
  rw [intervalIntegral.integral_const] at hm
  simp only [smul_eq_mul,mul_one] at hm
  unfold a b at *
  linarith

#print axioms pieces_total
#print axioms tent_int
end EHReflect.Arithmetic.Tiny91
