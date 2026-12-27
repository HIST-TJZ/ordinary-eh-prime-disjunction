import EHReflect.HeadLimit

/-! A continuous partition among possible marked large parts.
The pieces add with no dependence on the number of coordinates. -/
noncomputable section
namespace EHReflect.Arithmetic
open Finset Limit Moments

def gain (δ : ℝ) (i : ℕ) (t : Parts) := max 0 (t.getD i 0-6*δ)
def gains (δ : ℝ) (k : ℕ) (t : Parts) := ∑ i ∈ range (k+1), gain δ i t
def piece (δ : ℝ) (k : ℕ) (f : Parts → ℝ) (i : ℕ) (t : Parts) :=
  Limit.cap δ t * f t * (gain δ i t / max δ (gains δ k t))

variable {δ : ℝ} {k i : ℕ} {f : Parts → ℝ} {t : Parts}

theorem gain_cont (δ : ℝ) (i : ℕ) : Continuous (gain δ i) :=
  continuous_const.max ((parts_coord i).sub continuous_const)

theorem gains_cont (δ : ℝ) (k : ℕ) : Continuous (gains δ k) :=
  continuous_finset_sum _ fun i _ => gain_cont δ i

theorem piece_cont (hδ : 0 < δ) (hc : Continuous f) (k i : ℕ) :
    Continuous (piece δ k f i) :=
  ((cap_cont δ).mul hc).mul ((gain_cont δ i).div (continuous_const.max (gains_cont δ k))
    (fun _ => (hδ.trans_le (le_max_left _ _)).ne'))

theorem piece_nn (hδ : 0 < δ) (hf : ∀ t, 0 ≤ f t) (k i : ℕ) (t : Parts) :
    0 ≤ piece δ k f i t :=
  mul_nonneg (mul_nonneg (cap_nonneg _ _) (hf _))
    (div_nonneg (le_max_left _ _) (hδ.le.trans (le_max_left _ _)))

theorem gains_lower (hδ : 0 < δ) (ht : t.length = k+1) (he : Limit.cap δ t ≠ 0) :
    δ ≤ gains δ k t := by
  have hh := mt (cap_zero hδ) he
  rw [greatest_le (show 0 ≤ 12*δ by positivity)] at hh
  push_neg at hh
  obtain ⟨x,hx,hu⟩ := hh
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  refine le_trans ?_ (single_le_sum (f:=fun j => gain δ j t)
    (fun j _ => le_max_left _ _) (show i ∈ range (k+1) by rw [mem_range,← ht]; exact hi))
  change δ ≤ gain δ i t
  rw [gain,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact le_max_of_le_right (by linarith)

theorem pieces_total (hδ : 0 < δ) (ht : t.length = k+1) (f : Parts → ℝ) :
    ∑ i ∈ range (k+1), piece δ k f i t = Limit.cap δ t * f t := by
  simp only [piece,← mul_sum,← sum_div]
  by_cases he : Limit.cap δ t = 0
  · rw [he,zero_mul,zero_mul]
  have hh := gains_lower hδ ht he
  rw [max_eq_right hh,← gains,div_self (hδ.trans_le hh).ne',mul_one]

theorem inserted_small (t : Parts) (i : ℕ) {x a : ℝ} (hx : x ≤ a) (ha : 0 ≤ a) :
    (t.insertIdx i x).getD i 0 ≤ a := by
  induction i generalizing t with
  | zero => simpa using hx
  | succ i ih =>
    cases t with
    | nil => simpa [List.insertIdx] using ha
    | cons y t => simpa using ih t

theorem piece_away (hδ : 0 < δ) (k i : ℕ) (f : Parts → ℝ) :
    Away δ (piece δ k f i ∘ back i) := by
  intro t ht
  have hh : (back i t).getD i 0 ≤ 6*δ := inserted_small t.tail i ht (by positivity)
  simp only [Function.comp_apply,piece,gain,max_eq_left (sub_nonpos.mpr hh),zero_div,mul_zero]

#print axioms pieces_total
#print axioms piece_away
end EHReflect.Arithmetic
