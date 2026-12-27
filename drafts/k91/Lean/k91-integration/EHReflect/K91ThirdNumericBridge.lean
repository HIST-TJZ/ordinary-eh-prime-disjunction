import EHReflect.K91SlabReal
import EHReflect.K91ThirdGeneral
noncomputable section
namespace EHReflect.Resolution.K91
open EHReflect.Moments EHReflect.Moments.Coupled
open Finset MeasureTheory Set Filter
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem ceilLog_upper {n : ℕ} (hn : 0<n) : n≤2^ceilLog n := by
  have h : 2*n-1 < 2^(Nat.log2 (2*n-1)+1) := Nat.lt_log2_self
  unfold ceilLog
  rw [pow_succ] at h
  omega

theorem log_upper {n : ℕ} (hn : 0<n) : Real.log (n:ℝ)≤(7/10:ℝ)*(ceilLog n:ℝ) := by
  have h := ceilLog_upper hn
  have he := Real.log_le_log (by positivity : 0<(n:ℝ)) (by exact_mod_cast h : (n:ℝ)≤(2:ℝ)^ceilLog n)
  rw [Real.log_pow] at he
  have h2 : Real.log (2:ℝ)≤7/10 := Real.log_two_lt_d9.le.trans (by norm_num)
  exact he.trans (by nlinarith only [mul_le_mul_of_nonneg_left h2 (show 0≤(ceilLog n:ℝ) from Nat.cast_nonneg _)])

theorem depthMean_cast (n : ℕ) : depthMean n=(harmTail n:ℝ) := by
  induction n with
  | zero => norm_num [depthMean,harmTail]
  | succ n ih =>
    rw [depthMean,harmTail,ih,Rat.cast_add,Rat.cast_div,Rat.cast_add]
    push_cast
    ring

theorem depthMean_upper (n : ℕ) : depthMean n≤((if n<1000 then harmTail n else 7/10*(ceilLog (n+1):ℚ)):ℚ) := by
  by_cases h : n<1000
  · rw [if_pos h,depthMean_cast]
  · rw [if_neg h]
    push_cast
    exact (depthMean_log n).trans (by simpa only [Nat.cast_succ] using log_upper (Nat.succ_pos n))

theorem phi91_mono {r m m' c c' : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) (hc : 0 ≤ c) (hM : m ≤ m') (hC : c ≤ c') :
    phi91 r m c ≤ phi91 r m' c' := by unfold phi91;gcongr; exact hc.trans hC

theorem cap3_real (n : ℕ) :
    2*((n:ℝ)+7)^3*
      (phi91 2 (5/3) (1/3+4*Real.log ((n:ℝ)+7))+
       phi91 1 (29/20+depthMean n) (1/3+4*Real.log ((n:ℝ)+7)))≤(cap3 (n+7):ℝ) := by
  have hm := depthMean_upper n
  have hc0 : 0≤(1/3:ℝ)+4*Real.log ((n:ℝ)+7) := by have h := Real.log_nonneg (show 1≤(n:ℝ)+7 by have := Nat.cast_nonneg (α:=ℝ) n; linarith);linarith
  have hc := log_upper (n:=n+7) (by omega)
  push_cast at hc
  have hc' : (1/3:ℝ)+4*Real.log ((n:ℝ)+7)≤1/3+14/5*(ceilLog (n+7):ℝ) := by linarith
  have h1 := phi91_mono (r:=2) (m:=5/3) (by norm_num) (by norm_num) hc0 le_rfl hc'
  have h2 := phi91_mono (r:=1) (m:=29/20+depthMean n) (by norm_num)
    (by have h := depthMean_nn n;linarith) hc0 (add_le_add_left hm _) hc'
  have H := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0≤2*((n:ℝ)+7)^3 by positivity)
  refine H.trans_eq ?_
  unfold cap3
  dsimp only
  rw [show n+7-7=n by omega]
  unfold phi91 phi
  push_cast
  ring

theorem third_general_cap3 {f0 : Parts→ℝ} (hf : AllTests f0) (hs : SymmetricTest f0)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (hn : 2 ≤ n)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ n+5 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f0)) t| ≤ δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ n+5 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f0)) t| ≤ δ) :
    |thirdF91 f0 [2,2,n]| ≤(cap3 (n+7):ℝ)*δ := by
  have h := third_general_22n hf hs hδ n hn hS hD
  refine h.trans ?_
  have he := mul_le_mul_of_nonneg_right (cap3_real n) hδ
  convert he using 1
  ring
#print axioms cap3_real
#print axioms third_general_cap3
end EHReflect.Resolution.K91
