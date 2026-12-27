import EHReflect.SupportGrowth
noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff
open Support

theorem cutoff_inductionSeventh (P : ℝ → Prop)
    (base : ∀ u, 6/7 ≤ u → u ≤ 1 → P u)
    (step : ∀ u, 0 < u → u ≤ 6/7 → P (7/6*u) → P u) :
    ∀ u, 0 < u → u ≤ 1 → P u := by
  have aux : ∀ n : ℕ, ∀ u : ℝ, 0 < u → u ≤ 1 → (6/7:ℝ)^n ≤ u → P u := by
    intro n
    induction n with
    | zero =>
      intro u _ h₁ h₂
      rw [pow_zero] at h₂
      exact base u (by linarith) h₁
    | succ n ih =>
      intro u hu h₁ h₂
      rcases le_total (6/7) u with ha|ha
      · exact base u ha h₁
      rw [pow_succ] at h₂
      exact step u hu ha (ih _ (by positivity) (by linarith) (by linarith))
  intro u hu h₁
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 6/7) (by norm_num)).eventually (gt_mem_nhds hu)).exists
  exact aux n u hu h₁ hn.le

def fineFactor (k : ℕ) : ℝ := if k = 1 then 5/2 else if k = 2 then 11/4 else if k = 3 then 7/2 else 8

def rationalRun (B : ℝ) : ℕ → ℝ
  | 0 => 144*B^4
  | k+1 => 144*B^4*(7/6)^(4*(k+1)) + fineFactor (k+1)*rationalRun B k

def rationalPeak (B : ℝ) : ℝ := 144*B^4*(7/6)^18 + 6*rationalRun B 4

def RationalGrowth (k e : ℕ) (B f : ℝ) : Prop :=
  let C := rationalRun B k * (1/f); 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
    ∀ s : ℝ, ((k:ℝ)+1)/8 ≤ s → s ≤ 1 →
    ∀ F, SmoothCost k B F → Ends F → ∀ m, cost m u f s F ≤ C*(1/u)^e

variable {f : ℝ} (hf : 0 < f) (hf8 : f ≤ 1/8)
include hf hf8

theorem rationalInitial (B : ℝ) : RationalGrowth 0 18 B f := by
  refine ⟨by simp only [rationalRun]; positivity,?_⟩
  intro u hu hu' s hs hs' F hF hend m
  exact rough hu hu' hf (by linarith) (by simpa using hs) hs' hF hend m

theorem rationalAdvance {k e : ℕ} {B : ℝ}
    (hrel : e+4*(k+1)=18)
    (hm : 0 ≤ fineFactor (k+1))
    (hcoeff : 9/8*(7/6:ℝ)^4 ≤ fineFactor (k+1)*(1-(6/7:ℝ)^e)) (h : RationalGrowth k (e+4) B f) :
    RationalGrowth (k+1) e B f := by
  let C := rationalRun B k * (1/f)
  obtain ⟨hC,h⟩ := h
  change 0 ≤ C at hC
  let D := 144*B^4*(7/6)^(4*(k+1))*(1/f) + fineFactor (k+1)*C
  have hstart : 0 ≤ 144*B^4*(7/6)^(4*(k+1))*(1/f) := by positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have heq : rationalRun B (k+1)*(1/f) = D := by rw [rationalRun];unfold D C;ring
  unfold RationalGrowth
  rw [heq]
  refine ⟨hD,?_⟩
  apply cutoff_inductionSeventh (fun u => ∀ s : ℝ, (((k+1:ℕ):ℝ)+1)/8 ≤ s → s ≤ 1 →
    ∀ F, SmoothCost (k+1) B F → Ends F → ∀ m, cost m u f s F ≤ D*(1/u)^e)
  · intro u hu hu' s hs hs' F hF hend m
    have hu0 : 0 < u := by linarith
    have hinv : 1/u ≤ 7/6 := (div_le_iff₀ hu0).mpr (by linarith)
    have hrough := rough hu0 hu' hf (show f ≤ 1 by linarith)
      (by push_cast at hs; linarith [Nat.cast_nonneg (α:=ℝ) k]) hs' hF hend m
    have hpow : (1/u)^18 ≤ (7/6:ℝ)^(4*(k+1))*(1/u)^e := by
      rw [← hrel,pow_add,mul_comm ((1/u)^e)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hinv _) (by positivity)
    exact hrough.trans (by
      have h₁ := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 144*B^4*(1/f) by positivity)
      have h₂ := mul_le_mul_of_nonneg_right (show 144*B^4*(7/6)^(4*(k+1))*(1/f) ≤ D by unfold D; linarith only [mul_nonneg hm hC])
        (show 0 ≤ (1/u)^e by positivity)
      linarith only [h₁,h₂])
  · intro u hu hu' ih s hs hs' F hF hend m
    have h₀ := hs
    push_cast at h₀
    have hv : f*(7/6*u) < s := by
      have hle := mul_le_mul_of_nonneg_left (show 7/6*u ≤ 1 by linarith) hf.le
      linarith only [hle,hf8,h₀,Nat.cast_nonneg (α:=ℝ) k]
    have hband : band m u (7/6*u) f s F ≤ 9/8*(C*(1/u)^(e+4))*(7/6*u)^4 := by
      apply Support.estimate hF.profile hf hu (by linarith) hv hs' (by positivity)
      intro x hx j
      have hvx : x ≤ f := hx.2.trans (mul_le_of_le_one_right hf.le (show 7/6*u ≤ 1 by linarith))
      have hxx := (mul_pos hf hu).trans hx.1
      have hxy := div_pos hxx hf
      exact h u hu (by linarith) (s-x) (by linarith only [hvx,hf8,h₀]) (by linarith [hxx])
        _ (hF.quotient hxy) (step_ends hend hxy) j
    rw [Support.cut hu (show u ≤ 7/6*u by linarith) hf hs' hF.profile]
    refine (add_le_add (ih s hs hs' F hF hend m) hband).trans ?_
    have h₁ : (1/(7/6*u))^e = (6/7:ℝ)^e*(1/u)^e := by
      rw [show 1/(7/6*u)=(6/7)*(1/u) by ring, mul_pow]
    have h₂ : 9/8*(C*(1/u)^(e+4))*(7/6*u)^4 = (9/8*(7/6:ℝ)^4)*C*(1/u)^e := by
      rw [pow_add]; field_simp; ring
    rw [h₁,h₂]
    have hr : 0 ≤ 1-(6/7:ℝ)^e := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have h₃ : fineFactor (k+1)*C ≤ D := by unfold D; linarith
    have h₄ := mul_le_mul_of_nonneg_right hcoeff hC
    have h₅ := mul_le_mul_of_nonneg_left h₃ hr
    have h₆ : (6/7:ℝ)^e*D + (9/8*(7/6:ℝ)^4)*C ≤ D := by nlinarith only [h₄,h₅]
    calc
      D*((6/7:ℝ)^e*(1/u)^e) + (9/8*(7/6:ℝ)^4)*C*(1/u)^e
          = ((6/7:ℝ)^e*D + (9/8*(7/6:ℝ)^4)*C)*(1/u)^e := by ring
      _ ≤ D*(1/u)^e := mul_le_mul_of_nonneg_right h₆ (by positivity)

theorem rationalFourth (B : ℝ) : RationalGrowth 4 2 B f := by
  have h₁ : RationalGrowth 1 14 B f := rationalAdvance hf hf8 (by decide) (by norm_num [fineFactor]) (by norm_num [fineFactor]) (rationalInitial hf hf8 B)
  have h₂ : RationalGrowth 2 10 B f := rationalAdvance hf hf8 (by decide) (by norm_num [fineFactor]) (by norm_num [fineFactor]) h₁
  have h₃ : RationalGrowth 3 6 B f := rationalAdvance hf hf8 (by decide) (by norm_num [fineFactor]) (by norm_num [fineFactor]) h₂
  exact rationalAdvance hf hf8 (by decide) (by norm_num [fineFactor]) (by norm_num [fineFactor]) h₃

theorem rationalFifth (B : ℝ) :
    let D := rationalPeak B*(1/f); 0 ≤ D ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
      ∀ s : ℝ, 3/4 ≤ s → s ≤ 1 →
      ∀ F, SmoothCost 5 B F → Ends F → ∀ m, cost m u f s F ≤ D := by
  let C := rationalRun B 4 * (1/f)
  obtain ⟨hC,h⟩ := rationalFourth hf hf8 B
  change 0 ≤ C at hC
  let D := 144*B^4*(7/6)^18*(1/f) + 6*C
  have hstart : 0 ≤ 144*B^4*(7/6)^18*(1/f) := by positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hb : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ s : ℝ, 3/4 ≤ s → s ≤ 1 →
      ∀ F, SmoothCost 5 B F → Ends F → ∀ m, cost m u f s F ≤ D - 6*C*u^2 := by
    apply cutoff_inductionSeventh (fun u => ∀ s : ℝ, 3/4 ≤ s → s ≤ 1 →
      ∀ F, SmoothCost 5 B F → Ends F → ∀ m, cost m u f s F ≤ D - 6*C*u^2)
    · intro u hu hu' s hs hs' F hF hend m
      have hu0 : 0 < u := by linarith
      have hinv : 1/u ≤ 7/6 := (div_le_iff₀ hu0).mpr (by linarith)
      have hrough := rough hu0 hu' hf (show f ≤ 1 by linarith) (by linarith) hs' hF hend m
      have hp := pow_le_pow_left₀ (show 0 ≤ 1/u by positivity) hinv 18
      have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ 144*B^4*(1/f) by positivity)
      unfold D
      nlinarith only [hrough,hh,mul_nonneg hC (show 0 ≤ 1-u^2 by nlinarith)]
    · intro u hu hu' ih s hs hs' F hF hend m
      have hband : band m u (7/6*u) f s F ≤ 9/8*(C*(1/u)^2)*(7/6*u)^4 := by
        apply Support.estimate hF.profile hf hu (by linarith) (by
          have hv := mul_le_mul_of_nonneg_left (show 7/6*u ≤ 1 by linarith) hf.le
          linarith only [hv,hf8,hs]) hs' (by positivity)
        intro x hx j
        have hvx : x ≤ f := hx.2.trans (mul_le_of_le_one_right hf.le (show 7/6*u ≤ 1 by linarith))
        have hxx := (mul_pos hf hu).trans hx.1
        have hxy := div_pos hxx hf
        exact h u hu (by linarith) (s-x) (by norm_num; linarith [hvx,hf8,hs]) (by linarith [hxx])
          _ (hF.quotient hxy) (step_ends hend hxy) j
      rw [Support.cut hu (show u ≤ 7/6*u by linarith) hf hs' hF.profile]
      refine (add_le_add (ih s hs hs' F hF hend m) hband).trans ?_
      have he : 9/8*(C*(1/u)^2)*(7/6*u)^4 = (9/8*(7/6:ℝ)^4)*C*u^2 := by field_simp; ring
      rw [he]
      have hp : (9/8*(7/6:ℝ)^4) ≤ 6*((7/6:ℝ)^2-1) := by norm_num
      have hpaid := mul_le_mul_of_nonneg_right hp (show 0 ≤ C*u^2 by positivity)
      nlinarith only [hpaid]
  have heq : rationalPeak B*(1/f) = D := by unfold rationalPeak D C; ring
  rw [heq]
  refine ⟨hD,?_⟩
  intro u hu hu' s hs hs' F hF hend m
  exact (hb u hu hu' s hs hs' F hF hend m).trans (sub_le_self _ (by positivity))

#print axioms rationalAdvance
#print axioms rationalFifth
end EHReflect.Resolution.ABudget
