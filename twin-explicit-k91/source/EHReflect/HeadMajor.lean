import EHReflect.PrefixRoom

/-! A residual prime is bounded by a short square of width y/4.
The exact prefactor y pays for that moving sieve width. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit Filter Topology TopologicalSpace Moments

def Away (δ : ℝ) (g : Parts → ℝ) := ∀ t, firstVal t ≤ 6*δ → g t = 0
def headPay (δ η : ℝ) (g : Parts → ℝ) (x : Parts) :=
  if 6*δ < 1-x.sum then (1-x.sum)*(g (topUp x)+η) else 0
def shield (b : ℝ) := Lane.squared (sieveProfile b)
def headShield (x : Parts) := shield ((1-x.sum)/4)
def headTest (b δ η : ℝ) (g : Parts → ℝ) :=
  Test.plain (headPay δ η g) headShield (fun _ => shield b)

variable {g : Parts → ℝ} {η δ b : ℝ} {k X T : ℕ} {x : Parts}

theorem Away.face (hh : Away δ g) (hδ : 0 < δ) : OnFace g :=
  fun t ht => hh t (ht.trans (by positivity))

theorem prefix_cont (k : ℕ) (hc : Continuous g) (hη : 0 < η) :
    ∀ᶠ X in atTop, ∀ x T, PrefixRoom X k x T →
      g (part (Real.log X) T::x) ≤ g (topUp x)+η := by
  letI : MetricSpace Parts := metrizableSpaceMetric Parts
  have hu := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
    (compact_box k 0 1)).uniformContinuousOn_of_continuous
    (hc.comp List.continuous_cons).continuousOn
  obtain ⟨a,ha,hf⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  filter_upwards [log_gap_zero.eventually (gt_mem_nhds ha)] with X hX x T ht
  have hx : x ∈ wordBox k 0 1 := ⟨ht.len.le,ht.box⟩
  have hd : dist (part (Real.log X) T,x) (1-x.sum,x) < a := by
    rw [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.lower),neg_sub]
    exact max_lt (ht.gap.trans_lt hX) ha
  have he := hf (part (Real.log X) T,x) ⟨ht.here,hx⟩ (1-x.sum,x) ⟨ht.coord,hx⟩ hd
  rw [Real.dist_eq] at he
  change |g (part (Real.log X) T::x) - g (topUp x)| < η at he
  linarith only [(abs_lt.mp he).2]

theorem headPay_nn (hp : ∀ t, 0 ≤ g t) (hη : 0 < η) (hδ : 0 < δ) (x : Parts) :
    0 ≤ headPay δ η g x := by
  rw [headPay]
  split
  · rename_i h
    exact mul_nonneg (by linarith) (add_nonneg (hp _) hη.le)
  · exact le_rfl

theorem head_dominates (hp : ∀ t, 0 ≤ g t) (hη : 0 < η) (hδ : 0 < δ) (hh : Away δ g)
    (ht : PrefixRoom X k x T) (hX : Real.log 3 / Real.log X ≤ δ)
    (hf : g (part (Real.log X) T::x) ≤ g (topUp x)+η) :
    (if T.Prime then part (Real.log X) T * g (part (Real.log X) T::x) else 0) ≤
      headPay δ η g x * (headShield x).actual (Real.log X) T := by
  have hn : 0 ≤ headPay δ η g x * (headShield x).actual (Real.log X) T :=
    mul_nonneg (headPay_nn hp hη hδ x) (sq_nonneg _)
  split
  · rename_i ht'
    by_cases he : part (Real.log X) T ≤ 6*δ
    · rw [hh _ (show firstVal (part (Real.log X) T::x) ≤ 6*δ from he),mul_zero]
      exact hn
    have h₁ := (lt_of_not_ge he).trans_le ht.lower
    have h₂ : 0 < (1-x.sum)/4 := by linarith
    have h₃ : (1-x.sum)/4 ≤ part (Real.log X) T := by linarith only [hδ,he,ht.gap,hX]
    rw [headPay,if_pos h₁,headShield,shield,Lane.actual,
      sieve_prime_one h₂ h₃ ht',one_pow,mul_one]
    exact mul_le_mul ht.lower hf (hp _) ht.coord.1
  · exact hn

#print axioms head_dominates
#print axioms prefix_cont
end EHReflect.Arithmetic
