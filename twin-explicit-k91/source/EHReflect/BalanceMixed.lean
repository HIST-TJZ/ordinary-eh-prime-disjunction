import EHReflect.BalanceOrient

/-! The mixed defect is bounded linearly in the resolution depth, uniformly in rank. -/
noncomputable section
namespace EHReflect.Moments.Balanced
open MeasureTheory Filter Set Topology

variable {f : Parts → ℝ} {b C : ℝ}

theorem both (hf : AllTests f) (hs : SymmetricTest f) (hb : 0 < b) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*b)) (N : ℕ) :
    AlmostTwo (valid f b N (cap C b N)) := by
  induction N with
  | zero =>
    intro k
    filter_upwards [side_start hf hs he k] with t ht
    rintro ⟨n,m,h,hn,_⟩
    rw [show n=0 by omega,pow_zero,one_mul] at hn
    exact ht.trans ((mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2*C)).trans
      (increase hC hb 0))
  | succ N ih =>
    have h (j : ℕ) : AlmostTwo (valid f b (N+1) (cap C b (N+1)+
        2*C*(1/2:ℝ)^j)) := by
      induction j with
      | zero =>
        intro k
        filter_upwards [side_start hf hs he k,first_pair_good k] with t ht hg
        intro _
        rw [pow_zero,mul_one]
        have hh := (hg.2.1.coord 0).2
        have hx : firstVal t ≤ 1 := hh
        have hy : 0 ≤ cap C b (N+1) := by unfold cap;positivity
        exact ht.trans ((mul_le_of_le_one_right (by positivity) hx).trans
          (le_add_of_nonneg_left hy))
      | succ j hj =>
        rw [pow_succ,← mul_assoc,mul_one_div]
        exact contract hf hs hb hC he hd (by positivity) ih hj
    have ht : Tendsto (fun j : ℕ => cap C b (N+1)+2*C*(1/2:ℝ)^j) atTop
        (𝓝 (cap C b (N+1))) := by
      have hq := tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      simpa only [mul_zero,add_zero] using (hq.const_mul (2*C)).const_add (cap C b (N+1))
    intro k
    have ha : ∀ᵐ t ∂simplex (k+1) 1, ∀ j : ℕ, valid f b (N+1)
        (cap C b (N+1)+2*C*(1/2:ℝ)^j) t := ae_all_iff.mpr (fun j => h j k)
    filter_upwards [ha] with t ht'
    intro hl
    exact ge_of_tendsto ht (Eventually.of_forall fun j => ht' j hl)

theorem mixed (hf : AllTests f) (hs : SymmetricTest f) (hb : 0 < b) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*b))
    {n : ℕ} (hn : 1 ≤ 2^n*b) :
    AlmostTwo (fun l => |side (error f) l| ≤ cap C b (n+n)) := by
  intro k
  filter_upwards [both hf hs hb hC he hd (n+n) k,first_pair_good k] with t ht hg
  exact ht ⟨n,n,rfl,((hg.2.1.coord 0).2).trans hn,((hg.2.1.coord 1).2).trans hn⟩

theorem all (hf : AllTests f) (hs : SymmetricTest f) (hb : 0 < b) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*b))
    {n : ℕ} (hn : 1 ≤ 2^n*b) : Pointwise (error f) (cap C b (n+n)) := by
  intro k i hi
  cases i with
  | zero =>
    filter_upwards [hd k] with t ht
    exact ht.trans ((show C*b ≤ 2*C*b by linarith only [mul_nonneg hC hb.le]).trans
      (increase hC hb _))
  | succ i =>
    cases k with
    | zero => omega
    | succ r =>
      filter_upwards [ae_hold (show i ≤ r by omega) zero_le_one le_rfl
        (mixed hf hs hb hC he hd hn r),simplex_ae (r+1) 1] with t ht h
      rw [held_side (error_tail hs) (show i+1 < t.length by omega)] at ht
      exact ht

theorem moments (hf : AllTests f) (hs : SymmetricTest f) (hb : 0 < b) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*b))
    {n : ℕ} (hn : 1 ≤ 2^n*b) {w : Word} (hw : 0 < w.length) (hp : 0 ∉ w) :
    |integralMom f w - f [1]| ≤ 4*(grade w:ℝ)^4*cap C b (n+n) :=
  integral_interior hf hs (by unfold cap;positivity) (all hf hs hb hC he hd hn) hw hp

#print axioms both
#print axioms mixed
#print axioms all
#print axioms moments
end EHReflect.Moments.Balanced
