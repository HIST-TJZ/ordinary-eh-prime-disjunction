import EHReflect.ThirdDom

/-! The actual third rank with a small prime in the opposite
column has a tail of order rho squared, with b fixed. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology

variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {b ρ C B : ℝ} {X : ℕ} {s : Bool}

theorem PrefixBound.probe_le {k : ℕ} {f : Parts → ℝ} {D : ℝ}
    (h : PrefixBound f k D) (hl : 0 < Real.log X) :
    probe X k f ≤ (2:ℝ)^k * D := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (probe_total hl k) h.pos)
  rw [probe,sum_mul]
  apply sum_le_sum
  intro l hw
  obtain ⟨hx,hb⟩ := digit_box hl hw
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.bound _ hx hb)) (probeWt_nn _ _)

theorem third_major (hC : ShieldBound C) (hf : ShortProfile B b b baseSieve)
    (hb : b < 1/12) (hr : 0 < ρ) (hr' : ρ ≤ 1/64)
    (ht : Stage (.direct s) X (1/64)) (hz : Sized X b) (hu : Sized X (1/64)) :
    thirdMajor X s b ρ ≤ 3*(sqConst B/b)*(C/(1/64)*4) +
      B^2 * Test.totalError (1/64) 2 X := by
  have hh := boost_ready hf ht.base.window hz hr
  have he : ∀ x : Parts, x.length = 2 → inBox x → thirdGate x ≠ 0 →
      x.sum+(ρ+2*b)+2*(1/64) ≤ 1-(Mode.direct s).loss-1/64 := by
    intro x _ _ hx
    have hl : x.sum ≤ 3/4 := by by_contra hn; exact hx (if_neg hn)
    rw [Mode.loss]
    linarith
  have hd := hh.income_le ht hC hu thirdGate_bound he false
  rw [Mode.direct_ratio,one_mul,one_mul] at hd
  have hp := thirdGate_bound.probe_le ht.base.window.log_pos
  norm_num at hp
  have hc := hC.pos
  exact hd.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (by positivity)) hh.amount_nn) _)

theorem third_tail (he : OrdinaryEH) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i)) (s : Bool) (hb : 0 < b) (hb' : b < 1/12) :
    ThirdTail u (Board.forwards (fun i => board (S i)) s) b := by
  obtain ⟨C,hC⟩ := shield_exists
  obtain ⟨B,hB⟩ := base_profile
  let A := 3*(sqConst B/b)*(C/(1/64)*4) + 1
  intro ε hε
  have ht : Tendsto (fun m => (6*(Path.rad m/b)^2)*A) atTop (𝓝 0) := by
    simpa only [zero_div,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_mul] using
      ((((Path.rad_zero.div_const b).pow 2).const_mul 6).mul_const A)
  have hh : ∀ᶠ m in atTop, 2 ≤ m ∧ Path.rad m < 1/64 ∧ (6*(Path.rad m/b)^2)*A < ε :=
    (eventually_ge_atTop 2).and ((Path.rad_zero.eventually (gt_mem_nhds (by norm_num))).and
      (ht.eventually (gt_mem_nhds hε)))
  obtain ⟨m,hm,h₁,h₂⟩ := hh.exists
  have hp := Path.rad_pos hm
  have hu : Path.rad m < 1 := by linarith only [h₁]
  refine ⟨_,hp,hu,?_⟩
  have ho : (Mode.direct s).Allowed := trivial
  have hr := (Test.totalRapid he (1/64) 2).to_zero.const_mul (B^2)
  rw [mul_zero] at hr
  filter_upwards [hX,hS.eventually (ho.stage (by norm_num : (0:ℝ)<1/64)),
    hS.eventually (sized_eventual hb (by linarith)),
    hS.eventually (sized_eventual (by norm_num : (0:ℝ)<1/64) (by norm_num)),
    hS.eventually (hr.eventually (gt_mem_nhds zero_lt_one)),
    hS.eventually (log_gap_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)))]
    with i hi hs hz hv hw hx
  have hm' : thirdMajor (S i) s b (Path.rad m) ≤ A :=
    (third_major hC (hB b hb) hb' hp h₁.le (hs hi) hz hv).trans (add_le_add_left hw.le _)
  exact (third_dominated s hb hp hu hx).trans
    ((mul_le_mul_of_nonneg_left hm' (by positivity)).trans h₂.le)

#print axioms third_tail
end EHReflect.Arithmetic
