import EHReflect.K497ThinCover
noncomputable section
namespace EHReflect.Resolution.K497Thin
open Short Finset Arithmetic Limit SizedLimit Filter Topology MeasureTheory Thin

variable {ι : Type*} {u : Filter ι} {S : ι → ℕ} {X k n : ℕ}
    {b B η C ε d : ℝ} {s : Bool} {g : Parts → ℝ}

theorem average_bill (hC : Guard X C) (hw : Window X (pre X)) (hb : Sized X b)
    (hη : 0 < η) (hp : ∀ t, 0 ≤ g t) (hB : 0 ≤ B)
    (hg : ∀ x : Parts, x.length = k → inBox x → |g (topUp x)| ≤ B)
    (hx : Stage (.direct s) X b) (d : ℝ) :
    (∑ D ∈ (eligibleSet X d).powerset, fee (eligibleSet X d) D *
        (bill X b η g D).flipObserved (.direct s) X k {1}) ≤
    (Mode.direct s).ratio X * (4*C^2/b * probe X k (fun x => g (topUp x)+η)) +
      (B+η) * Test.totalError b k X := by
  let G := eligibleSet X d
  let T := (Mode.direct s).ratio X * (4*C^2/b * probe X k (fun x => g (topUp x)+η)) +
      (B+η) * Test.totalError b k X
  apply le_trans (b:=∑ D ∈ G.powerset, ticket G D * T) _ (by rw [← sum_mul,ticket_sum,one_mul])
  apply sum_le_sum
  intro D hD
  have hd := mem_powerset.mp hD
  have hpD := primes_mono (eligible_primes X d) hd
  have hu := bill_short hb.pos hη hp hB hg hw.log_pos s D
  have hy := sub_le_iff_le_add'.mp (abs_le.mp (hu.flip_estimate hx)).2
  have hz := bill_value hC hw hb hp hη k (Subset.trans hd (eligible_sub X d))
  apply le_trans (mul_le_mul_of_nonneg_left hy (fee_nn G hpD))
  unfold T
  rw [mul_add,mul_add (ticket _ _)]
  apply add_le_add
  · rw [fee,mul_assoc,mul_left_comm (keep D)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz
      (hx.allowed.ratio_nn _)) (ticket_nn _ _)
  · exact mul_le_mul_of_nonneg_right (fee_le G hpD)
      (mul_nonneg (add_nonneg hB hη.le) (Test.totalError_nn _ _ _))

theorem thin_head (he : EHAt (stride b)) (s : Bool) (hC : ∀ᶠ X in atTop, Guard X C)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u, GoodBase (S i))
    (hb : 0 < b) (hb' : b ≤ 1) (k : ℕ) (hc : Continuous g)
    (hp : ∀ t, 0 ≤ g t) (hh : Away b g) (hε : 0 < ε)
    (hgood : ∀ᶠ X in atTop, (∑ p∈eligibleSet X d,1/(p:ℝ))≤200 ∧ (∀ p∈eligibleSet X d,1000≤p)) (hd' : d ≤ 1) :
    ∀ᶠ i in u, (scopedRow d ((board (S i)).front s)).eval (marked last first b k g) ≤
      (toll*(4*C^2))/b * (∫ t, g t ∂simplex k 1) + ε := by
  let o := Mode.direct s
  have ho : o.Allowed := by trivial
  let D := (toll*(4*C^2))/b
  let η := (ε/2)/D
  have hD : 0 < D := by
    obtain ⟨_,hv⟩ := hC.exists
    have := hv.pos
    have := toll_pos
    unfold D
    positivity
  have hη : 0 < η := div_pos (half_pos hε) hD
  have hη' : D*η = ε/2 := mul_div_cancel₀ _ hD.ne'
  obtain ⟨B,hB,hg⟩ := (continuous_STest (hc.comp topUp_cont) k).bd
  have hu := ((top_plus_limit_at_level he k hc (hh.face hb) η).comp hS).const_mul (4*C^2/b)
  have h₁ := ((ho.ratio_limit_at_level he).comp hS).mul hu
  rw [one_mul] at h₁
  have h₂ := ((Test.totalRapid_at_level he k).to_zero.comp hS).const_mul (B+η)
  rw [mul_zero] at h₂
  have h₃ := (h₁.add h₂).const_mul toll
  rw [add_zero,← mul_assoc,← mul_div_assoc,show toll*(4*C^2)/b = D from rfl,
    mul_add,hη'] at h₃
  filter_upwards [hS.eventually window_eventual,hS.eventually (sized_eventual hb hb'),
    hS.eventually hC,hS.eventually (ho.stage hb),hX,hS.eventually
    (cover_row s hb hη hc hp hh k hgood hd'),h₃.eventually
      (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))] with i hw hz hstep hs hx hv ha
  refine hv.trans ((mul_le_mul_of_nonneg_left (average_bill hstep hw hz hη hp hB hg (hs hx) d)
    toll_pos.le).trans (ha.le.trans_eq ?_))
  rw [add_assoc,add_halves]

#print axioms average_bill
#print axioms thin_head

end EHReflect.Resolution.K497Thin
