import EHReflect.SlicePay224

noncomputable section
namespace EHReflect.Resolution.Triangle224
open Short Finset Arithmetic Limit Filter Topology MeasureTheory
open Thin57 (ticket toll toll_pos)
open scoped Classical

theorem average_board {X k : ℕ} {r δ B : ℝ} {P D0 : Finset ℕ} {f : Parts→ℝ} {o : Mode}
    (hr : 0<r) (hr' : r≤501/1000) (hw : Window X (pre X))
    (hB : 0≤B) (hnn : ∀ x,0≤f x)
    (hf : ∀ x : Parts,x.length=k → inBox x → |f x|≤B)
    (hroom : ∀ x : Parts,x.length=k → inBox x → f x≠0 → x.sum+2*r≤1-o.loss-δ)
    (hs : Stage224 o X δ) (hD : D0⊆primes X) (hP : P⊆primes X)
    (ht : ∀ D⊆primes X,
      (∑ i∈I×ˢI,∑ j∈I×ˢI,C i.1 i.2*C j.1 j.2*
        ((factor X*CrossLane224.kernel (Real.log X) (primes X) (F r i.1) (F r j.1))*
         (factor X*Thin.keep D*CrossLane224.kernel (Real.log X) (primes X)
           (MaskCross224.maskF (Real.log X) (primes X) D (F r i.2))
           (MaskCross224.maskF (Real.log X) (primes X) D (F r j.2)))))≤(21/10)/r^2) :
    (∑ D∈P.powerset,ticket P D*(Thin.keep (D0∪D)*
      o.flipCharge X k (fun x T Y=>f x*(jointPay X r (D0∪D) T Y)^2)))≤
      o.ratio X*((21/10)/r^2*probe X k f)+B*Test.totalError224 δ k X := by
  let K := o.ratio X*((21/10)/r^2*probe X k f)+B*Test.totalError224 δ k X
  refine le_trans (b:=∑ D∈P.powerset,ticket P D*K) ?_ (by rw [← sum_mul,Thin57.ticket_sum,one_mul])
  apply sum_le_sum
  intro D hD'
  have hU := union_subset hD ((mem_powerset.mp hD').trans hP)
  exact mul_le_mul_of_nonneg_left (joint_board_bound hr hr' hw hB hnn hf hroom hs hU (ht _ hU))
    (Thin57.ticket_nn _ _)

theorem sliced_actual_eventual {L : ℕ} (he : EHAt L) {s : Bool} {k : ℕ} {r δ d t B : ℝ}
    {f g : Parts→ℝ}
    (hr : 0<r) (hr' : r≤501/1000) (hδ : 0<δ) (hd : (2:ℝ)^(-78:ℤ)≤d) (hd' : d≤49/100)
    (ht : 0<t) (ht' : (201/100:ℝ)*t≤9/1000)
    (hB : 0≤B) (hnn : ∀ x,0≤f x)
    (hf : ∀ x : Parts,x.length=k → inBox x → |f x|≤B)
    (hroom : ∀ x : Parts,x.length=k → inBox x → f x≠0 → x.sum+2*r≤1-(Mode.direct s).loss-δ)
    (hhead : ∀ᶠ X : ℕ in atTop,∀ x T,PrefixRoom X k x T → ResidualInt X T → T.Prime →
      part (Real.log X) T*g (part (Real.log X) T::x)≠0 →
      r≤part (Real.log X) T ∧ part (Real.log X) T*g (part (Real.log X) T::x)≤f x) :
    ∀ᶠ X : ℕ in atTop,GoodBase X →
      (sliceRow d ((99/100)*t) ((201/100)*t) ((board X).front s)).eval
        (marked last first r k g) ≤
      toll*((Mode.direct s).ratio X*((21/10)/r^2*probe X k f)+B*Test.totalError224 δ k X) := by
  let o := Mode.direct s
  have ho : o.Allowed := by trivial
  filter_upwards [window_eventual,ho.stage224 hδ,joint_triangle hr hr',
    mask_budget_eventual he hd hd' ht (ht'.trans (by norm_num)),
    log_gap_zero.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/100)),hhead] with X hw hs htri hm hlog hhead hgood
  rw [slice_count,board_L,← Mode.flip_charge_right]
  have hcov := actual_slice_cover ho hr hr' hw.log_pos (hd'.trans (by norm_num)) ht' hlog hnn hhead hm.1 hm.2
  have hD : deterministic224 X d ((99/100)*t) ((201/100)*t)⊆primes X :=
    (deterministic_sub _ _ _ _).trans (eligible_sub _ _)
  have hP := random_sub X d ((99/100)*t) ((201/100)*t)
  exact hcov.trans (mul_le_mul_of_nonneg_left
    (average_board hr hr' hw hB hnn hf hroom (hs hgood) hD hP htri) toll_pos.le)

theorem sliced_actual_limit_upper {L : ℕ} {δ : ℝ} (he : EHAt L) (he' : EHAt (stride224 δ))
    {s : Bool} {k : ℕ} {r d t B : ℝ} {f g : Parts→ℝ}
    (hr : 0<r) (hr' : r≤501/1000) (hδ : 0<δ) (hd : (2:ℝ)^(-78:ℤ)≤d) (hd' : d≤49/100)
    (ht : 0<t) (ht' : (201/100:ℝ)*t≤9/1000)
    (hB : 0≤B) (hnn : ∀ x,0≤f x) (hc : Continuous f)
    (hf : ∀ x : Parts,x.length=k → inBox x → |f x|≤B)
    (hroom : ∀ x : Parts,x.length=k → inBox x → f x≠0 → x.sum+2*r≤1-(Mode.direct s).loss-δ)
    (hhead : ∀ᶠ X : ℕ in atTop,∀ x T,PrefixRoom X k x T → ResidualInt X T → T.Prime →
      part (Real.log X) T*g (part (Real.log X) T::x)≠0 →
      r≤part (Real.log X) T ∧ part (Real.log X) T*g (part (Real.log X) T::x)≤f x)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop,GoodBase X →
      (sliceRow d ((99/100)*t) ((201/100)*t) ((board X).front s)).eval
        (marked last first r k g) ≤
      toll*((21/10)/r^2*(∫ l,f l ∂cube k))+ε := by
  let o := Mode.direct s
  have ho : o.Allowed := by trivial
  have h1 := (ho.ratio_limit_at_level he).mul ((probe_limit_at_level he k hc).const_mul ((21/10)/r^2))
  have h2 := ((Test.totalRapid224_at_level he' k).to_zero).const_mul B
  have hlim := (h1.add h2).const_mul toll
  simp only [one_mul,mul_zero,add_zero] at hlim
  filter_upwards [sliced_actual_eventual he hr hr' hδ hd hd' ht ht' hB hnn hf hroom hhead,
    hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with X hb hc hgood
  exact (hb hgood).trans hc.le

#print axioms average_board
#print axioms sliced_actual_limit_upper
end EHReflect.Resolution.Triangle224
