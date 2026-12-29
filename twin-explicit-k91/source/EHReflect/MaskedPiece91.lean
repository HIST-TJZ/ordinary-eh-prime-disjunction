import EHReflect.SliceBound224
import EHReflect.FrozenTiny91
noncomputable section
namespace EHReflect.Arithmetic.Mask91
open Short Finset Limit Filter Topology MeasureTheory Set Moments
open Resolution.Triangle224
open Resolution.Thin57 (toll toll_pos)

def clamp (x : ℝ) := max 0 (min 1 x)
def prefixGate (r δ a : ℝ) (y : ℝ) := clamp ((y-2*r-δ)/(a-2*r-δ))
def prefixPay (r δ a η : ℝ) (g : Parts → ℝ) (x : Parts) :=
  prefixGate r δ a (1-x.sum)*(1-x.sum)*(g (topUp x)+η)
def weight (g : Parts → ℝ) (t : Parts) := firstVal t*g t

theorem clamp_nn (x : ℝ) : 0 ≤ clamp x := le_max_left _ _
theorem clamp_le (x : ℝ) : clamp x ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem clamp_zero {x : ℝ} (hx : x ≤ 0) : clamp x=0 :=
  max_eq_left ((min_le_right _ _).trans hx)
theorem clamp_one {x : ℝ} (hx : 1 ≤ x) : clamp x=1 := by
  rw [clamp,min_eq_left hx,max_eq_right zero_le_one]
theorem gate_zero {r δ a y : ℝ} (ha : 2*r+δ<a) (hy : y ≤ 2*r+δ) :
    prefixGate r δ a y=0 :=
  clamp_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
theorem gate_one {r δ a y : ℝ} (ha : 2*r+δ<a) (hy : a ≤ y) :
    prefixGate r δ a y=1 := by
  apply clamp_one
  exact (one_le_div (by linarith : 0<a-2*r-δ)).mpr (by linarith)
theorem gate_cont (r δ a : ℝ) : Continuous (prefixGate r δ a) :=
  continuous_const.max (continuous_const.min (((continuous_id.sub continuous_const).sub continuous_const).div_const _))
theorem pay_cont (r δ a η : ℝ) {g : Parts → ℝ} (hg : Continuous g) : Continuous (prefixPay r δ a η g) :=
  (((gate_cont r δ a).comp (continuous_const.sub List.continuous_sum)).mul
    (continuous_const.sub List.continuous_sum)).mul ((hg.comp topUp_cont).add continuous_const)
theorem pay_nn {r δ a η : ℝ} (hr : 0<r) (hδ : 0<δ) (ha : 2*r+δ<a) (he : 0<η)
    {g : Parts → ℝ} (hg : ∀ t,0 ≤ g t) (x : Parts) : 0 ≤ prefixPay r δ a η g x := by
  unfold prefixPay
  by_cases hy : 1-x.sum ≤ 2*r+δ
  · rw [gate_zero ha hy,zero_mul,zero_mul]
  exact mul_nonneg (mul_nonneg (clamp_nn _) (by linarith [lt_of_not_ge hy])) (add_nonneg (hg _) he.le)
theorem pay_room {r δ a η : ℝ} (ha : 2*r+δ<a) {g : Parts → ℝ} {x : Parts}
    (hg : prefixPay r δ a η g x ≠ 0) : x.sum+2*r ≤ 1-δ := by
  by_contra! hn
  exact hg (by unfold prefixPay;rw [gate_zero ha (by linarith),zero_mul,zero_mul])
theorem pay_upper {r δ a η : ℝ} (hr : 0<r) (hδ : 0<δ) (ha : 2*r+δ<a) (he : 0<η)
    {g : Parts → ℝ} (hg : ∀ t,0 ≤ g t) (hg0 : ∀ t,firstVal t ≤ a → g t=0)
    {x : Parts} (hx : inBox x) :
    prefixPay r δ a η g x ≤ weight g (topUp x)+η := by
  unfold prefixPay weight
  rw [top_first]
  by_cases hy : 1-x.sum ≤ 2*r+δ
  · rw [gate_zero ha hy,zero_mul,zero_mul,hg0 _ (by rw [top_first];linarith),mul_zero,zero_add]
    exact he.le
  have hY : 0 ≤ 1-x.sum := by linarith [lt_of_not_ge hy]
  have h1 : 1-x.sum ≤ 1 := sub_le_self _ (box_sum_nonneg hx)
  calc
    _  ≤  (1-x.sum)*(g (topUp x)+η) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hY (clamp_le _)) (add_nonneg (hg _) he.le)
    _ = (1-x.sum)*g (topUp x)+(1-x.sum)*η := by ring
    _  ≤  _ := add_le_add_left (mul_le_of_le_one_left he.le h1) _

theorem head_eventual {k : ℕ} {r δ a η : ℝ} (hr : 0<r) (hδ : 0<δ) (ha : 2*r+δ<a)
    (he : 0<η) {g : Parts → ℝ} (hc : Continuous g) (hg : ∀ t,0 ≤ g t)
    (hg0 : ∀ t,firstVal t ≤ a → g t=0) :
    ∀ᶠ X in atTop,∀ x T,PrefixRoom X k x T → ResidualInt X T → T.Prime → 
      part (Real.log X) T*g (part (Real.log X) T::x) ≠ 0 → 
      r ≤ part (Real.log X) T ∧ part (Real.log X) T*g (part (Real.log X) T::x) ≤ prefixPay r δ a η g x := by
  filter_upwards [prefix_cont k hc he] with X hf x T hx hT hprime hne
  have ht : a<part (Real.log X) T := by
    by_contra! h
    exact hne (by rw [hg0 _ (show firstVal (part (Real.log X) T::x) ≤ a from h),mul_zero])
  have hy := ht.trans_le hx.lower
  refine ⟨by linarith,?_⟩
  rw [prefixPay,gate_one ha hy.le,one_mul]
  exact mul_le_mul hx.lower (hf _ _ hx) (hg _) hx.coord.1

theorem piece_limit {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ} {L : ℕ}
    (he : EHAt L) {δ : ℝ} (he' : EHAt (stride224 δ))
    {s : Bool} {k : ℕ} {r a ell d : ℝ} {g : Parts → ℝ}
    (hr : 0<r) (hr' : r ≤ 501/1000) (hδ : 0<δ) (ha : 2*r+δ<a)
    (hell : (2:ℝ)^(-78:ℤ) ≤ ell) (hell' : ell ≤ 49/100)
    (hd : 0<d) (hd' : (201/100:ℝ)*d ≤ 9/1000)
    (hc : Continuous g) (hg : ∀ t,0 ≤ g t) (hg0 : ∀ t,firstVal t ≤ a → g t=0)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u,GoodBase (S i))
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in u,(Resolution.Triangle224.sliceRow ell ((99/100)*d) ((201/100)*d) ((board (S i)).front s)).eval
      (marked last first r k g) ≤ toll*((21/10)/r^2)*(∫ t,weight g t ∂simplex k 1)+eps := by
  let P := toll*((21/10)/r^2)
  have hP : 0<P := by unfold P;have := toll_pos;positivity
  let η := (eps/2)/P
  have hη : 0<η := div_pos (half_pos heps) hP
  have hη' : P*η=eps/2 := mul_div_cancel₀ _ hP.ne'
  obtain ⟨B,hB,hb⟩ := (continuous_STest (pay_cont r δ a η hc) k).bd
  have hnn := pay_nn hr hδ ha hη hg
  have hroom : ∀ x : Parts,x.length=k → inBox x → prefixPay r δ a η g x ≠ 0 → 
      x.sum+2*r ≤ 1-(Mode.direct s).loss-δ := by
    intro x _ _ hx
    simpa [Mode.loss] using pay_room ha hx
  have hactual := sliced_actual_eventual he (s:=s) hr hr' hδ hell hell' hd hd' hB hnn hb hroom
    (head_eventual hr hδ ha hη hc hg hg0)
  have hwc : Continuous (weight g) := firstVal_cont.mul hc
  have hface : OnFace (weight g) := by
    intro t ht
    unfold weight
    rw [hg0 _ (ht.trans (by linarith)),mul_zero]
  have hlim := (((Mode.Allowed.ratio_limit_at_level (o:=.direct s) (by trivial) he).comp hS).mul
    (((top_plus_limit_at_level he k hwc hface η).comp hS).const_mul ((21/10)/r^2))).add
      (((Test.totalRapid224_at_level he' k).to_zero.comp hS).const_mul B)
  have hlim' := hlim.const_mul toll
  simp only [one_mul,mul_zero,add_zero] at hlim'
  have ht : toll*(((21/10)/r^2)*((∫ t,weight g t ∂simplex k 1)+η))=
      P*(∫ t,weight g t ∂simplex k 1)+eps/2 := by
    rw [← mul_assoc,show toll*((21/10)/r^2)=P from rfl,mul_add,hη']
  rw [ht] at hlim'
  have hu := hlim'.eventually (gt_mem_nhds (show P*(∫ t,weight g t ∂simplex k 1)+eps/2<
      P*(∫ t,weight g t ∂simplex k 1)+eps by linarith))
  filter_upwards [hS.eventually hactual,hX,hS.eventually window_eventual,hu] with i hi hgood hw hlim
  have hprobe : probe (S i) k (prefixPay r δ a η g) ≤ probe (S i) k (fun x=>weight g (topUp x)+η) := by
    conv_rhs => rw [← one_mul (probe (S i) k (fun x=>weight g (topUp x)+η))]
    apply probe_upper hw.log_pos
    intro x _ hx
    simpa only [one_mul] using pay_upper hr hδ ha hη hg hg0 hx
  refine (hi hgood).trans ?_
  apply le_trans _ hlim.le
  apply mul_le_mul_of_nonneg_left _ toll_pos.le
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprobe (by positivity))
    ((show Mode.Allowed (.direct s) from trivial).ratio_nn _)

#print axioms piece_limit
end EHReflect.Arithmetic.Mask91
