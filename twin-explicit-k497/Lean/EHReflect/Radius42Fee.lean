import EHReflect.Radius42Mesh
import EHReflect.Radius42Partner
import EHReflect.RadiusFastRaw
import EHReflect.RadiusRetain
import EHReflect.RadiusFastSupport
import EHReflect.RadiusFastHigh

/-! Alternative q47 fee closure from a coarser strict energy cap512.
Original retention threshold 5/16 is preserved. The energy interface is explicit. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff
open Weighted Separate Coupling Four Mirror

variable {p m z I G q L r a j k J n d : ℕ} {β : Type*} {v : Ultrafilter ℕ}
    {T : Tables β} {F : ℝ → ℝ} {ρ : ℝ} {c : Parts → ℝ}
    {R : ℕ → Row β Pair} {x y : Pair → Parts} {τ : ℝ} {s : Bool} {P : Pair}

def fastMultiplier42 : ℝ := 2^28

theorem fastPositive42 : 0 < fastMultiplier42 := by norm_num [fastMultiplier42]

theorem shared_half42 (x y t : ℝ) (ht : 0 < t) :
    |x*y| ≤ (fastMultiplier42*(x^2*(1/t)) + fastMultiplier42⁻¹*(t*y^2))/2 := by
  let P := fastMultiplier42/t
  have hp : 0 < P := div_pos fastPositive42 ht
  have he : |x*y| ≤ (P*x^2+P⁻¹*y^2)/2 := by
    rw [abs_mul]
    apply le_of_mul_le_mul_left _ hp
    have h := sq_nonneg (P*|x|-|y|)
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at h
    have h' : P*((P*x^2+P⁻¹*y^2)/2) = (P^2*x^2+y^2)/2 := by
      field_simp [hp.ne']
      ring
    rw [h']
    nlinarith only [h]
  exact he.trans_eq (by unfold P;rw [inv_div];ring)

def fastFee42 (ρ : ℝ) (r L : ℕ) (x y : Pair → Parts) (F : ℝ → ℝ) :=
  (1/2:ℝ) • (fastMultiplier42 • chargeCut ρ r (2^L) x F + fastMultiplier42⁻¹ • partner ρ r x y F)

theorem fastFeeNN42 (ha : Facing x y) (hρ : 0 < ρ) (r L : ℕ) (F : ℝ → ℝ) (z : Pair) :
    0 ≤ fastFee42 ρ r L x y F z := by
  simp only [fastFee42,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  exact mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg fastPositive42.le (mul_nonneg (cutNN _ _ _ _ _) (rad_nn _)))
    (mul_nonneg (inv_nonneg.mpr fastPositive42.le) (partner_nn ha hρ r F z)))

theorem fastOneArm42 (ha : Facing x y) (hρ : Down 2 ρ (-L)) (he : P ∈ discarded ρ r x)
    (hl : (y P).length ≤ r) (F G : ℝ → ℝ) :
    |Q F (x P)*Q G (y P)| ≤ fastFee42 ρ r L x y F P + fastFee42 ρ r L y x G P := by
  have h₁ := mul_nonneg (inv_nonneg.mpr fastPositive42.le) (partner_nn ha hρ.pos r F P)
  have h₂ : 0 ≤ fastMultiplier42*chargeCut ρ r (2^L) y G P :=
    mul_nonneg fastPositive42.le (mul_nonneg (cutNN ρ r y G P) (rad_nn (D:=2^L) (y P)))
  have hs : P ∈ {w | ρ ≤ Limit.inner w ∧ (y w).length ≤ r} := ⟨he.1,hl⟩
  have hu := he.1.trans (ha P).2.1
  simp only [fastFee42,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hsum : (fastMultiplier42 * chargeCut ρ r (2^L) x F P +
      fastMultiplier42⁻¹ * partner ρ r y x G P)/2 ≤
      (1/2:ℝ)*(fastMultiplier42*chargeCut ρ r (2^L) x F P+fastMultiplier42⁻¹*partner ρ r x y F P)+
      (1/2:ℝ)*(fastMultiplier42*chargeCut ρ r (2^L) y G P+fastMultiplier42⁻¹*partner ρ r y x G P) := by
    linarith only [h₁,h₂]
  refine le_trans ?_ hsum
  rw [chargeCut,cut,indicator_of_mem he,radius_exact hρ hu,partner,indicator_of_mem hs]
  exact shared_half42 _ _ _ (hρ.pos.trans_le hu)

theorem fastLow42 {z : Pair} (hρ : Down 2 ρ (-L)) (hw : ρ ≤ Limit.inner z) (ho : ¬Retain ρ z)
    (hl : (first z).length ≤ r) (hl' : (last z).length ≤ r) (j k : ℕ) :
    |blend j k z| ≤ fastFee42 ρ r L first last (sym j) z + fastFee42 ρ r L last first (approximant k) z := by
  rcases Nat.even_or_odd (first z).length with ha|ha
  · exact fastOneArm42 forwardFacing hρ ⟨hw,ha,hl⟩ hl' _ _
  rcases Nat.even_or_odd (last z).length with hc|hc
  · rw [blend,mul_comm,add_comm]
    exact fastOneArm42 reverseFacing hρ ⟨hw,hc,hl'⟩ hl _ _
  exact (ho ⟨hw,ha,hc⟩).elim

theorem fastPoint42 (r L : ℕ) (j k J : ℕ) (hρ : Down 2 (gap j k J) (-L)) (w : Pair) :
    let d := gap j k J
    blend j k w - {w | Retain d w}.indicator (blend j k) w ≤
      Mirror.small j k J w + (fastFee42 d r L first last (sym j) w + fastFee42 d r L last first (approximant k) w) +
        (high d r first last w + high d r last first w) := by
  intro d
  have h₀ := add_nonneg (fastFeeNN42 forwardFacing hρ.pos r L (sym j) w)
    (fastFeeNN42 reverseFacing hρ.pos r L (approximant k) w)
  have h₁ := add_nonneg (high_nn d r first last w) (high_nn d r last first w)
  by_cases hw : d ≤ Limit.inner w
  · have hx : Mirror.small j k J w = 0 :=
      indicator_of_not_mem (show w ∉ {w | Limit.inner w < gap j k J} from not_lt.mpr hw) _
    rw [hx,zero_add]
    by_cases ho : Retain d w
    · rw [indicator_of_mem (show w ∈ {w | Retain d w} from ho),sub_self]
      exact add_nonneg h₀ h₁
    rw [indicator_of_not_mem (show w ∉ {w | Retain d w} from ho),sub_zero]
    apply (le_abs_self _).trans
    by_cases hl : (first w).length ≤ r ∧ (last w).length ≤ r
    · exact (fastLow42 hρ hw ho hl.1 hl.2 j k).trans
        (le_add_of_nonneg_right h₁)
    exact (Mirror.high_pair (gap_range _ _ _).1 hw (by omega) j k).trans (le_add_of_nonneg_left h₀)
  · have hx : Mirror.small j k J w = |blend j k w| :=
      indicator_of_mem (show w ∈ {w | Limit.inner w < gap j k J} from lt_of_not_ge hw) _
    rw [hx,indicator_of_not_mem (show w ∉ {w | Retain d w} from fun h => hw h.1),sub_zero]
    exact (le_abs_self _).trans ((le_add_of_nonneg_right h₀).trans (le_add_of_nonneg_right h₁))

theorem fastRemainder42 (r L : ℕ) {q : Row β Pair} (hp : q.Pos)
    (j k J : ℕ) (hρ : Down 2 (gap j k J) (-L)) :
    let d := gap j k J
    q.eval (blend j k) - (trim d q).eval (blend j k) ≤
      q.eval (Mirror.small j k J) + (q.eval (fastFee42 d r L first last (sym j)) +
        q.eval (fastFee42 d r L last first (approximant k))) +
        (q.eval (high d r first last) + q.eval (high d r last first)) := by
  intro d
  rw [trim_eval,← eval_sub,← Row.add,← Row.add,← Row.add,← Row.add]
  exact Row.mono hp fun _ _ => fastPoint42 r L j k J hρ _

theorem fastGuardTotal42 (hL : L ≤ 81) :
    (∑ i ∈ range (L+1), 2*Four.dy i * unitPriceSmall i) ≤ 7*(2:ℝ)^23 := by
  refine (sum_le_sum fun i _ => guard_costSmall i).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum,dy_series]
  have hl : (↑(L+1):ℝ) ≤ 82 := by exact_mod_cast (by omega : L+1 ≤ 82)
  linarith only [hl,Four.dy_pos (L+1)]

theorem Mesh42.fast_sum_cost (h : Mesh42 m z I G q L r a j)
    (hc : Core v T s m z G q a c) (he : FastEnergy L r F)
    (hF : Continuous (Grid.main (2^L) F)) :
    (∑ n ∈ ranks r, spend L a n (2^L) c F) < Four.dy 30 := by
  have hh := sum_le_sum (fun n hn => h.piece hc hF hn)
  refine hh.trans_lt ?_
  rw [← mul_sum,← mul_sum,mul_assoc (Four.dy q),mul_assoc (2:ℝ)]
  unfold FastEnergy at he
  have hp : 0 < Four.dy q := Four.dy_pos _
  have ht : Four.dy q ≤ Four.dy 42 := by
    unfold Four.dy
    exact pow_right_anti₀ (by norm_num) (by norm_num) h.fee
  have hx := mul_lt_mul_of_pos_left he (show (0:ℝ) < 2 by norm_num)
  have hy := mul_lt_mul_of_pos_left hx hp
  have hz := mul_lt_mul_of_pos_left hy (show (0:ℝ) < 4 by norm_num)
  exact hz.trans_le (by
    have hv := mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 4096)
    norm_num [Four.dy] at hv ⊢
    linarith only [hv])

theorem Mesh42.fast_main_event (h : Mesh42 m z I G q L r a j)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (hc : Core v T s m z G q a c) (he47 : FastEnergy L r F)
    (hF : Continuous (Grid.main (2^L) F)) :
    ∀ᶠ i in (v : Filter ℕ),
      (∑ n ∈ ranks r, (T.switched (2^z) i).eval
        (tile (choice s) (choice (!s)) (Path.width (2^m)) L a n (2^L) (Grid.main (2^L) F))) ≤
      Four.dy 30 := by
  have hp := he.rear s _ (at_step (pairGe h.window))
  have hlim : Tendsto (fun i => ∑ n ∈ ranks r, (T.switched (2^z) i).eval
        (tile (choice s) (choice (!s)) (Path.width (2^m)) L a n (2^L) (Grid.main (2^L) F)))
      v (𝓝 (∑ n ∈ ranks r, spend L a n (2^L) c F)) := by
    apply tendsto_finset_sum
    intro n hn
    have hn' := mem_range.mp (mem_filter.mp hn).1
    obtain ⟨B,hh⟩ := hc.family
    have h₁ : Four.rankFactor n ≤ (r:ℝ) := by
      rw [Four.rankFactor];exact_mod_cast (show n+1 ≤ r from hn')
    have h₂ := (mul_le_mul_of_nonneg_left h₁
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 50) (joint_pos h.bulk h.window).le)).trans
      (joint_rank h.ratio h.bits h.rankLimit)
    have ht := hh.exact hp.unit (joint_pos h.bulk h.window) h₂ _
      ((Grid.test_cont hF (Speed.length L a)).mul (rad_cont (show 0 < (2:ℕ)^L by positivity)))
    simpa only [tile,Row.smul,spend] using ht.const_mul (4/((n+1).factorial:ℝ))
  have hcost := h.fast_sum_cost hc he47 hF
  exact (hlim.eventually (gt_mem_nhds hcost)).mono fun _ hi => le_of_lt hi

theorem Mesh42.fast_square (h : Mesh42 m z I G q L r a j)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : Together v T m z G q a)
    (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1) (s : Bool) (hF : Regular F) (he47 : FastEnergy L r F)
    (hf : Jet (Icc 0 1) 9 (2^(9*(j+4)+74)) F)
    (ht : UpperRanks v (T.switched (2^z)) (choice s) (choice (!s))
      (ρ/400) (2*band (2^z)) Sharp.allowance) :
    ∀ᶠ i in (v : Filter ℕ),
      fastMultiplier42 * (T.switched (2^z) i).eval (chargeCut ρ r (2^L) (choice s) F) ≤ 33/128 := by
  have hm := pairGe h.bulk
  obtain ⟨c,hc⟩ := ho s
  have hp := he.rear s _ (at_step (pairGe h.window))
  have hb := roughBand hρ h.rough
  have h₀ : Path.width (2^m) ≤ ρ := by
    linarith only [liftWidth h.ratio h.window,hb,hρ.pos]
  have hx := Grid.rem_jet h.order hf h.close
  have hg : Continuous (Grid.main (2^L) F) := hf.cont.sub hx.cont
  have h₁ := h.fast_main_event he hc he47 hg
  have h₂ := residual_event hρ hρ' ht hp.unit hp.pos (choice_facing s)
    (mul_pos (by norm_num) (band_pos (pairGe h.window))) hb hx
  filter_upwards [hp.pos,hp.unit (1/2) (by norm_num),h₁,h₂] with i hi hs ha hr
  have hcost := ((row_cover (choice_facing s) hρ hρ' (Path.width_pos hm) h₀ h.bits hi hs
    (show 0 < (2:ℕ)^L by positivity) F).trans (add_le_add ha (mul_le_mul_of_nonneg_left hr (by positivity))))
  have hD : (2:ℝ)*(↑((2:ℕ)^L):ℝ)*Four.dy (L+64) = 2*Four.dy 64 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Four.dy,pow_add,← mul_assoc,mul_assoc 2 (2^L),
      ← mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow,mul_one,Four.dy]
  rw [hD] at hcost
  exact (mul_le_mul_of_nonneg_left hcost fastPositive42.le).trans (by norm_num [fastMultiplier42,Four.dy])

theorem Mesh42.fast_partner_control (h : Mesh42 m z I G q L r a j) (hf : Regular F) (hE : EHReflect.energy 1 (deriv F) ≤ 2)
    (hs : unitRows v R x) (hp : ∀ᶠ k in (v : Filter ℕ), (R k).Pos)
    (ha : Facing x y) (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (ht : ∀ i ∈ range (L+1), UpperRanks v R x y (guard i) (2*band (2^z)) Sharp.allowance) :
    ∀ᶠ k in (v : Filter ℕ), fastMultiplier42⁻¹ * (R k).eval (partner ρ r x y F) ≤ 7/32 := by
  have hr : r ≤ 1024 :=
    h.bits.trans ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h.cap).trans (by decide))
  have h₁ := roughBand (downDy L) h.rough
  have h₂ : ∀ᶠ k in (v : Filter ℕ), ∀ i ∈ range (L+1),
      (R k).eval (localGain ρ (guard i) r x y (rankSq F)) ≤ unitPriceSmall i :=
    (eventually_all_finset _).mpr fun i hi =>
      local_controlSmall hf hE (ht i hi) hs hp ha hρ.pos hρ'
        (mul_pos (by norm_num) (band_pos (pairGe h.window)))
        (h₁.trans (guard_lower h.samples (Nat.lt_succ_iff.mp (mem_range.mp hi)))) hr
  filter_upwards [hp,h₂] with k hk hh
  have hc := (partner_row hk ha hρ r F).trans ((sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (hh i hi) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (Four.dy_pos i).le))).trans (fastGuardTotal42 h.low))
  exact (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr fastPositive42.le)).trans
    (by norm_num [fastMultiplier42])

theorem Mesh42.fast_payFee (h : Mesh42 m z I G q L r a j)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : Coupling.Together v T m z G q a)
    (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1) (s : Bool) (hF : Regular F) (hE : EHReflect.energy 1 (deriv F) ≤ 2) (he47 : FastEnergy L r F)
    (hf : Jet (Icc 0 1) 9 (2^(9*(j+4)+74)) F)
    (ht : UpperRanks v (T.switched (2^z)) (choice s) (choice (!s))
      (ρ/400) (2*band (2^z)) Sharp.allowance)
    (hs : ∀ i ∈ range (L+1), UpperRanks v (T.switched (2^z)) (choice s) (choice (!s))
      (guard i) (2*band (2^z)) Sharp.allowance) :
    ∀ᶠ i in (v : Filter ℕ),
      (T.switched (2^z) i).eval (fastFee42 ρ r L (choice s) (choice (!s)) F) ≤ 61/256 := by
  have hm := pairGe h.window
  have hh := he.rear s _ (at_step hm)
  have hp := h.fast_square he ho hρ hρ' s hF he47 hf ht
  have hy := h.fast_partner_control hF hE hh.unit hh.pos (choice_facing s) hρ hρ' hs
  filter_upwards [hp,hy] with i h₁ h₂
  rw [fastFee42,Row.smul,Row.add,Row.smul,Row.smul]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ)≤1/2)).trans (by norm_num)

theorem Mesh42.fast_retain (h : Mesh42 m z I G q L r a j)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : Coupling.Together v T m z G q a)
    (hhigh : 9*L+35 ≤ r) (hleft : FastEnergy L r (sym j)) (hright : FastEnergy L r (approximant k))
    (hEL : EHReflect.energy 1 (deriv (sym j)) ≤ 2) (hER : EHReflect.energy 1 (deriv (approximant k)) ≤ 2)
    (hk : k ≤ j) (hρ : Down 2 (gap j k J) (-L))
    (htop : ∀ s, UpperRanks v (T.switched (2^z)) (choice s) (choice (!s))
      (gap j k J/400) (2*band (2^z)) Sharp.allowance)
    (hguard : ∀ s, ∀ i ∈ range (L+1), UpperRanks v (T.switched (2^z)) (choice s) (choice (!s))
      (guard i) (2*band (2^z)) Sharp.allowance)
    (hz : Tendsto (fun i => (T.switched (2^z) i).eval (blend j k)) v (𝓝 1))
    (hsym : ∀ᶠ i in (v : Filter ℕ), (T.switched (2^z) i).eval (Mirror.small j k J) ≤ 3/16) :
    ∀ᶠ i in (v : Filter ℕ),
      5/16 ≤ (trim (gap j k J) (T.switched (2^z) i)).eval (blend j k) := by
  have hm := pairGe h.window
  have hb := roughBand hρ h.rough
  have hx := fastHighNumeric hρ hhigh
  have hp := (he.rear false _ (at_step hm)).pos
  have hρ' := (gap_range j k J).2.le
  have h₁ := h.fast_payFee he ho hρ hρ' false (leftRegular j) hEL hleft (Grid.mirror_jet j)
    (htop false) (hguard false)
  have hjet := (Grid.approx_jet k).mono (subset_refl _) (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 2) (by omega : 9*(k+4)+73 ≤ 9*(j+4)+74))
  have h₂ := h.fast_payFee he ho hρ hρ' true (rightRegular k) hER hright hjet (htop true) (hguard true)
  have h₃ := Sharp.high_estimate he false hm hρ.pos hρ' (htop false) hb r
  have h₄ := Sharp.high_estimate he true hm hρ.pos hρ' (htop true) hb r
  filter_upwards [hp,h₁,h₂,h₃,h₄,hsym,hz.eventually (lt_mem_nhds (by norm_num : (63:ℝ)/64 < 1))]
      with i hi h₁i h₂i h₃i h₄i hsymi hmi
  have hε := (fastRemainder42 r L hi j k J hρ).trans
    (add_le_add (add_le_add hsymi (add_le_add h₁i h₂i)) (add_le_add (h₃i.trans hx) (h₄i.trans hx)))
  change 63/64 < (T.switched (2^z) i).eval (blend j k) at hmi
  linarith only [hε,hmi]



#print axioms Mesh42.fast_retain
end EHReflect.Resolution.Radius
