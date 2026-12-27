import EHReflect.RadiusFlex45A9Q34Mesh
import EHReflect.Radius34Guard
import EHReflect.RadiusFlex48A9Q37Gate
import EHReflect.Radius37Guard
import EHReflect.RadiusHighSplitBill
import EHReflect.RadiusFlex53Gate
import EHReflect.Radius39Guard
import EHReflect.RadiusSharpBend
import EHReflect.RadiusResidualTight

noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff
open Weighted Separate Coupling Four Mirror

variable {p m z G q L r J : ℕ} {β : Type*} {v : Ultrafilter ℕ}
    {T : Tables β} {F : ℝ → ℝ} {ρ : ℝ} {c : Parts → ℝ} {s : Bool}
    {R : ℕ → Row β Pair} {x y : Pair → Parts}

section
variable {P : Pair}
def fastMultiplier34 : ℝ := 1500000
theorem fastPositive34 : 0<fastMultiplier34 := by norm_num [fastMultiplier34]
theorem shared_half34 (x y t : ℝ) (ht : 0 < t) :
    |x*y| ≤ (fastMultiplier34*(x^2*(1/t)) + fastMultiplier34⁻¹*(t*y^2))/2 := by
  let P := fastMultiplier34/t
  have hp : 0 < P := div_pos fastPositive34 ht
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

def fastFee34 (ρ : ℝ) (r L : ℕ) (x y : Pair → Parts) (F : ℝ → ℝ) :=
  (1/2:ℝ) • (fastMultiplier34 • chargeCut ρ r (2^L) x F + fastMultiplier34⁻¹ • partner ρ r x y F)

theorem fastFeeNN34 (ha : Facing x y) (hρ : 0 < ρ) (r L : ℕ) (F : ℝ → ℝ) (z : Pair) :
    0 ≤ fastFee34 ρ r L x y F z := by
  simp only [fastFee34,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  exact mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg fastPositive34.le (mul_nonneg (cutNN _ _ _ _ _) (rad_nn _)))
    (mul_nonneg (inv_nonneg.mpr fastPositive34.le) (partner_nn ha hρ r F z)))

theorem fastOneArm34 (ha : Facing x y) (hρ : Down 2 ρ (-L)) (he : P ∈ discarded ρ r x)
    (hl : (y P).length ≤ r) (F G : ℝ → ℝ) :
    |Q F (x P)*Q G (y P)| ≤ fastFee34 ρ r L x y F P + fastFee34 ρ r L y x G P := by
  have h₁ := mul_nonneg (inv_nonneg.mpr fastPositive34.le) (partner_nn ha hρ.pos r F P)
  have h₂ : 0 ≤ fastMultiplier34*chargeCut ρ r (2^L) y G P :=
    mul_nonneg fastPositive34.le (mul_nonneg (cutNN ρ r y G P) (rad_nn (D:=2^L) (y P)))
  have hs : P ∈ {w | ρ ≤ Limit.inner w ∧ (y w).length ≤ r} := ⟨he.1,hl⟩
  have hu := he.1.trans (ha P).2.1
  simp only [fastFee34,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hsum : (fastMultiplier34 * chargeCut ρ r (2^L) x F P +
      fastMultiplier34⁻¹ * partner ρ r y x G P)/2 ≤
      (1/2:ℝ)*(fastMultiplier34*chargeCut ρ r (2^L) x F P+fastMultiplier34⁻¹*partner ρ r x y F P)+
      (1/2:ℝ)*(fastMultiplier34*chargeCut ρ r (2^L) y G P+fastMultiplier34⁻¹*partner ρ r y x G P) := by
    linarith only [h₁,h₂]
  refine le_trans ?_ hsum
  rw [chargeCut,cut,indicator_of_mem he,radius_exact hρ hu,partner,indicator_of_mem hs]
  exact shared_half34 _ _ _ (hρ.pos.trans_le hu)

theorem fastLow34 {z : Pair} (hρ : Down 2 ρ (-L)) (hw : ρ ≤ Limit.inner z) (ho : ¬Retain ρ z)
    (hl : (first z).length ≤ r) (hl' : (last z).length ≤ r) (j k : ℕ) :
    |blend j k z| ≤ fastFee34 ρ r L first last (sym j) z + fastFee34 ρ r L last first (approximant k) z := by
  rcases Nat.even_or_odd (first z).length with ha|ha
  · exact fastOneArm34 forwardFacing hρ ⟨hw,ha,hl⟩ hl' _ _
  rcases Nat.even_or_odd (last z).length with hc|hc
  · rw [blend,mul_comm,add_comm]
    exact fastOneArm34 reverseFacing hρ ⟨hw,hc,hl'⟩ hl _ _
  exact (ho ⟨hw,ha,hc⟩).elim


end
theorem splitPoint34 (r L : ℕ) (j k J : ℕ) (hρ : Down 2 (gap j k J) (-L)) (w : Pair) :
    let d := gap j k J
    blend j k w - {w | Retain d w}.indicator (blend j k) w ≤
      Mirror.small j k J w + (fastFee34 d r L first last (sym j) w + fastFee34 d r L last first (approximant k) w) +
        (splitHigh d r first last w + splitHigh d r last first w) := by
  intro d
  have h₀ := add_nonneg (fastFeeNN34 forwardFacing hρ.pos r L (sym j) w)
    (fastFeeNN34 reverseFacing hρ.pos r L (approximant k) w)
  have h₁ := add_nonneg (splitHigh_nn d r first last w) (splitHigh_nn d r last first w)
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
    · exact (fastLow34 hρ hw ho hl.1 hl.2 j k).trans
        (le_add_of_nonneg_right h₁)
    exact (split_high_pair (gap_range _ _ _).1 hw (by omega) j k).trans (le_add_of_nonneg_left h₀)
  · have hx : Mirror.small j k J w = |blend j k w| :=
      indicator_of_mem (show w ∈ {w | Limit.inner w < gap j k J} from lt_of_not_ge hw) _
    rw [hx,indicator_of_not_mem (show w ∉ {w | Retain d w} from fun h => hw h.1),sub_zero]
    exact (le_abs_self _).trans ((le_add_of_nonneg_right h₀).trans (le_add_of_nonneg_right h₁))

theorem splitRemainder34 (r L : ℕ) {q : Row β Pair} (hp : q.Pos)
    (j k J : ℕ) (hρ : Down 2 (gap j k J) (-L)) :
    let d := gap j k J
    q.eval (blend j k) - (trim d q).eval (blend j k) ≤
      q.eval (Mirror.small j k J) + (q.eval (fastFee34 d r L first last (sym j)) +
        q.eval (fastFee34 d r L last first (approximant k))) +
        (q.eval (splitHigh d r first last) + q.eval (splitHigh d r last first)) := by
  intro d
  rw [trim_eval,← eval_sub,← Row.add,← Row.add,← Row.add,← Row.add]
  exact Row.mono hp fun _ _ => splitPoint34 r L j k J hρ _


theorem MeshFlex45A9Q34.main_event (h : MeshFlex45A9Q34 m z G q L r)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (hc : ABudgetNat.Core v T s m z G q 9 c) (hE : Energy45 r F) (hJ : Jets45 F) (hb : Bend F 1664)
    (hF : Continuous (Grid.mainN fastD45 9 F)) :
    ∀ᶠ i in (v : Filter ℕ),
      (∑ n ∈ ranks r, (T.switched z i).eval
        (twoTile (choice s) (choice (!s)) (Path.width m) L 9 n fastD45 (2^L) (Grid.mainN fastD45 9 F))) ≤
      2561*Four.dy 34 := by
  have hp := he.rear s _ (at_step h.window)
  have hh := h
  have hlim : Tendsto (fun i => ∑ n ∈ ranks r, (T.switched z i).eval
        (twoTile (choice s) (choice (!s)) (Path.width m) L 9 n fastD45 (2^L) (Grid.mainN fastD45 9 F)))
      v (𝓝 (∑ n ∈ ranks r, spendFlex45A9Q34 L n c F)) := by
    apply tendsto_finset_sum
    intro n hn
    have hn' := mem_range.mp (mem_filter.mp hn).1
    obtain ⟨B,hf⟩ := hc.family
    have h₁ : Four.rankFactor n ≤ (r:ℝ) := by
      rw [Four.rankFactor];exact_mod_cast (show n+1 ≤ r from hn')
    have h₂ := (mul_le_mul_of_nonneg_left h₁
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 50) hh.nat_joint_pos.le)).trans hh.nat_joint_rank
    have ht := hf.exact hp.unit hh.nat_joint_pos h₂ _
      ((Grid.test_cont hF (Speed.length L 9)).mul (rad_cont (show 0 < (2:ℕ)^L by positivity)))
    simpa only [twoTile,Row.smul,spendFlex45A9Q34] using ht.const_mul (4/((n+1).factorial:ℝ))
  exact (hlim.eventually (gt_mem_nhds (h.sum_cost hc hE hJ hb hF))).mono fun _ hi => le_of_lt hi

theorem MeshFlex45A9Q34.square (h : MeshFlex45A9Q34 m z G q L r)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : ABudgetNat.Together v T m z G q 9)
    (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1) (s : Bool) (hE : Energy45 r F) (hJ : Jets45 F) (hB : Bend F 1664)
    (hf : Jet (Icc 0 1) 19 (2^272) F)
    (ht : UpperRanks v (T.switched z) (choice s) (choice (!s)) (ρ/400) (2*band z) Sharp.allowance) :
    ∀ᶠ i in (v : Filter ℕ),
      fastMultiplier34 * (T.switched z i).eval (chargeCut ρ r (2^L) (choice s) F) ≤ 29/128 := by
  obtain ⟨c,hc⟩ := ho s
  have hp := he.rear s _ (at_step h.window)
  have hb := h.nat_rough hρ
  have h₀ : Path.width m ≤ ρ := by linarith only [h.relative,hb,hρ.pos]
  have hx := rem45 hf
  have hg : Continuous (Grid.mainN fastD45 9 F) := hf.cont.sub hx.cont
  have h₁ := h.main_event he hc hE hJ hB hg
  have h₂ := residual45_event (hρ.lower (by have hh := h.low;omega)) hρ' ht hp.unit hp.pos (choice_facing s)
    (mul_pos (by norm_num) (band_pos h.window)) hb hx
  filter_upwards [hp.pos,hp.unit (1/2) (by norm_num),h₁,h₂] with i hi hs ha hr
  have hcost := ((twoRowCoverN (d:=fastD45) (k:=9) (choice_facing s) hρ hρ' (Path.width_pos h.bulk) h₀
    h.bits hi hs (show 0 < (2:ℕ)^L by positivity) F).trans
      (add_le_add ha (mul_le_mul_of_nonneg_left hr (by positivity))))
  have hpR : ((2^L:ℕ):ℝ)≤(2:ℝ)^61 := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) h.low
  have hcost' := hcost.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpR (by norm_num : (0:ℝ)≤2))
      (show (0:ℝ)≤6800*(2:ℝ)^61*(Four.dy 84)^2+Four.dy 100 by norm_num [Four.dy])) _)
  exact (mul_le_mul_of_nonneg_left hcost' fastPositive34.le).trans (by norm_num [fastMultiplier34,Four.dy])

theorem MeshFlex45A9Q34.partner_control (h : MeshFlex45A9Q34 m z G q L r) (hf : Regular F) (hE : EHReflect.energy 1 (deriv F) ≤ 3/4)
    (hs : unitRows v R x) (hp : ∀ᶠ k in (v : Filter ℕ), (R k).Pos)
    (ha : Facing x y) (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1)
    (ht : ∀ i ∈ range (L+1), UpperRanks v R x y (guardDirect i) (2*band z) Sharp.allowance) :
    ∀ᶠ k in (v : Filter ℕ), fastMultiplier34⁻¹ * (R k).eval (partner ρ r x y F) ≤ 1/4 := by
  have hr : r ≤ 512 :=
    h.bits.trans (by decide)
  have h₁ := h.rough
  have h₂ : ∀ᶠ k in (v : Filter ℕ), ∀ i ∈ range (L+1),
      (R k).eval (localGain ρ (guardDirect i) r x y (rankSq F)) ≤ unitPriceTightDirect i :=
    (eventually_all_finset _).mpr fun i hi =>
      local_controlTightDirect hf hE (ht i hi) hs hp ha hρ.pos hρ'
        (mul_pos (by norm_num) (band_pos (h.window)))
        (h₁.trans (guardDirect_lower h.samples (Nat.lt_succ_iff.mp (mem_range.mp hi)))) hr
        (h.rough.trans (div_le_div_of_nonneg_right (dy_antitone h.samples) (by norm_num)))
  filter_upwards [hp,h₂] with k hk hh
  have hc := (layer_partner_rowDirect hk ha hρ (by have := h.samples;omega : 1≤L) r F).trans (le_trans
    (add_le_add (mul_le_mul_of_nonneg_left (hh L (by simp)) (Four.dy_pos L).le)
      (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hh i (mem_range.mpr (mem_Ico.mp hi).2)) (Four.dy_pos i).le))
    (layer_cost34 h.samples h.low))
  exact (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr fastPositive34.le)).trans
    (by norm_num [fastMultiplier34])

theorem MeshFlex45A9Q34.payFee (h : MeshFlex45A9Q34 m z G q L r)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : ABudgetNat.Together v T m z G q 9)
    (hρ : Down 2 ρ (-L)) (hρ' : ρ ≤ 1) (s : Bool) (hF : Regular F)
    (hE : EHReflect.energy 1 (deriv F) ≤ 3/4) (hgrid : Energy45 r F) (hJ : Jets45 F) (hB : Bend F 1664)
    (hf : Jet (Icc 0 1) 19 (2^272) F)
    (ht : UpperRanks v (T.switched z) (choice s) (choice (!s)) (ρ/400) (2*band z) Sharp.allowance)
    (hs : ∀ i ∈ range (L+1), UpperRanks v (T.switched z) (choice s) (choice (!s)) (guardDirect i) (2*band z) Sharp.allowance) :
    ∀ᶠ i in (v : Filter ℕ),
      (T.switched z i).eval (fastFee34 ρ r L (choice s) (choice (!s)) F) ≤ 61/256 := by
  have hh := he.rear s _ (at_step h.window)
  have hp := h.square he ho hρ hρ' s hgrid hJ hB hf ht
  have hy := h.partner_control hF hE hh.unit hh.pos (choice_facing s) hρ hρ' hs
  filter_upwards [hp,hy] with i h₁ h₂
  rw [fastFee34,Row.smul,Row.add,Row.smul,Row.smul]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ)≤1/2)).trans (by norm_num)

theorem MeshFlex45A9Q34.retainGate (h : MeshFlex45A9Q34 m z G q L r) :
    ABudgetNat.RetainGateDirect m z G q 9 L 2 0 J := by
  intro p β v T he ho hBL hBR hk hρ htop hguard hz hsym
  have hb := h.nat_rough hρ
  have hx := splitPrice512 hρ (h.low.trans (by decide))
  rw [← h.high] at hx
  have hp := (he.rear false _ (at_step h.window)).pos
  have hρ' := (gap_range 2 0 J).2.le
  have hleft := mirrorSharp19tight 2 (by decide)
  have hright : Jet (Icc 0 1) 19 (2^272) (approximant 0) :=
    (approxSharp19tight 0 (by decide)).mono (subset_refl _) (by norm_num)
  have hBL' : Bend (sym 2) 1664 := by
    have ht := sym_bend_small 2
    refine ⟨ht.first,⟨ht.second.1,?_⟩⟩
    intro x hx
    exact (ht.second.2 x hx).trans (by norm_num [Four.width,Four.dy])
  have hBR' : Bend (approximant 0) 1664 := by
    have ht := approx_bend 0
    refine ⟨ht.first,⟨ht.second.1,?_⟩⟩
    intro x hx
    exact (ht.second.2 x hx).trans (by norm_num [Four.width,Four.dy])
  have h₁ := h.payFee he ho hρ hρ' false (leftRegular 2) refLeftTight (energy45_left r) jets45_left hBL' hleft
    (htop false) (hguard false)
  have h₂ := h.payFee he ho hρ hρ' true (rightRegular 0) refRightTight (energy45_right r) jets45_right hBR' hright
    (htop true) (hguard true)
  have h₃ := splitHigh_estimate he false h.window hρ.pos hρ' (htop false) hb r
  have h₄ := splitHigh_estimate he true h.window hρ.pos hρ' (htop true) hb r
  filter_upwards [hp,h₁,h₂,h₃,h₄,hsym,hz.eventually (lt_mem_nhds (by norm_num : (63:ℝ)/64 < 1))]
      with i hi h₁i h₂i h₃i h₄i hsymi hmi
  have hε := (splitRemainder34 r L hi 2 0 J hρ).trans
    (add_le_add (add_le_add hsymi (add_le_add h₁i h₂i)) (add_le_add (h₃i.trans hx) (h₄i.trans hx)))
  change 63/64 < (T.switched z i).eval (blend 2 0) at hmi
  linarith only [hε,hmi]

#print axioms MeshFlex45A9Q34.retainGate
end EHReflect.Resolution.Radius
