import EHReflect.MirrorMain
import EHReflect.RadiusFastProfile
import EHReflect.OppLimit
set_option linter.unnecessarySeqFocus false

/-! Fixed wider profiles, with a signed main term 5/2.
The reflected odd-rank identity remains exactly the singleton test. -/
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Short

def narrow : ℝ → ℝ := Four.profile (1/8)
def broad : ℝ → ℝ := Four.profile (1/2)
def reflect : ℝ → ℝ := fun x => (1/2:ℝ)*(narrow x + (1/2-x+narrow (1-x)))
def edge : ℝ := 1/40
def gap : ℝ := edge * Four.dy 14 ^ 2 / 4
def blend (w : Pair) := Q reflect (first w) * Q broad (last w)
def focus (w : Pair) := Four.single (first w) * Q broad (last w)

theorem edge_pos : 0 < edge := by norm_num [edge]
theorem gap_down : Down 2 gap (-36) := by
  refine ⟨by norm_num [gap,edge,Four.dy],?_⟩
  norm_num [gap,edge,Four.dy]
theorem gap_pos : 0 < gap := gap_down.pos
theorem gap_lt : gap < 1 := by norm_num [gap,edge,Four.dy]

theorem profileBound {η x : ℝ} (hη : 0 < η) (hx : 0 ≤ x) :
    |Four.profile η x| ≤ 1/2 := by
  by_cases ht : 1/2-η/2 ≤ x
  · rw [profile_zero hη ht,abs_zero];norm_num
  have ht' : 0 ≤ 1/2-x := by linarith
  unfold Four.profile turn
  rw [← mul_assoc,show η*location η x = 1/2-x by
    rw [location,mul_div_cancel₀ _ hη.ne']]
  rw [abs_mul,abs_of_nonneg ht',abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_right ht' (Real.smoothTransition.le_one _)).trans (by linarith)

theorem broadBound {x : ℝ} (hx : 0≤x) : |broad x| ≤ 1 := by
  exact (profileBound (by norm_num : (0:ℝ)<1/2) hx).trans (by norm_num)
theorem narrowBound {x : ℝ} (hx : 0≤x) : |narrow x| ≤ 1 := by
  exact (profileBound (by norm_num : (0:ℝ)<1/8) hx).trans (by norm_num)
theorem broadZero {x : ℝ} (hx : 1/4≤x) : broad x=0 :=
  profile_zero (by norm_num) (by linarith)
theorem narrowZero {x : ℝ} (hx : 7/16≤x) : narrow x=0 :=
  profile_zero (by norm_num) (by linarith)
theorem dualZero {x : ℝ} (hx : 11/16≤x) : 1/2-x+narrow (1-x)=0 := by
  rw [narrow,profile_linear (by norm_num : (0:ℝ)<1/8) (by linarith)]
  ring
theorem reflectZero {x : ℝ} (hx : 11/16≤x) : reflect x=0 := by
  rw [reflect,dualZero hx,narrowZero (by linarith),add_zero,mul_zero]
theorem reflectBound {x : ℝ} (hx : 0≤x) : |reflect x|≤1 := by
  by_cases h : 11/16≤x
  · rw [reflectZero h,abs_zero];norm_num
  have hx' : x ≤ 1 := by linarith
  have he : 1/2-x+narrow (1-x) =
      (1/2-x)*(1-Real.smoothTransition (location (1/8) (1-x)-1/2)) := by
    unfold narrow Four.profile turn
    rw [← mul_assoc,show (1/8:ℝ)*location (1/8) (1-x)=x-1/2 by
      unfold location;ring]
    ring
  have hd : |1/2-x+narrow (1-x)|≤1 := by
    rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (Real.smoothTransition.nonneg _))).trans
      (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [reflect,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (narrowBound hx) hd))
    (by norm_num)).trans (by norm_num)

theorem broadSmooth : ContDiff ℝ ∞ broad := profile_smooth _
theorem narrowSmooth : ContDiff ℝ ∞ narrow := profile_smooth _
theorem reflectSmooth : ContDiff ℝ ∞ reflect := by
  exact contDiff_const.mul (narrowSmooth.add ((contDiff_const.sub contDiff_id).add
    (narrowSmooth.comp (contDiff_const.sub contDiff_id))))
theorem broadEnds : Ends broad := fun x hx => broadZero (by linarith)
theorem reflectEnds : Ends reflect := fun x hx => reflectZero (by linarith)
theorem reflectAtZero : HasDerivAt reflect (-1) 0 := by
  apply ((hasDerivAt_id' (0:ℝ)).const_sub (1/2:ℝ)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ)<1/4)] with x hx
  rw [reflect,narrow,profile_linear (by norm_num : (0:ℝ)<1/8) (by linarith),
    profile_zero (by norm_num : (0:ℝ)<1/8) (by linarith)]
  ring
theorem midValue : Real.smoothTransition (1/2)=1/2 := by
  unfold Real.smoothTransition
  rw [show (1:ℝ)-1/2=1/2 by norm_num]
  have h := expNegInvGlue.pos_of_pos (by norm_num : (0:ℝ)<1/2)
  field_simp
  <;> ring
theorem midDeriv : deriv Real.smoothTransition (1/2)=2 := by
  rw [Sharp.formula,show (1:ℝ)-1/2=1/2 by norm_num]
  have h := expNegInvGlue.pos_of_pos (by norm_num : (0:ℝ)<1/2)
  norm_num
  field_simp
  <;> ring
theorem broadAtZero : HasDerivAt broad (-(5/2)) 0 := by
  have he : location (1/2) (0:ℝ)=1 := by norm_num [location]
  -- Use the generic location derivative, then evaluate at zero.
  have h := ((Sharp.turn_d (location (1/2) 0)).comp (0:ℝ)
    (loc_deriv (1/2) 0)).const_mul (1/2:ℝ)
  convert h using 1
  rw [he,show (1:ℝ)-1/2=1/2 by norm_num,midValue,midDeriv]
  norm_num
theorem reflectNorm : Tendsto (fun X => Test.norm X (Lane.linear reflect)) atTop (𝓝 1) := by
  obtain ⟨B,hB⟩ := smooth_cost (b:=1) reflectSmooth (fun x hx => reflectEnds x hx.le) 6
  simpa only [reflectAtZero.deriv,neg_neg] using single_tendsto (k:=0) reflectEnds hB
theorem broadNorm : Tendsto (fun X => Test.norm X (Lane.linear broad)) atTop (𝓝 (5/2:ℝ)) := by
  obtain ⟨B,hB⟩ := smooth_cost (b:=1) broadSmooth (fun x hx => broadEnds x hx.le) 6
  simpa only [broadAtZero.deriv,neg_neg] using single_tendsto (k:=0) broadEnds hB

theorem blendCont : Continuous blend :=
  ((Q_cont reflectSmooth.continuous).comp fst_cont).mul
    ((Q_cont broadSmooth.continuous).comp snd_cont)
theorem reflectIdentity (x : ℝ) : reflect x - reflect (1-x)=1/2-x := by
  simp only [reflect,sub_sub_cancel];ring
theorem reflectOdd (l : Parts) (h : l.sum=1) (ho : Odd l.length) :
    Q reflect l = Four.single l := by
  have hr := Q_reflect l reflect
  rw [h,ho.neg_one_pow] at hr
  have hd := diff_sub l reflect (fun v => reflect (1-v)) 0
  rw [show (fun v => reflect v-reflect (1-v)) = fun v : ℝ => 1/2-v from funext reflectIdentity] at hd
  have ht := diff_sub l half (fun v => half (1-v)) 0
  rw [show (fun v => half v-half (1-v))=fun v : ℝ => 1/2-v from funext half_reflection] at ht
  have hz := Q_reflect l half
  rw [h,ho.neg_one_pow] at hz
  unfold Q at hr hz
  rw [hr] at hd
  rw [hz] at ht
  rw [Four.single,← Q_half_rankOne h ho]
  unfold Q
  linarith only [hd,ht]
theorem broadQ {l : Parts} (hl : posList l) {x : ℝ} (hx : 0≤x) :
    |diff l broad x|≤2^l.length := by
  induction l generalizing x with
  | nil => simpa using broadBound hx
  | cons t l ih =>
    obtain ⟨ht,hl'⟩ := List.forall_mem_cons.mp hl
    rw [diff_cons,List.length_cons,pow_succ,mul_two]
    exact (abs_sub _ _).trans (add_le_add (ih hl' hx) (ih hl' (add_nonneg hx ht.le)))

variable {u : Ultrafilter ℕ} {S : ℕ→ℕ} {d : ℝ}
theorem signed (he : EHAt (stride edge)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i))
    (hd : 0<d) (hd' : d≤1/12) (hl : 2*d≤edge/2) :
    Tendsto (fun i => ((board (S i)).switched d).eval blend) u (𝓝 (5/2)) := by
  let J := Test.purePair (Lane.linear reflect) (Lane.linear broad)
  let o := Mode.reverse false d
  have ho : o.Allowed := ⟨hd,hd'⟩
  have hA : (Lane.linear reflect).Controls 1 (11/16) :=
    Lane.linear_ctrl (fun _ hx => reflectBound hx) (fun _ ht => reflectZero ht.le)
  have hB : (Lane.linear broad).Controls 1 (1/4) :=
    Lane.linear_ctrl (fun _ hx => broadBound hx) (fun _ ht => broadZero ht.le)
  have ht : ∀ᶠ i in (u : Filter ℕ), J.ShortTest o (S i) 0 {1} edge (1*1) := by
    filter_upwards [hS.eventually window_eventual] with i hi
    apply Test.pair_short hA hB _ hi.log_pos
    change _≤1-2*d-edge
    unfold edge at hl ⊢
    linarith only [hl]
  have hv : Tendsto (fun i => J.value (S i) 0 {1}) u (𝓝 (5/2)) := by
    simp only [J,Test.pair_value]
    simpa only [one_mul] using (reflectNorm.comp hS).mul (broadNorm.comp hS)
  have hh := Test.observe_limit_at_level (J:=fun _=>J) (K:=fun _=>{1}) he ho edge_pos hS hX ht hv
  apply hh.congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only [J]
  rw [Test.pair_observed]
  exact (Mode.count_sym (o:=o) ho (board (S i))
    (fun x z => Q reflect x * Q broad z)
    (fun _ _ _ _ h h' => congrArg₂ (·*·) (Q_perm h _) (Q_perm h' _))).symm

#print axioms signed
#print axioms reflectOdd
end EHReflect.Resolution.K497
