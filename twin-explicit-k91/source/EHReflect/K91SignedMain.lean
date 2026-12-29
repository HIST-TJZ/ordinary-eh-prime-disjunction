import EHReflect.K91SmoothedProfiles
import EHReflect.Frozen91
import EHReflect.MirrorMain
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Short
open scoped ContDiff

theorem symMixed_deriv0_91 : HasDerivAt symMixed91 (-1) 0 := by
  have h : HasDerivAt (fun x:ℝ=>1/2-x) (-1) 0 := by
    simpa using (hasDerivAt_const 0 (1/2:ℝ)).sub (hasDerivAt_id 0)
  apply h.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (by norm_num [symLo91] : (0:ℝ)<symLo91)] with x hx
  exact symMixed_affine91 hx.le

theorem broadMixed_deriv0_91 : HasDerivAt broadMixed91 (-65) 0 := by
  let A := cumulative91 broadHi91 broadCoeff091 broadLo91
  let C := cumulative91 broadHi91 broadCoeff691 broadLo91
  have he : HasDerivAt (fun x:ℝ=>Real.exp (-65*x)) (-65) 0 := by
    have H := ((hasDerivAt_const 0 (-65:ℝ)).mul (hasDerivAt_id 0)).exp
    norm_num at H ⊢
    exact H
  have h : HasDerivAt (fun x:ℝ=>Real.exp (-65*x)-A+C*x^6) (-65) 0 := by
    have H := (he.sub_const A).add ((hasDerivAt_id 0).pow 6 |>.const_mul C)
    norm_num at H ⊢
    exact H
  apply h.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds broadRange91.1] with x hx
  exact broadMixed_nearzero91 hx.le

theorem symMixed_ends91 : Ends symMixed91 := fun x hx=>
  symMixed_zero91 (by norm_num [symLo91]; linarith)
theorem broadMixed_ends91 : Ends broadMixed91 := fun x hx=>
  broadMixed_zero91 (by norm_num [broadHi91]; linarith)

def localBlend91 (w : Pair) := Q symMixed91 (first w)*Q broadMixed91 (last w)

theorem signed_main91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i)) :
    Tendsto (fun i=>((board (S i)).switched d).eval localBlend91) u (𝓝 65) := by
  let o := Mode.reverse false d
  let J := Test.purePair (Lane.linear symMixed91) (Lane.linear broadMixed91)
  let e : ℝ := 1/10^6
  have ho : o.Allowed := by
    change 0<d ∧ d≤1/12
    norm_num [d,Resolution.K91.d]
  have he' := eh_at_frozen (δ:=e) he (by norm_num [e,f,Resolution.K91.f])
  obtain ⟨A,hA⟩ := smooth_cost (b:=1-symLo91) symMixed_smooth91 (fun x hx=>symMixed_zero91 hx.le) 6
  obtain ⟨B,hB⟩ := smooth_cost (b:=broadHi91) broadMixed_smooth91 (fun x hx=>broadMixed_zero91 hx.le) 6
  have ha : (Lane.linear symMixed91).Controls A (1-symLo91) :=
    Lane.linear_ctrl hA.bound (fun x hx=>symMixed_zero91 hx.le)
  have hb : (Lane.linear broadMixed91).Controls B broadHi91 :=
    Lane.linear_ctrl hB.bound (fun x hx=>broadMixed_zero91 hx.le)
  have ht : ∀ᶠ i in (u : Filter ι), J.ShortTest o (S i) 0 {1} e (A*B) := by
    filter_upwards [hS.eventually window_eventual] with i hi
    apply Test.pair_short ha hb _ hi.log_pos
    change (1-symLo91)+broadHi91≤1-2*d-e
    norm_num [symLo91,broadHi91,d,Resolution.K91.d,e]
  have hN1 : Tendsto (fun X=>Test.norm X (Lane.linear symMixed91)) atTop (𝓝 1) := by
    simpa only [symMixed_deriv0_91.deriv,neg_neg] using single_tendsto (k:=0) symMixed_ends91 hA
  have hN2 : Tendsto (fun X=>Test.norm X (Lane.linear broadMixed91)) atTop (𝓝 65) := by
    simpa only [broadMixed_deriv0_91.deriv,neg_neg] using single_tendsto (k:=0) broadMixed_ends91 hB
  have hv : Tendsto (fun i=>J.value (S i) 0 {1}) u (𝓝 65) := by
    simp only [J,Test.pair_value]
    simpa only [one_mul] using ((hN1.comp hS).mul (hN2.comp hS))
  have hh := Test.observe_limit224_at_level (J:=fun _ =>J) (K:=fun _ =>{1}) he' ho (show 0<e by norm_num [e]) hS hX ht hv
  apply hh.congr'
  refine Eventually.of_forall fun i=>?_
  dsimp only [J]
  rw [Test.pair_observed]
  exact (Mode.count_sym (o:=o) ho (board (S i))
    (fun x z=>Q symMixed91 x*Q broadMixed91 z)
    (fun _ _ _ _ h h'=>congrArg₂ (· * ·) (Q_perm h _) (Q_perm h' _))).symm

#print axioms signed_main91
end EHReflect.Arithmetic.Frozen91
