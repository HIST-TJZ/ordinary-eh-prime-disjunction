import EHReflect.TinyHead91
import EHReflect.OneProbe
noncomputable section
namespace EHReflect.Arithmetic.Tiny91
open Short Finset Limit Filter Topology MeasureTheory Set Moments
open DirectMark224
open Resolution.Sharp (aux_guard224)

def price (b E eps : ℝ) := (21/10)*((51/100)*(E+eps)/b)

theorem marked_limit {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    {F : ℝ→ℝ} {b tau δ E ζ : ℝ} {g : Parts→ℝ} (s : Bool)
    (he : EHAt (stride224 δ)) (hδ : 0<δ) (hb : 0<b) (hb' : b≤1)
    (ht : 0<tau) (ht' : tau<1) (hroom : 2*b+tau+δ≤1/200)
    (hF : GenericShield224.Profile F) (hE : cumulative (deriv (deriv F)) 1≤E)
    (hζ : 0<ζ) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u,GoodBase (S i))
    (k : ℕ) (hc : Continuous g) (hg : ∀ t,0≤g t)
    (hA : ∀ t,firstVal t≤1/4→g t=0) {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in u,((board (S i)).front s).eval (markedTiny first last F b tau k g)≤
      (tau/b)^2*(price b E ζ*(∫ t,g t ∂simplex k 1)+eps) := by
  have hE0 : 0≤E := by
    apply le_trans _ hE
    unfold cumulative
    exact intervalIntegral.integral_nonneg zero_le_one (fun _ _=>sq_nonneg _)
  have hP : 0<price b E ζ := by unfold price;positivity
  let η := (eps/2)/price b E ζ
  have hη : 0<η := div_pos (half_pos heps) hP
  have hη' : price b E ζ*η=eps/2 := mul_div_cancel₀ _ hP.ne'
  obtain ⟨B,hB⟩ := Four.smooth_cost (b:=1) hF.smooth (fun x hx=>hF.ends _ hx.le) 7
  obtain ⟨C,hC,hcg⟩ := (continuous_STest (hc.comp topUp_cont) k).bd
  have hbatches := hS.eventually (ready_eventual he ht ht'.le hb hb' hB hF.ends hE hζ)
  let J := fun i=>test (S i) F b tau δ η g
  let K := fun i=>upto (S i) tau
  have hT : ∀ᶠ i in u,(J i).ShortTest (.direct s) (S i) k (K i) δ ((C+η)*B^2) := by
    filter_upwards [hbatches,hS.eventually window_eventual] with i hbatch hw
    exact short hb ht hδ hroom hη hg hC hw.log_pos hcg hbatch s
  have hV : ∀ᶠ i in u,(J i).value (S i) k (K i)≤price b E ζ*probe (S i) k (fun x=>g (topUp x)+η) := by
    filter_upwards [hbatches,hS.eventually window_eventual,
      hS.eventually (sized_eventual (by norm_num : (0:ℝ)<1/10) (by norm_num)),
      hS.eventually aux_guard224] with i hbatch hw hz ha
    exact value hw hb ht hδ hroom hη hg hz ha hbatch.lower hbatch.upper
  have hf : OnFace g := fun t ht=>hA t (ht.trans (by norm_num))
  have hL := ((top_plus_limit_at_level he k hc hf η).comp hS).const_mul (price b E ζ)
  have hU := Test.observe_upper224_at_level (J:=J) (K:=K) he (show Mode.Allowed (.direct s) from trivial)
    hδ hS hX hT hV hL (half_pos heps)
  filter_upwards [hU,hS.eventually (actual s hb ht ht' hδ hroom hη hc hg hA k F)] with i hi ha
  exact ha.trans (mul_le_mul_of_nonneg_left (hi.trans_eq (by rw [mul_add,hη',add_assoc,add_halves])) (sq_nonneg _))

#print axioms marked_limit
end EHReflect.Arithmetic.Tiny91
