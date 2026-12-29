import EHReflect.H4Decorated91
noncomputable section
namespace EHReflect.H4Color91
open MeasureTheory Set Filter
set_option maxHeartbeats 250000

/-- Harmonic measure factorial consumes one selected point. The integrand G
    may depend on every remaining point; no independence hypothesis. -/
theorem density_pick91 (b : ℝ) (G : ℝ→Parts→ℝ) (l : Parts) :
    density b l*pick G l=pick (fun x t=>densityAtom b x*density b t*G x t) l := by
  induction l generalizing G with
  | nil=>simp [pick]
  | cons x l ih=>
    simp only [pick,density_cons]
    have h := ih (G:=fun y t=>G y (x::t))
    rw [mul_add]
    have he : (fun y t=>densityAtom b y*(densityAtom b x*density b t)*G y (x::t)) =
        (fun y t=>densityAtom b x*(densityAtom b y*density b t*G y (x::t))) := by funext y t;ring
    -- use linearity in the recursion, stated locally to avoid a cyclic import.
    have hscale : ∀ (c : ℝ) (F : ℝ→Parts→ℝ) (t : Parts),
        pick (fun y r=>c*F y r) t=c*pick F t := by
      intro c F t
      induction t generalizing F with
      | nil=>simp [pick]
      | cons y t ih=>simp only [pick,ih];ring
    rw [he,hscale,←h]
    ring

theorem density_pick_test91 {n : ℕ} {b : ℝ} (hb : 0<b) {G : ℝ→Parts→ℝ} (hG : PickTest n G) :
    PickTest n (fun x t=>densityAtom b x*density b t*G x t) := by
  obtain ⟨C,hC,hbound⟩:=hG.bd
  refine ⟨(((densityAtom_test hb).meas.comp measurable_fst).mul ((density_meas b).comp measurable_snd)).mul hG.meas,
    (1/b)*(1/b)^n*C,by positivity,?_⟩
  intro x hx l hl hbox
  have h1 : |densityAtom b x|≤1/b := by
    have h:=density_bound hb [x]
    have hn:=density_nonneg hb [x]
    simpa [density,abs_of_nonneg] using (abs_of_nonneg hn).trans_le h
  have h2 := density_bound hb l
  rw [hl] at h2
  rw [abs_mul,abs_mul,abs_of_nonneg (density_nonneg hb l)]
  exact mul_le_mul (mul_le_mul h1 h2 (density_nonneg hb l) (by positivity)) (hbound x hx l hl hbox) (abs_nonneg _) (by positivity)

theorem natInt_pick91 {n : ℕ} {b s : ℝ} (hb : 0<b) (hs : 0≤s) (hs' : s≤1)
    {G : ℝ→Parts→ℝ} (hG : PickTest (n+1) G) :
    natInt (n+1) b s (pick G)=∫ x in (0:ℝ)..s,densityAtom b x*natInt n b (s-x) (G x) := by
  have hT := density_pick_test91 hb hG
  have h := pick_integral hT hs hs'
  have hsplit := (headMark_test hT).split hs hs'
  unfold natInt
  simp_rw [density_pick91]
  rw [h,hsplit,Nat.factorial_succ,Nat.cast_mul]
  have he : residual n s (headMark (fun x t=>densityAtom b x*density b t*G x t)) =
      fun x=>densityAtom b x*(∫ l,density b l*G x l ∂simplex n (s-x)) := by
    funext x
    unfold residual headMark
    simp only [List.getD_cons_zero,List.tail_cons]
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with l
    ring
  rw [he]
  simp_rw [←mul_div_assoc]
  rw [intervalIntegral.integral_div]
  push_cast
  field_simp
  ring

theorem natInt_pick_atom91 {b s : ℝ} (hs : 0<s) (G : ℝ→Parts→ℝ) :
    natInt 0 b s (pick G)=densityAtom b s*G s [] := by
  simp [natInt,simplex_atom hs,pick,density]

#print axioms natInt_pick91
#print axioms natInt_pick_atom91
end EHReflect.H4Color91
