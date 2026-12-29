import EHReflect.H4Color91
noncomputable section
namespace EHReflect.H4Color91
open MeasureTheory Set Filter
set_option maxHeartbeats 300000

def smallProd (u b : ℝ) (l : Parts) : ℝ := (l.map (fun x=>densityAtom u x*below b x)).prod

theorem smallProd_cons (u b x : ℝ) (l : Parts) :
    smallProd u b (x::l)=densityAtom u x*below b x*smallProd u b l := rfl

theorem smallProd_test {u : ℝ} (hu : 0<u) (b : ℝ) (m : ℕ) : STest m (smallProd u b) := by
  refine ⟨?_,(1/u)^m,by positivity,?_⟩
  · apply parts_by_chart
    intro a ha
    induction a with
    | nil=>simp [smallProd]
    | cons x l ih=>
      rw [List.forall_mem_cons] at ha
      simp only [List.map_cons,smallProd_cons]
      exact (((densityAtom_test hu).meas.comp ha.1).mul ((below_test b).meas.comp ha.1)).mul (ih ha.2)
  intro l hl hb
  rw [←hl]
  clear hl
  induction l with
  | nil=>simp [smallProd]
  | cons x l ih=>
    rw [smallProd_cons,abs_mul,abs_mul,List.length_cons,pow_succ]
    have hh := List.forall_mem_cons.mp hb
    have h1 : |densityAtom u x|≤1/u := by
      have h:=density_bound hu [x]
      have hn:=density_nonneg hu [x]
      simpa [density,abs_of_nonneg] using (abs_of_nonneg hn).trans_le h
    have h2 : |below b x|≤1 := by unfold below;split <;> norm_num
    calc
      _≤((1/u)*1)*(1/u)^l.length := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) (ih hh.2) (abs_nonneg _) (by positivity)
      _=(1/u)^l.length*(1/u) := by ring

theorem smallProd_eq (u b : ℝ) (l : Parts) :
    smallProd u b l=if ∀ x∈l,x≤b then density u l else 0 := by
  induction l with
  | nil=>simp [smallProd,density]
  | cons x l ih=>
    rw [smallProd_cons,ih,density_cons]
    simp only [List.forall_mem_cons]
    by_cases hx : x≤b <;> by_cases ht : ∀ y∈l,y≤b <;> simp [below,hx,ht]

theorem natInt_void {n : ℕ} {u s : ℝ} (hs : s≤0) (f : Parts→ℝ) : natInt n u s f=0 := by
  simp [natInt,simplex_void n hs]

def colorCell (k : ℕ) (u b s : ℝ) (f : Parts→ℝ) (l : Parts) : ℝ :=
  smallProd u b l*natInt k b (s-l.sum) (fun t=>f (l++t))

theorem colorCell_meas {k : ℕ} {u b s : ℝ} (hu : 0<u) {f : Parts→ℝ} (hf : Measurable f) :
    Measurable (colorCell k u b s f) := by
  apply (smallProd_test hu b 0).meas.mul
  unfold natInt
  exact (simplex_meas k (f:=fun l t : Parts=>density b t*f (l++t)) (measurable_const.sub sum_meas)
    ((density_meas b).comp measurable_snd |>.mul (hf.comp (mappend measurable_fst measurable_snd)))).div_const _

theorem colorCell_test {k m : ℕ} {u b s : ℝ} (hu : 0<u) (hb : 0<b) (hs : s≤1)
    {f : Parts→ℝ} (hf : STest (k+m+1) f) : STest m (colorCell k u b s f) := by
  obtain ⟨B,hB,hbound⟩:=hf.bd
  refine ⟨colorCell_meas hu hf.meas,(1/u)^m*((1/b)^(k+1)*B/(k+1).factorial),by positivity,?_⟩
  intro l hl hbL
  have hnon : 0≤l.sum:=List.sum_nonneg fun x hx=>(hbL x hx).1
  have hr : s-l.sum≤1:=by linarith
  have hnorm : |natInt k b (s-l.sum) (fun t=>f (l++t))| ≤ (1/b)^(k+1)*B/(k+1).factorial := by
    unfold natInt
    rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤(k+1).factorial)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hpoint : ∀ᵐ t ∂simplex k (s-l.sum), ‖density b t*f (l++t)‖≤(1/b)^(k+1)*B := by
      filter_upwards [simplex_box k hr] with t ht
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (density_nonneg hb t)]
      have hD:=density_bound hb t
      rw [ht.1] at hD
      have hlen : (l++t).length=k+m+1 := by rw [List.length_append,hl,ht.1];omega
      have hbox : inBox (l++t) := by intro x hx;rcases List.mem_append.mp hx with h|h;exact hbL x h;exact ht.2 x h
      exact mul_le_mul hD (hbound _ hlen hbox) (abs_nonneg _) (by positivity)
    rw [←Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const hpoint).trans (by
      simpa using mul_le_mul_of_nonneg_left (simplex_mass_le k (s-l.sum)) (show 0≤(1/b)^(k+1)*B by positivity))
  unfold colorCell
  rw [abs_mul]
  have hp : |smallProd u b l|≤(1/u)^m := by
    clear hnorm hr hnon hf hbound hB B
    rw [←hl]
    clear hl
    induction l with
    | nil=>simp [smallProd]
    | cons x l ih=>
      rw [smallProd_cons,abs_mul,abs_mul,List.length_cons,pow_succ]
      have hL:=List.forall_mem_cons.mp hbL
      have hD : |densityAtom u x|≤1/u := by
        have h:=density_bound hu [x]
        have hn:=density_nonneg hu [x]
        simpa [density,abs_of_nonneg] using (abs_of_nonneg hn).trans_le h
      have hb1 : |below b x|≤1 := by unfold below;split <;> norm_num
      calc
        _≤((1/u)*1)*(1/u)^l.length :=mul_le_mul (mul_le_mul hD hb1 (abs_nonneg _) (by positivity)) (ih hL.2) (abs_nonneg _) (by positivity)
        _=(1/u)^l.length*(1/u) := by ring
  exact mul_le_mul hp hnorm (abs_nonneg _) (by positivity)

theorem colorCell_cons (k : ℕ) (u b s x : ℝ) (f : Parts→ℝ) (l : Parts) :
    colorCell k u b s f (x::l)=densityAtom u x*below b x*colorCell k u b (s-x) (fun t=>f (x::t)) l := by
  unfold colorCell
  rw [smallProd_cons,List.sum_cons,show s-(x+l.sum)=s-x-l.sum by ring]
  simp only [List.cons_append]
  ring

theorem colorCube {k m : ℕ} {u b s : ℝ} (hu : 0<u) (hub : u≤b) (hs : 0≤s) (hs' : s≤1)
    {f : Parts→ℝ} (hf : STest (k+m+1) f) (hy : SymmetricTest f) :
    natInt (k+m) u s (restrictCount b m f)=
      (∫ l,colorCell k u b s f l ∂cube m)/(m.factorial:ℝ) := by
  induction m generalizing s f with
  | zero =>
    rw [Nat.add_zero,color_zero hub,cube,integral_dirac]
    simp [colorCell,smallProd]
  | succ m ih =>
    have hb : 0<b:=hu.trans_le hub
    have hf' : STest (k+m+2) f := by convert hf using 1 <;> omega
    have hm := mark_small_exact (n:=k+m) (m:=m) (b:=b) hu hs hs' hf' hy
    have hEq : (∫ x in (0:ℝ)..s, densityAtom u x * below b x *
          natInt (k+m) u (s-x) (restrictCount b m (fun t=>f (x::t)))) =
        (∫ x,∫ l,colorCell k u b s f (x::l) ∂cube m ∂unitMeasure)/(m.factorial:ℝ) := by
      rw [←integral_div]
      have he : (∫ x in (0:ℝ)..s, densityAtom u x * below b x *
          natInt (k+m) u (s-x) (restrictCount b m (fun t=>f (x::t)))) =
          ∫ x in (0:ℝ)..s, (∫ l,colorCell k u b s f (x::l) ∂cube m)/(m.factorial:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hs] at hx
        have hi:=ih (sub_nonneg.mpr hx.2) (by linarith [hx.1])
          (hf'.cons ⟨hx.1,hx.2.trans hs'⟩) (hy.cons x)
        dsimp only
        rw [hi]
        simp_rw [colorCell_cons,integral_const_mul]
        ring
      rw [he,intervalIntegral.integral_of_le hs,integral_Ioc_eq_integral_Ioo,unitMeasure]
      have hset : Ioo (0:ℝ) s ∩ Ioo 0 1=Ioo 0 s := inter_eq_left.mpr (Ioo_subset_Ioo_right hs')
      rw [←hset,←Measure.restrict_restrict measurableSet_Ioo,←integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      by_cases hxs : x<s
      · simp [hxs,hx.1,Set.indicator_of_mem (show x∈Ioo 0 s from ⟨hx.1,hxs⟩)]
      · rw [indicator_of_not_mem (show x∉Ioo (0:ℝ) s from fun h=>hxs h.2)]
        have hz : (∫ l,colorCell k u b s f (x::l) ∂cube m)=0 := by
          calc
            _=∫ _ : Parts, (0:ℝ) ∂cube m := by
              apply integral_congr_ae
              filter_upwards [cube_box m] with l hl
              have hn : 0≤l.sum := List.sum_nonneg fun y hy=>(hl.2 y hy).1
              rw [colorCell_cons,colorCell,natInt_void (by linarith)]
              ring
            _=0:=integral_zero _ _
        rw [hz,zero_div]
    rw [hEq,←(colorCell_test (k:=k) (m:=m+1) hu hb hs' hf).cube_split] at hm
    rw [Nat.add_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have hm0 : (m:ℝ)+1≠0 := by positivity
    have hm1 : (m.factorial:ℝ)≠0 := by positivity
    field_simp [hm0,hm1] at hm ⊢
    nlinarith only [hm]

#print axioms colorCube
end EHReflect.H4Color91
