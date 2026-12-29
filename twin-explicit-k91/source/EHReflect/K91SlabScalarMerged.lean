import EHReflect.K91SlabGeometry
noncomputable section
namespace EHReflect.Resolution.K91
open Set Filter Topology MeasureTheory Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def slabNormLocal (n : ℕ) : ℝ := (1/4)*((n:ℝ)+1)*((n:ℝ)+2)*((n:ℝ)+3)*((n:ℝ)+4)*((n:ℝ)+5)*((n:ℝ)+6)
def slabL (j : ℕ) : ℝ := (5/6)^(6*slabC j)
def slabG (j : ℕ) (x y z : ℝ) : ℝ :=
    slabNormLocal (slabN j)*x^2*y^2*z^(slabN j)
def lowPrice (j : ℕ) : ℝ := 1/(slabNormLocal (slabN j)*(d:ℝ)^2*(slabU j:ℝ)^2*slabL j)
def weightedPrice (j : ℕ) : ℝ := 1/(slabNormLocal (slabN j)*(d:ℝ)*(slabU j:ℝ)*slabL j)

theorem slabNorm_pos (n : ℕ) : 0<slabNormLocal n := by unfold slabNormLocal;positivity
theorem slabL_pos (j : ℕ) : 0<slabL j := by unfold slabL;positivity
theorem lowPrice_pos (j : ℕ) : 0<lowPrice j := by
  have := slabNorm_pos (slabN j)
  have := slabU_pos j
  have := slabL_pos j
  have : 0<(d:ℝ) := by norm_num [d]
  unfold lowPrice
  positivity
theorem weightedPrice_pos (j : ℕ) : 0<weightedPrice j := by
  have := slabNorm_pos (slabN j)
  have := slabU_pos j
  have := slabL_pos j
  have : 0<(d:ℝ) := by norm_num [d]
  unfold weightedPrice
  positivity
theorem slab_point (j : ℕ) (hj : j<52) {ε : ℝ} (he : 0<ε) :
    ∃ η>0, ∀ x y z : ℝ, 0<x → 0<y → 0<z →
      (d:ℝ)≤x → x≤2*(d:ℝ) → (slabU j:ℝ)≤y → y≤2*(slabU j:ℝ) →
      |x+y+z-1|≤η →
      1≤((1+ε)*lowPrice j)*slabG j x y z ∧
      x*y*z≤((1+ε)*weightedPrice j)*slabG j x y z := by
  obtain ⟨η,hη,hpow⟩ := slab_approx_lower j hj he
  refine ⟨η,hη,?_⟩
  intro x y z hx hy hz hd hdx hu huy hsum
  have hz' : 1-(slabW j:ℝ)-η≤z := by rw [slabW_real];linarith only [(abs_le.mp hsum).1,hdx,huy]
  obtain ⟨hP,hP'⟩ := hpow z hz.le hz'
  have hden := slabNorm_pos (slabN j)
  have hL := slabL_pos j
  have hU := slabU_pos j
  have hD : 0<(d:ℝ) := by norm_num [d]
  change slabL j/(1+ε)≤z^(slabN j) at hP
  change slabL j/(1+ε)≤z^(slabN j-1) at hP'
  have he' : 0<1+ε := by linarith
  have hxy : (d:ℝ)*(slabU j:ℝ)≤x*y := mul_le_mul hd hu hU.le hx.le
  have hxy0 : 0≤(d:ℝ)*(slabU j:ℝ) := by positivity
  have hxy2 := pow_le_pow_left₀ hxy0 hxy 2
  have hlow : slabNormLocal (slabN j)*(d:ℝ)^2*(slabU j:ℝ)^2*(slabL j/(1+ε))≤slabG j x y z := by
    unfold slabG
    have hh : (d:ℝ)^2*(slabU j:ℝ)^2≤x^2*y^2 := by simpa only [mul_pow] using hxy2
    have hh2 := mul_le_mul (mul_le_mul_of_nonneg_left hh hden.le) hP (by positivity) (by positivity)
    convert hh2 using 1 <;> ring
  have hfacL : (1+ε)*lowPrice j*(slabNormLocal (slabN j)*(d:ℝ)^2*(slabU j:ℝ)^2*(slabL j/(1+ε)))=1 := by
    unfold lowPrice
    field_simp [he'.ne',hden.ne',hD.ne',hU.ne',hL.ne']
  refine ⟨?_,?_⟩
  · calc
      1 = _ := hfacL.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (mul_nonneg he'.le (lowPrice_pos j).le)
  · have hn : 1≤slabN j := by have := (slabCells j hj).2.2.1;omega
    have hzpow : z^(slabN j)=z^(slabN j-1)*z := by rw [←pow_succ,Nat.sub_add_cancel hn]
    have hmul : slabNormLocal (slabN j)*(d:ℝ)*(slabU j:ℝ)*(slabL j/(1+ε))*(x*y*z)≤slabG j x y z := by
      unfold slabG
      rw [hzpow]
      have hh := mul_le_mul hxy hP' (by positivity) (by positivity)
      have he := mul_le_mul_of_nonneg_left hh hden.le
      have he2 := mul_le_mul_of_nonneg_right he (by positivity : 0≤x*y*z)
      convert he2 using 1 <;> ring
    have hfac : ((1+ε)*weightedPrice j)*(slabNormLocal (slabN j)*(d:ℝ)*(slabU j:ℝ)*(slabL j/(1+ε))*(x*y*z))=x*y*z := by
      unfold weightedPrice
      field_simp [he'.ne',hden.ne',hD.ne',hU.ne',hL.ne']
      ring
    calc
      x*y*z = _ := hfac.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul (mul_nonneg he'.le (weightedPrice_pos j).le)

def cutP : ℝ := (d:ℝ)*(1/64)*(1-2*(d:ℝ)-1/64)
def regLowPrice : ℝ := 1/cutP^2
def regWeightedPrice : ℝ := 1/cutP
theorem cutP_pos : 0<cutP := by norm_num [cutP,d]

theorem regular_point {ε : ℝ} (he : 0<ε) :
    ∃ η>0, ∀ x y z : ℝ, 0<x → (d:ℝ)≤x → x≤2*(d:ℝ) →
      1/64≤y → 1/64≤z → |x+y+z-1|≤η →
      1≤(1+ε)^2*regLowPrice*(x*y*z)^2 ∧
      x*y*z≤(1+ε)*regWeightedPrice*(x*y*z)^2 := by
  let η : ℝ := ε/(1+ε)*(1-2*(d:ℝ)-1/64)
  have hW : 0<1-2*(d:ℝ)-1/64 := by norm_num [d]
  have hη : 0<η := mul_pos (div_pos he (by linarith)) hW
  refine ⟨η,hη,?_⟩
  intro x y z hx hd hdx hy hz hsum
  have hp := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz)
  have hs : (1/64:ℝ)*(1-2*(d:ℝ)-η-1/64)≤y*z := by nlinarith only [hp,(abs_le.mp hsum).1,hdx]
  have hh : 1-2*(d:ℝ)-η-1/64=(1-2*(d:ℝ)-1/64)/(1+ε) := by
    unfold η;field_simp;ring
  rw [hh] at hs
  have hD : 0<(d:ℝ) := by norm_num [d]
  have hprod : cutP/(1+ε)≤x*y*z := by
    have h := mul_le_mul hd hs (by positivity) hx.le
    unfold cutP
    convert h using 1 <;> ring
  have hprod0 : 0≤cutP/(1+ε) := div_nonneg cutP_pos.le (by linarith)
  have hp2 := pow_le_pow_left₀ hprod0 hprod 2
  have he' : 0<1+ε := by linarith
  have hc := cutP_pos
  refine ⟨?_,?_⟩
  · have hfac : (1+ε)^2*regLowPrice*(cutP/(1+ε))^2=1 := by unfold regLowPrice;field_simp [he'.ne',hc.ne']
    have hcoef : 0≤(1+ε)^2*regLowPrice := by unfold regLowPrice;positivity
    calc
      1 = _ := hfac.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hp2 hcoef
  · have hprodpos : 0≤x*y*z := by positivity
    have h := mul_le_mul_of_nonneg_right hprod hprodpos
    have hfac : (1+ε)*regWeightedPrice*(cutP/(1+ε)*(x*y*z))=x*y*z := by unfold regWeightedPrice;field_simp [he'.ne',hc.ne'];ring
    calc
      x*y*z = _ := hfac.symm
      _ ≤ (1+ε)*regWeightedPrice*((x*y*z)*(x*y*z)) := mul_le_mul_of_nonneg_left h (by unfold regWeightedPrice;positivity)
      _ = _ := by ring


theorem eventually_approx_cap {ι : Type*} {u : Filter ι} {F G : ι→ℝ}
    {g : ℝ} (hg : Tendsto G u (𝓝 g)) (c : ℝ) (k : ℕ)
    (h : ∀ ε>0, ∀ᶠ i in u, F i≤(1+ε)^k*c*G i)
    {cap : ℝ} (hc : c*g≤cap) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ i in u, F i≤cap+ε := by
  have hcont : Continuous (fun γ:ℝ => (1+γ)^k*c*g) := by fun_prop
  have hzero : (fun γ:ℝ => (1+γ)^k*c*g) 0 < cap+ε := by simp;linarith
  have hnear : ∀ᶠ γ : ℝ in 𝓝 0, (1+γ)^k*c*g<cap+ε :=
    hcont.continuousAt.eventually (gt_mem_nhds hzero)
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let γ := η/2
  have hγ : 0<γ := by unfold γ;positivity
  have hγ' : γ<η := by unfold γ;linarith
  have hlt : (1+γ)^k*c*g<cap+ε := hball (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hγ];exact hγ')
  have ht := (tendsto_const_nhds.mul hg : Tendsto (fun i => ((1+γ)^k*c)*G i) u (𝓝 (((1+γ)^k*c)*g)))
  filter_upwards [h γ hγ,ht.eventually (gt_mem_nhds hlt)] with i hi ht'
  exact hi.trans ht'.le


theorem slabLow_strict : lowSum<LUpper := by
  have h := sum_le_sum (s:=range 52) (fun j hj=>(slabCells j (mem_range.mp hj)).2.2.2.2.2.2.2.1)
  rw [←sum_div,←Nat.cast_sum,←sumNat_eq] at h
  have hnum : ((sumNat 52 slabLR:ℕ):ℚ)/10^24+42454/10^24<LUpper := by decide +kernel
  exact (add_le_add h regLow_upper).trans_lt hnum
theorem slabWeighted_strict : weightedSum<JUpper := by
  have h := sum_le_sum (s:=range 52) (fun j hj=>(slabCells j (mem_range.mp hj)).2.2.2.2.2.2.2.2)
  rw [←sum_div,←Nat.cast_sum,←sumNat_eq] at h
  have hnum : ((sumNat 52 slabJR:ℕ):ℚ)/10^40+11877472/10^40<JUpper := by decide +kernel
  exact (add_le_add h regWeighted_upper).trans_lt hnum


#print axioms slab_point
#print axioms regular_point
#print axioms eventually_approx_cap
#print axioms slabLow_strict
#print axioms slabWeighted_strict
end EHReflect.Resolution.K91
