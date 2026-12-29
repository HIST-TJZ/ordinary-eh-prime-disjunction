import EHReflect.K91MixedSharedBase

/- replay source K91LocalAggregate -/

/- source K91ShiftedTail -/
noncomputable section
namespace EHReflect.K91Mixed
open NormedSpace MeasureTheory Set
open scoped Topology
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 300000
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem exp_tail_shift91 (U P Q : A) (j : ℕ) (s c : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (h : ∀ n : ℕ, ‖P*U^n*Q‖ ≤ (n:ℝ)*c) :
    ‖P*U^j*NormedSpace.exp ℝ (s • (U-1))*Q‖ ≤ (s+j)*c := by
  have he : s • (U-1)=s • U+algebraMap ℝ A (-s) := by
    rw [Algebra.algebraMap_eq_smul_one,neg_smul,smul_sub,sub_eq_add_neg]
  rw [he,NormedSpace.exp_add_of_commute (Algebra.commute_algebraMap_right _ _),exp_algebraMap_real]
  rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,mul_smul_comm,smul_mul_assoc,norm_smul,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) (s • U)
  have hs' := (hsum.mul_left (P*U^j)).mul_right Q
  rw [←hs'.tsum_eq]
  have hnorm : ∀ n : ℕ, ‖P*U^j*((n.factorial:ℝ)⁻¹ • (s • U)^n)*Q‖ ≤
      ((n:ℝ)+j)*((n.factorial:ℝ)⁻¹*s^n)*c := by
    intro n
    rw [smul_pow,smul_smul,mul_smul_comm,smul_mul_assoc,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have h' : ‖P*U^j*U^n*Q‖≤((n:ℝ)+j)*c := by
      rw [mul_assoc P,←pow_add]
      simpa [Nat.cast_add,add_comm] using h (j+n)
    exact (mul_le_mul_of_nonneg_left h' (show 0≤(n.factorial:ℝ)⁻¹*s^n by positivity)).trans_eq (by ring)
  have hscalar := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) s
  rw [←Real.exp_eq_exp_ℝ] at hscalar
  have hsum' : HasSum (fun n : ℕ=>((n:ℝ)+j)*((n.factorial:ℝ)⁻¹*s^n)*c)
      ((s*Real.exp s+(j:ℝ)*Real.exp s)*c) := by
    convert ((poisson_weight_sum91 s).add (hscalar.mul_left (j:ℝ))).mul_right c using 1
    funext n
    simp only [smul_eq_mul]
    ring
  have hsn : Summable (fun n : ℕ=>‖P*U^j*((n.factorial:ℝ)⁻¹ • (s • U)^n)*Q‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hnorm hsum'.summable
  refine (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsn).trans
    (Summable.tsum_le_tsum hnorm hsn hsum'.summable)) (Real.exp_nonneg _)).trans_eq ?_
  rw [hsum'.tsum_eq]
  calc
    _ = (s+j)*c*(Real.exp s*Real.exp (-s)) := by ring
    _ = _ := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

theorem kernel_tail_shift91 (U P Q : A) (j : ℕ) (hU : ‖U‖≤1) {t c : ℝ}
    (ht : 0≤t) (hc : 0≤c) {k : ℝ→ℝ}
    (hk : IntegrableOn k (Ioi 0)) (hks : IntegrableOn (fun s=>s*|k s|) (Ioi 0))
    (h : ∀ n : ℕ, ‖P*U^n*Q‖≤(n:ℝ)*c) :
    ‖P*U^j*kernelOp U t k*Q‖≤
      c*(t*(∫ s in Ioi 0,s*|k s|)+(j:ℝ)*(∫ s in Ioi 0,|k s|)) := by
  let F := fun s : ℝ=>k s • NormedSpace.exp ℝ (s • (t • (U-1)))
  have hF : IntegrableOn F (Ioi 0) := kernelOp_integrable U hU ht hk
  have hL : IntegrableOn (fun s=>P*U^j*F s) (Ioi 0) := hF.const_mul _
  have hR : IntegrableOn (fun s=>P*U^j*F s*Q) (Ioi 0) := hL.mul_const _
  have he : P*U^j*kernelOp U t k*Q=∫ s in Ioi 0,P*U^j*F s*Q := by
    unfold kernelOp
    rw [←integral_const_mul_of_integrable hF,←integral_mul_const_of_integrable hL]
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul,←integral_const_mul,←integral_add (hks.const_mul t) (hk.abs.const_mul (j:ℝ)),←integral_const_mul]
  apply integral_mono_ae hR.norm (((hks.const_mul t).add (hk.abs.const_mul (j:ℝ))).const_mul c)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change ‖P*U^j*(k s • NormedSpace.exp ℝ (s • (t • (U-1))))*Q‖≤_
  rw [mul_smul_comm,smul_mul_assoc,norm_smul,Real.norm_eq_abs,smul_smul]
  exact (mul_le_mul_of_nonneg_left (exp_tail_shift91 U P Q j (s*t) c (mul_nonneg hs.le ht) hc h)
    (abs_nonneg _)).trans_eq (by simp only [Pi.add_apply];ring)

#print axioms exp_tail_shift91
#print axioms kernel_tail_shift91
end EHReflect.K91Mixed

/- source K91LeakAbstract -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter
open scoped ENNReal
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 300000

def RankLeak91 (b : ℕ) (A : End91 (MarkLp b)) (a e : ℝ) : Prop :=
    ‖A‖≤a ∧ ∀ r g : ℕ, 0<g → ‖rankP91 b r*A*rankQ91 b (r+g)‖≤e/(2:ℝ)^g

theorem rankPQ_disjoint91 (b r g : ℕ) : rankP91 b r*rankQ91 b (r+g)=0 := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [ContinuousLinearMap.zero_apply]
  apply Lp.ext
  change projectCLM91 (rankLow91 b r) (rankLow_meas91 b r)
    (projectCLM91 (rankLow91 b (r+g))ᶜ (rankLow_meas91 b (r+g)).compl f)=ᵐ[markMeasure91 b] ((0:MarkLp b):State→ℝ)
  filter_upwards [projectCLM_ae91 (rankLow91 b r) (rankLow_meas91 b r)
    (projectCLM91 (rankLow91 b (r+g))ᶜ (rankLow_meas91 b (r+g)).compl f),
    projectCLM_ae91 (rankLow91 b (r+g))ᶜ (rankLow_meas91 b (r+g)).compl f,
    Lp.coeFn_zero (E:=ℝ) (p:=∞) (μ:=markMeasure91 b)] with st hP hQ h0
  rw [hP,h0]
  by_cases hs : st∈rankLow91 b r
  · have hs' : rank91 b st.2<r := hs
    have hmem : st ∉ (rankLow91 b (r+g))ᶜ := by
      intro hh
      have ha : ¬ rank91 b st.2<r+g := hh
      omega
    rw [Set.indicator_of_mem hs,hQ,Set.indicator_of_not_mem hmem]
    rfl
  · rw [Set.indicator_of_not_mem hs]
    rfl

theorem rankLeak_id91 (b : ℕ) : RankLeak91 b 1 1 0 := by
  constructor
  · exact le_of_eq norm_one
  · intro r g hg
    simp [rankPQ_disjoint91]

theorem RankLeak91.weaken {b : ℕ} {A : End91 (MarkLp b)} {a e a' e' : ℝ}
    (h : RankLeak91 b A a e) (ha : a≤a') (he : e≤e') : RankLeak91 b A a' e' :=
  ⟨h.1.trans ha,fun r g hg=>(h.2 r g hg).trans (div_le_div_of_nonneg_right he (by positivity))⟩

theorem RankLeak91.add {b : ℕ} {A B : End91 (MarkLp b)} {a e c d : ℝ}
    (hA : RankLeak91 b A a e) (hB : RankLeak91 b B c d) :
    RankLeak91 b (A+B) (a+c) (e+d) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hA.1 hB.1),?_⟩
  intro r g hg
  rw [mul_add,add_mul]
  exact ((norm_add_le _ _).trans (add_le_add (hA.2 r g hg) (hB.2 r g hg))).trans_eq (by ring)

theorem RankLeak91.neg {b : ℕ} {A : End91 (MarkLp b)} {a e : ℝ}
    (hA : RankLeak91 b A a e) : RankLeak91 b (-A) a e := by
  refine ⟨by simpa using hA.1,?_⟩
  intro r g hg
  rw [mul_neg,neg_mul,norm_neg]
  exact hA.2 r g hg

theorem RankLeak91.sub {b : ℕ} {A B : End91 (MarkLp b)} {a e c d : ℝ}
    (hA : RankLeak91 b A a e) (hB : RankLeak91 b B c d) :
    RankLeak91 b (A-B) (a+c) (e+d) := by
  simpa [sub_eq_add_neg] using hA.add hB.neg

theorem norm_markCLM_smul_le91 {b : ℕ} (A : End91 (MarkLp b)) (t : ℝ) :
    ‖t • A‖ ≤ |t| * ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [ContinuousLinearMap.smul_apply]
  calc
    _ = ‖t‖*‖A x‖ := norm_smul _ _
    _ ≤ |t| * ‖A‖*‖x‖ := by
      rw [Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg _)).trans_eq (by ring)

theorem RankLeak91.smul {b : ℕ} {A : End91 (MarkLp b)} {a e : ℝ}
    (hA : RankLeak91 b A a e) (t : ℝ) : RankLeak91 b (t • A) (|t| * a) (|t| * e) := by
  refine ⟨(norm_markCLM_smul_le91 A t).trans (mul_le_mul_of_nonneg_left hA.1 (abs_nonneg _)),?_⟩
  intro r g hg
  rw [mul_smul_comm,smul_mul_assoc]
  exact ((norm_markCLM_smul_le91 _ t).trans (mul_le_mul_of_nonneg_left (hA.2 r g hg) (abs_nonneg _))).trans_eq (by ring)

theorem rankLeak_apply91 {b : ℕ} {T : End91 (MarkLp b)} {a e δ Δ : ℝ}
    (hδ : 0≤δ) (hΔ : 0≤Δ) (r g : ℕ) (hT : ‖T‖≤a)
    (hcross : ‖rankP91 b r*T*rankQ91 b (r+g)‖≤e)
    (z : MarkLp b) (hlo : ‖rankP91 b (r+g) z‖≤δ) (hhi : ‖z‖≤Δ) :
    ‖rankP91 b r (T z)‖≤a*δ+e*Δ := by
  have hsplit : z=rankP91 b (r+g) z+rankQ91 b (r+g) z := by
    rw [←ContinuousLinearMap.add_apply,rankPQ_split91]
    rfl
  have hnorm : ‖rankP91 b r*(T:End91 (MarkLp b))‖≤a :=
    (norm_mul_le _ _).trans ((mul_le_mul (rankP_norm91 b r) hT (norm_nonneg _) zero_le_one).trans_eq (one_mul a))
  have h1 : ‖rankP91 b r (T (rankP91 b (r+g) z))‖≤a*δ :=
    (ContinuousLinearMap.le_opNorm (rankP91 b r*T) _).trans
      (mul_le_mul hnorm hlo (norm_nonneg _) ((norm_nonneg _).trans hnorm))
  have h2 : ‖rankP91 b r (T (rankQ91 b (r+g) z))‖≤e*Δ :=
    (ContinuousLinearMap.le_opNorm (rankP91 b r*T*rankQ91 b (r+g)) _).trans
      (mul_le_mul hcross hhi (norm_nonneg _) ((norm_nonneg _).trans hcross))
  conv_lhs => rw [hsplit]
  simp only [map_add]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem rankLeak_product3_91 {b : ℕ} {X Y Z : End91 (MarkLp b)}
    {a c d ex ey ez : ℝ} (hX : RankLeak91 b X a ex) (hY : RankLeak91 b Y c ey)
    (hZ : RankLeak91 b Z d ez) (r g : ℕ) (hg : 0<g) :
    ‖rankP91 b r*X*Y*Z*rankQ91 b (r+3*g)‖≤(a*c*ez+a*ey*d+ex*c*d)/(2:ℝ)^g := by
  have hA : ‖rankP91 b r*X‖≤a := (norm_mul_le _ _).trans
    ((mul_le_mul (rankP_norm91 b r) hX.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul a))
  have hC : ‖Z*rankQ91 b (r+3*g)‖≤d := (norm_mul_le _ _).trans
    ((mul_le_mul hZ.1 (rankQ_norm91 b (r+3*g)) (norm_nonneg _) ((norm_nonneg _).trans hZ.1)).trans_eq (mul_one d))
  have hxy := hY.2 (r+g) g hg
  have hxz := hZ.2 (r+2*g) g hg
  rw [show r+g+g=r+2*g by omega] at hxy
  rw [show r+2*g+g=r+3*g by omega] at hxz
  have h := local_product3_91 (rankP91 b r) (rankP91 b (r+g)) (rankQ91 b (r+g))
    (rankP91 b (r+2*g)) (rankQ91 b (r+2*g)) (rankQ91 b (r+3*g)) X Y Z
    (rankPQ_split91 b (r+g)) (rankPQ_split91 b (r+2*g)) hA hY.1 hC
    (rankP_norm91 b (r+g)) (rankP_norm91 b (r+2*g)) (hX.2 r g hg) hxy hxz
  exact h.trans_eq (by ring)

#print axioms rankLeak_apply91
#print axioms rankLeak_product3_91
end EHReflect.K91Mixed

/- source K91LeakResolvent -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 400000

theorem gamma_abs_int91 (n : ℕ) :
    (∫ s in Ioi 0, |gammaKernel91 n s|)=1 := by
  refine (setIntegral_congr_fun measurableSet_Ioi (fun s hs=>abs_of_nonneg (gammaKernel_nonneg91 n hs.le))).trans (gammaKernel_int91 n)

theorem gamma_weighted91 (n : ℕ) :
    IntegrableOn (fun s=>s*|gammaKernel91 n s|) (Ioi 0) ∧
    (∫ s in Ioi 0,s*|gammaKernel91 n s|)=(n:ℝ)+1 := by
  have h : (fun s:ℝ=>s*gammaKernel91 n s)=((n:ℝ)+1) • gammaKernel91 (n+1) := by
    funext s
    simp [gammaKernel91,gammaMon,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    field_simp
    ring
  have hI : IntegrableOn (fun s=>s*gammaKernel91 n s) (Ioi 0) := by
    rw [h]; exact (gammaKernel_integrable91 (n+1)).smul _
  have he : (fun s=>s*|gammaKernel91 n s|)=ᵐ[volume.restrict (Ioi 0)] (fun s=>s*gammaKernel91 n s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [abs_of_nonneg (gammaKernel_nonneg91 n hs.le)]
  refine ⟨hI.congr he.symm,?_⟩
  rw [integral_congr_ae he,h]
  change (∫ s in Ioi 0,((n:ℝ)+1)*gammaKernel91 (n+1) s) = _
  rw [integral_const_mul,gammaKernel_int91,mul_one]

theorem markedR_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0≤t) (n : ℕ) :
    RankLeak91 b ((R91 (markUCLM91 b i hi) t)^(n+1)) 1 ((n+1:ℕ)*t) := by
  rw [←R91_pow_kernel _ (markUCLM_norm91 b i hi) ht n]
  refine ⟨(kernelOp_bound _ (markUCLM_norm91 b i hi) ht (gammaKernel_integrable91 n)).trans_eq
    (gamma_abs_int91 n),?_⟩
  intro r g hg
  have hh := markedKernelTail91 b i hi r g hg ht (gammaKernel_integrable91 n) (gamma_weighted91 n).1
  rw [(gamma_weighted91 n).2] at hh
  exact hh.trans_eq (by push_cast;ring)

theorem markedR_shift_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0≤t) (n j : ℕ) :
    RankLeak91 b ((markUCLM91 b i hi)^j*(R91 (markUCLM91 b i hi) t)^(n+1)) 1 ((n+1:ℕ)*t+j) := by
  let U := markUCLM91 b i hi
  have hU : ‖U‖≤1 := markUCLM_norm91 b i hi
  have hPow : ‖U^j‖≤1 := (norm_pow_le U j).trans (pow_le_one₀ (norm_nonneg _) hU)
  refine ⟨(norm_mul_le _ _).trans ((mul_le_mul hPow (markedR_leak91 b i hi ht n).1
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)),?_⟩
  intro r g hg
  rw [←mul_assoc,←R91_pow_kernel _ hU ht n]
  have hh := kernel_tail_shift91 U (rankP91 b r) (rankQ91 b (r+g)) j hU ht
    (show 0≤(1:ℝ)/(2:ℝ)^g by positivity) (gammaKernel_integrable91 n) (gamma_weighted91 n).1
    (fun m=>by simpa [U,rankP91,rankQ91,div_eq_mul_inv,mul_assoc] using markU_pow_tail91 i hi m r g hg)
  rw [(gamma_weighted91 n).2,gamma_abs_int91] at hh
  exact hh.trans_eq (by push_cast;ring)

theorem D_R_power_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0≤t) (n : ℕ) :
    RankLeak91 b (D91 (markUCLM91 b i hi)*(R91 (markUCLM91 b i hi) t)^(n+1)) 2
      (2*(n+1:ℕ)*t+1) := by
  unfold D91
  rw [sub_mul,one_mul]
  have h1 := markedR_shift_leak91 b i hi ht n 1
  have h2 := markedR_leak91 b i hi ht n
  have h := h1.sub h2
  norm_num at h
  have he : ((n:ℝ)+1)*t+1+((n:ℝ)+1)*t=2*(n+1:ℕ)*t+1 := by push_cast;ring
  rw [he] at h
  exact h

theorem D2_R_power_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0≤t) (n : ℕ) :
    RankLeak91 b (D91 (markUCLM91 b i hi)^2*(R91 (markUCLM91 b i hi) t)^(n+1)) 4
      (4*(n+1:ℕ)*t+4) := by
  let U := markUCLM91 b i hi
  let R := R91 U t
  change RankLeak91 b ((D91 U)^2*R^(n+1)) 4 _
  unfold D91
  rw [show (U-1)^2*R^(n+1)=U^2*R^(n+1)-(2:ℝ) • (U*R^(n+1))+R^(n+1) by simp [two_smul];noncomm_ring]
  have h1 := markedR_shift_leak91 b i hi ht n 2
  have h2 := (markedR_shift_leak91 b i hi ht n 1).smul 2
  have h3 := markedR_leak91 b i hi ht n
  have h := (h1.sub h2).add h3
  norm_num at h
  have he : ((n:ℝ)+1)*t+2+2*(((n:ℝ)+1)*t+1)+((n:ℝ)+1)*t=4*(n+1:ℕ)*t+4 := by push_cast;ring
  rw [he] at h
  exact h

#print axioms D2_R_power_leak91
end EHReflect.K91Mixed

/- source K91LeakScaled -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 400000
section
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem scaledR91_one (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) :
    (t • D91 U)*R91 U t=R91 U t-1 := by
  have h := R91_inverse_left U hU ht
  change (1-t • D91 U)*R91 U t=1 at h
  rw [sub_mul,one_mul] at h
  exact eq_sub_iff_add_eq.mpr (by rw [←h];abel)

theorem scaledR91_pow (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) (n : ℕ) :
    (t • D91 U)*R91 U t^(n+1)=R91 U t^(n+1)-R91 U t^n := by
  rw [pow_succ',←mul_assoc,scaledR91_one U hU ht,sub_mul,one_mul]

theorem scaledR91_pow2 (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) (n : ℕ) :
    (t • D91 U)^2*R91 U t^(n+2)=R91 U t^(n+2)-2 • R91 U t^(n+1)+R91 U t^n := by
  rw [pow_two,mul_assoc,show n+2=(n+1)+1 by omega,scaledR91_pow U hU ht,
    mul_sub,scaledR91_pow U hU ht,scaledR91_pow U hU ht]
  abel
end

theorem markedShiftKernel_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0≤t)
    (j : ℕ) {k : ℝ→ℝ} (hk : IntegrableOn k (Ioi 0))
    (hks : IntegrableOn (fun s=>s*|k s|) (Ioi 0)) {N M : ℝ}
    (hN : (∫ s in Ioi 0, |k s|)≤N) (hM : (∫ s in Ioi 0,s*|k s|)≤M) :
    RankLeak91 b ((markUCLM91 b i hi)^j*kernelOp (markUCLM91 b i hi) t k) N (t*M+j*N) := by
  let U := markUCLM91 b i hi
  have hU : ‖U‖≤1 := markUCLM_norm91 b i hi
  have hPow : ‖U^j‖≤1 := (norm_pow_le U j).trans (pow_le_one₀ (norm_nonneg _) hU)
  have hn := (kernelOp_bound U hU ht hk).trans hN
  refine ⟨(norm_mul_le _ _).trans ((mul_le_mul hPow hn (norm_nonneg _) zero_le_one).trans_eq (one_mul N)),?_⟩
  intro r g hg
  change ‖rankP91 b r*(U^j*kernelOp U t k)*rankQ91 b (r+g)‖≤_
  rw [←mul_assoc]
  have hh := kernel_tail_shift91 U (rankP91 b r) (rankQ91 b (r+g)) j hU ht
    (show 0≤(1:ℝ)/(2:ℝ)^g by positivity) hk hks
    (fun m=>by simpa [U,rankP91,rankQ91,div_eq_mul_inv,mul_assoc] using markU_pow_tail91 i hi m r g hg)
  exact hh.trans (((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hM ht)
    (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg j))) (by positivity))).trans_eq (by ring))

theorem largeP1_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0<t) :
    RankLeak91 b (t • smooth1 (markUCLM91 b i hi) t) 7 (17*t) := by
  let U := markUCLM91 b i hi
  have hU : ‖U‖≤1 := markUCLM_norm91 b i hi
  have he : t • smooth1 U t=-(3:ℝ) • 1-kernelOp U t dp1Kernel91 := by
    unfold smooth1
    rw [←smul_mul_assoc,P1_kernel U hU ht.le]
    change (t • (U-1))*kernelOp U t p1Kernel91=_
    rw [kernelOp_ibp U hU ht.le p1Kernel_int dp1Kernel_int p1Kernel_deriv p1Kernel_lim]
    norm_num [p1Kernel91]
  refine ⟨?_,?_⟩
  · change ‖t • (D91 U*P1 U t)‖≤_
    rw [←smul_mul_assoc]
    exact scaledD_P1_norm91 U hU ht.le
  · intro r g hg
    change ‖rankP91 b r*(t • smooth1 U t)*rankQ91 b (r+g)‖≤_
    rw [he,mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,
      rankPQ_disjoint91,smul_zero,zero_sub,norm_neg]
    have h := markedKernelTail91 b i hi r g hg ht.le dp1Kernel_int weighted_dp1_91.1
    refine h.trans ?_
    have hh := mul_le_mul_of_nonneg_left weighted_dp1_91.2 (show 0≤t/(2:ℝ)^g by positivity)
    calc
      _ ≤ _ := hh
      _ = 8*t/(2:ℝ)^g := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith [ht.le]) (by positivity)

theorem largeP2_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0<t) :
    RankLeak91 b (t^2 • smooth2 (markUCLM91 b i hi) t) 17 (124*t) := by
  let U := markUCLM91 b i hi
  have hU : ‖U‖≤1 := markUCLM_norm91 b i hi
  have he : t^2 • smooth2 U t=(6:ℝ) • 1+kernelOp U t d2p2Kernel91 := by
    unfold smooth2
    rw [←smul_mul_assoc,←smul_pow,pow_two,mul_assoc,P2_kernel U hU ht.le]
    change (t • (U-1))*((t • (U-1))*kernelOp U t p2Kernel91)=_
    rw [kernelOp_ibp U hU ht.le p2Kernel_int dp2Kernel_int p2Kernel_deriv p2Kernel_lim]
    have h0 : p2Kernel91 0=0 := by norm_num [p2Kernel91]
    rw [h0,zero_smul,neg_zero,zero_sub,mul_neg,
      kernelOp_ibp U hU ht.le dp2Kernel_int d2p2Kernel_int dp2Kernel_deriv dp2Kernel_lim]
    norm_num [dp2Kernel91,sub_eq_add_neg]
    abel
  refine ⟨?_,?_⟩
  · change ‖t^2 • (D91 U^2*P2 U t)‖≤_
    rw [←smul_mul_assoc,←smul_pow]
    exact scaledD2_P2_norm91 U hU ht.le
  · intro r g hg
    change ‖rankP91 b r*(t^2 • smooth2 U t)*rankQ91 b (r+g)‖≤_
    rw [he,mul_add,add_mul,mul_smul_comm,mul_one,smul_mul_assoc,rankPQ_disjoint91,smul_zero,zero_add]
    have h := markedKernelTail91 b i hi r g hg ht.le d2p2Kernel_int weighted_d2p2_91.1
    refine h.trans ?_
    have hh := mul_le_mul_of_nonneg_left weighted_d2p2_91.2 (show 0≤t/(2:ℝ)^g by positivity)
    calc
      _ ≤ _ := hh
      _ = 54*t/(2:ℝ)^g := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith [ht.le]) (by positivity)

theorem smallP1_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0≤t) :
    RankLeak91 b (smooth1 (markUCLM91 b i hi) t) (7/2) (24*t+7) := by
  let U := markUCLM91 b i hi
  have hU := markUCLM_norm91 b i hi
  have hL1 : (∫ s in Ioi 0,|p1Kernel91 s|)≤7/4 := by simpa [p1Kernel91,abs_mul,abs_of_nonneg (Real.exp_nonneg _)] using p1_L1.2
  have hA := markedShiftKernel_leak91 b i hi ht 1 p1Kernel_int weighted_p1_91.1 hL1 weighted_p1_91.2
  have hB := markedShiftKernel_leak91 b i hi ht 0 p1Kernel_int weighted_p1_91.1 hL1 weighted_p1_91.2
  refine ⟨smooth1_small_norm91 U hU ht,?_⟩
  intro r g hg
  change ‖rankP91 b r*(smooth1 U t)*rankQ91 b (r+g)‖≤_
  unfold smooth1 D91
  rw [P1_kernel U hU ht,sub_mul,one_mul]
  have h := (hA.sub hB).2 r g hg
  norm_num at h
  exact h.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

theorem smallP2_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0≤t) :
    RankLeak91 b (smooth2 (markUCLM91 b i hi) t) 14 (192*t+68) := by
  let U := markUCLM91 b i hi
  have hU := markUCLM_norm91 b i hi
  have hL1 : (∫ s in Ioi 0,|p2Kernel91 s|)≤7/2 := by simpa [p2Kernel91,abs_mul,abs_of_nonneg (Real.exp_nonneg _)] using p2_L1.2
  have hA := markedShiftKernel_leak91 b i hi ht 2 p2Kernel_int weighted_p2_91.1 hL1 weighted_p2_91.2
  have hB := (markedShiftKernel_leak91 b i hi ht 1 p2Kernel_int weighted_p2_91.1 hL1 weighted_p2_91.2).smul 2
  have hC := markedShiftKernel_leak91 b i hi ht 0 p2Kernel_int weighted_p2_91.1 hL1 weighted_p2_91.2
  refine ⟨smooth2_small_norm91 U hU ht,?_⟩
  intro r g hg
  change ‖rankP91 b r*(smooth2 U t)*rankQ91 b (r+g)‖≤_
  unfold smooth2 D91
  rw [P2_kernel U hU ht,
    show (U-1)^2*kernelOp U t p2Kernel91=U^2*kernelOp U t p2Kernel91-(2:ℝ) • (U*kernelOp U t p2Kernel91)+
      kernelOp U t p2Kernel91 by simp [two_smul];noncomm_ring]
  have h := ((hA.sub hB).add hC).2 r g hg
  norm_num at h
  exact h.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

#print axioms scaledR91_pow2
#print axioms largeP2_leak91
#print axioms smallP2_leak91
end EHReflect.K91Mixed

/- source K91LocalContact -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 400000
section
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]
def C1small91 (U : A) (t : ℝ) := D91 U*R91 U t^3
def C2small91 (U : A) (t : ℝ) := D91 U^2*R91 U t^3+(3:ℝ) • (D91 U^2*R91 U t^4)
def C1large91 (U : A) (t : ℝ) := t • C1small91 U t
def C2large91 (U : A) (t : ℝ) := t^2 • C2small91 U t
def Q1largeCore91 (U : A) (t : ℝ) := C1large91 U t-(4:ℝ) • C1large91 U (2*t)
def Q2largeCore91 (U : A) (t : ℝ) := C2large91 U t-(2:ℝ) • C2large91 U (2*t)
def Q1smallCore91 (U : A) (t : ℝ) := C1small91 U t-(8:ℝ) • C1small91 U (2*t)
def Q2smallCore91 (U : A) (t : ℝ) := C2small91 U t-(8:ℝ) • C2small91 U (2*t)

theorem C2_factor91 (U : A) (t : ℝ) :
    C2small91 U t=(D91 U^2*R91 U t^3)*(1+(3:ℝ) • R91 U t) := by
  unfold C2small91
  rw [mul_add,mul_one,mul_smul_comm,mul_assoc,←pow_succ]

theorem C2large_norm91 (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) :
    ‖C2large91 U t‖≤4 := by
  unfold C2large91
  rw [C2_factor91,←smul_mul_assoc,←smul_mul_assoc,←smul_pow]
  exact (norm_mul_le _ _).trans ((mul_le_mul (scaledD2_R3_norm91 U hU ht) (P2_extra_norm91 U hU ht)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 4))

theorem C1large_eq91 (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) :
    C1large91 U t=R91 U t^3-R91 U t^2 := by
  unfold C1large91 C1small91
  rw [←smul_mul_assoc,scaledR91_pow U hU ht 2]

theorem C2large_eq91 (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) :
    C2large91 U t=(R91 U t^3-2 • R91 U t^2+R91 U t)+(3:ℝ) • (R91 U t^4-2 • R91 U t^3+R91 U t^2) := by
  unfold C2large91 C2small91
  rw [smul_add,smul_comm (t^2) (3:ℝ),←smul_mul_assoc,←smul_mul_assoc,←smul_pow,
    scaledR91_pow2 U hU ht 1,scaledR91_pow2 U hU ht 2]
  norm_num
end

theorem C1large_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0≤t) :
    RankLeak91 b (C1large91 (markUCLM91 b i hi) t) (11/20) (5*t) := by
  let U := markUCLM91 b i hi
  have hU := markUCLM_norm91 b i hi
  refine ⟨?_,?_⟩
  · change ‖t • (D91 U*R91 U t^3)‖≤_
    rw [←smul_mul_assoc]
    exact scaledD_R3_norm91 U hU ht
  · intro r g hg
    change ‖rankP91 b r*C1large91 U t*rankQ91 b (r+g)‖≤_
    rw [C1large_eq91 U hU ht]
    have h := (markedR_leak91 b i hi ht 2).sub (markedR_leak91 b i hi ht 1)
    have h' := h.2 r g hg
    norm_num at h'
    exact h'.trans_eq (by ring)

theorem C2large_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0≤t) :
    RankLeak91 b (C2large91 (markUCLM91 b i hi) t) 4 (44*t) := by
  let U := markUCLM91 b i hi
  have hU := markUCLM_norm91 b i hi
  refine ⟨C2large_norm91 U hU ht,?_⟩
  intro r g hg
  change ‖rankP91 b r*C2large91 U t*rankQ91 b (r+g)‖≤_
  rw [C2large_eq91 U hU ht]
  have h1 := (((markedR_leak91 b i hi ht 2).sub ((markedR_leak91 b i hi ht 1).smul 2)).add
    (markedR_leak91 b i hi ht 0))
  have h2 := (((markedR_leak91 b i hi ht 3).sub ((markedR_leak91 b i hi ht 2).smul 2)).add
    (markedR_leak91 b i hi ht 1)).smul 3
  have he := (h1.add h2).2 r g hg
  norm_num at he
  have hh := he.trans_eq (show _=44*t/(2:ℝ)^g by ring)
  simpa [smul_add,two_smul] using hh

theorem Q1largeCore_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0≤t) :
    RankLeak91 b (Q1largeCore91 (markUCLM91 b i hi) t) (11/4) (45*t) := by
  have h := (C1large_leak91 b i hi ht).sub ((C1large_leak91 b i hi (show 0≤2*t by positivity)).smul 4)
  unfold Q1largeCore91
  convert h using 1 <;> norm_num <;> ring

theorem Q2largeCore_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0≤t) :
    RankLeak91 b (Q2largeCore91 (markUCLM91 b i hi) t) 12 (220*t) := by
  have h := (C2large_leak91 b i hi ht).sub ((C2large_leak91 b i hi (show 0≤2*t by positivity)).smul 2)
  unfold Q2largeCore91
  convert h using 1 <;> norm_num <;> ring

theorem Q1smallCore_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0≤t) :
    RankLeak91 b (Q1smallCore91 (markUCLM91 b i hi) t) 18 (102*t+9) := by
  have h := (D_R_power_leak91 b i hi ht 2).sub ((D_R_power_leak91 b i hi (show 0≤2*t by positivity) 2).smul 8)
  unfold Q1smallCore91 C1small91
  convert h using 1 <;> norm_num <;> ring

theorem Q2smallCore_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0≤t) :
    RankLeak91 b (Q2smallCore91 (markUCLM91 b i hi) t) 144 (1020*t+144) := by
  have h (s : ℝ) (hs : 0≤s) := (D2_R_power_leak91 b i hi hs 2).add ((D2_R_power_leak91 b i hi hs 3).smul 3)
  have h' := (h t ht).sub ((h (2*t) (by positivity)).smul 8)
  unfold Q2smallCore91 C2small91
  convert h' using 1 <;> norm_num <;> ring

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]

theorem smooth1_small_diff_eq91 (U : End91 E) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) :
    smooth1 U t-smooth1 U (2*t)=t^3 • (Q1smallCore91 U t*D91 U^3) := by
  unfold smooth1
  rw [P1_highpass91 U hU ht,P1_highpass91 U hU (by positivity)]
  simp only [mul_add,mul_one,mul_smul_comm,←mul_assoc,Q1smallCore91,C1small91,sub_mul,smul_mul_assoc]
  module

theorem smooth2_small_diff_eq91 (U : End91 E) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) :
    smooth2 U t-smooth2 U (2*t)=t^3 • (Q2smallCore91 U t*D91 U^3) := by
  have hc (s : ℝ) : D91 U^2*((1+(3:ℝ) • R91 U s)*R91 U s^3*D91 U^3)=C2small91 U s*D91 U^3 := by
    rw [←mul_assoc]
    congr 1
    rw [show (1+(3:ℝ) • R91 U s)*R91 U s^3=R91 U s^3+(3:ℝ) • R91 U s^4 by
      rw [add_mul,one_mul,smul_mul_assoc,←pow_succ']]
    rw [mul_add,mul_smul_comm]
    rfl
  unfold smooth2
  rw [P2_highpass91 U hU ht,P2_highpass91 U hU (by positivity),mul_add,mul_add]
  simp only [mul_one,mul_smul_comm]
  rw [hc t,hc (2*t)]
  unfold Q2smallCore91
  rw [sub_mul,smul_mul_assoc,smul_sub,smul_smul,show (2*t)^3=t^3*8 by ring]
  abel
end

#print axioms Q2smallCore_leak91
#print axioms smooth2_small_diff_eq91
end EHReflect.K91Mixed

/- source K91LocalCost -/
noncomputable section
namespace EHReflect.K91Mixed
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 300000

def T91 : ℝ := (2:ℝ)^91
def E91 : ℝ := 2048*(T91+1)

theorem localCost91 :
    3*(144:ℝ)^2*E91/(2:ℝ)^131*23≤1/3 := by norm_num [E91,T91]

theorem rankLeak_product3_apply_frozen91 {b : ℕ} {X Y Z : End91 (MarkLp b)}
    {a c d ex ey ez δ : ℝ}
    (hX : RankLeak91 b X a ex) (hY : RankLeak91 b Y c ey) (hZ : RankLeak91 b Z d ez)
    (ha : a≤144) (hc : c≤144) (hd : d≤144)
    (heX : ex≤E91) (heY : ey≤E91) (heZ : ez≤E91)
    (hδ : 0≤δ) (r : ℕ) (z : MarkLp b)
    (hlo : ‖rankP91 b (r+393) z‖≤δ) (hhi : ‖z‖≤23*δ) :
    ‖rankP91 b r ((X*Y*Z) z)‖≤a*c*d*δ+δ/3 := by
  have ha0 := (norm_nonneg _).trans hX.1
  have hc0 := (norm_nonneg _).trans hY.1
  have hd0 := (norm_nonneg _).trans hZ.1
  have heX0 : 0≤ex := by
    have h := (norm_nonneg _).trans (hX.2 r 1 (by decide))
    norm_num at h
    linarith
  have heY0 : 0≤ey := by
    have h := (norm_nonneg _).trans (hY.2 r 1 (by decide))
    norm_num at h
    linarith
  have heZ0 : 0≤ez := by
    have h := (norm_nonneg _).trans (hZ.2 r 1 (by decide))
    norm_num at h
    linarith
  have hN : ‖X*Y*Z‖≤a*c*d := (norm_mul_le _ _).trans
    (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hX.1 hY.1 (norm_nonneg _) ha0))
      hZ.1 (norm_nonneg _) (mul_nonneg ha0 hc0))
  have hcross := rankLeak_product3_91 hX hY hZ r 131 (by decide)
  change ‖rankP91 b r*(X*Y*Z)*rankQ91 b (r+393)‖≤_ at hcross
  have h1 : a*c*ez≤144^2*E91 := by
    have hx := mul_le_mul ha hc hc0 (by norm_num : (0:ℝ)≤144)
    exact (mul_le_mul hx heZ heZ0 (by norm_num)).trans_eq (by ring)
  have h2 : a*ey*d≤144^2*E91 := by
    rw [show a*ey*d=(a*d)*ey by ring]
    have hx := mul_le_mul ha hd hd0 (by norm_num : (0:ℝ)≤144)
    exact (mul_le_mul hx heY heY0 (by norm_num)).trans_eq (by ring)
  have h3 : ex*c*d≤144^2*E91 := by
    rw [show ex*c*d=(c*d)*ex by ring]
    have hx := mul_le_mul hc hd hd0 (by norm_num : (0:ℝ)≤144)
    exact (mul_le_mul hx heX heX0 (by norm_num)).trans_eq (by ring)
  have hcross' : ‖rankP91 b r*(X*Y*Z)*rankQ91 b (r+393)‖≤3*(144:ℝ)^2*E91/(2:ℝ)^131 :=
    hcross.trans (div_le_div_of_nonneg_right ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)) (by positivity))
  have h := rankLeak_apply91 hδ (show 0≤23*δ by positivity) r 393 hN hcross' z hlo hhi
  refine h.trans ?_
  have hl := mul_le_mul_of_nonneg_right localCost91 hδ
  linarith only [hl,show 3*(144:ℝ)^2*E91/(2:ℝ)^131*(23*δ)=
    (3*(144:ℝ)^2*E91/(2:ℝ)^131*23)*δ by ring]

theorem rankLeak_product2_apply_frozen91 {b : ℕ} {X Y : End91 (MarkLp b)}
    {a c ex ey δ : ℝ}
    (hX : RankLeak91 b X a ex) (hY : RankLeak91 b Y c ey)
    (ha : a≤144) (hc : c≤144) (heX : ex≤E91) (heY : ey≤E91)
    (hδ : 0≤δ) (r : ℕ) (z : MarkLp b)
    (hlo : ‖rankP91 b (r+393) z‖≤δ) (hhi : ‖z‖≤23*δ) :
    ‖rankP91 b r ((X*Y) z)‖≤a*c*δ+δ/3 := by
  have h := rankLeak_product3_apply_frozen91 hX hY (rankLeak_id91 b) ha hc
    (by norm_num) heX heY (by norm_num [E91,T91] : 0≤E91) hδ r z hlo hhi
  simpa using h

#print axioms localCost91
#print axioms rankLeak_product3_apply_frozen91
end EHReflect.K91Mixed

/- replay source K91LocalStepCore -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 500000
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]

section
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]
theorem Q1core_scale91 (U : A) (t : ℝ) : Q1largeCore91 U t=t • Q1smallCore91 U t := by
  unfold Q1largeCore91 C1large91 Q1smallCore91
  rw [smul_smul,smul_sub,smul_smul,show (4:ℝ)*(2*t)=t*8 by ring]

theorem Q2core_scale91 (U : A) (t : ℝ) : Q2largeCore91 U t=t^2 • Q2smallCore91 U t := by
  unfold Q2largeCore91 C2large91 Q2smallCore91
  rw [smul_smul,smul_sub,smul_smul,show (2:ℝ)*(2*t)^2=t^2*8 by ring]
end

theorem smooth1_large_diff_eq91 (U : End91 E) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) :
    smooth1 U t-smooth1 U (2*t)=t^2 • (Q1largeCore91 U t*D91 U^3) := by
  rw [smooth1_small_diff_eq91 U hU ht,Q1core_scale91,smul_mul_assoc,smul_smul,
    show t^2*t=t^3 by ring]

theorem smooth2_large_diff_eq91 (U : End91 E) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) :
    smooth2 U t-smooth2 U (2*t)=t • (Q2largeCore91 U t*D91 U^3) := by
  rw [smooth2_small_diff_eq91 U hU ht,Q2core_scale91,smul_mul_assoc,smul_smul,
    show t*t^2=t^3 by ring]

theorem mul_scaled3_91 (B C Q D : End91 E) (t : ℝ) :
    B*C*(t^2 • (Q*D))=((t • B)*(t • C)*Q)*D := by
  simp only [mul_smul_comm,smul_mul_assoc,smul_smul,mul_assoc,pow_two]

theorem mul_scaled2_91 (B Q D : End91 E) (t : ℝ) :
    B*(t • (Q*D))=((t • B)*Q)*D := by
  simp only [mul_smul_comm,smul_mul_assoc,mul_assoc]
end

theorem largeP1_at2_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0<t) :
    RankLeak91 b (t • smooth1 (markUCLM91 b i hi) (2*t)) 7 (17*t) := by
  have h := (largeP1_leak91 b i hi (show 0<2*t by positivity)).smul (1/2)
  have hh : (1/2:ℝ) • ((2*t) • smooth1 (markUCLM91 b i hi) (2*t))=
      t • smooth1 (markUCLM91 b i hi) (2*t) := by rw [smul_smul]; congr 1;ring
  rw [hh,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at h
  apply h.weaken (by norm_num) ?_
  norm_num
  ring_nf
  linarith

theorem largeP2_at2_leak91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) {t : ℝ} (ht : 0<t) :
    RankLeak91 b (t^2 • smooth2 (markUCLM91 b i hi) (2*t)) 17 (124*t) := by
  have h := (largeP2_leak91 b i hi (show 0<2*t by positivity)).smul (1/4)
  have hh : (1/4:ℝ) • ((2*t)^2 • smooth2 (markUCLM91 b i hi) (2*t))=
      t^2 • smooth2 (markUCLM91 b i hi) (2*t) := by rw [smul_smul]; congr 1;ring
  rw [hh,abs_of_pos (by norm_num : (0:ℝ)<1/4)] at h
  apply h.weaken (by norm_num) ?_
  norm_num
  linarith

#print axioms smooth1_large_diff_eq91
#print axioms smooth2_large_diff_eq91
#print axioms largeP1_at2_leak91
#print axioms largeP2_at2_leak91
end EHReflect.K91Mixed

/- replay source K91LocalStepApply -/
noncomputable section
namespace EHReflect.K91Mixed
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem project_step3_apply91 (P A B C A' B' C' Q R S X Y Z : End91 E)
    (f : E) {a b c : ℝ}
    (hEq : A*B*C-A'*B'*C'=Q*X+R*Y+S*Z)
    (h1 : ‖P (Q (X f))‖≤a) (h2 : ‖P (R (Y f))‖≤b) (h3 : ‖P (S (Z f))‖≤c) :
    ‖P ((A*B*C) f-(A'*B'*C') f)‖≤a+b+c := by
  have he := congrArg (fun T : End91 E=>T f) hEq
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply] at he
  simp only [ContinuousLinearMap.mul_apply]
  rw [he,map_add,map_add]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add h1 h2) h3)

theorem project_step3_scaled_apply91 (P A B C A' B' C' Q R S X Y Z : End91 E)
    (f : E) {a b c ell : ℝ} (hell : 0≤ell)
    (hEq : A*B*C-A'*B'*C'=ell • (Q*X+R*Y+S*Z))
    (h1 : ‖P (Q (X f))‖≤a) (h2 : ‖P (R (Y f))‖≤b) (h3 : ‖P (S (Z f))‖≤c) :
    ‖P ((A*B*C) f-(A'*B'*C') f)‖≤ell*(a+b+c) := by
  have he := congrArg (fun T : End91 E=>T f) hEq
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply] at he
  simp only [ContinuousLinearMap.mul_apply]
  rw [he,map_smul,map_add,map_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg hell]
  exact mul_le_mul_of_nonneg_left
    (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add h1 h2) h3)) hell

theorem project_step2_apply91 (P A B A' B' Q R X Y : End91 E)
    (f : E) {a b : ℝ}
    (hEq : A*B-A'*B'=Q*X+R*Y)
    (h1 : ‖P (Q (X f))‖≤a) (h2 : ‖P (R (Y f))‖≤b) :
    ‖P ((A*B) f-(A'*B') f)‖≤a+b := by
  have he := congrArg (fun T : End91 E=>T f) hEq
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply] at he
  simp only [ContinuousLinearMap.mul_apply]
  rw [he,map_add]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem project_step2_scaled_apply91 (P A B A' B' Q R X Y : End91 E)
    (f : E) {a b ell : ℝ} (hell : 0≤ell)
    (hEq : A*B-A'*B'=ell • (Q*X+R*Y))
    (h1 : ‖P (Q (X f))‖≤a) (h2 : ‖P (R (Y f))‖≤b) :
    ‖P ((A*B) f-(A'*B') f)‖≤ell*(a+b) := by
  have he := congrArg (fun T : End91 E=>T f) hEq
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply] at he
  simp only [ContinuousLinearMap.mul_apply]
  rw [he,map_smul,map_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg hell]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) hell

#print axioms project_step3_apply91
#print axioms project_step3_scaled_apply91
#print axioms project_step2_apply91
#print axioms project_step2_scaled_apply91
end EHReflect.K91Mixed

/- replay source K91LocalStepIdentity -/
noncomputable section
namespace EHReflect.K91Mixed
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]

theorem step3_large_identity91 (A B C A' B' C' Q R S X Y Z : End91 E) (t : ℝ)
    (h : A*B*C-A'*B'*C'=B*C*(A-A')+A'*C*(B-B')+A'*B'*(C-C'))
    (hA : A-A'=t^2 • (Q*X)) (hB : B-B'=t^2 • (R*Y)) (hC : C-C'=t^2 • (S*Z)) :
    A*B*C-A'*B'*C'=((t • B)*(t • C)*Q)*X+((t • A')*(t • C)*R)*Y+((t • A')*(t • B')*S)*Z := by
  rw [h,hA,hB,hC,mul_scaled3_91,mul_scaled3_91,mul_scaled3_91]

theorem step3_small_identity91 (A B C A' B' C' Q R S X Y Z : End91 E) (t : ℝ)
    (h : A*B*C-A'*B'*C'=B*C*(A-A')+A'*C*(B-B')+A'*B'*(C-C'))
    (hA : A-A'=t^3 • (Q*X)) (hB : B-B'=t^3 • (R*Y)) (hC : C-C'=t^3 • (S*Z)) :
    A*B*C-A'*B'*C'=t^3 • (B*C*Q*X+A'*C*R*Y+A'*B'*S*Z) := by
  rw [h,hA,hB,hC]
  simp only [mul_smul_comm,←mul_assoc,←smul_add]

theorem mixed_product2_identity91 (A B A' B' : End91 E)
    (hAB : Commute A B) (hA'B : Commute A' B) :
    A*B-A'*B'=B*(A-A')+A'*(B-B') := by
  simp only [mul_sub]
  rw [hAB.symm.eq,hA'B.symm.eq]
  abel

theorem step2_large_identity91 (A B A' B' Q R X Y : End91 E) (t : ℝ)
    (h : A*B-A'*B'=B*(A-A')+A'*(B-B'))
    (hA : A-A'=t • (Q*X)) (hB : B-B'=t^2 • (R*Y)) :
    A*B-A'*B'=((t • B)*Q)*X+((t^2 • A')*R)*Y := by
  rw [h,hA,hB,mul_scaled2_91,mul_scaled2_91]

theorem step2_small_identity91 (A B A' B' Q R X Y : End91 E) (t : ℝ)
    (h : A*B-A'*B'=B*(A-A')+A'*(B-B'))
    (hA : A-A'=t^3 • (Q*X)) (hB : B-B'=t^3 • (R*Y)) :
    A*B-A'*B'=t^3 • (B*Q*X+A'*R*Y) := by
  rw [h,hA,hB]
  simp only [mul_smul_comm,←mul_assoc,←smul_add]

#print axioms step3_large_identity91
#print axioms step3_small_identity91
#print axioms step2_large_identity91
#print axioms step2_small_identity91
end EHReflect.K91Mixed

/- replay source K91LocalStepLargeThree -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 30000
set_option maxHeartbeats 80000
theorem mixed3_step_local_large91 {b : ℕ} (i j k : Fin 3) (hi : i.val≤b) (hj : j.val≤b) (hk : k.val≤b)
    (hij : i<j) (hik : i<k) (hjk : j<k)
    {t : ℝ} (ht : 0<t) (htT : t≤T91) {δ : ℝ} (hδ : 0≤δ) (r : ℕ) (f : MarkLp b)
    (hilo : ‖rankP91 b (r+393) ((D91 (markUCLM91 b i hi)^3) f)‖≤δ)
    (hjlo : ‖rankP91 b (r+393) ((D91 (markUCLM91 b j hj)^3) f)‖≤δ)
    (hklo : ‖rankP91 b (r+393) ((D91 (markUCLM91 b k hk)^3) f)‖≤δ)
    (hihi : ‖(D91 (markUCLM91 b i hi)^3) f‖≤23*δ)
    (hjhi : ‖(D91 (markUCLM91 b j hj)^3) f‖≤23*δ)
    (hkhi : ‖(D91 (markUCLM91 b k hk)^3) f‖≤23*δ) :
    ‖rankP91 b r ((smooth1 (markUCLM91 b i hi) t*smooth1 (markUCLM91 b j hj) t*
      smooth1 (markUCLM91 b k hk) t) f-
      (smooth1 (markUCLM91 b i hi) (2*t)*smooth1 (markUCLM91 b j hj) (2*t)*
      smooth1 (markUCLM91 b k hk) (2*t)) f)‖≤(1617/4+1:ℝ)*δ := by
  let U := markUCLM91 b i hi
  let V := markUCLM91 b j hj
  let W := markUCLM91 b k hk
  have hU := markUCLM_norm91 b i hi
  have hV := markUCLM_norm91 b j hj
  have hW := markUCLM_norm91 b k hk
  have hUV := markUCLM_commute91 b i j hi hj hij
  have hUW := markUCLM_commute91 b i k hi hk hik
  have hVW := markUCLM_commute91 b j k hj hk hjk
  have ht2 : 0≤2*t := by positivity
  have hEq0 := mixed_product3_identity91 (smooth1 U t) (smooth1 V t) (smooth1 W t)
    (smooth1 U (2*t)) (smooth1 V (2*t)) (smooth1 W (2*t))
    (smooth11_commute91 U V hU hV hUV ht.le ht.le)
    (smooth11_commute91 U W hU hW hUW ht.le ht.le)
    (smooth11_commute91 U V hU hV hUV ht2 ht.le)
    (smooth11_commute91 U W hU hW hUW ht2 ht.le)
    (smooth11_commute91 V W hV hW hVW ht.le ht.le)
    (smooth11_commute91 V W hV hW hVW ht2 ht.le)
  have hEq := step3_large_identity91
    (smooth1 U t) (smooth1 V t) (smooth1 W t) (smooth1 U (2*t)) (smooth1 V (2*t)) (smooth1 W (2*t))
    (Q1largeCore91 U t) (Q1largeCore91 V t) (Q1largeCore91 W t)
    (D91 U^3) (D91 V^3) (D91 W^3) t hEq0
    (smooth1_large_diff_eq91 U hU ht.le) (smooth1_large_diff_eq91 V hV ht.le)
    (smooth1_large_diff_eq91 W hW ht.le)
  have h1 := rankLeak_product3_apply_frozen91
    (largeP1_leak91 b j hj ht) (largeP1_leak91 b k hk ht) (Q1largeCore_leak91 b i hi ht.le)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold E91; nlinarith only [htT,ht.le])
    (by unfold E91; nlinarith only [htT,ht.le])
    (by unfold E91; nlinarith only [htT,ht.le])
    hδ r ((D91 U^3) f) hilo hihi
  have h2 := rankLeak_product3_apply_frozen91
    (largeP1_at2_leak91 b i hi ht) (largeP1_leak91 b k hk ht) (Q1largeCore_leak91 b j hj ht.le)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold E91; nlinarith only [htT,ht.le])
    (by unfold E91; nlinarith only [htT,ht.le])
    (by unfold E91; nlinarith only [htT,ht.le])
    hδ r ((D91 V^3) f) hjlo hjhi
  have h3 := rankLeak_product3_apply_frozen91
    (largeP1_at2_leak91 b i hi ht) (largeP1_at2_leak91 b j hj ht) (Q1largeCore_leak91 b k hk ht.le)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold E91; nlinarith only [htT,ht.le])
    (by unfold E91; nlinarith only [htT,ht.le])
    (by unfold E91; nlinarith only [htT,ht.le])
    hδ r ((D91 W^3) f) hklo hkhi
  have hh := project_step3_apply91 (rankP91 b r)
    (smooth1 U t) (smooth1 V t) (smooth1 W t) (smooth1 U (2*t)) (smooth1 V (2*t)) (smooth1 W (2*t))
    ((t • smooth1 V t)*(t • smooth1 W t)*Q1largeCore91 U t)
    ((t • smooth1 U (2*t))*(t • smooth1 W t)*Q1largeCore91 V t)
    ((t • smooth1 U (2*t))*(t • smooth1 V (2*t))*Q1largeCore91 W t)
    (D91 U^3) (D91 V^3) (D91 W^3) f hEq h1 h2 h3
  exact hh.trans_eq (by ring)

#print axioms mixed3_step_local_large91
end EHReflect.K91Mixed

/- replay source K91SmallThree -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 30000
set_option maxHeartbeats 120000
theorem mixed3_step_local_small91 {b : ℕ} (i j k : Fin 3) (hi : i.val≤b) (hj : j.val≤b) (hk : k.val≤b)
    (hij : i<j) (hik : i<k) (hjk : j<k)
    {t : ℝ} (ht : 0<t) (htT : t≤1) {δ : ℝ} (hδ : 0≤δ) (r : ℕ) (f : MarkLp b)
    (hilo : ‖rankP91 b (r+393) ((D91 (markUCLM91 b i hi)^3) f)‖≤δ)
    (hjlo : ‖rankP91 b (r+393) ((D91 (markUCLM91 b j hj)^3) f)‖≤δ)
    (hklo : ‖rankP91 b (r+393) ((D91 (markUCLM91 b k hk)^3) f)‖≤δ)
    (hihi : ‖(D91 (markUCLM91 b i hi)^3) f‖≤23*δ)
    (hjhi : ‖(D91 (markUCLM91 b j hj)^3) f‖≤23*δ)
    (hkhi : ‖(D91 (markUCLM91 b k hk)^3) f‖≤23*δ) :
    ‖rankP91 b r ((smooth1 (markUCLM91 b i hi) t*smooth1 (markUCLM91 b j hj) t*
      smooth1 (markUCLM91 b k hk) t) f-
      (smooth1 (markUCLM91 b i hi) (2*t)*smooth1 (markUCLM91 b j hj) (2*t)*
      smooth1 (markUCLM91 b k hk) (2*t)) f)‖≤(1323/2+1:ℝ)*t^3*δ := by
  let U := markUCLM91 b i hi
  let V := markUCLM91 b j hj
  let W := markUCLM91 b k hk
  have hU := markUCLM_norm91 b i hi
  have hV := markUCLM_norm91 b j hj
  have hW := markUCLM_norm91 b k hk
  have hUV := markUCLM_commute91 b i j hi hj hij
  have hUW := markUCLM_commute91 b i k hi hk hik
  have hVW := markUCLM_commute91 b j k hj hk hjk
  have ht2 : 0≤2*t := by positivity
  have hEq0 := mixed_product3_identity91 (smooth1 U t) (smooth1 V t) (smooth1 W t)
    (smooth1 U (2*t)) (smooth1 V (2*t)) (smooth1 W (2*t))
    (smooth11_commute91 U V hU hV hUV ht.le ht.le)
    (smooth11_commute91 U W hU hW hUW ht.le ht.le)
    (smooth11_commute91 U V hU hV hUV ht2 ht.le)
    (smooth11_commute91 U W hU hW hUW ht2 ht.le)
    (smooth11_commute91 V W hV hW hVW ht.le ht.le)
    (smooth11_commute91 V W hV hW hVW ht2 ht.le)
  have hEq := step3_small_identity91
    (smooth1 U t) (smooth1 V t) (smooth1 W t) (smooth1 U (2*t)) (smooth1 V (2*t)) (smooth1 W (2*t))
    (Q1smallCore91 U t) (Q1smallCore91 V t) (Q1smallCore91 W t)
    (D91 U^3) (D91 V^3) (D91 W^3) t hEq0
    (smooth1_small_diff_eq91 U hU ht.le) (smooth1_small_diff_eq91 V hV ht.le)
    (smooth1_small_diff_eq91 W hW ht.le)
  have hT : (1:ℝ)≤T91 := by norm_num [T91]
  have h1 := rankLeak_product3_apply_frozen91
    (smallP1_leak91 b j hj ht.le) (smallP1_leak91 b k hk ht.le) (Q1smallCore_leak91 b i hi ht.le)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold E91; linarith only [hT,htT,ht.le])
    (by unfold E91; linarith only [hT,htT,ht.le])
    (by unfold E91; linarith only [hT,htT,ht.le])
    hδ r ((D91 U^3) f) hilo hihi
  have h2 := rankLeak_product3_apply_frozen91
    (smallP1_leak91 b i hi ht2) (smallP1_leak91 b k hk ht.le) (Q1smallCore_leak91 b j hj ht.le)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold E91; linarith only [hT,htT,ht.le])
    (by unfold E91; linarith only [hT,htT,ht.le])
    (by unfold E91; linarith only [hT,htT,ht.le])
    hδ r ((D91 V^3) f) hjlo hjhi
  have h3 := rankLeak_product3_apply_frozen91
    (smallP1_leak91 b i hi ht2) (smallP1_leak91 b j hj ht2) (Q1smallCore_leak91 b k hk ht.le)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold E91; linarith only [hT,htT,ht.le])
    (by unfold E91; linarith only [hT,htT,ht.le])
    (by unfold E91; linarith only [hT,htT,ht.le])
    hδ r ((D91 W^3) f) hklo hkhi
  have hh := project_step3_scaled_apply91 (rankP91 b r)
    (smooth1 U t) (smooth1 V t) (smooth1 W t) (smooth1 U (2*t)) (smooth1 V (2*t)) (smooth1 W (2*t))
    (smooth1 V t*smooth1 W t*Q1smallCore91 U t)
    (smooth1 U (2*t)*smooth1 W t*Q1smallCore91 V t)
    (smooth1 U (2*t)*smooth1 V (2*t)*Q1smallCore91 W t)
    (D91 U^3) (D91 V^3) (D91 W^3) f (show 0≤t^3 by positivity) hEq h1 h2 h3
  exact hh.trans_eq (by ring)


end EHReflect.K91Mixed

/- replay source K91LargeTwo -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 20000
set_option maxHeartbeats 120000
theorem mixed21_step_local_large91 {b : ℕ} (i j : Fin 3) (hi : i.val≤b) (hj : j.val≤b)
    (hc : Commute (markUCLM91 b i hi) (markUCLM91 b j hj))
    {t : ℝ} (ht : 0<t) (htT : t≤T91) {δ : ℝ} (hδ : 0≤δ) (r : ℕ) (f : MarkLp b)
    (hilo : ‖rankP91 b (r+393) ((D91 (markUCLM91 b i hi)^3) f)‖≤δ)
    (hjlo : ‖rankP91 b (r+393) ((D91 (markUCLM91 b j hj)^3) f)‖≤δ)
    (hihi : ‖(D91 (markUCLM91 b i hi)^3) f‖≤23*δ)
    (hjhi : ‖(D91 (markUCLM91 b j hj)^3) f‖≤23*δ) :
    ‖rankP91 b r ((smooth2 (markUCLM91 b i hi) t*smooth1 (markUCLM91 b j hj) t) f-
      (smooth2 (markUCLM91 b i hi) (2*t)*smooth1 (markUCLM91 b j hj) (2*t)) f)‖≤(523/4+1:ℝ)*δ := by
  let U := markUCLM91 b i hi
  let V := markUCLM91 b j hj
  have hU := markUCLM_norm91 b i hi
  have hV := markUCLM_norm91 b j hj
  have hUV := smooth21_commute91 U V hU hV hc ht.le ht.le
  have ht2 : 0≤2*t := by positivity
  have hUV' := smooth21_commute91 U V hU hV hc ht2 ht.le
  have hEq0 := mixed_product2_identity91 (smooth2 U t) (smooth1 V t) (smooth2 U (2*t))
    (smooth1 V (2*t)) hUV hUV' 
  have hEq := step2_large_identity91
    (smooth2 U t) (smooth1 V t) (smooth2 U (2*t)) (smooth1 V (2*t))
    (Q2largeCore91 U t) (Q1largeCore91 V t) (D91 U^3) (D91 V^3) t hEq0
    (smooth2_large_diff_eq91 U hU ht.le) (smooth1_large_diff_eq91 V hV ht.le)
  have h1 := rankLeak_product2_apply_frozen91
    (largeP1_leak91 b j hj ht) (Q2largeCore_leak91 b i hi ht.le)
    (by norm_num) (by norm_num)
    (by unfold E91; nlinarith only [htT,ht.le]) (by unfold E91; nlinarith only [htT,ht.le])
    hδ r ((D91 U^3) f) hilo hihi
  have h2 := rankLeak_product2_apply_frozen91
    (largeP2_at2_leak91 b i hi ht) (Q1largeCore_leak91 b j hj ht.le)
    (by norm_num) (by norm_num)
    (by unfold E91; nlinarith only [htT,ht.le]) (by unfold E91; nlinarith only [htT,ht.le])
    hδ r ((D91 V^3) f) hjlo hjhi
  have hh := project_step2_apply91 (rankP91 b r)
    (smooth2 U t) (smooth1 V t) (smooth2 U (2*t)) (smooth1 V (2*t))
    ((t • smooth1 V t)*Q2largeCore91 U t)
    ((t^2 • smooth2 U (2*t))*Q1largeCore91 V t)
    (D91 U^3) (D91 V^3) f hEq h1 h2
  exact hh.trans (by linarith only [hδ])


end EHReflect.K91Mixed

/- replay source K91SmallTwo -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 20000
set_option maxHeartbeats 120000
theorem mixed21_step_local_small91 {b : ℕ} (i j : Fin 3) (hi : i.val≤b) (hj : j.val≤b)
    (hc : Commute (markUCLM91 b i hi) (markUCLM91 b j hj))
    {t : ℝ} (ht : 0<t) (htT : t≤1) {δ : ℝ} (hδ : 0≤δ) (r : ℕ) (f : MarkLp b)
    (hilo : ‖rankP91 b (r+393) ((D91 (markUCLM91 b i hi)^3) f)‖≤δ)
    (hjlo : ‖rankP91 b (r+393) ((D91 (markUCLM91 b j hj)^3) f)‖≤δ)
    (hihi : ‖(D91 (markUCLM91 b i hi)^3) f‖≤23*δ)
    (hjhi : ‖(D91 (markUCLM91 b j hj)^3) f‖≤23*δ) :
    ‖rankP91 b r ((smooth2 (markUCLM91 b i hi) t*smooth1 (markUCLM91 b j hj) t) f-
      (smooth2 (markUCLM91 b i hi) (2*t)*smooth1 (markUCLM91 b j hj) (2*t)) f)‖≤757*t^3*δ := by
  let U := markUCLM91 b i hi
  let V := markUCLM91 b j hj
  have hU := markUCLM_norm91 b i hi
  have hV := markUCLM_norm91 b j hj
  have hUV := smooth21_commute91 U V hU hV hc ht.le ht.le
  have ht2 : 0≤2*t := by positivity
  have hUV' := smooth21_commute91 U V hU hV hc ht2 ht.le
  have hEq0 := mixed_product2_identity91 (smooth2 U t) (smooth1 V t) (smooth2 U (2*t))
    (smooth1 V (2*t)) hUV hUV' 
  have hEq := step2_small_identity91
    (smooth2 U t) (smooth1 V t) (smooth2 U (2*t)) (smooth1 V (2*t))
    (Q2smallCore91 U t) (Q1smallCore91 V t) (D91 U^3) (D91 V^3) t hEq0
    (smooth2_small_diff_eq91 U hU ht.le) (smooth1_small_diff_eq91 V hV ht.le)
  have hT : (1:ℝ)≤T91 := by norm_num [T91]
  have h1 := rankLeak_product2_apply_frozen91
    (smallP1_leak91 b j hj ht.le) (Q2smallCore_leak91 b i hi ht.le)
    (by norm_num) (by norm_num)
    (by unfold E91; linarith only [hT,htT,ht.le]) (by unfold E91; linarith only [hT,htT,ht.le])
    hδ r ((D91 U^3) f) hilo hihi
  have h2 := rankLeak_product2_apply_frozen91
    (smallP2_leak91 b i hi ht2) (Q1smallCore_leak91 b j hj ht.le)
    (by norm_num) (by norm_num)
    (by unfold E91; linarith only [hT,htT,ht.le]) (by unfold E91; linarith only [hT,htT,ht.le])
    hδ r ((D91 V^3) f) hjlo hjhi
  have hh := project_step2_scaled_apply91 (rankP91 b r)
    (smooth2 U t) (smooth1 V t) (smooth2 U (2*t)) (smooth1 V (2*t))
    (smooth1 V t*Q2smallCore91 U t)
    (smooth2 U (2*t)*Q1smallCore91 V t)
    (D91 U^3) (D91 V^3) f (show 0≤t^3 by positivity) hEq h1 h2
  refine hh.trans ?_
  have hh' : 7/2*144*δ+δ/3+(14*18*δ+δ/3)≤757*δ := by linarith only [hδ]
  exact (mul_le_mul_of_nonneg_left hh' (show 0≤t^3 by positivity)).trans_eq (by ring)


end EHReflect.K91Mixed

/- replay source K91GenericClosure -/
noncomputable section
namespace EHReflect.K91Mixed
open Set Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 300000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]

theorem generic_local3_91 (U V W P : End91 E) (hU : ‖U‖≤1) (hV : ‖V‖≤1) (hW : ‖W‖≤1) (hPN : ‖P‖≤1) {δ : ℝ} (hδ : 0≤δ) (f:E) (hM : ‖f‖≤δ*T91^3)
    (hlarge : ∀ t:ℝ, 0<t → t≤T91 → ‖P ((smooth1 U t*smooth1 V t*smooth1 W t) f-(smooth1 U (2*t)*smooth1 V (2*t)*smooth1 W (2*t)) f)‖≤(1617/4+1:ℝ)*δ)
    (hsmall : ∀ t:ℝ, 0<t → t≤1 → ‖P ((smooth1 U t*smooth1 V t*smooth1 W t) f-(smooth1 U (2*t)*smooth1 V (2*t)*smooth1 W (2*t)) f)‖≤(1323/2+1:ℝ)*t^3*δ) :
    ‖P ((D91 U*D91 V*D91 W) f)‖≤513*92*δ := by
  let v := fun n : ℕ=>P ((smooth1 U ((2:ℝ)^n)*smooth1 V ((2:ℝ)^n)*smooth1 W ((2:ℝ)^n)) f)
  let u := fun n : ℕ=>P ((smooth1 U ((1/2:ℝ)^n)*smooth1 V ((1/2:ℝ)^n)*smooth1 W ((1/2:ℝ)^n)) f)
  have ht := localized3_telescope91 (v:=v) (u:=u) (w:=P ((D91 U*D91 V*D91 W) f)) hδ 91
  rw [show (513:ℝ)*92*δ=513*((91:ℝ)+1)*δ by ring]
  apply ht
  · rfl
  · intro n hn
    have hT : (2:ℝ)^n ≤ T91 := by unfold T91;exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h := hlarge ((2:ℝ)^n) (by positivity) hT
    simpa [v,pow_succ,mul_comm (2:ℝ),←map_sub] using h
  · have ht : 0<T91 := by norm_num [T91]
    have hn : ‖smooth1 U T91*smooth1 V T91*smooth1 W T91‖≤(7/T91)^3 :=
      (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul (D_P1_norm91 U hU ht) (D_P1_norm91 V hV ht) (norm_nonneg _) (by positivity)))
      (D_P1_norm91 W hW ht) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hf := (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_mul hn hM (norm_nonneg _) (by positivity))
    have hP := (ContinuousLinearMap.le_opNorm P _).trans (mul_le_mul hPN hf (norm_nonneg _) zero_le_one)
    refine hP.trans_eq ?_
    field_simp [ht.ne']
    ring
  · intro n
    have hT : (1/2:ℝ)^(n+1)≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h := hsmall ((1/2:ℝ)^(n+1)) (by positivity) hT
    have he : 2*(1/2:ℝ)^(n+1)=(1/2:ℝ)^n := by rw [pow_succ];ring
    rw [he] at h
    refine (show ‖u (n+1)-u n‖≤(1323/2+1:ℝ)*((1/2:ℝ)^(n+1))^3*δ from (by
      simpa [u,←map_sub] using h)).trans_eq ?_
    rw [←pow_mul,Nat.mul_comm (n+1) 3,pow_mul]
    norm_num [one_div_pow]
    ring
  · have hprod : Tendsto (fun n : ℕ => smooth1 U ((1/2:ℝ)^n)*smooth1 V ((1/2:ℝ)^n)*smooth1 W ((1/2:ℝ)^n)) atTop (𝓝 (D91 U*D91 V*D91 W)) :=
      ((smooth1_limit91 U hU).mul (smooth1_limit91 V hV)).mul (smooth1_limit91 W hW)
    have hp : Continuous (fun A : End91 E => P (A f)) := P.continuous.comp (ContinuousLinearMap.apply ℝ E f).continuous
    exact (hp.tendsto _).comp hprod



theorem generic_local21_91 (U V P : End91 E) (hU : ‖U‖≤1) (hV : ‖V‖≤1) (hPN : ‖P‖≤1) {δ : ℝ} (hδ : 0≤δ) (f:E) (hM : ‖f‖≤δ*T91^3)
    (hlarge : ∀ t:ℝ, 0<t → t≤T91 → ‖P ((smooth2 U t*smooth1 V t) f-(smooth2 U (2*t)*smooth1 V (2*t)) f)‖≤(523/4+1:ℝ)*δ)
    (hsmall : ∀ t:ℝ, 0<t → t≤1 → ‖P ((smooth2 U t*smooth1 V t) f-(smooth2 U (2*t)*smooth1 V (2*t)) f)‖≤757*t^3*δ) :
    ‖P ((D91 U^2*D91 V) f)‖≤513*92*δ := by
  let v := fun n : ℕ=>P ((smooth2 U ((2:ℝ)^n)*smooth1 V ((2:ℝ)^n)) f)
  let u := fun n : ℕ=>P ((smooth2 U ((1/2:ℝ)^n)*smooth1 V ((1/2:ℝ)^n)) f)
  have ht := localized21_telescope91 (v:=v) (u:=u) (w:=P ((D91 U^2*D91 V) f)) hδ 91
  rw [show (513:ℝ)*92*δ=513*((91:ℝ)+1)*δ by ring]
  apply ht
  · rfl
  · intro n hn
    have hT : (2:ℝ)^n ≤ T91 := by unfold T91;exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h := hlarge ((2:ℝ)^n) (by positivity) hT
    simpa [v,pow_succ,mul_comm (2:ℝ),←map_sub] using h
  · have ht : 0<T91 := by norm_num [T91]
    have hn : ‖smooth2 U T91*smooth1 V T91‖≤(17/T91^2)*(7/T91) :=
      (norm_mul_le _ _).trans (mul_le_mul (D2_P2_norm91 U hU ht) (D_P1_norm91 V hV ht) (norm_nonneg _) (by positivity))
    have hf := (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_mul hn hM (norm_nonneg _) (by positivity))
    have hP := (ContinuousLinearMap.le_opNorm P _).trans (mul_le_mul hPN hf (norm_nonneg _) zero_le_one)
    refine hP.trans_eq ?_
    field_simp [ht.ne']
    ring
  · intro n
    have hT : (1/2:ℝ)^(n+1)≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h := hsmall ((1/2:ℝ)^(n+1)) (by positivity) hT
    have he : 2*(1/2:ℝ)^(n+1)=(1/2:ℝ)^n := by rw [pow_succ];ring
    rw [he] at h
    refine (show ‖u (n+1)-u n‖≤(757:ℝ)*((1/2:ℝ)^(n+1))^3*δ from (by
      simpa [u,←map_sub] using h)).trans_eq ?_
    rw [←pow_mul,Nat.mul_comm (n+1) 3,pow_mul]
    norm_num [one_div_pow]
    ring
  · have hprod : Tendsto (fun n : ℕ => smooth2 U ((1/2:ℝ)^n)*smooth1 V ((1/2:ℝ)^n)) atTop (𝓝 (D91 U^2*D91 V)) :=
      (smooth2_limit91 U hU).mul (smooth1_limit91 V hV)
    have hp : Continuous (fun A : End91 E => P (A f)) := P.continuous.comp (ContinuousLinearMap.apply ℝ E f).continuous
    exact (hp.tendsto _).comp hprod



end EHReflect.K91Mixed

/- replay source K91LocalizedClosure -/
noncomputable section
namespace EHReflect.K91Mixed
open Set Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 30000
set_option maxHeartbeats 150000

theorem mixed3_local_frozen91 {b : ℕ} (i j k : Fin 3) (hi : i.val≤b) (hj : j.val≤b) (hk : k.val≤b)
    (hij : i<j) (hik : i<k) (hjk : j<k)
    {δ : ℝ} (hδ : 0≤δ) (r : ℕ) (f : MarkLp b)
    (hilo : ‖rankP91 b (r+393) ((D91 (markUCLM91 b i hi)^3) f)‖≤δ)
    (hjlo : ‖rankP91 b (r+393) ((D91 (markUCLM91 b j hj)^3) f)‖≤δ)
    (hklo : ‖rankP91 b (r+393) ((D91 (markUCLM91 b k hk)^3) f)‖≤δ)
    (hihi : ‖(D91 (markUCLM91 b i hi)^3) f‖≤23*δ)
    (hjhi : ‖(D91 (markUCLM91 b j hj)^3) f‖≤23*δ)
    (hkhi : ‖(D91 (markUCLM91 b k hk)^3) f‖≤23*δ)
    (hM : ‖f‖≤δ*T91^3) :
    ‖rankP91 b r ((D91 (markUCLM91 b i hi)*D91 (markUCLM91 b j hj)*D91 (markUCLM91 b k hk)) f)‖≤513*92*δ := by
  exact generic_local3_91 (markUCLM91 b i hi) (markUCLM91 b j hj) (markUCLM91 b k hk) (rankP91 b r)
    (markUCLM_norm91 b i hi) (markUCLM_norm91 b j hj) (markUCLM_norm91 b k hk) (rankP_norm91 b r) hδ f hM
    (fun t ht htT => mixed3_step_local_large91 i j k hi hj hk hij hik hjk ht htT hδ r f hilo hjlo hklo hihi hjhi hkhi)
    (fun t ht htT => mixed3_step_local_small91 i j k hi hj hk hij hik hjk ht htT hδ r f hilo hjlo hklo hihi hjhi hkhi)

theorem mixed21_local_frozen91 {b : ℕ} (i j : Fin 3) (hi : i.val≤b) (hj : j.val≤b)
    (hc : Commute (markUCLM91 b i hi) (markUCLM91 b j hj))
    {δ : ℝ} (hδ : 0≤δ) (r : ℕ) (f : MarkLp b)
    (hilo : ‖rankP91 b (r+393) ((D91 (markUCLM91 b i hi)^3) f)‖≤δ)
    (hjlo : ‖rankP91 b (r+393) ((D91 (markUCLM91 b j hj)^3) f)‖≤δ)
    (hihi : ‖(D91 (markUCLM91 b i hi)^3) f‖≤23*δ)
    (hjhi : ‖(D91 (markUCLM91 b j hj)^3) f‖≤23*δ)
    (hM : ‖f‖≤δ*T91^3) :
    ‖rankP91 b r ((D91 (markUCLM91 b i hi)^2*D91 (markUCLM91 b j hj)) f)‖≤513*92*δ := by
  exact generic_local21_91 (markUCLM91 b i hi) (markUCLM91 b j hj) (rankP91 b r)
    (markUCLM_norm91 b i hi) (markUCLM_norm91 b j hj) (rankP_norm91 b r) hδ f hM
    (fun t ht htT => mixed21_step_local_large91 i j hi hj hc ht htT hδ r f hilo hjlo hihi hjhi)
    (fun t ht htT => mixed21_step_local_small91 i j hi hj hc ht htT hδ r f hilo hjlo hihi hjhi)

#print axioms mixed3_local_frozen91
#print axioms mixed21_local_frozen91
end EHReflect.K91Mixed

/- replay source K91MixedLocalDensity -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Moments
open scoped ENNReal
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 30000

theorem markD_commute91 (b : ℕ) (i j : Fin 3) (hi : i.val≤b) (hj : j.val≤b) (hij : i<j) :
    Commute (markDCLM91 b i hi) (markDCLM91 b j hj) := by
  unfold markDCLM91
  exact ((markUCLM_commute91 b i j hi hj hij).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)

theorem mixedD1_local_transport91 {f : Parts→ℝ} (hf : Measurable f) {M ε : ℝ}
    (hM : Almost (fun t=>|f t|≤M)) (R k : ℕ) (hR : k<R) (hk : 1≤k)
    (h : ∀ b : ℕ, ∀ hb : 1≤b,
      ‖rankP91 b R (((markDCLM91 b 1 hb)^2*markDCLM91 b 0 (by omega)) (lpLift91 b hf hM))‖≤ε) :
    ∀ᵐ t ∂simplex k 1, |defect 1 (side (error f)) t|≤ε := by
  let c : Shape := (0,0,0)
  have hr : rank91 k c=k := by simp [rank91,c]
  let F := lpLift91 k hf hM
  let T := (markDCLM91 k 1 hk*markDCLM91 k 1 hk*markDCLM91 k 0 (by omega)) F
  have hnorm : ‖rankP91 k R T‖≤ε := by
    have he := h k hk
    simpa [T,pow_two] using he
  have hbound := projectCLM_ae_bound91 (rankLow91 k R) (rankLow_meas91 k R) T hnorm
  have hco : T=ᵐ[markMeasure91 k] markD91 1 (markD91 1 (markD91 0 (liftParts91 f))) :=
    (markDCLM_mixed111_ae91 k 1 1 0 hk hk (by omega) F).trans
      (markD_congr_ae91 1 hk (markD_congr_ae91 1 hk (markD_congr_ae91 0 (by omega) (lpLift_coe91 k hf hM))))
  have ha : ∀ᵐ st ∂markMeasure91 k, st∈rankLow91 k R →
      |markD91 1 (markD91 1 (markD91 0 (liftParts91 f))) st|≤ε := by
    filter_upwards [hco,hbound] with st h1 h2 hs
    rw [←h1]
    exact h2 hs
  have h' := markMeasure_ae_iff91.mp ha c
  rw [hr] at h'
  filter_upwards [h'] with t ht
  have hb' : (t,c)∈rankLow91 k R := by simpa [rankLow91,hr] using hR
  have he := ht hb'
  rw [markD_mixed111_91 f 1 (by decide) (t,c) rfl] at he
  simpa [idx91,c] using he

theorem density_mixed_local91 {f : Parts→ℝ} (hf : Measurable f) (hs : SymmetricTest f)
    {M δ : ℝ} (hM0 : 0≤M) (hδ : 0≤δ)
    (hM : Almost (fun t=>|f t|≤M)) (hsize : M≤δ*T91^3)
    (hglobal : Almost (fun t=>|error (error (error f)) t|≤23*δ)) (R : ℕ)
    (hlocal : ∀ k < R+393, ∀ᵐ t ∂simplex k 1, |error (error (error f)) t|≤δ) :
    (∀ k i : ℕ, i≤k → k<R → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤513*92*δ) ∧
    (∀ k i : ℕ, 1 ≤ i → i≤k → k<R → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤513*92*δ) := by
  have hδ' : 0≤23*δ := by positivity
  have hlow (b : ℕ) (i : Fin 3) (hi : i.val≤b) :
      ‖rankP91 b (R+393) ((D91 (markUCLM91 b i hi)^3) (lpLift91 b hf hM))‖≤δ :=
    lpLift_pure3_local91 b (R+393) i hi hf hs hM hδ hlocal
  have hhigh (b : ℕ) (i : Fin 3) (hi : i.val≤b) :
      ‖(D91 (markUCLM91 b i hi)^3) (lpLift91 b hf hM)‖≤23*δ :=
    lpLift_pure3_bound91 b i hi hf hs hM hδ' hglobal
  have hnorm (b : ℕ) : ‖lpLift91 b hf hM‖≤δ*T91^3 := (lpLift_norm91 b hf hM0 hM).trans hsize
  constructor
  · intro k i hik hkR
    by_cases hi : i=0
    · subst i
      filter_upwards [hlocal k (by omega)] with t ht
      exact ht.trans (by linarith)
    · apply mixed21_local_transport91 hf hM R k i hkR (by omega) hik
      intro b hb
      have hi0 : (0:Fin 3).val≤b := by omega
      have hU := markUCLM_commute91 b 0 1 hi0 hb (by decide)
      have h := mixed21_local_frozen91 0 1 hi0 hb hU hδ R (lpLift91 b hf hM)
        (hlow b 0 hi0) (hlow b 1 hb) (hhigh b 0 hi0) (hhigh b 1 hb) (hnorm b)
      have hd := markD_commute91 b 0 1 hi0 hb (by decide)
      have he := hd.pow_left 2
      change ‖rankP91 b R ((markDCLM91 b 1 hb*(markDCLM91 b 0 hi0)^2) (lpLift91 b hf hM))‖≤_
      rw [he.symm.eq]
      exact h
  · intro k i hi hik hkR
    by_cases h1 : i=1
    · subst i
      apply mixedD1_local_transport91 hf hM R k hkR hik
      intro b hb
      have hi0 : (0:Fin 3).val≤b := by omega
      have hU := (markUCLM_commute91 b 0 1 hi0 hb (by decide)).symm
      exact mixed21_local_frozen91 1 0 hb hi0 hU hδ R (lpLift91 b hf hM)
        (hlow b 1 hb) (hlow b 0 hi0) (hhigh b 1 hb) (hhigh b 0 hi0) (hnorm b)
    · apply mixed111_local_transport91 hf hM R k i hkR (by omega) hik
      intro b hb
      have h0 : (0:Fin 3).val≤b := by omega
      have h1' : (1:Fin 3).val≤b := by omega
      have h := mixed3_local_frozen91 0 1 2 h0 h1' hb (by decide) (by decide) (by decide)
        hδ R (lpLift91 b hf hM) (hlow b 0 h0) (hlow b 1 h1') (hlow b 2 hb)
        (hhigh b 0 h0) (hhigh b 1 h1') (hhigh b 2 hb) (hnorm b)
      have hd01 := markD_commute91 b 0 1 h0 h1' (by decide)
      have hd02 := markD_commute91 b 0 2 h0 hb (by decide)
      have hd12 := markD_commute91 b 1 2 h1' hb (by decide)
      change ‖rankP91 b R ((markDCLM91 b 2 hb*markDCLM91 b 1 h1'*markDCLM91 b 0 h0) (lpLift91 b hf hM))‖≤_
      rw [hd12.symm.eq,mul_assoc,hd02.symm.eq,←mul_assoc,hd01.symm.eq]
      exact h

#print axioms density_mixed_local91
end EHReflect.K91Mixed
