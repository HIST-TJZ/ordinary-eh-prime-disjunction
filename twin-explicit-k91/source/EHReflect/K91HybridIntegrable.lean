import EHReflect.K91HybridPieceNumeric
noncomputable section
namespace EHReflect.Resolution.K91
open Set MeasureTheory Finset
open EHReflect.Arithmetic.Hybrid91
set_option maxHeartbeats 2000000

theorem rawComp_right_eq (lam : ℝ) {j : ℕ} (hj : j≤3) {x : ℝ} (hx : right<x) :
    rawComp lam j x= -(-lam)^j*Real.exp (-lam*x) := by
  have hr : taperRaw x=0 := by
    unfold taperRaw clipU
    change 1-poly (min 1 (max 0 (q x)))=0
    rw [max_eq_right (zero_le_one.trans (q_right hx.le)),min_eq_left (q_right hx.le),poly_one]
    ring
  have h3 : rawDDD x=0 := by unfold rawDDD;rw [if_neg (fun h=>not_lt_of_ge h.2 hx)]
  interval_cases j <;> simp only [rawComp,hr,rawD_zero_right hx.le,rawDD_zero_right hx.le,h3] <;> norm_num <;> ring

theorem three_union : Iic left ∪ (Ioc left right ∪ Ioi right)=univ := by
  have h : left≤right := by norm_num [left,right]
  ext x
  change (x≤left ∨ (left<x∧x≤right) ∨ right<x) ↔ True
  refine ⟨fun _=>trivial,fun _=>?_⟩
  by_cases hL : x≤left
  · exact Or.inl hL
  · by_cases hR : x≤right
    · exact Or.inr (Or.inl ⟨lt_of_not_ge hL,hR⟩)
    · exact Or.inr (Or.inr (lt_of_not_ge hR))

theorem integral_three {F : ℝ→ℝ} (h0 : IntegrableOn F (Iic left)) (h1 : IntegrableOn F (Ioc left right)) (h2 : IntegrableOn F (Ioi right)) :
    Integrable F ∧ (∫ x,F x)=(∫ x in Iic left,F x)+(∫ x in Ioc left right,F x)+(∫ x in Ioi right,F x) := by
  have h12 : IntegrableOn F (Ioc left right ∪ Ioi right) := integrableOn_union.mpr ⟨h1,h2⟩
  have hdis1 : Disjoint (Ioc left right) (Ioi right) := by rw [Set.disjoint_left];intro x hx hy;exact not_lt_of_ge hx.2 hy
  have hdis0 : Disjoint (Iic left) (Ioc left right ∪ Ioi right) := by
    rw [Set.disjoint_left]
    intro x hx hy
    rcases hy with hy|hy
    · exact not_lt_of_ge hx hy.1
    · have h : left≤right := by norm_num [left,right]
      exact not_lt_of_ge (hx.trans h) hy
  refine ⟨integrableOn_univ.mp (three_union ▸ integrableOn_union.mpr ⟨h0,h12⟩),?_⟩
  have he := setIntegral_union hdis0 (measurableSet_Ioc.union measurableSet_Ioi) h0 h12
  rw [three_union,setIntegral_univ] at he
  rw [setIntegral_union hdis1 measurableSet_Ioi h1 h2] at he
  simpa only [add_assoc] using he

theorem rawComp_int {lam : ℕ} (hl : lam=20∨lam=40) {j : ℕ} (hj : j≤3) :
    Integrable (rawComp lam j) ∧ Integrable (fun x=>rawComp lam j x^2) := by
  have hlam : 0<(lam:ℝ) := by rcases hl with rfl|rfl <;> norm_num
  have h0 : IntegrableOn (rawComp lam j) (Iic left) := (integrableOn_congr_fun (fun x hx=>rawComp_left lam hj hx) measurableSet_Iic).mpr (integrable_zero ℝ ℝ (volume.restrict (Iic left)))
  have h0s : IntegrableOn (fun x=>rawComp lam j x^2) (Iic left) :=
    (integrableOn_congr_fun (fun x hx=>by simp [rawComp_left lam hj hx]) measurableSet_Iic).mpr (integrable_zero ℝ ℝ (volume.restrict (Iic left)))
  let mid := fun x:ℝ=> -polyEval (polyH lam j) (q x)*Real.exp (-(lam:ℝ)*x)
  have hm : Continuous mid := by
    unfold mid
    exact (((poly_cont _).comp (by unfold q;fun_prop)).neg).mul (by fun_prop)
  have hm1 : IntegrableOn mid (Ioc left right) := (hm.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hm2 : IntegrableOn (fun x=>mid x^2) (Ioc left right) := ((hm.pow 2).locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h1 : IntegrableOn (rawComp lam j) (Ioc left right) :=
    (integrableOn_congr_fun (fun x hx=>rawComp_middle hl hj hx) measurableSet_Ioc).mpr hm1
  have h1s : IntegrableOn (fun x=>rawComp lam j x^2) (Ioc left right) :=
    (integrableOn_congr_fun (fun x hx=>congrArg (fun z:ℝ=>z^2) (rawComp_middle hl hj hx)) measurableSet_Ioc).mpr hm2
  have h2 : IntegrableOn (rawComp lam j) (Ioi right) := by
    refine (integrableOn_congr_fun (fun x hx=>rawComp_right_eq lam hj hx) measurableSet_Ioi).mpr ?_
    exact (integrableOn_exp_mul_Ioi (a:=-(lam:ℝ)) (by linarith) right).const_mul _
  have h2s : IntegrableOn (fun x=>rawComp lam j x^2) (Ioi right) := by
    refine (integrableOn_congr_fun (fun x hx=>rawComp_right lam hj hx) measurableSet_Ioi).mpr ?_
    exact (integrableOn_exp_mul_Ioi (a:=-(2*(lam:ℝ))) (by linarith) right).const_mul _
  exact ⟨(integral_three h0 h1 h2).1,(integral_three h0s h1s h2s).1⟩
#print axioms rawComp_int
end EHReflect.Resolution.K91
