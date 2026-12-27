import EHReflect.CrossLane224
import EHReflect.PairedEventual497
import EHReflect.SizedJet

noncomputable section
namespace EHReflect.Arithmetic.Gram224
open Short Finset Filter Topology MeasureTheory
open scoped ContDiff
open CrossLane224 (kernel gram_form)

def form {ι : Type*} (J : Finset ι) (X : ℕ) (P : Finset ℕ) (F : ι→ℝ→ℝ) (c : ι→ℝ) :=
  factor X * ∑ i∈J,∑ j∈J,c i*c j*kernel (Real.log X) P (F i) (F j)

theorem cost_zero (k : ℕ) : SmoothCost k 0 (fun _ => (0:ℝ)) := by
  induction k with
  | zero => exact ⟨continuous_const,fun _ _ => by norm_num⟩
  | succ k ih => exact ⟨fun _ _ => by norm_num,fun _=>0,fun x=>hasDerivAt_const x 0,ih⟩

theorem cost_scale {k : ℕ} {B : ℝ} {F : ℝ→ℝ} (h : SmoothCost k B F) (c : ℝ) :
    SmoothCost k (|c| *B) (fun x => c*F x) := by
  induction k generalizing F with
  | zero =>
    refine ⟨continuous_const.mul h.cont,fun x hx=>?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.bound x hx) (abs_nonneg _)
  | succ k ih =>
    obtain ⟨g,hd,hg⟩ := h.2
    refine ⟨fun x hx => ?_,fun x=>c*g x,fun x=>(hd x).const_mul c,ih hg⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.1 x hx) (abs_nonneg _)

theorem cost_sum {ι : Type*} (J : Finset ι) {k : ℕ} (F : ι→ℝ→ℝ) (B : ι→ℝ)
    (c : ι→ℝ) (h : ∀ i∈J,SmoothCost k (B i) (F i)) :
    SmoothCost k (∑ i∈J,|c i| *B i) (fun x => ∑ i∈J,c i*F i x) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using cost_zero k
  | @insert i J hi ih =>
    simp only [sum_insert hi]
    exact EHReflect.Resolution.SizedLimit.addCosts (cost_scale (h i (mem_insert_self _ _)) (c i))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem ends_sum {ι : Type*} (J : Finset ι) (F : ι→ℝ→ℝ) (c : ι→ℝ) (he : ∀ i∈J,Ends (F i)) :
    Ends (fun x => ∑ i∈J,c i*F i x) := by
  intro x hx
  apply sum_eq_zero
  intro i hi
  rw [he i hi x hx,mul_zero]

theorem deriv_sum {ι : Type*} (J : Finset ι) (F : ι→ℝ→ℝ) (c : ι→ℝ)
    (hd : ∀ i∈J,Differentiable ℝ (F i)) (x : ℝ) :
    deriv (fun t=>∑ i∈J,c i*F i t) x=∑ i∈J,c i*deriv (F i) x := by
  exact (HasDerivAt.sum (fun i hi=>((hd i hi x).hasDerivAt.const_mul (c i)))).deriv

theorem ortho_energy {ι : Type*} (J : Finset ι) (F : ι→ℝ→ℝ) (c : ι→ℝ)
    (hd : ∀ i∈J,ContDiff ℝ 1 (F i))
    (ho : ∀ i∈J,∀ j∈J,i≠j → ∀ x∈Set.Icc (0:ℝ) 1,deriv (F i) x*deriv (F j) x=0) :
    energy497 (fun x => ∑ i∈J,c i*F i x)=∑ i∈J,(c i)^2*energy497 (F i) := by
  classical
  unfold energy497
  have hfun : (∫ x in (0:ℝ)..1,(deriv (fun t=>∑ i∈J,c i*F i t) x)^2)=
      ∫ x in (0:ℝ)..1,∑ i∈J,(c i)^2*(deriv (F i) x)^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    change (deriv (fun t=>∑ i∈J,c i*F i t) x)^2=_
    rw [deriv_sum J F c (fun i hi => (hd i hi).differentiable le_rfl),sq,sum_mul_sum]
    have hx' : x∈Set.Icc (0:ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hx
    apply sum_congr rfl
    intro i hi
    rw [sum_eq_single i]
    · ring
    · intro j hj hne
      have hz := ho i hi j hj (Ne.symm hne) x hx'
      calc
        c i * deriv (F i) x * (c j * deriv (F j) x)=c i*c j*(deriv (F i) x*deriv (F j) x) := by ring
        _ =0 := by rw [hz,mul_zero]
    · exact fun he => (he hi).elim
  rw [hfun,intervalIntegral.integral_finset_sum]
  · apply sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul]
  · intro i hi
    exact (continuous_const.mul (((hd i hi).continuous_deriv le_rfl).pow 2)).intervalIntegrable _ _

theorem form_scale {ι : Type*} (J : Finset ι) (X : ℕ) (P : Finset ℕ) (F : ι→ℝ→ℝ) (c : ι→ℝ) (r : ℝ) :
    form J X P F (fun i=>r*c i)=r^2*form J X P F c := by
  unfold form
  simp_rw [mul_sum]

  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem form_eventual_ball {ι : Type*} (J : Finset ι) (F : ι→ℝ→ℝ) (B : ι→ℝ) {η : ℝ}
    (hη : 0<η) (hc : ∀ i∈J,SmoothCost 6 (B i) (F i))
    (he : ∀ i∈J,Ends (F i))
    (hd : ∀ i∈J,ContDiff ℝ 1 (F i))
    (ho : ∀ i∈J,∀ j∈J,i≠j → ∀ x∈Set.Icc (0:ℝ) 1,deriv (F i) x*deriv (F j) x=0) :
    ∀ᶠ X : ℕ in atTop, ∀ c : ι→ℝ, (∀ i∈J,|c i|≤1) →
      form J X (large X (pre X)) F c≤(∑ i∈J,(c i)^2*energy497 (F i))+η := by
  have hB : 0≤∑ i∈J,B i := sum_nonneg fun i hi => (hc i hi).nn
  filter_upwards [paired_eventual497 (b:=1) (by norm_num) (by norm_num) hB hη] with X hX c hball
  have hcost : SmoothCost 6 (∑ i∈J,B i) (fun t=>∑ i∈J,c i*F i t) :=
    (cost_sum J F B c hc).mono (sum_le_sum fun i hi => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hball i hi) (hc i hi).nn)
  have h := hX _ (ends_sum J F c he) hcost
  rw [ortho_energy J F c hd ho] at h
  simp only [one_mul] at h
  unfold form
  rw [gram_form]
  simpa [paired] using h

theorem form_all_coeff {ι : Type*} (J : Finset ι) (F : ι→ℝ→ℝ) (B : ι→ℝ) {η : ℝ}
    (hη : 0<η) (hc : ∀ i∈J,SmoothCost 6 (B i) (F i))
    (he : ∀ i∈J,Ends (F i))
    (hd : ∀ i∈J,ContDiff ℝ 1 (F i))
    (ho : ∀ i∈J,∀ j∈J,i≠j → ∀ x∈Set.Icc (0:ℝ) 1,deriv (F i) x*deriv (F j) x=0) :
    ∀ᶠ X : ℕ in atTop, ∀ c : ι→ℝ,
      form J X (large X (pre X)) F c≤∑ i∈J,(c i)^2*(energy497 (F i)+η) := by
  classical
  filter_upwards [form_eventual_ball J F B hη hc he hd ho] with X hX c
  let R := ∑ i∈J,(c i)^2
  have hR : 0≤R := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hr : R=0
  · have hz (i) (hi : i∈J) : c i=0 := by
      have hh : (c i)^2≤R := single_le_sum (fun j _=>sq_nonneg _) hi
      nlinarith only [hh,hr,sq_nonneg (c i)]
    unfold form
    simp_rw [show (∑ i∈J,∑ j∈J,c i*c j*kernel (Real.log X) (large X (pre X)) (F i) (F j))=0 from
      sum_eq_zero fun i hi => by rw [hz i hi]; simp, mul_zero]
    rw [sum_eq_zero fun i hi => by rw [hz i hi]; simp]
  · have hs : 0<Real.sqrt R := Real.sqrt_pos.2 (lt_of_le_of_ne hR (Ne.symm hr))
    have hsq := Real.sq_sqrt hR
    let d := fun i=>c i/Real.sqrt R
    have hb : ∀ i∈J,|d i|≤1 := by
      intro i hi
      have hh : (c i)^2≤R := single_le_sum (fun j _=>sq_nonneg _) hi
      rw [abs_div,abs_of_pos hs,div_le_one hs]
      rw [← sq_abs] at hh
      nlinarith only [hh,hsq,hs,sq_nonneg (|c i|-Real.sqrt R),abs_nonneg (c i)]
    have hnorm := hX d hb
    have hscaled := mul_le_mul_of_nonneg_left hnorm hR
    have hfun : (fun i=>Real.sqrt R*d i)=c := by funext i; dsimp [d]; field_simp [hs.ne']
    have hl := form_scale J X (large X (pre X)) F d (Real.sqrt R)
    rw [hfun,hsq] at hl
    rw [← hl] at hscaled
    apply hscaled.trans_eq
    rw [mul_add,mul_sum]
    have hh (i) : R*(d i)^2=(c i)^2 := by
      rw [← hsq]
      dsimp [d]
      field_simp [hs.ne']
    simp_rw [← mul_assoc,hh]
    unfold R
    rw [sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring

#print axioms form_all_coeff
end EHReflect.Arithmetic.Gram224
