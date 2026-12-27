import EHReflect.BernPoint
import EHReflect.ScaleStab

/-! Two-coordinate antisymmetric tests are differences of normalized moments. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set Finset

def pairSkew (f : Parts → ℝ) (x : ℝ) := f [x,1-x] - f [1-x,x]

theorem pairSkew_meas {f : Parts → ℝ} (hf : AllTests f) : Measurable (pairSkew f) :=
  ((hf 2).meas.comp (mcons measurable_id (mcons (measurable_const.sub measurable_id)
    measurable_const))).sub ((hf 2).meas.comp (mcons (measurable_const.sub measurable_id)
      (mcons measurable_id measurable_const)))

theorem pairSkew_bd {f : Parts → ℝ} (hf : AllTests f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc (0:ℝ) 1, |pairSkew f x| ≤ B := by
  obtain ⟨B,hB,h⟩ := (hf 2).bd
  refine ⟨B+B,by positivity,?_⟩
  intro x hx
  have hy : 1-x ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hx.2,by linarith [hx.1]⟩
  have hb : inBox [] := by simp [inBox]
  exact (abs_sub _ _).trans (add_le_add (h _ rfl ((hb.cons hy).cons hx)) (h _ rfl ((hb.cons hx).cons hy)))

theorem pairSkew_ae {f : Parts → ℝ} {C : ℝ} (hf : Almost (fun t => |f t| ≤ C)) :
    ∀ᵐ x ∂unitMeasure, |pairSkew f x| ≤ 2*C := by
  have h₁ := simplex_pair_ae (s:=1) le_rfl (hf 1)
  have h₂ := simplex_pair_ae (s:=1) le_rfl (ae_bring (le_refl 1) zero_le_one le_rfl (hf 1))
  filter_upwards [h₁,h₂] with x hx hy
  have h' : |f [1-x,x]| ≤ C := hy
  exact (abs_sub _ _).trans ((add_le_add hx h').trans_eq (by ring))

theorem two_grade {n k : ℕ} (hk : k ≤ n) :
    grade [k,n-k] = n+2 ∧ grade [n-k,k] = n+2 := by
  simp only [grade,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
  omega

theorem two_weight {n k : ℕ} (hk : k ≤ n) (x : ℝ) :
    weight [k,n-k] * mon [k,n-k] [x,1-x] = ((n:ℝ)+1) * bernAtom n k x := by
  have he : (n.choose k : ℝ)*k.factorial*(n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [weight,(two_grade hk).1,show n+2-1=n+1 by omega,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ,← he]
  simp only [mon_cons,mon,term,bernAtom,List.getD_cons_zero,List.tail_cons]
  field_simp
  ring

theorem skew_identity {f : Parts → ℝ} (hf : AllTests f) {n k : ℕ} (hk : k ≤ n) :
    (∫ x in (0:ℝ)..1, bernAtom n k x * pairSkew f x) =
      (integralMom f [k,n-k]-integralMom f [n-k,k])/((n:ℝ)+1) := by
  let F := fun t => mon [k,n-k] t * f t
  let G := fun t => mon [k,n-k] t * f (bring 1 t)
  let H := fun t => mon [n-k,k] t * f t
  have hF : STest 2 F := (mon_test [k,n-k]).mul (hf _)
  have hG : STest 2 G := (mon_test [k,n-k]).mul ((hf _).rearrange (bring_meas 1)
    (fun t ht => bring_perm (by simp only [List.length_cons,List.length_nil] at ht; omega)))
  have hH : STest 2 H := (mon_test [n-k,k]).mul (hf _)
  have he : raw f [n-k,k] = ∫ t, G t ∂simplex 1 1 := by
    apply hH.exchange hG _ zero_le_one le_rfl
    intro x y t
    simp only [H,G,mon_cons,bring_next,List.getD_cons_zero,skipAt,List.tail_cons]
    ring
  have hw : weight [n-k,k] = weight [k,n-k] := by
    rw [weight,weight,(two_grade hk).2,(two_grade hk).1]
  have h₁ : raw f [k,n-k] = ∫ t, F t ∂simplex 1 1 := rfl
  rw [integralMom,integralMom,hw,h₁,he,← mul_sub,
    ← integral_sub (hF.integrable le_rfl) (hG.integrable le_rfl),
    (hF.sub hG).rank_two zero_le_one le_rfl,eq_div_iff (by positivity),mul_comm,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [F,G,bring_next,List.getD_cons_zero,skipAt,List.tail_cons,
    ← mul_sub,pairSkew,← mul_assoc,two_weight hk]

#print axioms skew_identity
end EHReflect.Moments
