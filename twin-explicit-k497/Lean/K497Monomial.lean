import K497Contract
import EHReflect.FractionTerms
noncomputable section
namespace EHReflect.Moments.K497
open MeasureTheory Filter Set Topology Finset intervalIntegral Fractional

theorem term_nn' {s : ℝ} (hs : 0≤s) (n : ℕ) : 0≤term n s := by unfold term; positivity

theorem mon_integral_total (w : Word) (hw : 0<w.length) {s : ℝ} (hs : 0<s) (hs' : s≤1) :
    (∫ t,mon w t ∂simplex (w.length-1) s) = term (grade w-1) s := by
  induction w generalizing s with
  | nil => simp at hw
  | cons i w ih =>
    cases w with
    | nil =>
      simp [simplex_atom hs,grade,mon]
    | cons j w =>
      let l : Word := j::w
      have hl : 0<l.length := by simp [l]
      have he : (i::l).length-1 = (l.length-1)+1 := by simp; omega
      change (∫ t,mon (i::l) t ∂simplex ((i::l).length-1) s) = _
      rw [he]
      have hI : Integrable (mon (i::l)) (simplex ((l.length-1)+1) s) := by
        have ht := mon_test (i::l)
        have hlen : (i::l).length = (l.length-1)+1+1 := by simp; omega
        rw [hlen] at ht
        exact ht.integrable hs'
      obtain ⟨_,h⟩ := simplex_split hs.le hs' (mon_meas (i::l)) hI
      rw [h]
      have ha : ∀ᵐ x ∂volume.restrict (Ioc 0 s),
          residual (l.length-1) s (mon (i::l)) x = term i x * term (grade l-1) (s-x) := by
        have ha' : ∀ᵐ x ∂volume.restrict (Ioo 0 s),
            residual (l.length-1) s (mon (i::l)) x = term i x * term (grade l-1) (s-x) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          unfold residual
          simp only [mon_cons,MeasureTheory.integral_const_mul]
          rw [ih hl (sub_pos.mpr hx.2) (by linarith only [hs',hx.1])]
        rwa [MeasureTheory.restrict_Ioo_eq_restrict_Ioc] at ha'
      have hh : (∫ x in (0:ℝ)..s, residual (l.length-1) s (mon (i::l)) x) =
          ∫ x in (0:ℝ)..s, term i x * term (grade l-1) (s-x) :=
        intervalIntegral.integral_congr_ae_restrict (by rw [uIoc_of_le hs.le]; exact ha)
      rw [hh,convolution]
      congr 1
      unfold grade
      simp [l]
      omega

theorem binomial_density_bound {i j : ℕ} {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    ((i+j+1).factorial:ℝ)*term i x*term j (1-x) ≤ (i+j+1:ℕ) := by
  have h := term_add (i+j) x (1-x)
  rw [show x+(1-x)=1 by ring] at h
  have he : i ∈ range (i+j+1) := mem_range.mpr (by omega)
  have hb := single_le_sum (f:=fun k => term k x*term (i+j-k) (1-x))
    (fun k _ => mul_nonneg (term_nn' hx.1 k) (term_nn' (sub_nonneg.mpr hx.2) _)) he
  rw [← h] at hb
  change term i x*term (i+j-i) (1-x)≤term (i+j) 1 at hb
  rw [show i+j-i=j by omega] at hb
  have hh := mul_le_mul_of_nonneg_left hb (show 0≤((i+j+1).factorial:ℝ) by positivity)
  rw [← mul_assoc] at hh
  refine hh.trans_eq ?_
  unfold term
  rw [one_pow,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

#print axioms binomial_density_bound
end EHReflect.Moments.K497
