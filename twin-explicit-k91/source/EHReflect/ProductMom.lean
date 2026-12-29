import EHReflect.Parity

/-! Positive monomials on the genuine open simplex detect zero density. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set

def ones (r : ℕ) : Word := List.replicate r 1
def productMass (f : Parts → ℝ) (n : ℕ) :=
  ∫ t, t.prod * f t ∂simplex n 1

@[simp] theorem ones_len (r : ℕ) : (ones r).length = r := by simp [ones]
@[simp] theorem ones_grade (r : ℕ) : grade (ones r) = r+r := by simp [grade,ones,List.sum_replicate]
@[simp] theorem ones_pos (r : ℕ) : 0 ∉ ones r := by simp [ones]

theorem mon_ones {t : Parts} {r : ℕ} (ht : t.length = r) : mon (ones r) t = t.prod := by
  subst r
  induction t with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons,show ones (l.length+1)=1::ones l.length by simp [ones,List.replicate_succ],
      mon_cons,term_one,ih,List.prod_cons]

theorem product_moment (f : Parts → ℝ) (n : ℕ) :
    integralMom f (ones (n+1)) = weight (ones (n+1)) * productMass f n := by
  rw [integralMom,raw,ones_len,Nat.add_sub_cancel,productMass]
  congr 1
  apply integral_congr_ae
  filter_upwards [simplex_ae n 1] with t ht
  rw [mon_ones ht.1]

theorem prod_test (k : ℕ) : STest k (List.prod : Parts → ℝ) := by
  refine ⟨prod_meas,1,zero_le_one,?_⟩
  intro t ht hb
  rw [← mon_ones ht,abs_of_nonneg (mon_bounds _ hb).1]
  exact (mon_bounds _ hb).2

theorem product_integrable {f : Parts → ℝ} (hf : AllTests f) (n : ℕ) :
    Integrable (fun t => t.prod * f t) (simplex n 1) :=
  ((prod_test (n+1)).mul (hf _)).integrable le_rfl

theorem pos_product {t : Parts} (ht : posList t) : 0 < t.prod :=
  by
    induction t with
    | nil => exact zero_lt_one
    | cons x l ih =>
      obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp ht
      exact mul_pos hx (ih hl)

theorem product_ae_nn {f : Parts → ℝ} (h : Almost (fun t => 0 ≤ f t)) (n : ℕ) :
    0 ≤ᵐ[simplex n 1] (fun t => t.prod * f t) := by
  filter_upwards [simplex_ae n 1,h n] with t ht hn
  exact mul_nonneg (pos_product ht.2.1).le hn

theorem product_nonneg {f : Parts → ℝ} (h : Almost (fun t => 0 ≤ f t)) (n : ℕ) :
    0 ≤ productMass f n := integral_nonneg_of_ae (product_ae_nn h n)

theorem product_detects {f : Parts → ℝ} (hf : AllTests f)
    (h : Almost (fun t => 0 ≤ f t)) {n : ℕ} (hz : productMass f n = 0) :
    ∀ᵐ t ∂simplex n 1, f t = 0 := by
  have he := (integral_eq_zero_iff_of_nonneg_ae (product_ae_nn h n) (product_integrable hf n)).mp hz
  filter_upwards [he,simplex_ae n 1] with t he ht
  exact (mul_eq_zero.mp he).resolve_left (pos_product ht.2.1).ne'

theorem moment_tends_zero {α : Type*} {L : Filter α} {f : α → Parts → ℝ} {n : ℕ}
    (h : Tendsto (fun i => integralMom (f i) (ones (n+1))) L (nhds 0)) :
    Tendsto (fun i => productMass (f i) n) L (nhds 0) := by
  have ht := h.div_const (weight (ones (n+1)))
  have hp := (weight_pos (ones (n+1))).ne'
  simpa only [product_moment,mul_div_cancel_left₀ _ hp,zero_div] using ht

#print axioms product_detects
end EHReflect.Moments
