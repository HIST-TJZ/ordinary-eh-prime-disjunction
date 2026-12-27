import EHReflect.RankPay

/-! A one-column domination of the measure suffices for all three budgets. -/
noncomputable section
namespace EHReflect.Four
open MeasureTheory Set

def firstK (P M : ℝ) := P*200*16*M*(3/4)^2*Real.exp (3/2*Real.log 2)/16^2
def secondK (P M : ℝ) := P*200*48*M^2
def massK (P : ℝ) := P*200*(5/4)*Real.exp (5/4*Real.log 2)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a c : Ω → Parts}
  {P D M : ℝ} {n : ℕ} {F g : ℝ → ℝ}

theorem Projection.first (h : Projection μ a c P) (hP : 0 ≤ P)
    (hb : CenterBump (width n) M F g) (hD : firstK P M ≤ D) (p : ℕ × ℕ) :
    BudgetBound (μ.restrict (blocks a c p)) (fun z => A (a z).length (Q F (a z)))
      (firstBudget rho D n p.1 p.2) := by
  obtain ⟨j,hj⟩ := h.adjust_full (w:=fun i => (3/4:ℝ)^i) hP p (fun _ => by positivity)
    hb.profile.absQ_test (fun _ => abs_nonneg _)
  have hr := rho_pos
  have ht := hb.first_total (low_pos p.1) (low_le _) (by norm_num : (0:ℝ) ≤ 3/4) j
  rw [exp_low_first] at ht
  apply hj.mono
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 200))
    (div_nonneg hP (dy_pos p.2).le)).trans
  unfold firstBudget
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ rho^(256*n))) (by positivity))
  rw [width,dy_rho,dy_rho,pow_add,show 256*n=(128*n)*2 by omega,pow_mul rho (128*n)]
  unfold firstK
  exact le_of_eq (by field_simp; ring)

theorem Projection.second (h : Projection μ a c P) (hP : 0 ≤ P)
    (hb : CenterBump (width n) M F g) (hD : secondK P M ≤ D) (p : ℕ × ℕ) :
    BudgetBound (μ.restrict (blocks a c p)) (fun z => B (a z).length (Q F (a z)))
      (squareBudget rho D n p.1 p.2) := by
  obtain ⟨j,hj⟩ := h.adjust (w:=fun _ => 1) hP p (fun _ => zero_le_one)
    (rankSq_test hb.profile) (fun _ => sq_nonneg _)
  simp only [adjusted,one_mul] at hj
  have hr := rho_pos
  have ht := square_dyadic hb p.1 j
  apply hj.mono
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 200))
    (div_nonneg hP (dy_pos p.2).le)).trans
  unfold squareBudget
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD
    (by positivity : 0 ≤ rho^(128*n+256*(p.1-n)))) (by positivity))
  rw [dy_rho]
  unfold secondK
  exact le_of_eq (by ring)

theorem Projection.mass (h : Projection μ a c P) (hP : 0 ≤ P)
    (hD : massK P ≤ D) (p : ℕ × ℕ) :
    BudgetBound (μ.restrict (blocks a c p)) (fun z => C (a z).length)
      (massBudget rho D p.1 p.2) := by
  obtain ⟨j,hj⟩ := h.adjust_full (w:=fun i => (5/4:ℝ)^i) hP p (fun _ => by positivity)
    (fun k => STest.const k 1) (fun _ => zero_le_one)
  simp only [adjusted,mul_one] at hj
  have hr := rho_pos
  have ht := mass_total_bound (low_pos p.1) (low_le _) zero_le_one le_rfl
    (by norm_num : (0:ℝ) ≤ 5/4) j
  rw [one_mul,exp_low_mass] at ht
  apply hj.mono
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 200))
    (div_nonneg hP (dy_pos p.2).le)).trans
  unfold massBudget
  refine le_trans ?_ (div_le_div_of_nonneg_right hD (by positivity))
  rw [dy_rho,pow_add]
  unfold massK
  exact le_of_eq (by field_simp; ring)

structure FourthTest (Y : Parts → ℝ) (H : ℝ) : Prop where
  test : ∀ k, STest k Y
  estimate : ∀ j m, bandTotal j (low m) (dy m) 1 rankFactor (fun l => Y l^4) ≤ H*(dy m)^4

theorem fourth_Q {b : ℝ} (h : SmoothCost 6 b F) : ∃ H, FourthTest (Q F) H := by
  obtain ⟨H,_,hH⟩ := fourth_rank b
  exact ⟨H, h.profile.Qtest, fun j m => hH F h _ (dy_pos m) (dy_le m) j⟩

theorem Projection.fourth (h : Projection μ c a P) (hP : 0 ≤ P)
    {Y : Parts → ℝ} {H : ℝ} (hy : FourthTest Y H)
    (hD : P*H ≤ D) (p : ℕ × ℕ) :
    BudgetBound (μ.restrict (blocks a c p)) (fun z => Y (c z)^4)
      (fourthBudget rho D p.1 p.2) := by
  obtain ⟨j,hj⟩ := h p.swap (fun l => Y l^4) (fun k => (hy.test k).pow 4)
    (fun _ => by positivity)
  rw [blocks_swap]
  apply hj.mono
  apply (mul_le_mul_of_nonneg_left (hy.estimate j p.2) (div_nonneg hP (dy_pos p.1).le)).trans
  have hr := rho_pos
  unfold fourthBudget
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD
    (by positivity : 0 ≤ rho^(512*p.2))) (by positivity))
  rw [dy_rho,dy_rho,show 512*p.2 = (128*p.2)*4 by omega,pow_mul rho (128*p.2)]
  exact le_of_eq (by ring)

#print axioms Projection.first
#print axioms Projection.second
#print axioms Projection.mass
#print axioms Projection.fourth
end EHReflect.Four
