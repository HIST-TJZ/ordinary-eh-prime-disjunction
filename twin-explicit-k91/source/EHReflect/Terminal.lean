import EHReflect.ProjectionBounds

/-! Terminal contradiction. The two projections are used separately.
The pair tests below never ask for a square at the arithmetic endpoint. -/
noncomputable section
namespace EHReflect.Four
open MeasureTheory Filter Set Finset

def single (l : Parts) : ℝ := 1/2 * rankOne l

theorem single_test (k : ℕ) : STest k single := by
  have hm : Measurable (rankOne : Parts → ℝ) := by
    exact Measurable.ite (length_meas (measurableSet_singleton 1)) measurable_const measurable_const
  refine ⟨measurable_const.mul hm,1,by norm_num,?_⟩
  intro l _ _
  unfold single rankOne
  split <;> norm_num [abs_of_pos (by norm_num : (0:ℝ)<1/2)]

theorem single_fourth : FourthTest single 1 := by
  refine ⟨single_test,?_⟩
  intro j m
  let f := fun l => (single l)^4
  unfold bandTotal rankTotal
  cases j with
  | zero => simp; positivity
  | succ j =>
    rw [sum_eq_single_of_mem 0 (by simp)]
    · have hd := dy_le m
      have he := natInt_atom (u:=low m) zero_lt_one ((small (dy m)).indicator f)
      rw [one_mul,sieveGate,if_pos (by unfold low; linarith : low m < 1)] at he
      change rankFactor 0 * natInt 0 (low m) 1 ((small (dy m)).indicator f) ≤ _
      rw [he,rankFactor,Nat.cast_zero,zero_add,one_mul,one_mul]
      by_cases hl : [(1:ℝ)] ∈ small (dy m)
      · have hh : (1:ℝ) ≤ dy m := by simpa [small] using hl
        rw [indicator_of_mem hl,le_antisymm hd hh]
        norm_num [f,single,rankOne]
      · rw [indicator_of_not_mem hl]
        positivity
    · intro i hi hn
      have hz : natInt i (low m) 1 ((small (dy m)).indicator f) =
          natInt i (low m) 1 (fun _ => 0) := by
        apply natInt_congr
        intro l hl _ _
        have hlen : l.length ≠ 1 := by omega
        by_cases ha : l ∈ small (dy m)
        · rw [indicator_of_mem ha]
          simp [f,single,rankOne,hlen]
        · rw [indicator_of_not_mem ha]
      change rankFactor i * natInt i (low m) 1 ((small (dy m)).indicator f) = _
      rw [hz]
      simp [natInt]

structure TestPath (F : ℕ → ℝ → ℝ) : Prop where
  regular : ∀ n, ∃ b, SmoothCost 6 b (F n)
  bumps : ∃ M, ∀ n, ∃ g, CenterBump (width n) M (fun x => F (n+1) x - F n x) g
  eventual : ∀ x, ∀ᶠ n in atTop, F n x = half x

variable {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {a c : Ω → Parts} {F : ℕ → ℝ → ℝ} {P : ℝ}

theorem projection_steps (hF : TestPath F) (hP : 0 ≤ P)
    (ha : Measurable a) (hc : Measurable c) (h₁ : Projection μ a c P) (h₂ : Projection μ c a P)
    {Y : Parts → ℝ} {H : ℝ} (hy : FourthTest Y H)
    (hi : ∀ n, Integrable (fun z => Q (F n) (a z) * Y (c z)) μ) :
    StepsSummable μ (fun n z => Q (F n) (a z) * Y (c z)) := by
  obtain ⟨M,hb⟩ := hF.bumps
  let D := max 1 (max (max (firstK P M) (secondK P M)) (max (massK P) (P*H)))
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htop : max (max (firstK P M) (secondK P M)) (max (massK P) (P*H)) ≤ D := le_max_right _ _
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp htop
  obtain ⟨ha₁,ha₂⟩ := max_le_iff.mp h₃
  obtain ⟨ha₃,ha₄⟩ := max_le_iff.mp h₄
  let X := fun (n : ℕ) (z : Ω) => Q (fun t => F (n+1) t - F n t) (a z)
  apply steps μ _ (blocks a c) (fun z => (a z).length) X (fun z => Y (c z))
    (blocks_meas ha hc) (blocks_disjoint a c) (blocks_cover a c) hi _ rho_pos rho_lt hD
  · intro n p
    obtain ⟨g,hg⟩ := hb n
    exact h₁.first hP hg ha₁ p
  · intro n p
    obtain ⟨g,hg⟩ := hb n
    exact h₁.second hP hg ha₂ p
  · exact h₁.mass hP ha₃
  · exact h₂.fourth hP hy ha₄
  · intro n z
    simp only [X,Q,diff_sub,sub_mul]

theorem integral_one_integrable {f : Ω → ℝ} (h : (∫ w, f w ∂μ) = 1) :
    Integrable f μ := by
  by_contra h'
  exact one_ne_zero (h.symm.trans (integral_undef h'))

theorem forced_pair_mass (hF : TestPath F) (hP : 0 ≤ P)
    (ha : Measurable a) (hc : Measurable c) (h₁ : Projection μ a c P) (h₂ : Projection μ c a P)
    (hodd : ∀ᵐ w ∂μ, (a w).sum = 1 ∧ Odd (a w).length ∧
                       (c w).sum = 1 ∧ Odd (c w).length)
    (hmain : ∀ i j, (∫ w, Q (F i) (a w) * Q (F j) (c w) ∂μ) = 1) :
    (∫ w, rankOne (a w) * rankOne (c w) ∂μ) = 4 := by
  have hA (j : ℕ) : StepsSummable μ (fun i w => Q (F i) (a w) * Q (F j) (c w)) := by
    obtain ⟨b,hb⟩ := hF.regular j
    obtain ⟨H,hH⟩ := fourth_Q hb
    exact projection_steps hF hP ha hc h₁ h₂ hH
      (fun i => integral_one_integrable (hmain i j))
  have hB (j : ℕ) : (∫ w, single (a w) * Q (F j) (c w) ∂μ) = 1 := by
    apply integral_of_stabilizing (fun i w => Q (F i) (a w) * Q (F j) (c w))
      _ one_ne_zero (fun i => hmain i j) (hA j)
    filter_upwards [hodd] with w hw
    filter_upwards [Q_eventually F hF.eventual (a w)] with i hi
    rw [hi,Q_half_rankOne hw.1 hw.2.1,single]
  have hC : StepsSummable μ (fun j w => Q (F j) (c w) * single (a w)) := by
    apply projection_steps hF hP hc ha h₂ h₁ single_fourth
    intro j
    exact (integral_one_integrable (hB j)).congr (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  apply two_limits_mass μ a c F hF.eventual hodd hmain hA
  have he : (fun j w => Q (F j) (c w) * single (a w)) =
      (fun j w => 1/2 * rankOne (a w) * Q (F j) (c w)) :=
    funext fun _ => funext fun _ => mul_comm _ _
  rwa [he] at hC

theorem terminal_contradiction (hF : TestPath F) (hP : 0 ≤ P)
    (ha : Measurable a) (hc : Measurable c) (h₁ : Projection μ a c P) (h₂ : Projection μ c a P)
    (hodd : ∀ᵐ w ∂μ, (a w).sum = 1 ∧ Odd (a w).length ∧
                       (c w).sum = 1 ∧ Odd (c w).length)
    (hmain : ∀ i j, (∫ w, Q (F i) (a w) * Q (F j) (c w) ∂μ) = 1)
    (hn : ∀ᵐ w ∂μ, ¬ ((a w).length = 1 ∧ (c w).length = 1)) : False := by
  have h := forced_pair_mass hF hP ha hc h₁ h₂ hodd hmain
  rw [no_pair_mass_zero μ a c hn] at h
  norm_num at h

#print axioms forced_pair_mass
#print axioms terminal_contradiction
end EHReflect.Four
