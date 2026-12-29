import EHReflect.NaturalOrder

/-! A dyadic band is paid for by marking any part in it. This works
for arbitrary nonnegative external rank multipliers. -/
noncomputable section
namespace EHReflect
open MeasureTheory Finset Set

def rankTotal (m : ℕ) (u s : ℝ) (w : ℕ → ℝ) (f : Parts → ℝ) : ℝ :=
  ∑ i ∈ range m, w i * natInt i u s f

def bandTotal (m : ℕ) (u v s : ℝ) (w : ℕ → ℝ) (f : Parts → ℝ) : ℝ :=
  rankTotal m u s w ((small v).indicator f)

def bandRow (i : ℕ) (u v s : ℝ) (w : ℕ → ℝ) (f : Parts → ℝ) (x : ℝ) : ℝ :=
  w (i+1) * (densityAtom u x * below v x * natInt i u (s-x) (fun l => f (x::l)))

def bandRows (m : ℕ) (u v s : ℝ) (w : ℕ → ℝ) (f : Parts → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range m, bandRow i u v s w f x

variable {u v s : ℝ} {f : Parts → ℝ} {w : ℕ → ℝ}

theorem natInt_small_atom (hu : 0 < u) (huv : u ≤ v) (hvs : v < s)
    (f : Parts → ℝ) : natInt 0 u s ((small v).indicator f) = 0 := by
  have hs := (hu.trans_le huv).trans hvs
  have hn : [s] ∉ small v := by simp [small,hvs]
  rw [natInt,simplex_atom hs,integral_dirac,indicator_of_not_mem hn,mul_zero,zero_div]

theorem bandRows_integrable (hu : 0 < u) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hf : ∀ k, STest k f) (m : ℕ) (v : ℝ) (w : ℕ → ℝ) :
    IntervalIntegrable (bandRows m u v s w f) volume 0 s := by
  have hi := IntervalIntegrable.sum (range m) (f:=fun i => bandRow i u v s w f)
    (fun i _ => (natInt_chosen_integrable (n:=i) (below_test v) (hf _) hu hs hs').const_mul
      (w (i+1)))
  convert hi using 1
  funext h
  rw [Finset.sum_apply,bandRows]

theorem bandRows_bound (hu : 0 < u) (huv : u ≤ v) (hvs : v < s) (hs' : s ≤ 1)
    (hf : ∀ k, STest k f) (hf0 : ∀ l, 0 ≤ f l) (hy : SymmetricTest f)
    (hw : ∀ i, 0 ≤ w i) (m : ℕ) :
    bandTotal (m+1) u v s w f ≤ ∫ x in (0:ℝ)..s, bandRows m u v s w f x := by
  have hs := (hu.trans_le huv).trans hvs
  have hi (i : ℕ) : IntervalIntegrable (bandRow i u v s w f) volume 0 s :=
    (natInt_chosen_integrable (n:=i) (below_test v) (hf _) hu hs.le hs').const_mul _
  unfold bandTotal rankTotal bandRows
  rw [sum_range_succ',natInt_small_atom hu huv hvs,mul_zero,add_zero,
    intervalIntegral.integral_finset_sum (f:=fun i => bandRow i u v s w f) (fun i _ => hi i)]
  apply sum_le_sum
  intro i _
  unfold bandRow
  rw [intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (hw _)
  exact (band_upper hu hs' (hf _) hf0).trans_eq
    (natInt_chosen hy (below_test v) (hf (i+2)) hu hs.le hs')

theorem bandRows_eq (m : ℕ) (u v s x : ℝ) (w : ℕ → ℝ) (f : Parts → ℝ) :
    bandRows m u v s w f x = densityAtom u x * below v x *
      rankTotal m u (s-x) (fun i => w (i+1)) (fun l => f (x::l)) := by
  unfold bandRows bandRow rankTotal
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem band_bound (hu : 0 < u) (huv : u ≤ v) (hvs : v < s) (hs' : s ≤ 1)
    (hf : ∀ k, STest k f) (hf0 : ∀ l, 0 ≤ f l) (hy : SymmetricTest f)
    (hw : ∀ i, 0 ≤ w i) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hnext : ∀ x ∈ Ioc u v, rankTotal m u (s-x) (fun i => w (i+1)) (fun l => f (x::l))
      ≤ x * B) :
    bandTotal (m+1) u v s w f ≤ v * B := by
  have hv := hu.trans_le huv
  have hs := hv.trans hvs
  refine (bandRows_bound hu huv hvs hs' hf hf0 hy hw m).trans ?_
  have hi := bandRows_integrable hu hs.le hs' hf m v w
  have h₁ : IntervalIntegrable (bandRows m u v s w f) volume 0 v :=
    hi.mono_set (by rw [uIcc_of_le hv.le,uIcc_of_le hs.le]; exact Icc_subset_Icc le_rfl hvs.le)
  have h₂ : IntervalIntegrable (bandRows m u v s w f) volume v s :=
    hi.mono_set (by rw [uIcc_of_le hvs.le,uIcc_of_le hs.le]; exact Icc_subset_Icc hv.le le_rfl)
  have h₃ : (∫ x in v..s, bandRows m u v s w f x) = 0 := by
    rw [intervalIntegral.integral_of_le hvs.le]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [bandRows_eq,below,if_neg (not_le.mpr hx.1),mul_zero,zero_mul]
    rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,h₃,add_zero]
  have h₄ : v * B = ∫ _ in (0:ℝ)..v, B := by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [h₄]
  apply intervalIntegral.integral_mono_on hv.le h₁ (continuous_const.intervalIntegrable _ _)
  intro x hx
  rw [bandRows_eq,below,if_pos hx.2,mul_one,densityAtom,sieveGate]
  split
  · next h =>
      have hx' := hu.trans h
      exact (mul_le_mul_of_nonneg_left (hnext x ⟨h,hx.2⟩) (by positivity : 0 ≤ 1/x)).trans_eq
        (by field_simp)
  · rw [zero_mul]; exact hB

#print axioms band_bound
end EHReflect
