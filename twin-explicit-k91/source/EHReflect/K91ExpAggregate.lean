import EHReflect.K91ExpGrade
noncomputable section
namespace EHReflect
open Finset MeasureTheory Set Filter Topology Moments
open Moments.Coupled Grid Arithmetic

def prefactor91 (L : ℝ) (k : ℕ) := if k=0 then 0 else (2*L)^k/((k-1).factorial:ℝ)

theorem prefactor_nn91 {L : ℝ} (hL : 0≤L) (k : ℕ) : 0≤prefactor91 L k := by
  unfold prefactor91
  split <;> positivity

theorem mom_nn91 {f : Parts → ℝ} (hf : ∀ l,0≤f l) (w : Word) : 0 ≤ integralMom f w := by
  unfold integralMom raw
  apply mul_nonneg (weight_pos _).le
  apply integral_nonneg_of_ae
  filter_upwards [simplex_box (w.length-1) (s:=1) le_rfl] with l hl
  exact mul_nonneg (mon_bounds _ hl.2).1 (hf _)

theorem rankMom_nn91 {f : Parts → ℝ} (hf : ∀ l,0≤f l) (r k : ℕ) :
    0≤rankLaw91 (integralMom f) [] r k := by
  unfold rankLaw91
  exact div_nonneg (sum_nonneg (fun w hw => mul_nonneg (partitionWeight_nn91 _) (mom_nn91 hf _))) (by positivity)

theorem parityMomBound91 {f : Parts → ℝ} (hf : ∀ l,0≤f l) (R k : ℕ) (p : Bool) :
    (∑ n ∈ range R, if decide ((n+1)%2=1)=p then rankLaw91 (integralMom f) [] (n+1) k else 0) ≤
      Law91 (integralMom f) [] k p := by
  have H : (∑ n ∈ range (R+1), if decide (n%2=1)=p then rankLaw91 (integralMom f) [] n k else 0) =
      (∑ n ∈ range R, if decide ((n+1)%2=1)=p then rankLaw91 (integralMom f) [] (n+1) k else 0) +
      if decide (0%2=1)=p then rankLaw91 (integralMom f) [] 0 k else 0 := sum_range_succ' _ _
  have hbase : 0 ≤ if decide (0%2=1)=p then rankLaw91 (integralMom f) [] 0 k else 0 := by
    split
    · exact rankMom_nn91 hf _ _
    · rfl
  have hsum : (∑ n ∈ range R, if decide ((n+1)%2=1)=p then rankLaw91 (integralMom f) [] (n+1) k else 0) ≤
      parityLaw91 (integralMom f) [] R k p := by unfold parityLaw91; rw [H]; linarith
  refine hsum.trans ?_
  by_cases h : k≤R
  · rw [parityLaw_stable91 _ _ h]; rfl
  · unfold parityLaw91 Law91
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega : R+1≤k+1))
    intro r hr hn
    split
    · exact rankMom_nn91 hf _ _
    · rfl

theorem expAggregate91 {L u : ℝ} (hL : 0≤L) (hu : 0<u)
    {f : Parts → ℝ} (hf : AllTests f) (hnn : ∀ l,0≤f l)
    (R : ℕ) (p : Bool) (B : ℝ)
    (hB : ∀ K, Real.exp (-2*L)*∑ k ∈ range K,prefactor91 L k*Law91 (integralMom f) [] k p≤B) :
    (∑ n ∈ range R, if decide ((n+1)%2=1)=p then
      natInt n u 1 (fun l=>rankSq (exp91 L) l*f l) else 0) ≤ B := by
  let g := fun (M n : ℕ) => (∫ l,roughRect91 L u M (n+1) f l ∂simplex n 1)/((n+1).factorial:ℝ)
  have lim : Tendsto (fun M : ℕ => ∑ n ∈ range R, if decide ((n+1)%2=1)=p then g M n else 0)
      atTop (𝓝 (∑ n ∈ range R, if decide ((n+1)%2=1)=p then
      natInt n u 1 (fun l=>rankSq (exp91 L) l*f l) else 0)) := by
    apply tendsto_finset_sum
    intro n hn
    split
    · have h := (roughRect_limit91 hL hu hf hnn n).div_const ((n+1).factorial:ℝ)
      simpa only [g,natInt,mul_assoc] using h
    · exact tendsto_const_nhds
  apply le_of_tendsto lim
  filter_upwards with M
  have H (n : ℕ) (hn : n ∈ range R) :
      g M n ≤ Real.exp (-2*L)*∑ k∈range (R*M+1),
        prefactor91 L k * rankLaw91 (integralMom f) [] (n+1) k := by
    have H0 := gradeIntBound91 (u:=u) hL hf hnn M n
    have heq :
      (∑ k∈range ((n+1)*M+1), ((2*L)^k/((k-1).factorial:ℝ)) * rankLaw91 (integralMom f) [] (n+1) k) =
        ∑ k∈range ((n+1)*M+1), prefactor91 L k * rankLaw91 (integralMom f) [] (n+1) k := by
      apply sum_congr rfl
      intro k hk
      by_cases hz : k=0
      · subst k
        simp [prefactor91,rankLaw_n_zero91 _ _ (Nat.succ_pos _)]
      · simp [prefactor91,hz]
    rw [heq] at H0
    refine H0.trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply sum_le_sum_of_subset_of_nonneg
    · apply range_mono
      have hn' := mem_range.mp hn
      exact Nat.add_le_add_right (Nat.mul_le_mul_right M (by omega)) _
    · intro k hk hnk
      exact mul_nonneg (prefactor_nn91 hL k) (rankMom_nn91 hnn _ _)
  have H1 := sum_le_sum (fun n hn =>
      show (if decide ((n+1)%2=1)=p then g M n else 0) ≤
        if decide ((n+1)%2=1)=p then Real.exp (-2*L)*∑ k∈range (R*M+1),
          prefactor91 L k * rankLaw91 (integralMom f) [] (n+1) k else 0 by
        split
        · exact H n hn
        · rfl)
  refine H1.trans ?_
  have He (n : ℕ) :
      (if decide ((n+1)%2=1)=p then Real.exp (-2*L)*∑ k∈range (R*M+1),
          prefactor91 L k * rankLaw91 (integralMom f) [] (n+1) k else 0) =
      Real.exp (-2*L)*∑ k∈range (R*M+1),
          prefactor91 L k * (if decide ((n+1)%2=1)=p then rankLaw91 (integralMom f) [] (n+1) k else 0) := by
    split <;> simp [*]
  simp only [He,← mul_sum]
  rw [sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun k hk=> ?_)) (Real.exp_pos _).le).trans (hB _)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (parityMomBound91 hnn R k p) (prefactor_nn91 hL k)

#print axioms expAggregate91
end EHReflect
