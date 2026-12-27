import EHReflect.K91ExpIntegral
noncomputable section
namespace EHReflect
open Finset MeasureTheory Set Filter Topology Moments
open Moments.Coupled Grid Arithmetic

theorem gradeSize91 (w : Word) (hz : 0∉w) :
    grade (w.map (fun i=>i-1))=w.sum := by
  induction w with
  | nil => simp [grade]
  | cons a w ih =>
    simp only [List.mem_cons,not_or] at hz
    simp only [List.map_cons,grade,List.sum_cons,List.length_cons,List.length_map] at ih ⊢
    have h := ih hz.2
    omega

theorem coeffWordIntegral91 {f : Parts → ℝ} (hf : AllTests f) (L : ℝ)
    (w : Word) (n k : ℕ) (hw : w ∈ counts (n+1) k) :
    (∫ l, coeffWord91 L w l * f l ∂simplex n 1) =
      ((2*L)^k/((k-1).factorial:ℝ)) *
        (partitionWeight91 w * integralMom f (w.map (fun i=>i-1))) := by
  obtain ⟨hr,hs⟩ := Grid.mem.mp hw
  by_cases hz : 0∈w
  · simp [coeffWord91,weight_lowzero91 w 0 (Or.inl rfl) hz]
  · have hg := gradeSize91 w hz
    unfold coeffWord91 integralMom raw weight
    rw [hg,hs,List.length_map,hr,Nat.add_sub_cancel]
    simp only [mul_assoc,integral_const_mul]
    field_simp
    ring

theorem gradeIntBound91 {L u : ℝ} (hL : 0≤L) {f : Parts → ℝ} (hf : AllTests f)
    (hnn : ∀ l,0≤f l) (M n : ℕ) :
    (∫ l, roughRect91 L u M (n+1) f l ∂simplex n 1) / ((n+1).factorial:ℝ) ≤
      Real.exp (-2*L) * ∑ k ∈ range ((n+1)*M+1),
        ((2*L)^k/((k-1).factorial:ℝ)) * rankLaw91 (integralMom f) [] (n+1) k := by
  let G := fun l : Parts => (∑ k ∈ range ((n+1)*M+1), ∑ w ∈ counts (n+1) k, coeffWord91 L w l)*f l
  have htest (k : ℕ) : STest (n+1) (fun l=> ∑ w ∈ counts (n+1) k,coeffWord91 L w l) := by
    have aux (s : Finset Word) (h : ∀ w∈s,w.length=n+1) :
        STest (n+1) (fun l=> ∑ w∈s,coeffWord91 L w l) := by
      induction s using Finset.induction_on with
      | empty => simpa using STest.const (n+1) 0
      | insert w s hw ih =>
        simp only [sum_insert hw]
        apply STest.add
        · rw [← h w (mem_insert_self _ _)]
          exact coeffWord_test91 _ _
        · exact ih (fun w hw=>h w (mem_insert_of_mem hw))
    exact aux _ (fun w hw=>(Grid.mem.mp hw).1)
  have hsum (s : Finset ℕ) : STest (n+1) (fun l=>∑ k∈s, ∑ w∈counts (n+1) k,coeffWord91 L w l) := by
    induction s using Finset.induction_on with
    | empty => simpa using STest.const (n+1) 0
    | insert k s hk ih =>
      simp only [sum_insert hk]
      exact (htest k).add ih
  have hG : STest (n+1) G := (hsum _).mul (hf _)
  have H : (∫ l, roughRect91 L u M (n+1) f l ∂simplex n 1) ≤
      ∫ l, Real.exp (-2*L)*G l ∂simplex n 1 := by
    apply integral_mono_ae ((roughRect_test91 _ _ _ _ (hf _)).integrable le_rfl)
      (((STest.const _ (Real.exp (-2*L))).mul hG).integrable le_rfl)
    filter_upwards [simplex_box n (s:=1) le_rfl] with l hl
    by_cases h : l∈small u
    · rw [roughRect91,indicator_of_not_mem (show l∉(small u)ᶜ by simpa)]
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (sum_nonneg (fun k hk=>sum_nonneg (fun w hw=>coeffWord_nn91 hL hl.2 w))) (hnn _))
    · rw [roughRect91,indicator_of_mem (show l∈(small u)ᶜ from h)]
      have He := rectUpper91 hL M hl.2
      rw [hl.1] at He
      have he : rect91 L M (n+1) l=partial91 L M l := by rw [← hl.1]; exact (partialRect91 _ _ _).symm
      rw [he]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left He (Real.exp_pos _).le) (hnn _)).trans_eq (by unfold G;ring)
  have hp : 0≤((n+1).factorial:ℝ) := by positivity
  apply (div_le_div_of_nonneg_right H hp).trans
  rw [integral_const_mul,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold G
  simp only [sum_mul]
  rw [integral_finset_sum]
  · rw [sum_div]
    apply sum_le_sum
    intro k hk
    rw [integral_finset_sum]
    · rw [sum_congr rfl (fun w hw=>coeffWordIntegral91 hf L w n k hw),← mul_sum]
      unfold rankLaw91
      simp only [List.nil_append]
      ring_nf
      rfl
    · intro w hw
      have h := (coeffWord_test91 L w)
      rw [(Grid.mem.mp hw).1] at h
      exact (h.mul (hf _)).integrable le_rfl
  · intro k hk
    simpa only [sum_mul] using ((htest k).mul (hf _)).integrable le_rfl

#print axioms gradeIntBound91
end EHReflect
