import EHReflect.BoardScale

/-! Applying the two orientations to the same genuine finite table.
The hypotheses below are still estimates of arithmetic sums. -/
noncomputable section
namespace EHReflect.Arithmetic
open Limit Filter Topology Set Path

namespace Board

variable {ι : Type*} {u : Ultrafilter ι} {E : ι → Board} {A : ℝ} {M : ℝ → ℝ}

def forwards (E : ι → Board) (s : Bool) (i : ι) := (E i).front s
def changes (E : ι → Board) (z : ℕ × ι) := (E z.2).switched (band z.1)

theorem direction (h : Tendsto (fun i => (E i).X) u atTop) (bad : ∀ i, Bad (E i).X)
    (s : Bool)
    (f : ∀ b : ℝ, 0 < b → b < 1/12 →
      Fixed u (forwards E s) first last b 0 (M b) A ∧ ThirdTail u (forwards E s) b)
    (g : ∀ b d : ℝ, 0 < b → 0 < d → b+2*d < 1/12 →
      Fixed u (fun i => (E i).switched d) (choice s) (choice (!s)) b (2*d) (M b) A) :
    Direction u (forwards E s) (changes E) (choice s) (choice (!s)) (M ∘ width) A := by
  constructor
  · refine ⟨front_basic h s,front_other h s,Eventually.of_forall fun i => absent (bad i) s,?_⟩
    filter_upwards [eventually_ge_atTop 2,width_zero.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/12))] with m hm h₁
    exact f _ (width_pos hm) h₁
  · filter_upwards [eventually_ge_atTop 2] with m hm
    exact switch_basic h s (band_pos hm) (band_limit hm)
  · filter_upwards [eventually_ge_atTop 2,change_zero.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/12))] with m hm h₁
    exact g _ _ (width_pos hm) (band_pos hm) h₁
  · filter_upwards [eventually_ge_atTop 2] with m hm
    exact Eventually.of_forall fun i => (E i).exact_link s _ (band_pos hm) (band_limit hm)
  · intro n b hb hl
    have hsmall : b < 1/12 := by
      unfold Four.rankFactor at hl
      nlinarith [show 0 ≤ b*n by positivity]
    have hz : Tendsto (fun m => b+2*band m) atTop (𝓝 b) := by
      simpa using (band_zero.const_mul 2).const_add b
    filter_upwards [eventually_ge_atTop 2,hz.eventually (gt_mem_nhds hsmall)] with m hm h₁
    exact (g _ _ hb (band_pos hm) h₁).upper n

theorem incompatible (h : Tendsto (fun i => (E i).X) u atTop) (bad : ∀ i, Bad (E i).X)
    (hA : 0 ≤ A)
    (f : ∀ (s : Bool) (b : ℝ), 0 < b → b < 1/12 →
      Fixed u (forwards E s) first last b 0 (M b) A ∧ ThirdTail u (forwards E s) b)
    (g : ∀ (s : Bool) (b d : ℝ), 0 < b → 0 < d → b+2*d < 1/12 →
      Fixed u (fun i => (E i).switched d) (choice s) (choice (!s)) b (2*d) (M b) A)
    (ht : mixedTail u (changes E)) (hm : mixedMain u (changes E)) : False :=
  rows_impossible hA (direction h bad false (f _) (g _)) (direction h bad true (f _) (g _))
    (Eventually.of_forall fun _ => Eventually.of_forall fun i => noPair (bad i) _) ht hm

#print axioms incompatible
end Board
end EHReflect.Arithmetic
