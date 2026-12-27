import EHReflect.HeadMap
import EHReflect.MomentAE

/-! Dual action of the two merges against any continuous prefix test. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology Set MeasureTheory Moments

def dual (n : ℕ) (d f : Parts → ℝ) := ∫ t, d t * f t ∂simplex n 1

variable {n : ℕ} {d g f : Parts → ℝ}

theorem dual_add (hd : STest (n+1) d) (hg : STest (n+1) g) (hf : Continuous f) :
    dual n (fun t => d t + g t) f = dual n d f + dual n g f := by
  simp only [dual,add_mul]
  exact integral_add ((hd.mul (continuous_STest hf _)).integrable le_rfl)
    ((hg.mul (continuous_STest hf _)).integrable le_rfl)

theorem dual_sub (hd : STest (n+1) d) (hg : STest (n+1) g) (hf : Continuous f) :
    dual n (fun t => d t - g t) f = dual n d f - dual n g f := by
  simp only [dual,sub_mul]
  exact integral_sub ((hd.mul (continuous_STest hf _)).integrable le_rfl)
    ((hg.mul (continuous_STest hf _)).integrable le_rfl)

theorem dual_id (n : ℕ) (d g f : Parts → ℝ) :
    dual n d (Lift id g f) = dual n (fun t => g t*d t) f := by
  apply integral_congr_ae
  filter_upwards [anchor_simplex n] with l hl
  simp only [Lift,id_eq,hl]
  ring

theorem dual_two (hd : STest (n+2) d) (hg : Continuous g) (hf : Continuous f) :
    dual (n+1) d (Lift fuse g f) = dual n (fun t => g t * branch 0 d t) f := by
  refine (fuse_branch hd (hg.mul (hf.comp anchor_cont))).trans ?_
  apply integral_congr_ae
  filter_upwards [anchor_simplex n] with l hl
  simp only [Function.comp_apply,hl]
  ring

theorem dual_three (hd : STest (n+3) d) (hf : Continuous f) :
    dual (n+2) d (Lift (fuse ∘ fuse) (fun _ => 1) f) =
      dual n (branch 0 (branch 0 d)) f := by
  simp only [dual,Lift,Function.comp_apply,one_mul]
  exact (fuse_twice hd (hf.comp anchor_cont)).trans (anchor_int _ _ _)

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β Pair}
    {a c : Pair → Parts} {b δ C : ℝ}
    (h : Family u (samples R a c b δ) C d)
    (hs : unitRows u R a) (hδ : 0 < δ)
include h hs hδ

theorem Family.single (n : ℕ) (hg : Continuous g) (hc : Continuous f) (hf : Large δ f) :
    Tendsto (fun i => (R i).eval (marked a c b n (Lift id g f))) u
      (𝓝 (dual n (fun t => g t*d t) f)) := by
  rw [← dual_id]
  exact h.head hs hδ (head_one n) hg hc hf

theorem Family.double (n : ℕ) (hg : Continuous g) (hc : Continuous f) (hf : Large δ f) :
    Tendsto (fun i => (R i).eval (marked a c b (n+1) (Lift fuse g f))) u
      (𝓝 (dual n (fun t => g t*branch 0 d t) f)) := by
  rw [← dual_two (h.tests _) hg hc]
  exact h.head hs hδ (head_two n) hg hc hf

theorem Family.triple (n : ℕ) (hc : Continuous f) (hf : Large δ f) :
    Tendsto (fun i => (R i).eval (marked a c b (n+2) (Lift (fuse ∘ fuse) (fun _ => 1) f))) u
      (𝓝 (dual n (branch 0 (branch 0 d)) f)) := by
  rw [← dual_three (h.tests _) hc]
  exact h.head hs hδ (head_three n) continuous_const hc hf

#print axioms Family.single
#print axioms Family.double
#print axioms Family.triple
end EHReflect.Limit
