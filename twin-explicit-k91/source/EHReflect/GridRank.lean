import EHReflect.GridCompare

/-! The tested polynomial is needed only on the closed unit interval. The estimates therefore also hold for a bounded smooth continuation. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution.Geo Limit MeasureTheory Filter Set

def tested (M : ℕ) (G : ℝ → ℝ) (t : Parts) := probe M t*(Q G t)^2

theorem test_cont {G : ℝ → ℝ} (h : Continuous G) (M : ℕ) :
    Continuous (tested M G) := (probeCont M).mul ((Q_cont h).pow _)

theorem diff_agree {F G : ℝ → ℝ} (h : EqOn F G (Icc (0:ℝ) 1))
    {t : Parts} (hb : inBox t) (x : ℝ) (hx : 0 ≤ x) (hu : x + t.sum ≤ 1) :
    diff t F x = diff t G x := by
  induction t generalizing x with
  | nil =>
    rw [List.sum_nil,add_zero] at hu
    exact h ⟨hx,hu⟩
  | cons a t ih =>
    rw [List.sum_cons] at hu
    have ha := (hb a List.mem_cons_self).1
    rw [diff_cons,diff_cons,ih hb.tail x hx (by linarith),ih hb.tail _ (by positivity) (by linarith)]

variable {D M n N : ℕ} {w : Word} {c : Parts → ℝ} {B : ℝ} {F : ℕ → ℝ} {G : ℝ → ℝ}

def column (D M : ℕ) (F : ℕ → ℝ) (c : Parts → ℝ) (w : Word) (t : Parts) :=
  ((D.factorial:ℝ)*(fd w F)^2)*(mon w t*probe M t*c t)

theorem column_int (hc : AllTests c) (M : ℕ) (F : ℕ → ℝ) (hw : w ∈ counts (n+1) D) :
    Integrable (column D M F c w) (simplex n 1) := by
  have ht : STest (n+1) (mon w) := by rw [← (mem.mp hw).1];exact mon_test w
  exact (((ht.mul (continuous_STest (probeCont M) _)).mul (hc _)).integrable le_rfl).const_mul _

theorem rank_point (hg : EqOn G (curve D F) (Icc (0:ℝ) 1)) (M : ℕ)
    {t : Parts} (hl : t.length = n+1) (hs : t.sum=1) (hb : inBox t) (hc : 0 ≤ c t) :
    c t * tested M G t ≤ ∑ w ∈ counts (n+1) D, column D M F c w t := by
  have hh : Q G t = Q (curve D F) t := diff_agree hg hb 0 le_rfl (by linarith only [hs])
  have hj := jensen D F hs hb
  rw [hl,← hh] at hj
  rw [tested,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hj (mul_nonneg hc (tensor_pay M hb).1)).trans_eq ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  unfold basis column
  ring

theorem rank_bound (hc : AllTests c) (hp : Almost (fun t => 0 ≤ c t))
    (hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ N → integralMom c w ≤ B)
    (hn : cost n M D ≤ N) (hD : 0 < D) (hB : 0 ≤ B) (hG : Continuous G)
    (hg : EqOn G (curve D F) (Icc (0:ℝ) 1)) :
    (∫ t, c t * tested M G t ∂simplex n 1) ≤
      ((n+1).factorial:ℝ)*(B*(D*mass (n+1) D F)) := by
  have h₁ := ((hc (n+1)).mul (continuous_STest (test_cont hG M) _)).integrable (n:=n) (s:=1) le_rfl
  have h₂ := fun w => column_int (D:=D) (n:=n) (w:=w) hc M F
  have h₃ : (∫ t, c t * tested M G t ∂simplex n 1) ≤
      ∫ t, ∑ w ∈ counts (n+1) D, column D M F c w t ∂simplex n 1 := by
    apply integral_mono_ae h₁ (integrable_finset_sum _ h₂)
    filter_upwards [hp n,simplex_ae n 1,simplex_box n (s:=1) le_rfl] with t ht ha hb
    exact rank_point hg M ha.1 ha.2.2 hb.2 ht
  rw [integral_finset_sum _ h₂] at h₃
  have he := sum_le_sum (s:=counts (n+1) D) (fun w hw => atom_compare hc hm hn hw hD hB F)
  refine (h₃.trans he).trans_eq ?_
  rw [← mul_sum,← mul_sum,mass]
  field_simp

#print axioms test_cont
#print axioms diff_agree
#print axioms column_int
#print axioms rank_point
#print axioms rank_bound
end EHReflect.Grid
