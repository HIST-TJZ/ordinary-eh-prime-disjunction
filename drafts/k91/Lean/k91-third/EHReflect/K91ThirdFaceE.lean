import EHReflect.K91MarkedMidpoint
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0

def headFace91 (w : Word) : ℝ := ((grade w:ℝ)-1)*(if w.headD 0 = 0 then 1 else 0)

theorem headFace_child_head91 (r : Word) (n i : ℕ) (hi : i∈range (n+1)) :
    headFace91 (child [] r n i) = ((grade (parent [] r n):ℝ)-1)*(if i=0 then 1 else 0) := by
  unfold headFace91
  rw [(child_stats [] r n i hi).2.2]
  simp [child]

theorem headFace_parent_head91 (r : Word) (n : ℕ) : headFace91 (parent [] r n)=0 := by
  simp [headFace91,parent]

theorem splitGap_headFace_head91 (r : Word) (n : ℕ) :
    splitGap headFace91 [] r n = coeff [] r n := by
  unfold splitGap av
  rw [sum_congr rfl (fun i hi=>headFace_child_head91 r n i hi),headFace_parent_head91,←mul_sum]
  simp only [sum_ite_eq',Finset.mem_range,Nat.zero_lt_succ,if_true,mul_one,sub_zero]
  unfold coeff
  ring

theorem headFace_child_tail91 (a : ℕ) (l r : Word) (n i : ℕ) (hi : i∈range (n+1)) :
    headFace91 (child (a::l) r n i) = headFace91 (parent (a::l) r n) := by
  unfold headFace91
  rw [(child_stats (a::l) r n i hi).2.2]
  simp [child,parent]

theorem splitGap_headFace_tail91 (a : ℕ) (l r : Word) (n : ℕ) :
    splitGap headFace91 (a::l) r n = 0 := by
  unfold splitGap av
  rw [sum_congr rfl (fun i hi=>headFace_child_tail91 a l r n i hi),sum_const,card_range,nsmul_eq_mul]
  push_cast
  field_simp

theorem av_add91 (n : ℕ) (f g : ℕ→ℝ) : av n (fun i=>f i+g i)=av n f+av n g := by
  unfold av
  rw [sum_add_distrib]
  ring

def corrE91 (gS gD : ℝ) (w : Word) : ℝ := gD*face w+(gS-gD)*headFace91 w
def correctedE91 (f : Parts→ℝ) (gS gD : ℝ) (w : Word) := thirdE91 f w-corrE91 gS gD w

theorem splitGap_corrE_head91 (gS gD : ℝ) (r : Word) (n : ℕ) :
    splitGap (corrE91 gS gD) [] r n = gS*coeff [] r n := by
  have h1 := splitGap_face [] r n
  have h2 := splitGap_headFace_head91 r n
  unfold splitGap corrE91 at *
  rw [av_add91,av_mul,av_mul]
  linear_combination gD*h1+(gS-gD)*h2

theorem splitGap_corrE_tail91 (gS gD : ℝ) (a : ℕ) (l r : Word) (n : ℕ) :
    splitGap (corrE91 gS gD) (a::l) r n = gD*coeff (a::l) r n := by
  have h1 := splitGap_face (a::l) r n
  have h2 := splitGap_headFace_tail91 a l r n
  unfold splitGap corrE91 at *
  rw [av_add91,av_mul,av_mul]
  linear_combination gD*h1+(gS-gD)*h2

theorem correctedE_head91 {f : Parts→ℝ} (hf : AllTests f) (gS gD : ℝ) (r : Word) (n : ℕ) :
    splitGap (correctedE91 f gS gD) [] r n =
      coeff [] r n*(thirdS91 f (n::r)-gS) := by
  have h1 := source_marked_head91 hf.error_all r n
  have h2 := splitGap_corrE_head91 gS gD r n
  unfold splitGap correctedE91
  rw [av_sub]
  unfold splitGap thirdS91 at *
  unfold thirdE91
  linear_combination h1-h2

theorem correctedE_tail91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (gS gD : ℝ) (a : ℕ) (l r : Word) (n : ℕ) :
    splitGap (correctedE91 f gS gD) (a::l) r n =
      coeff (a::l) r n*(thirdD91 f (a::n::(l++r))-gD) := by
  have h1 := source_marked_tail91 hf.error_all (error_tail hs) a l r n
  have h2 := splitGap_corrE_tail91 gS gD a l r n
  unfold splitGap correctedE91
  rw [av_sub]
  unfold splitGap thirdD91 at *
  unfold thirdE91
  linear_combination h1-h2

#print axioms correctedE_head91
#print axioms correctedE_tail91
end EHReflect.Moments
