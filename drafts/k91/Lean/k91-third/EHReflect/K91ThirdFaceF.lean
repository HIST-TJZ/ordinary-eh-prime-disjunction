import EHReflect.K91ThirdFaceFCounts
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0

def corrF91 (e0 gS gD : ℝ) (w : Word) : ℝ :=
  e0*face w+((grade w:ℝ)-1)*((grade w:ℝ)-2)*
    (gD*chooseZ91 w/4+(gD/4-gS/3)*(O91 w-Z91 w))

def correctedF91 (f : Parts→ℝ) (gS gD : ℝ) (w : Word) :=
  thirdF91 f w-corrF91 (thirdE91 f [0]) gS gD w

theorem splitGap_chooseZ91 (l r : Word) (n : ℕ) :
    splitGap chooseZ91 l r n = (2*Z91 (l++r)+(if n=0 then 1 else 0))/((n:ℝ)+1) := by
  unfold splitGap av
  rw [sum_chooseZ91]
  field_simp
  ring

theorem splitGap_OZ91 (l r : Word) (n : ℕ) :
    splitGap (fun w=>O91 w-Z91 w) l r n = -3*(if n=0 then 1 else 0)/((n:ℝ)+1) := by
  unfold splitGap av
  rw [sum_OZ91]
  field_simp
  split_ifs <;> ring

theorem corrF_split91 (e0 gS gD : ℝ) (l r : Word) (n : ℕ) :
    splitGap (corrF91 e0 gS gD) l r n = coeff l r n*(e0+corrE91 gS gD (n::(l++r))) := by
  let G := (grade (parent l r n):ℝ)-1
  have he : (grade (n::(l++r)):ℝ)-1=G-1 := by
    unfold G grade parent
    simp only [List.length_cons,List.length_append,List.sum_cons,List.sum_append,Nat.cast_add,Nat.cast_succ]
    ring
  have hchild : ∀ i∈range (n+1), corrF91 e0 gS gD (child l r n i) =
      e0*face (child l r n i)+G*(G-1)*(gD/4*chooseZ91 (child l r n i)+(gD/4-gS/3)*
        (O91 (child l r n i)-Z91 (child l r n i))) := by
    intro i hi
    unfold corrF91 G
    rw [(child_stats l r n i hi).2.2]
    ring
  have hav : av n (fun i=>corrF91 e0 gS gD (child l r n i)) =
      av n (fun i=> e0*face (child l r n i)+G*(G-1)*(gD/4*chooseZ91 (child l r n i)+(gD/4-gS/3)*
        (O91 (child l r n i)-Z91 (child l r n i)))) := by
    unfold av
    rw [sum_congr rfl hchild]
  have h1 := splitGap_face l r n
  have h2 := splitGap_chooseZ91 l r n
  have h3 := splitGap_OZ91 l r n
  unfold splitGap at *
  rw [hav,av_add91,av_mul,av_mul,av_add91,av_mul,av_mul]
  unfold corrF91 corrE91 headFace91 face Z91 at *
  rw [he,show (n::(l++r)).headD 0=n by rfl]
  simp only [List.count_cons,beq_iff_eq] at *
  push_cast
  unfold coeff at *
  have hG : (grade (parent l r n):ℝ)-2=G-1 := by unfold G; ring
  rw [hG]
  change _ = G/((n:ℝ)+1) * _
  have hG' : (grade (parent l r n):ℝ)-1=G := rfl
  rw [hG'] at *
  by_cases h : n=0
  · subst n
    simp only [if_true,Nat.cast_zero,zero_add,div_one] at *
    linear_combination e0*h1+G*(G-1)*(gD/4*h2+(gD/4-gS/3)*h3)
  · simp only [h,if_false,Nat.cast_zero,zero_add] at *
    linear_combination e0*h1+G*(G-1)*(gD/4*h2+(gD/4-gS/3)*h3)

theorem correctedF_split91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (gS gD : ℝ) (l r : Word) (n : ℕ) :
    splitGap (correctedF91 f gS gD) l r n =
      coeff l r n*(correctedE91 f gS gD (n::(l++r))-thirdE91 f [0]) := by
  have h1 := thirdF_split91 hf hs l r n
  have h2 := corrF_split91 (thirdE91 f [0]) gS gD l r n
  unfold splitGap correctedF91
  rw [av_sub]
  unfold splitGap correctedE91 at *
  linear_combination h1-h2

#print axioms corrF_split91
#print axioms correctedF_split91
end EHReflect.Moments
