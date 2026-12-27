import EHReflect.K91CorrectedEJump
import EHReflect.K91SharpSecondSpan
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0

theorem correctedE_tail_perm91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (gS gD : ℝ) (a : ℕ) {w v : Word} (hp : w.Perm v) :
    correctedE91 f gS gD (a::w)=correctedE91 f gS gD (a::v) := by
  unfold correctedE91 thirdE91 corrE91 face headFace91 grade
  rw [integralMom_tail_perm hf.error_all (error_tail hs) a hp]
  rw [(hp.cons a).length_eq,(hp.cons a).sum_eq,(hp.cons a).count_eq 0]
  simp

theorem correctedE_single91 (f : Parts→ℝ) (gS gD : ℝ) (n : ℕ) :
    correctedE91 f gS gD [n]=thirdE91 f [0] := by
  unfold correctedE91 thirdE91 corrE91
  rw [Coupled.anchor (error f) n]
  cases n <;> simp [face,headFace91,grade]

theorem correctedE_span91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (N G : ℕ) (hGN : G≤N) (gS gD : ℝ)
    (hS : ∀ w : Word, 0<w.length → grade w=G-1 →
      |thirdS91 f w-gS|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (hD : ∀ w : Word, 2≤w.length → grade w=G-1 →
      |thirdD91 f w-gD|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (l r : Word) (a b : ℕ) (hg : grade (node l r (a+b+1))=G) :
    |span (correctedE91 f gS gD) l r a b|≤
      2*(N:ℝ)^2*δ*(2*(node l r (a+b+1)).length+1/3+4*Real.log (N:ℝ)) :=
  sharp_second_span (by positivity) hGN (correctedE_jump91 hf hs hδ N G hGN gS gD hS hD) l r a b hg

theorem correctedE_anchor91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (N G : ℕ) (hGN : G≤N) (gS gD : ℝ)
    (hS : ∀ w : Word, 0<w.length → grade w=G-1 →
      |thirdS91 f w-gS|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (hD : ∀ w : Word, 2≤w.length → grade w=G-1 →
      |thirdD91 f w-gD|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (w : Word) (hw : 0<w.length) (hg : grade w=G) :
    |correctedE91 f gS gD w-thirdE91 f [0]|≤
      2*(N:ℝ)^2*δ*((w.length:ℝ)-1)*(w.length+1/3+4*Real.log (N:ℝ)) := by
  let B := 2*(N:ℝ)^2*δ
  let c := (1/3:ℝ)+4*Real.log (N:ℝ)
  have aux (n : ℕ) : ∀ (w : Word), w.length=n → 0<w.length → grade w=G →
      |correctedE91 f gS gD w-thirdE91 f [0]|≤B*((w.length:ℝ)-1)*(w.length+c) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro (_|⟨a,(_|⟨b,z⟩)⟩) hn hw hg
      · simp at hw
      · rw [correctedE_single91,sub_self,abs_zero]
        simp
      · let t := node [] z (a+b+1)
        have he : (a::b::z).length=t.length+1 := pair_len [] z a b
        have hgt : grade t=G := by rw [←pair_grade]; exact hg
        have ht := ih t.length (by omega) t rfl (by simp [t,node]) hgt
        have hu := correctedE_span91 hf hs hδ N G hGN gS gD hS hD [] z a b hgt
        rw [span,abs_sub_comm] at hu
        have hu' : |correctedE91 f gS gD (a::b::z)-correctedE91 f gS gD t|≤B*(2*t.length+c) := hu.trans_eq (by dsimp [B,c,t]; ring)
        refine (abs_sub_le (correctedE91 f gS gD (a::b::z)) (correctedE91 f gS gD t) (thirdE91 f [0])).trans ?_
        rw [he,Nat.cast_succ]
        exact (add_le_add hu' ht).trans_eq (by ring)
  simpa only [B,c,add_assoc] using aux _ w rfl hw hg

#print axioms correctedE_tail_perm91
#print axioms correctedE_anchor91
end EHReflect.Moments
