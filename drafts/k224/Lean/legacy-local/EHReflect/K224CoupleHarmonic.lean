import EHReflect.K224CoupleCancel
import Mathlib.Data.Complex.ExponentialBounds
noncomputable section
namespace EHReflect.Moments.K497
open MeasureTheory Set Filter Finset Coupled

theorem centerF_anchor_all (f : Parts→ℝ) : Anchor (centerF f) := by
  intro n
  have he := correct_anchor (anchor f) (integralMom (error f) [0]) n
  unfold centerF
  unfold corrected at he
  linarith only [he]

theorem log_bound07 {p N G : ℕ} (hp : 0<p) (hn : p≤N) (hu : (N:ℝ)≤2^G) :
    Real.log p≤(7/10:ℝ)*G := by
  have hh : (p:ℝ)≤2^G := (show (p:ℝ)≤N by exact_mod_cast hn).trans hu
  refine (Real.log_le_log (by positivity) hh).trans ?_
  rw [Real.log_pow]
  have h₂ : Real.log 2 ≤ 7/10 := Real.log_two_lt_d9.le.trans (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg G)]

theorem weighted_interior_harmonic {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {h C B : ℝ} (hh : 0≤h) (hh' : h<1) (hB : 0≤B) (hC : 0≤C)
    (hd : HeadPointwise (error f) h C B) {w : Word} (hw : 0<w.length) (hp : 0∉w)
    {G : ℕ} (hu : (grade w:ℝ)≤2^G) :
    |integralMom f w-f [1]|≤3*(grade w:ℝ)^2*((w.length:ℝ)-1)*
      (w.length/2+1+4*(7/10:ℝ)*G)*(C+B*(grade w:ℝ)*h) := by
  let N := grade w
  let A := (N:ℝ)*(C+B*(N:ℝ)*h)
  let D := (N:ℝ)*A
  have hA : 0≤A := by dsimp [A]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  have he := centered_bound hf hh hh' hB hC hd N
  have ht : ∀ l r a b, grade (node l r (a+b+1))≤N →
      |jump (centerF f) l (b::r) a + jump (centerF f) (l++[a]) r b - jump (centerF f) l r (a+b+1)| ≤
      price 0 D (node l r (a+b+1)).length (a+b+1) := by
    intro l r a b hg
    have hx := center_triple hf hs he hA l r a b hg
    refine hx.trans ?_
    have hp := price_floor hD 0 (node l r (a+b+1)).length (Nat.succ_pos (a+b))
    change 3*(N:ℝ)*A*((node l r (a+b+1)).length+1) ≤ price 0 D (node l r (a+b+1)).length (a+b+1)
    simpa only [D,zero_add,mul_assoc] using hp
  have h0 := telescope_ranks (centerF_anchor_all f) (show 0≤3*D by positivity)
    (show 0≤(7/10:ℝ)*G by positivity) (N:=N) (fun z a b hgt => by
      refine (compare_triple hD ht [] z a b hgt).trans ?_
      have hp : a+b+1≤N := by rw [node_grade] at hgt; omega
      have hlog := log_bound07 (Nat.succ_pos _) hp hu
      unfold price
      have hhlog := mul_le_mul_of_nonneg_left hlog (show 0≤12*D by positivity)
      linarith only [hhlog]) w hw le_rfl
  have hface : face w=0 := by simp [face,List.count_eq_zero_of_not_mem hp]
  rw [centerF_anchor,sub_zero,centerF,hface,mul_zero,sub_zero,value_single] at h0
  exact h0.trans_eq (by dsimp [D,A,N];ring)
#print axioms weighted_interior_harmonic
end EHReflect.Moments.K497
