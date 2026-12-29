import EHReflect.MomentControl
import EHReflect.CrossRect
import EHReflect.MomentSource
import EHReflect.EverySplit
import Mathlib.Tactic.LinearCombination
import EHReflect.DensitySign
import EHReflect.CoupleEnvelope
import EHReflect.CoupleMove
import EHReflect.CoupleSecond

import EHReflect.K224MomentMass
import EHReflect.K224MomentSwap
import EHReflect.K224MomentPerm
import EHReflect.K224MomentGap
import EHReflect.K224FaceMass
import EHReflect.K224MomentCanonical
import EHReflect.K224CoupleTriple
import EHReflect.K224CoupleTelescope

/- replay source K91ThirdSource -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section

theorem AllTests.side_all91 {f : Parts → ℝ} (hf : AllTests f) : AllTests (side f) := by
  rintro (_|_|n)
  · refine ⟨(branch_meas (hf 0).meas _).sub (((hf 0).mark_test _).meas),0,le_rfl,?_⟩
    intro t ht _
    rw [List.eq_nil_of_length_eq_zero ht]
    simp [side,defect,branch,mark]
  · refine ⟨(branch_meas (hf 0).meas _).sub (((hf 0).mark_test _).meas),0,le_rfl,?_⟩
    rintro (_|⟨x,(_|⟨y,l⟩)⟩) ht _
    · simp at ht
    · simp [side,defect,branch,mark]
    · simp at ht
  · exact hf.side_test n

theorem error_tail_tail91 {f : Parts → ℝ} (hs : TailSym f) : TailSym (error f) := by
  intro x l k h
  simp only [error_eq]
  rw [show f (x::l) = f (x::k) from hs x l k h]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => hs _ _ _ (h.cons (x-t))

theorem side_tail2_91 {f : Parts → ℝ} (hs : TailSym f) :
    ∀ x y, SymmetricTest (fun l => side f (x::y::l)) := by
  intro x y l k hp
  simp only [side_eq]
  rw [show f (x::y::l) = f (x::y::k) from hs x _ _ (hp.cons y)]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => hs _ _ _ ((hp.cons (y-t)).cons t)

theorem sum_coeff91 (w : Word) :
    (∑ i∈range w.length, ((w.getD i 0:ℝ)+1))=(grade w:ℝ) := by
  induction w with
  | nil => simp [grade]
  | cons x w ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [List.getD_cons_zero,List.getD_cons_succ,ih,grade,List.sum_cons,Nat.cast_add,List.length_cons,Nat.cast_succ]
    ring

theorem unit_moment_sub_const_mass {f : Parts→ℝ} (hf : AllTests f) (w : Word) (hw : 0<w.length) (C : ℝ) :
    (∑ i∈range w.length, ((w.getD i 0:ℝ)+1)*(integralMom f (wordBump w i)-C)) =
      (grade w:ℝ)*(integralMom f w-C) := by
  have h := generalized_moment_mass hf hw
  simp_rw [mul_sub]
  rw [sum_sub_distrib,←sum_mul,h,sum_coeff91]

-- First marked slot: no new invariance assumption needed.
theorem source_marked_head91 {e : Parts→ℝ} (he : AllTests e) (r : Word) (n : ℕ) :
    splitGap (integralMom e) [] r n = coeff [] r n * integralMom (error e) (n::r) := by
  rw [split_gap_integral he,weight_step,integralMom]
  unfold raw
  simp only [List.length_nil,zero_add,List.length_cons,Nat.add_sub_cancel,reduced,List.nil_append,error]
  ring

-- Source for a split in the tail; hold moves that marked coordinate next to the
-- original head, so the resulting density is the genuinely mixed defect.
theorem source_marked_tail91 {e : Parts→ℝ} (he : AllTests e) (hT : TailSym e)
    (a : ℕ) (l r : Word) (n : ℕ) :
    splitGap (integralMom e) (a::l) r n = coeff (a::l) r n * integralMom (side e) (a::n::(l++r)) := by
  have hlen : (a::n::(l++r)).length = l.length+r.length+2 := by simp
  have hrot : rotateOK (l.length+r.length+1) (hold l.length) := hold_ok (Nat.le_add_right l.length r.length)
  have hm : STest (l.length+r.length+2) (mon (a::n::(l++r))) := by rw [←hlen]; exact mon_test _
  have hint := hrot 1 zero_le_one le_rfl _ (hm.mul (he.side_test (l.length+r.length)))
  rw [split_gap_integral he,weight_step,integralMom]
  have hw : weight (reduced (a::l) r n)=weight (a::n::(l++r)) := by
    unfold weight grade
    simp only [reduced,List.cons_append,List.length_cons,List.length_append,List.sum_cons,List.sum_append]
    congr 2 <;> omega
  rw [hw,raw,hlen,show l.length+r.length+2-1=l.length+r.length+1 by omega,← hint]
  rw [mul_assoc]
  congr 1
  congr 1
  simp only [List.length_cons,show l.length+1+r.length=l.length+r.length+1 by omega]
  apply integral_congr_ae
  filter_upwards [simplex_ae (l.length+r.length+1) 1] with t ht
  have hz := held_side hT (show l.length+1<t.length by omega)
  cases t with
  | nil => simp at ht
  | cons x t =>
    simp only [List.length_cons,List.getD_cons_zero,List.getD_cons_succ,hold_cons] at *
    rw [←hz]
    simp only [reduced,List.cons_append,mon_cons,bring]
    rw [show mon (l ++ n :: r) t = mon (reduced l r n) t by rfl, mon_skip l r n t]

#print axioms source_marked_head91
#print axioms source_marked_tail91
end
end EHReflect.Moments

/- replay source K91ThirdMoments -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section

theorem secondSame_perm91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (a : ℕ) {w v : Word} (hp : w.Perm v) :
    integralMom (error (error f)) (a::w)=integralMom (error (error f)) (a::v) :=
  integralMom_tail_perm hf.error_all.error_all (error_tail_tail91 (error_tail hs)) a hp

theorem secondDistinct_tail_perm91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (a b : ℕ) {w v : Word} (hp : w.Perm v) :
    integralMom (side (error f)) (a::b::w)=integralMom (side (error f)) (a::b::v) := by
  have hh := integralMom_perm_from hf.error_all.side_all91 2 (by
    intro l hl x y t
    cases l with
    | nil => simp at hl
    | cons z l =>
      cases l with
      | nil => simp at hl
      | cons u l =>
        exact side_tail2_91 (error_tail hs) z u _ _ ((List.Perm.swap y x t).append_left l))
    hp [a,b] (by simp)
  simpa using hh

theorem secondDistinct_swap91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (a b : ℕ) (w : Word) :
    integralMom (side (error f)) (a::b::w)=integralMom (side (error f)) (b::a::w) := by
  have hg := hf.error_all.side_all91
  have h1 : STest (w.length+2) (mon (b::a::w)) := by simpa only [List.length_cons,Nat.add_assoc] using mon_test (b::a::w)
  have hr := bring_ok (n:=w.length+1) (i:=1) (by omega) 1 zero_le_one le_rfl _ (h1.mul (hg _))
  have hw : weight (a::b::w)=weight (b::a::w) := by
    unfold weight grade
    simp only [List.length_cons,List.sum_cons]
    rw [show a+(b+w.sum)=b+(a+w.sum) by omega]
  unfold integralMom raw
  rw [hw]
  simp only [List.length_cons,show ∀ t : ℕ,t+1+1-1=t+1 by omega]
  rw [←hr]
  congr 1
  apply integral_congr_ae
  filter_upwards [simplex_ae (w.length+1) 1,simplex_box (w.length+1) (s:=1) le_rfl] with t ht hb
  cases t with
  | nil => simp at ht
  | cons x t =>
    cases t with
    | nil => simp at ht
    | cons y l =>
      obtain ⟨hx,hy,hl⟩ : x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧ inBox l := by
        have h := hb.2
        obtain ⟨hx,h⟩ := List.forall_mem_cons.mp h
        obtain ⟨hy,hl⟩ := List.forall_mem_cons.mp h
        exact ⟨hx,hy,hl⟩
      simp only [bring_next,skipAt,List.getD_cons_zero,List.tail_cons,mon_cons]
      rw [side_exchange hf hs hx hy hl]
      ring

-- Anchor-free first normalized source for the density with only its constant
-- singleton subtracted. The first marked error is not itself centered.
def thirdF91 (f : Parts→ℝ) (w : Word) := integralMom f w - f [1]
def thirdE91 (f : Parts→ℝ) (w : Word) := integralMom (error f) w
def thirdS91 (f : Parts→ℝ) (w : Word) := integralMom (error (error f)) w
def thirdD91 (f : Parts→ℝ) (w : Word) := integralMom (side (error f)) w

theorem thirdF_anchor91 (f : Parts→ℝ) : thirdF91 f [0]=0 := by
  rw [thirdF91,value_single,sub_self]

theorem thirdF_perm91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {w v : Word} (hp : w.Perm v) : thirdF91 f w=thirdF91 f v := by
  unfold thirdF91
  rw [integralMom_perm hf hs hp]

theorem thirdF_split91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (l r : Word) (n : ℕ) : splitGap (thirdF91 f) l r n =
      coeff l r n*thirdE91 f (n::(l++r)) := by
  unfold splitGap thirdF91
  rw [av_sub,av_const]
  have he := integral_source hf hs (grade (parent l r n)) l r n le_rfl
  unfold splitGap at he
  unfold thirdE91
  linarith only [he]

theorem thirdF_mass91 {f : Parts→ℝ} (hf : AllTests f) (w : Word) (hw : 0<w.length) :
    (∑ i∈range w.length, ((w.getD i 0:ℝ)+1)*thirdF91 f (wordBump w i)) =
      (grade w:ℝ)*thirdF91 f w :=
  unit_moment_sub_const_mass hf w hw _

#print axioms secondDistinct_swap91
#print axioms secondDistinct_tail_perm91
#print axioms thirdF_split91
end
end EHReflect.Moments

/- replay source K91ThirdBlock00 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_00 : ((-91:ℝ)/108) * thirdF91 f [0,0,0,0,0,1] + ((-2839:ℝ)/15120) * thirdF91 f [0,0,0,0,0,1,1] + ((107:ℝ)/945) * thirdF91 f [0,0,0,0,0,2] + ((29:ℝ)/252) * thirdF91 f [0,0,0,0,1,1] + ((-613:ℝ)/15120) * thirdF91 f [0,0,0,0,1,2] + ((77:ℝ)/60) * thirdF91 f [0,0,0,0,2] + ((-17:ℝ)/180) * thirdF91 f [0,0,0,0,4] + ((91:ℝ)/108) * thirdF91 f [0,0,0,1,1] + ((-11:ℝ)/15) * thirdF91 f [0,0,0,1,2] + ((-17:ℝ)/180) * thirdF91 f [0,0,0,1,3] + ((-13:ℝ)/36) * thirdF91 f [0,0,1,1,1] + ((-1:ℝ)) * thirdF91 f [1] + ((-863:ℝ)/1890) * integralMom (error f) [0,0,0,0,0,0,1] + ((29:ℝ)/36) * integralMom (error f) [0,0,0,0,0,1] + ((91:ℝ)/36) * integralMom (error f) [1,0,0,0,0] + ((107:ℝ)/270) * integralMom (error f) [1,0,0,0,0,0] + ((863:ℝ)/3780) * integralMom (error f) [1,0,0,0,0,0,0] + ((-613:ℝ)/3780) * integralMom (error f) [1,0,0,0,0,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * thirdF91 f [0] = 0 := by
    simpa using thirdF_anchor91 f
  have row1 : ((-1:ℝ)) * thirdF91 f [0] + ((1:ℝ)) * thirdF91 f [1] = 0 := by
    have hv := thirdF_mass91 hf [0] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((-1:ℝ)) * thirdF91 f [0,0,0,0,0,0,1] + ((1:ℝ)/4) * thirdF91 f [0,0,0,0,0,0,2] + ((3:ℝ)/4) * thirdF91 f [0,0,0,0,0,1,1] = 0 := by
    have hv := thirdF_mass91 hf [0,0,0,0,0,0,1] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,0,1,0,1] = thirdF91 f [0,0,0,0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,0,0,1,0,0,1] = thirdF91 f [0,0,0,0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p2 : thirdF91 f [0,0,1,0,0,0,1] = thirdF91 f [0,0,0,0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p3 : thirdF91 f [0,1,0,0,0,0,1] = thirdF91 f [0,0,0,0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p4 : thirdF91 f [1,0,0,0,0,0,1] = thirdF91 f [0,0,0,0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1,p2,p3,p4] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,0,0,1] + ((-1:ℝ)) * thirdF91 f [0,0,0,0,0,0,2] + ((-4:ℝ)) * integralMom (error f) [1,0,0,0,0,0,0] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,0,0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,0,0,0,1,0] = thirdF91 f [0,0,0,0,0,0,0,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,0,0,1] + ((-1:ℝ)) * thirdF91 f [0,0,0,0,0,1,1] + ((-8:ℝ)) * integralMom (error f) [0,0,0,0,0,0,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,0,0] [1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,0,1] + ((-1:ℝ)) * thirdF91 f [0,0,0,0,0,2] + ((-7:ℝ)/2) * integralMom (error f) [1,0,0,0,0,0] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,0,0,1,0] = thirdF91 f [0,0,0,0,0,0,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,0,1] + ((-1:ℝ)) * thirdF91 f [0,0,0,0,1,1] + ((-7:ℝ)) * integralMom (error f) [0,0,0,0,0,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,0] [1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,1,1] + ((-1:ℝ)) * thirdF91 f [0,0,0,0,1,2] + ((-4:ℝ)) * integralMom (error f) [1,0,0,0,0,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,0,1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,0,1,0,1] = thirdF91 f [0,0,0,0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,0,0,0,1,1,0] = thirdF91 f [0,0,0,0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * thirdF91 f [0,0,0,0,2] + ((3:ℝ)/7) * thirdF91 f [0,0,0,0,3] + ((4:ℝ)/7) * thirdF91 f [0,0,0,1,2] = 0 := by
    have hv := thirdF_mass91 hf [0,0,0,0,2] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,1,0,2] = thirdF91 f [0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,1,0,0,2] = thirdF91 f [0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p2 : thirdF91 f [1,0,0,0,2] = thirdF91 f [0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,1] + ((-1:ℝ)) * thirdF91 f [0,0,0,0,2] + ((-3:ℝ)) * integralMom (error f) [1,0,0,0,0] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,0,1,0] = thirdF91 f [0,0,0,0,0,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row10 : ((-1:ℝ)) * thirdF91 f [0,0,0,0,3] + ((1:ℝ)/2) * thirdF91 f [0,0,0,0,4] + ((1:ℝ)/2) * thirdF91 f [0,0,0,1,3] = 0 := by
    have hv := thirdF_mass91 hf [0,0,0,0,3] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,1,0,3] = thirdF91 f [0,0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,1,0,0,3] = thirdF91 f [0,0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    have p2 : thirdF91 f [1,0,0,0,3] = thirdF91 f [0,0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * thirdF91 f [0,0,0,1,1] + ((4:ℝ)/7) * thirdF91 f [0,0,0,1,2] + ((3:ℝ)/7) * thirdF91 f [0,0,1,1,1] = 0 := by
    have hv := thirdF_mass91 hf [0,0,0,1,1] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,2,1] = thirdF91 f [0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,1,0,1,1] = thirdF91 f [0,0,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p2 : thirdF91 f [1,0,0,1,1] = thirdF91 f [0,0,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  linear_combination ((-1:ℝ)) * row0 + ((-1:ℝ)) * row1 + ((-863:ℝ)/3780) * row2 + ((-863:ℝ)/15120) * row3 + ((863:ℝ)/15120) * row4 + ((-107:ℝ)/945) * row5 + ((-29:ℝ)/252) * row6 + ((613:ℝ)/15120) * row7 + ((-119:ℝ)/270) * row8 + ((-91:ℝ)/108) * row9 + ((-17:ℝ)/90) * row10 + ((-91:ℝ)/108) * row11

#print axioms third_block_00
end
end EHReflect.Moments

/- replay source K91ThirdBlock01 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_01 : ((91:ℝ)/108) * thirdF91 f [0,0,0,0,0,1] + ((2839:ℝ)/15120) * thirdF91 f [0,0,0,0,0,1,1] + ((-107:ℝ)/945) * thirdF91 f [0,0,0,0,0,2] + ((-29:ℝ)/252) * thirdF91 f [0,0,0,0,1,1] + ((613:ℝ)/15120) * thirdF91 f [0,0,0,0,1,2] + ((-77:ℝ)/60) * thirdF91 f [0,0,0,0,2] + ((41:ℝ)/420) * thirdF91 f [0,0,0,0,4] + ((-91:ℝ)/108) * thirdF91 f [0,0,0,1,1] + ((181:ℝ)/4320) * thirdF91 f [0,0,0,1,1,1] + ((107:ℝ)/945) * thirdF91 f [0,0,0,1,2] + ((41:ℝ)/420) * thirdF91 f [0,0,0,1,3] + ((-41:ℝ)/60) * thirdF91 f [0,0,0,3] + ((251:ℝ)/3780) * thirdF91 f [0,0,1,1,1] + ((-5591:ℝ)/30240) * thirdF91 f [0,0,1,1,2] + ((77:ℝ)/60) * thirdF91 f [0,0,1,2] + ((41:ℝ)/140) * thirdF91 f [0,0,1,3] + ((41:ℝ)/280) * thirdF91 f [0,0,1,4] + ((23:ℝ)/1890) * thirdF91 f [0,1,1,1,1] + ((-91:ℝ)/18) * integralMom (error f) [0,0,0,0,1] + ((-2839:ℝ)/1890) * integralMom (error f) [0,0,0,0,1,1] + ((107:ℝ)/135) * integralMom (error f) [0,0,0,0,2] + ((29:ℝ)/36) * integralMom (error f) [0,0,0,1,1] + ((25:ℝ)/378) * integralMom (error f) [0,0,0,1,2] + ((77:ℝ)/10) * integralMom (error f) [0,0,0,2] + ((-41:ℝ)/210) * integralMom (error f) [1,0,0,0,2] + ((-463:ℝ)/504) * integralMom (error f) [1,0,0,1,1] + ((-41:ℝ)/105) * integralMom (error f) [4,0,0,0] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,1] + ((-1:ℝ)) * thirdF91 f [0,0,0,1,1] + ((-6:ℝ)) * integralMom (error f) [0,0,0,0,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,1] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,1,0,0] = thirdF91 f [0,0,0,0,0,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row1 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,1,1] + ((-1:ℝ)) * thirdF91 f [0,0,0,1,1,1] + ((-8:ℝ)) * integralMom (error f) [0,0,0,0,1,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,1] [1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,1,0,0,1] = thirdF91 f [0,0,0,0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,2] + ((-1:ℝ)) * thirdF91 f [0,0,0,1,2] + ((-7:ℝ)) * integralMom (error f) [0,0,0,0,2] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * thirdF91 f [0,0,0,0,1,2] + ((-1:ℝ)) * thirdF91 f [0,0,0,2,2] + ((-4:ℝ)) * integralMom (error f) [1,0,0,0,2] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,2] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,2,0,1] = thirdF91 f [0,0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,0,0,2,1,0] = thirdF91 f [0,0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * thirdF91 f [0,0,0,3] + ((4:ℝ)/7) * thirdF91 f [0,0,0,4] + ((3:ℝ)/7) * thirdF91 f [0,0,1,3] = 0 := by
    have hv := thirdF_mass91 hf [0,0,0,3] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,0,3] = thirdF91 f [0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [1,0,0,3] = thirdF91 f [0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row5 : ((-1:ℝ)) * thirdF91 f [0,0,0,4] + ((5:ℝ)/8) * thirdF91 f [0,0,0,5] + ((3:ℝ)/8) * thirdF91 f [0,0,1,4] = 0 := by
    have hv := thirdF_mass91 hf [0,0,0,4] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,0,4] = thirdF91 f [0,0,1,4] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [1,0,0,4] = thirdF91 f [0,0,1,4] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row6 : ((2:ℝ)/5) * thirdF91 f [0,0,0,0,4] + ((2:ℝ)/5) * thirdF91 f [0,0,0,1,3] + ((1:ℝ)/5) * thirdF91 f [0,0,0,2,2] + ((-1:ℝ)) * thirdF91 f [0,0,0,5] + ((-8:ℝ)/5) * integralMom (error f) [4,0,0,0] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0] [] 4
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,3,1] = thirdF91 f [0,0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,0,0,4,0] = thirdF91 f [0,0,0,0,4] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * thirdF91 f [0,0,1,1,1] + ((3:ℝ)/4) * thirdF91 f [0,0,1,1,2] + ((1:ℝ)/4) * thirdF91 f [0,1,1,1,1] = 0 := by
    have hv := thirdF_mass91 hf [0,0,1,1,1] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,1,2,1] = thirdF91 f [0,0,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,0,2,1,1] = thirdF91 f [0,0,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p2 : thirdF91 f [1,0,1,1,1] = thirdF91 f [0,1,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)) * thirdF91 f [0,0,0,0,1,1] + ((-1:ℝ)) * thirdF91 f [0,0,1,1,1] + ((-7:ℝ)) * integralMom (error f) [0,0,0,1,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,0] [1,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)) * thirdF91 f [0,0,0,0,1,2] + ((-1:ℝ)) * thirdF91 f [0,0,1,1,2] + ((-8:ℝ)) * integralMom (error f) [0,0,0,1,2] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,1] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,1,0,0,2] = thirdF91 f [0,0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * thirdF91 f [0,0,0,1,1,1] + ((-1:ℝ)) * thirdF91 f [0,0,1,1,2] + ((-4:ℝ)) * integralMom (error f) [1,0,0,1,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,1,1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,1,1,0,1] = thirdF91 f [0,0,0,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,0,1,1,1,0] = thirdF91 f [0,0,0,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row11 : ((1:ℝ)) * thirdF91 f [0,0,0,0,2] + ((-1:ℝ)) * thirdF91 f [0,0,1,2] + ((-6:ℝ)) * integralMom (error f) [0,0,0,2] = 0 := by
    have hv := thirdF_split91 hf hs [0,0] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((91:ℝ)/108) * row0 + ((2839:ℝ)/15120) * row1 + ((-107:ℝ)/945) * row2 + ((41:ℝ)/840) * row3 + ((41:ℝ)/60) * row4 + ((41:ℝ)/105) * row5 + ((41:ℝ)/168) * row6 + ((46:ℝ)/945) * row7 + ((-29:ℝ)/252) * row8 + ((-25:ℝ)/3024) * row9 + ((463:ℝ)/2016) * row10 + ((-77:ℝ)/60) * row11

#print axioms third_block_01
end
end EHReflect.Moments

/- replay source K91ThirdBlock02 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_02 : ((-1:ℝ)/315) * thirdF91 f [0,0,0,0,4] + ((-181:ℝ)/4320) * thirdF91 f [0,0,0,1,1,1] + ((-4:ℝ)/189) * thirdF91 f [0,0,0,1,2] + ((-191:ℝ)/1260) * thirdF91 f [0,0,0,1,3] + ((229:ℝ)/1890) * thirdF91 f [0,0,1,1,1] + ((817:ℝ)/280) * thirdF91 f [0,0,1,3] + ((-131:ℝ)/80) * thirdF91 f [0,0,1,4] + ((157:ℝ)/18) * thirdF91 f [0,0,2] + ((-1583:ℝ)/2520) * thirdF91 f [0,0,2,2] + ((-139:ℝ)/45) * thirdF91 f [0,0,4] + ((-2:ℝ)/7) * thirdF91 f [0,0,5] + ((1:ℝ)) * thirdF91 f [0,1] + ((181:ℝ)/4320) * thirdF91 f [0,1,1,1,1] + ((39:ℝ)/28) * thirdF91 f [0,1,1,2] + ((-6767:ℝ)/5040) * thirdF91 f [0,1,1,3] + ((-157:ℝ)/45) * thirdF91 f [0,1,2] + ((-1591:ℝ)/3360) * thirdF91 f [0,1,2,2] + ((-157:ℝ)/90) * thirdF91 f [0,1,3] + ((-4:ℝ)/35) * thirdF91 f [0,1,4] + ((-2:ℝ)/3) * thirdF91 f [0,2] + ((-1:ℝ)/3) * thirdF91 f [1,1] + ((-39:ℝ)/224) * thirdF91 f [1,1,1,2] + ((8:ℝ)/315) * integralMom (error f) [0,0,0,4] + ((181:ℝ)/540) * integralMom (error f) [0,0,1,1,1] + ((83:ℝ)/90) * integralMom (error f) [1,0,0,2] + ((191:ℝ)/315) * integralMom (error f) [1,0,0,3] + ((-229:ℝ)/270) * integralMom (error f) [2,0,0,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((-1:ℝ)) * thirdF91 f [0,0,1,3] + ((1:ℝ)/2) * thirdF91 f [0,0,1,4] + ((1:ℝ)/4) * thirdF91 f [0,0,2,3] + ((1:ℝ)/4) * thirdF91 f [0,1,1,3] = 0 := by
    have hv := thirdF_mass91 hf [0,0,1,3] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,1,3] = thirdF91 f [0,1,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row1 : ((2:ℝ)/3) * thirdF91 f [0,0,0,1,2] + ((1:ℝ)/3) * thirdF91 f [0,0,1,1,1] + ((-1:ℝ)) * thirdF91 f [0,0,1,3] + ((-7:ℝ)/3) * integralMom (error f) [2,0,0,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,1] [] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,1,0,2] = thirdF91 f [0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,0,1,2,0] = thirdF91 f [0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * thirdF91 f [0,0,0,0,4] + ((-1:ℝ)) * thirdF91 f [0,0,1,4] + ((-8:ℝ)) * integralMom (error f) [0,0,0,4] = 0 := by
    have hv := thirdF_split91 hf hs [0,0] [4] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((-1:ℝ)) * thirdF91 f [0,0,2] + ((3:ℝ)/5) * thirdF91 f [0,0,3] + ((2:ℝ)/5) * thirdF91 f [0,1,2] = 0 := by
    have hv := thirdF_mass91 hf [0,0,2] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,2] = thirdF91 f [0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * thirdF91 f [0,0,2,2] + ((3:ℝ)/4) * thirdF91 f [0,0,2,3] + ((1:ℝ)/4) * thirdF91 f [0,1,2,2] = 0 := by
    have hv := thirdF_mass91 hf [0,0,2,2] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,3,2] = thirdF91 f [0,0,2,3] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [1,0,2,2] = thirdF91 f [0,1,2,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)) * thirdF91 f [0,0,0,1,2] + ((-1:ℝ)) * thirdF91 f [0,0,2,2] + ((-7:ℝ)/2) * integralMom (error f) [1,0,0,2] = 0 := by
    have hv := thirdF_split91 hf hs [0,0] [2] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,1,0,2] = thirdF91 f [0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)) * thirdF91 f [0,0,0,1,3] + ((-1:ℝ)) * thirdF91 f [0,0,2,3] + ((-4:ℝ)) * integralMom (error f) [1,0,0,3] = 0 := by
    have hv := thirdF_split91 hf hs [0,0] [3] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,1,0,3] = thirdF91 f [0,0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * thirdF91 f [0,0,3] + ((2:ℝ)/3) * thirdF91 f [0,0,4] + ((1:ℝ)/3) * thirdF91 f [0,1,3] = 0 := by
    have hv := thirdF_mass91 hf [0,0,3] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,3] = thirdF91 f [0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * thirdF91 f [0,0,4] + ((5:ℝ)/7) * thirdF91 f [0,0,5] + ((2:ℝ)/7) * thirdF91 f [0,1,4] = 0 := by
    have hv := thirdF_mass91 hf [0,0,4] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,4] = thirdF91 f [0,1,4] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * thirdF91 f [0,1] + ((2:ℝ)/3) * thirdF91 f [0,2] + ((1:ℝ)/3) * thirdF91 f [1,1] = 0 := by
    have hv := thirdF_mass91 hf [0,1] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * thirdF91 f [0,0,0,1,1,1] + ((-1:ℝ)) * thirdF91 f [0,1,1,1,1] + ((-8:ℝ)) * integralMom (error f) [0,0,1,1,1] = 0 := by
    have hv := thirdF_split91 hf hs [0] [1,1,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * thirdF91 f [0,1,1,2] + ((3:ℝ)/8) * thirdF91 f [0,1,1,3] + ((1:ℝ)/2) * thirdF91 f [0,1,2,2] + ((1:ℝ)/8) * thirdF91 f [1,1,1,2] = 0 := by
    have hv := thirdF_mass91 hf [0,1,1,2] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,2,1,2] = thirdF91 f [0,1,2,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  linear_combination ((-8269:ℝ)/2520) * row0 + ((229:ℝ)/630) * row1 + ((-1:ℝ)/315) * row2 + ((-157:ℝ)/18) * row3 + ((107:ℝ)/120) * row4 + ((-83:ℝ)/315) * row5 + ((-191:ℝ)/1260) * row6 + ((-157:ℝ)/30) * row7 + ((-2:ℝ)/5) * row8 + ((-1:ℝ)) * row9 + ((-181:ℝ)/4320) * row10 + ((-39:ℝ)/28) * row11

#print axioms third_block_02
end
end EHReflect.Moments

/- replay source K91ThirdBlock03 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_03 : ((202:ℝ)/315) * thirdF91 f [0,0,0,1,2] + ((187:ℝ)/1260) * thirdF91 f [0,0,0,1,3] + ((41:ℝ)/60) * thirdF91 f [0,0,0,3] + ((-77:ℝ)/60) * thirdF91 f [0,0,1,1] + ((-121:ℝ)/2520) * thirdF91 f [0,0,1,1,1] + ((1769:ℝ)/3360) * thirdF91 f [0,0,1,1,2] + ((-4:ℝ)/35) * thirdF91 f [0,0,1,3] + ((-1783:ℝ)/2520) * thirdF91 f [0,1,1,2] + ((-187:ℝ)/1260) * thirdF91 f [0,1,1,3] + ((77:ℝ)/60) * thirdF91 f [0,1,2] + ((-1769:ℝ)/3360) * thirdF91 f [0,1,2,2] + ((-41:ℝ)/60) * thirdF91 f [0,1,3] + ((8:ℝ)/35) * thirdF91 f [0,1,4] + ((2:ℝ)/3) * thirdF91 f [0,2] + ((1:ℝ)) * thirdF91 f [1] + ((1:ℝ)/3) * thirdF91 f [1,1] + ((77:ℝ)/60) * thirdF91 f [1,1,1] + ((-77:ℝ)/60) * thirdF91 f [1,1,2] + ((-1:ℝ)) * thirdF91 f [1,2] + ((-1:ℝ)) * thirdF91 f [2] + ((-202:ℝ)/45) * integralMom (error f) [0,0,1,2] + ((-374:ℝ)/315) * integralMom (error f) [0,0,1,3] + ((-41:ℝ)/10) * integralMom (error f) [0,0,3] + ((-2:ℝ)) * integralMom (error f) [0,1] + ((1:ℝ)) * integralMom (error f) [1,0] + ((77:ℝ)/24) * integralMom (error f) [1,0,1] + ((121:ℝ)/720) * integralMom (error f) [1,0,1,1] + ((-1769:ℝ)/840) * integralMom (error f) [1,0,1,2] + ((2:ℝ)/5) * integralMom (error f) [3,0,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * thirdF91 f [0,0,0,1,2] + ((-1:ℝ)) * thirdF91 f [0,1,1,2] + ((-7:ℝ)) * integralMom (error f) [0,0,1,2] = 0 := by
    have hv := thirdF_split91 hf hs [0,1] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,0,0,2] = thirdF91 f [0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row1 : ((1:ℝ)) * thirdF91 f [0,0,1,1,1] + ((-1:ℝ)) * thirdF91 f [0,1,1,2] + ((-7:ℝ)/2) * integralMom (error f) [1,0,1,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,1,1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,1,0,1] = thirdF91 f [0,0,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,1,1,1,0] = thirdF91 f [0,0,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * thirdF91 f [0,0,0,1,3] + ((-1:ℝ)) * thirdF91 f [0,1,1,3] + ((-8:ℝ)) * integralMom (error f) [0,0,1,3] = 0 := by
    have hv := thirdF_split91 hf hs [0,1] [3] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,0,0,3] = thirdF91 f [0,0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * thirdF91 f [0,0,1,1] + ((-1:ℝ)) * thirdF91 f [0,1,2] + ((-5:ℝ)/2) * integralMom (error f) [1,0,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,0,1] = thirdF91 f [0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,1,1,0] = thirdF91 f [0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * thirdF91 f [0,0,1,1,2] + ((-1:ℝ)) * thirdF91 f [0,1,2,2] + ((-4:ℝ)) * integralMom (error f) [1,0,1,2] = 0 := by
    have hv := thirdF_split91 hf hs [0,1,2] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,2,0,1] = thirdF91 f [0,0,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,1,2,1,0] = thirdF91 f [0,0,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)) * thirdF91 f [0,0,0,3] + ((-1:ℝ)) * thirdF91 f [0,1,3] + ((-6:ℝ)) * integralMom (error f) [0,0,3] = 0 := by
    have hv := thirdF_split91 hf hs [0] [3] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)/2) * thirdF91 f [0,0,1,3] + ((1:ℝ)/2) * thirdF91 f [0,1,1,2] + ((-1:ℝ)) * thirdF91 f [0,1,4] + ((-7:ℝ)/4) * integralMom (error f) [3,0,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,1] [] 3
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,0,3] = thirdF91 f [0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,1,2,1] = thirdF91 f [0,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p2 : thirdF91 f [0,1,3,0] = thirdF91 f [0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)) * thirdF91 f [0,0,1] + ((-1:ℝ)) * thirdF91 f [0,2] + ((-3:ℝ)/2) * integralMom (error f) [1,0] = 0 := by
    have hv := thirdF_split91 hf hs [0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,0] = thirdF91 f [0,0,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * thirdF91 f [1] + ((1:ℝ)) * thirdF91 f [2] = 0 := by
    have hv := thirdF_mass91 hf [1] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * thirdF91 f [1,1] + ((1:ℝ)) * thirdF91 f [1,2] = 0 := by
    have hv := thirdF_mass91 hf [1,1] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [2,1] = thirdF91 f [1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * thirdF91 f [0,0,1] + ((-1:ℝ)) * thirdF91 f [1,1] + ((-3:ℝ)) * integralMom (error f) [0,1] = 0 := by
    have hv := thirdF_split91 hf hs [1] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,0] = thirdF91 f [0,0,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * thirdF91 f [1,1,1] + ((1:ℝ)) * thirdF91 f [1,1,2] = 0 := by
    have hv := thirdF_mass91 hf [1,1,1] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,2,1] = thirdF91 f [1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [2,1,1] = thirdF91 f [1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  linear_combination ((202:ℝ)/315) * row0 + ((-121:ℝ)/2520) * row1 + ((187:ℝ)/1260) * row2 + ((-77:ℝ)/60) * row3 + ((1769:ℝ)/3360) * row4 + ((41:ℝ)/60) * row5 + ((-8:ℝ)/35) * row6 + ((-2:ℝ)/3) * row7 + ((-1:ℝ)) * row8 + ((-1:ℝ)) * row9 + ((2:ℝ)/3) * row10 + ((-77:ℝ)/60) * row11

#print axioms third_block_03
end
end EHReflect.Moments

/- replay source K91ThirdBlock04 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_04 : ((77:ℝ)/60) * thirdF91 f [0,0,1,1] + ((335:ℝ)/1512) * thirdF91 f [0,0,1,1,1] + ((-1033:ℝ)/3024) * thirdF91 f [0,0,1,1,2] + ((-77:ℝ)/60) * thirdF91 f [0,0,1,2] + ((-867:ℝ)/280) * thirdF91 f [0,0,1,3] + ((167:ℝ)/112) * thirdF91 f [0,0,1,4] + ((-157:ℝ)/18) * thirdF91 f [0,0,2] + ((1583:ℝ)/2520) * thirdF91 f [0,0,2,2] + ((-109:ℝ)/2016) * thirdF91 f [0,1,1,1,1] + ((-77:ℝ)/60) * thirdF91 f [1,1,1] + ((39:ℝ)/224) * thirdF91 f [1,1,1,2] + ((77:ℝ)/60) * thirdF91 f [1,1,2] + ((4:ℝ)/35) * thirdF91 f [1,1,3] + ((1:ℝ)) * thirdF91 f [1,2] + ((-1583:ℝ)/2520) * thirdF91 f [1,2,2] + ((167:ℝ)/112) * thirdF91 f [1,2,3] + ((139:ℝ)/30) * thirdF91 f [1,3] + ((139:ℝ)/45) * thirdF91 f [2,2] + ((-77:ℝ)/12) * integralMom (error f) [0,1,1] + ((-335:ℝ)/216) * integralMom (error f) [0,1,1,1] + ((1033:ℝ)/378) * integralMom (error f) [0,1,1,2] + ((77:ℝ)/10) * integralMom (error f) [0,1,2] + ((867:ℝ)/40) * integralMom (error f) [0,1,3] + ((-167:ℝ)/14) * integralMom (error f) [0,1,4] + ((314:ℝ)/9) * integralMom (error f) [0,2] + ((-1583:ℝ)/360) * integralMom (error f) [0,2,2] + ((109:ℝ)/504) * integralMom (error f) [1,1,1,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * thirdF91 f [0,0,1,1] + ((-1:ℝ)) * thirdF91 f [1,1,1] + ((-5:ℝ)) * integralMom (error f) [0,1,1] = 0 := by
    have hv := thirdF_split91 hf hs [] [1,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * thirdF91 f [1,1,1,1] + ((1:ℝ)) * thirdF91 f [1,1,1,2] = 0 := by
    have hv := thirdF_mass91 hf [1,1,1,1] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,1,2,1] = thirdF91 f [1,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [1,2,1,1] = thirdF91 f [1,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p2 : thirdF91 f [2,1,1,1] = thirdF91 f [1,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * thirdF91 f [0,0,1,1,1] + ((-1:ℝ)) * thirdF91 f [1,1,1,1] + ((-7:ℝ)) * integralMom (error f) [0,1,1,1] = 0 := by
    have hv := thirdF_split91 hf hs [] [1,1,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * thirdF91 f [0,0,1,1,2] + ((-1:ℝ)) * thirdF91 f [1,1,1,2] + ((-8:ℝ)) * integralMom (error f) [0,1,1,2] = 0 := by
    have hv := thirdF_split91 hf hs [1] [1,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,0,1,2] = thirdF91 f [0,0,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * thirdF91 f [0,1,1,1,1] + ((-1:ℝ)) * thirdF91 f [1,1,1,2] + ((-4:ℝ)) * integralMom (error f) [1,1,1,1] = 0 := by
    have hv := thirdF_split91 hf hs [1,1,1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,1,1,0,1] = thirdF91 f [0,1,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [1,1,1,1,0] = thirdF91 f [0,1,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)) * thirdF91 f [0,0,1,2] + ((-1:ℝ)) * thirdF91 f [1,1,2] + ((-6:ℝ)) * integralMom (error f) [0,1,2] = 0 := by
    have hv := thirdF_split91 hf hs [1] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,0,2] = thirdF91 f [0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * thirdF91 f [1,1,3] + ((1:ℝ)/2) * thirdF91 f [1,1,4] + ((1:ℝ)/2) * thirdF91 f [1,2,3] = 0 := by
    have hv := thirdF_mass91 hf [1,1,3] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [2,1,3] = thirdF91 f [1,2,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)) * thirdF91 f [0,0,1,3] + ((-1:ℝ)) * thirdF91 f [1,1,3] + ((-7:ℝ)) * integralMom (error f) [0,1,3] = 0 := by
    have hv := thirdF_split91 hf hs [] [1,3] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)) * thirdF91 f [0,0,1,4] + ((-1:ℝ)) * thirdF91 f [1,1,4] + ((-8:ℝ)) * integralMom (error f) [0,1,4] = 0 := by
    have hv := thirdF_split91 hf hs [] [1,4] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * thirdF91 f [1,2] + ((3:ℝ)/5) * thirdF91 f [1,3] + ((2:ℝ)/5) * thirdF91 f [2,2] = 0 := by
    have hv := thirdF_mass91 hf [1,2] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * thirdF91 f [0,0,2] + ((-1:ℝ)) * thirdF91 f [1,2] + ((-4:ℝ)) * integralMom (error f) [0,2] = 0 := by
    have hv := thirdF_split91 hf hs [] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row11 : ((1:ℝ)) * thirdF91 f [0,0,2,2] + ((-1:ℝ)) * thirdF91 f [1,2,2] + ((-7:ℝ)) * integralMom (error f) [0,2,2] = 0 := by
    have hv := thirdF_split91 hf hs [] [2,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((77:ℝ)/60) * row0 + ((-335:ℝ)/1512) * row1 + ((335:ℝ)/1512) * row2 + ((-1033:ℝ)/3024) * row3 + ((-109:ℝ)/2016) * row4 + ((-77:ℝ)/60) * row5 + ((167:ℝ)/56) * row6 + ((-867:ℝ)/280) * row7 + ((167:ℝ)/112) * row8 + ((139:ℝ)/18) * row9 + ((-157:ℝ)/18) * row10 + ((1583:ℝ)/2520) * row11

#print axioms third_block_04
end
end EHReflect.Moments

/- replay source K91ThirdBlock05 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_05 : ((139:ℝ)/45) * thirdF91 f [0,0,4] + ((2:ℝ)/7) * thirdF91 f [0,0,5] + ((-1:ℝ)) * thirdF91 f [0,1] + ((-1727:ℝ)/2520) * thirdF91 f [0,1,1,2] + ((167:ℝ)/112) * thirdF91 f [0,1,1,3] + ((397:ℝ)/180) * thirdF91 f [0,1,2] + ((1:ℝ)) * thirdF91 f [0,1,2,2] + ((437:ℝ)/180) * thirdF91 f [0,1,3] + ((-4:ℝ)/35) * thirdF91 f [0,1,4] + ((-4:ℝ)/35) * thirdF91 f [1,1,3] + ((1583:ℝ)/2520) * thirdF91 f [1,2,2] + ((-167:ℝ)/112) * thirdF91 f [1,2,3] + ((-139:ℝ)/30) * thirdF91 f [1,3] + ((1:ℝ)) * thirdF91 f [2] + ((-139:ℝ)/45) * thirdF91 f [2,2] + ((-1:ℝ)) * thirdF91 f [2,2,2] + ((-4:ℝ)) * integralMom (error f) [0,0] + ((2:ℝ)) * integralMom (error f) [0,1] + ((-278:ℝ)/15) * integralMom (error f) [0,4] + ((-2:ℝ)) * integralMom (error f) [0,5] + ((1:ℝ)) * integralMom (error f) [1] + ((2:ℝ)) * integralMom (error f) [1,0] + ((1727:ℝ)/720) * integralMom (error f) [1,1,2] + ((-167:ℝ)/28) * integralMom (error f) [1,1,3] + ((-397:ℝ)/72) * integralMom (error f) [1,2] + ((-4:ℝ)) * integralMom (error f) [1,2,2] + ((-437:ℝ)/60) * integralMom (error f) [1,3] + ((2:ℝ)/5) * integralMom (error f) [4,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * thirdF91 f [0,1,1,2] + ((-1:ℝ)) * thirdF91 f [1,2,2] + ((-7:ℝ)/2) * integralMom (error f) [1,1,2] = 0 := by
    have hv := thirdF_split91 hf hs [1] [2] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,1,2] = thirdF91 f [0,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [1,1,0,2] = thirdF91 f [0,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row1 : ((1:ℝ)) * thirdF91 f [0,1,1,3] + ((-1:ℝ)) * thirdF91 f [1,2,3] + ((-4:ℝ)) * integralMom (error f) [1,1,3] = 0 := by
    have hv := thirdF_split91 hf hs [1] [3] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,1,3] = thirdF91 f [0,1,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [1,1,0,3] = thirdF91 f [0,1,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row2 : ((-1:ℝ)) * thirdF91 f [1,3] + ((2:ℝ)/3) * thirdF91 f [1,4] + ((1:ℝ)/3) * thirdF91 f [2,3] = 0 := by
    have hv := thirdF_mass91 hf [1,3] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * thirdF91 f [0,0,4] + ((-1:ℝ)) * thirdF91 f [1,4] + ((-6:ℝ)) * integralMom (error f) [0,4] = 0 := by
    have hv := thirdF_split91 hf hs [] [4] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * thirdF91 f [0,0,5] + ((-1:ℝ)) * thirdF91 f [1,5] + ((-7:ℝ)) * integralMom (error f) [0,5] = 0 := by
    have hv := thirdF_split91 hf hs [] [5] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((2:ℝ)/5) * thirdF91 f [0,1,4] + ((2:ℝ)/5) * thirdF91 f [1,1,3] + ((1:ℝ)/5) * thirdF91 f [1,2,2] + ((-1:ℝ)) * thirdF91 f [1,5] + ((-7:ℝ)/5) * integralMom (error f) [4,1] = 0 := by
    have hv := thirdF_split91 hf hs [1] [] 4
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,4] = thirdF91 f [0,1,4] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [1,3,1] = thirdF91 f [1,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    have p2 : thirdF91 f [1,4,0] = thirdF91 f [0,1,4] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)) * thirdF91 f [0,1] + ((-1:ℝ)) * thirdF91 f [2] + ((-1:ℝ)) * integralMom (error f) [1] = 0 := by
    have hv := thirdF_split91 hf hs [] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0] = thirdF91 f [0,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * thirdF91 f [2,2] + ((1:ℝ)) * thirdF91 f [2,3] = 0 := by
    have hv := thirdF_mass91 hf [2,2] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [3,2] = thirdF91 f [2,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)) * thirdF91 f [0,1,2] + ((-1:ℝ)) * thirdF91 f [2,2] + ((-5:ℝ)/2) * integralMom (error f) [1,2] = 0 := by
    have hv := thirdF_split91 hf hs [] [2] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,2] = thirdF91 f [0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)) * thirdF91 f [0,1,2,2] + ((-1:ℝ)) * thirdF91 f [2,2,2] + ((-4:ℝ)) * integralMom (error f) [1,2,2] = 0 := by
    have hv := thirdF_split91 hf hs [2] [2] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [2,0,1,2] = thirdF91 f [0,1,2,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [2,1,0,2] = thirdF91 f [0,1,2,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * thirdF91 f [0,1,3] + ((-1:ℝ)) * thirdF91 f [2,3] + ((-3:ℝ)) * integralMom (error f) [1,3] = 0 := by
    have hv := thirdF_split91 hf hs [] [3] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,3] = thirdF91 f [0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (error f) [0,0] + ((1:ℝ)/2) * integralMom (error f) [0,1] + ((1:ℝ)/2) * integralMom (error f) [1,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((-1727:ℝ)/2520) * row0 + ((167:ℝ)/112) * row1 + ((139:ℝ)/30) * row2 + ((139:ℝ)/45) * row3 + ((2:ℝ)/7) * row4 + ((-2:ℝ)/7) * row5 + ((-1:ℝ)) * row6 + ((53:ℝ)/60) * row7 + ((397:ℝ)/180) * row8 + ((1:ℝ)) * row9 + ((437:ℝ)/180) * row10 + ((4:ℝ)) * row11

#print axioms third_block_05
end
end EHReflect.Moments

/- replay source K91ThirdBlock06 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_06 : ((7:ℝ)/72) * integralMom (error f) [0,0,0,0,0,0,0] + ((379:ℝ)/945) * integralMom (error f) [0,0,0,0,0,0,1] + ((-17:ℝ)/24) * integralMom (error f) [0,0,0,0,0,1] + ((-46:ℝ)/105) * integralMom (error f) [0,0,0,0,0,2] + ((79:ℝ)/18) * integralMom (error f) [0,0,0,0,1] + ((2929:ℝ)/1890) * integralMom (error f) [0,0,0,0,1,1] + ((58:ℝ)/135) * integralMom (error f) [0,0,0,0,2] + ((133:ℝ)/90) * integralMom (error f) [0,0,0,1,1] + ((-431:ℝ)/315) * integralMom (error f) [0,0,0,1,2] + ((-79:ℝ)/18) * integralMom (error f) [0,0,0,2] + ((2:ℝ)/45) * integralMom (error f) [0,0,0,3] + ((-8:ℝ)/315) * integralMom (error f) [0,0,0,4] + ((-3:ℝ)/2) * integralMom (error f) [0,0,1] + ((-335:ℝ)/36) * integralMom (error f) [0,0,1,1] + ((-13:ℝ)/90) * integralMom (error f) [0,0,1,1,1] + ((265:ℝ)/54) * integralMom (error f) [0,0,1,2] + ((-4:ℝ)/315) * integralMom (error f) [0,0,1,3] + ((3:ℝ)/4) * integralMom (error f) [0,0,2] + ((3:ℝ)/8) * integralMom (error f) [0,1,1] + ((335:ℝ)/216) * integralMom (error f) [0,1,1,1] + ((-2:ℝ)/315) * integralMom (error f) [1,0,0,3] + ((3:ℝ)/8) * integralMom (error f) [1,0,1] + ((335:ℝ)/216) * integralMom (error f) [1,0,1,1] + ((-7:ℝ)/12) * integralMom (side (error f)) [0,0,0,0,0,0] + ((7:ℝ)/27) * integralMom (side (error f)) [0,0,0,0,0,1] + ((133:ℝ)/15) * integralMom (side (error f)) [0,0,0,0,1] + ((-91:ℝ)/90) * integralMom (side (error f)) [0,0,0,1,1] + ((-70:ℝ)/9) * integralMom (side (error f)) [0,0,0,2] + ((-395:ℝ)/36) * integralMom (side (error f)) [0,1,0,0] + ((-13:ℝ)/5) * integralMom (side (error f)) [0,1,0,0,0] + ((-23:ℝ)/15) * integralMom (side (error f)) [0,1,0,0,0,0] + ((-431:ℝ)/90) * integralMom (side (error f)) [0,1,0,0,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [0,0,0,0,0,1] + ((-6:ℝ)) * integralMom (side (error f)) [0,0,0,0,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [0,0,0,0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row1 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [0,0,0,0,0,2] + ((-7:ℝ)/2) * integralMom (side (error f)) [0,1,0,0,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [0,0,0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,0,0,0,0,1,0] = integralMom (error f) [0,0,0,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [0,0,0,0,1,1] + ((-7:ℝ)) * integralMom (side (error f)) [0,0,0,0,0,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [0,0,0] [1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [0,0,0,0,2] + ((-3:ℝ)) * integralMom (side (error f)) [0,1,0,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [0,0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,0,0,0,1,0] = integralMom (error f) [0,0,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [0,0,0,1,1] + ((-6:ℝ)) * integralMom (side (error f)) [0,0,0,0,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [0,0] [1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,1,1] + ((-1:ℝ)) * integralMom (error f) [0,0,0,1,2] + ((-7:ℝ)/2) * integralMom (side (error f)) [0,1,0,0,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [0,0,1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,0,0,1,0,1] = integralMom (error f) [0,0,0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [0,0,0,1,1,0] = integralMom (error f) [0,0,0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [0,0,0,2] + ((-5:ℝ)/2) * integralMom (side (error f)) [0,1,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,0,0,1,0] = integralMom (error f) [0,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * integralMom (error f) [0,0,0,3] + ((4:ℝ)/7) * integralMom (error f) [0,0,0,4] + ((2:ℝ)/7) * integralMom (error f) [0,0,1,3] + ((1:ℝ)/7) * integralMom (error f) [1,0,0,3] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,0,0,3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,3] = integralMom (error f) [0,0,1,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * integralMom (error f) [0,0,1] + ((1:ℝ)/2) * integralMom (error f) [0,0,2] + ((1:ℝ)/4) * integralMom (error f) [0,1,1] + ((1:ℝ)/4) * integralMom (error f) [1,0,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,0,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * integralMom (error f) [0,0,1,1] + ((2:ℝ)/3) * integralMom (error f) [0,0,1,2] + ((1:ℝ)/6) * integralMom (error f) [0,1,1,1] + ((1:ℝ)/6) * integralMom (error f) [1,0,1,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,0,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,0,2,1] = integralMom (error f) [0,0,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,1,1] + ((-1:ℝ)) * integralMom (error f) [0,0,1,1,1] + ((-7:ℝ)) * integralMom (side (error f)) [0,0,0,1,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [0] [1,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row11 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,2] + ((-1:ℝ)) * integralMom (error f) [0,0,1,2] + ((-6:ℝ)) * integralMom (side (error f)) [0,0,0,2] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [0] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((7:ℝ)/72) * row0 + ((46:ℝ)/105) * row1 + ((-1:ℝ)/27) * row2 + ((13:ℝ)/15) * row3 + ((-133:ℝ)/90) * row4 + ((431:ℝ)/315) * row5 + ((79:ℝ)/18) * row6 + ((-2:ℝ)/45) * row7 + ((3:ℝ)/2) * row8 + ((335:ℝ)/36) * row9 + ((13:ℝ)/90) * row10 + ((35:ℝ)/27) * row11

#print axioms third_block_06
end
end EHReflect.Moments

/- replay source K91ThirdBlock07 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_07 : ((-43:ℝ)/6) * integralMom (error f) [0,0,0,1] + ((-583:ℝ)/1512) * integralMom (error f) [0,0,0,1,2] + ((1:ℝ)) * integralMom (error f) [0,0,1] + ((911:ℝ)/90) * integralMom (error f) [0,0,1,1] + ((-1121:ℝ)/1890) * integralMom (error f) [0,0,1,1,1] + ((6:ℝ)/5) * integralMom (error f) [0,0,1,3] + ((-77:ℝ)/6) * integralMom (error f) [0,0,2] + ((2263:ℝ)/840) * integralMom (error f) [0,0,2,2] + ((12:ℝ)) * integralMom (error f) [0,0,3] + ((-110:ℝ)/27) * integralMom (error f) [0,1,1,2] + ((14:ℝ)/5) * integralMom (error f) [0,1,2] + ((-867:ℝ)/40) * integralMom (error f) [0,1,3] + ((2309:ℝ)/210) * integralMom (error f) [0,1,4] + ((-151:ℝ)/6) * integralMom (error f) [0,2] + ((1583:ℝ)/360) * integralMom (error f) [0,2,2] + ((-7:ℝ)/5) * integralMom (error f) [0,2,3] + ((145:ℝ)/8) * integralMom (error f) [0,3] + ((4:ℝ)) * integralMom (error f) [1,0,2] + ((-803:ℝ)/540) * integralMom (error f) [1,1,2] + ((6197:ℝ)/2520) * integralMom (error f) [1,1,3] + ((145:ℝ)/24) * integralMom (error f) [1,2] + ((-7961:ℝ)/7560) * integralMom (error f) [1,2,2] + ((-1321:ℝ)/54) * integralMom (side (error f)) [0,0,1,2] + ((-3:ℝ)/2) * integralMom (side (error f)) [0,1] + ((43:ℝ)/3) * integralMom (side (error f)) [0,1,0] + ((2263:ℝ)/240) * integralMom (side (error f)) [0,1,0,2] + ((-911:ℝ)/36) * integralMom (side (error f)) [0,1,1] + ((1121:ℝ)/270) * integralMom (side (error f)) [0,2,0,1] + ((73:ℝ)/36) * integralMom (side (error f)) [0,3,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((2:ℝ)/3) * integralMom (error f) [0,0,0,1,2] + ((1:ℝ)/3) * integralMom (error f) [0,0,1,1,1] + ((-1:ℝ)) * integralMom (error f) [0,0,1,3] + ((-7:ℝ)/3) * integralMom (side (error f)) [0,2,0,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [0,1] [] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,0,1,0,2] = integralMom (error f) [0,0,0,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [0,0,1,2,0] = integralMom (error f) [0,0,0,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (error f) [0,0,2] + ((3:ℝ)/5) * integralMom (error f) [0,0,3] + ((1:ℝ)/5) * integralMom (error f) [0,1,2] + ((1:ℝ)/5) * integralMom (error f) [1,0,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,0,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * integralMom (error f) [0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [0,0,2] + ((-2:ℝ)) * integralMom (side (error f)) [0,1,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,0,1,0] = integralMom (error f) [0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * integralMom (error f) [0,0,0,1,2] + ((-1:ℝ)) * integralMom (error f) [0,0,2,2] + ((-7:ℝ)/2) * integralMom (side (error f)) [0,1,0,2] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [0] [2] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,0,1,0,2] = integralMom (error f) [0,0,0,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * integralMom (error f) [0,0,0,1,2] + ((-1:ℝ)) * integralMom (error f) [0,1,1,2] + ((-7:ℝ)) * integralMom (side (error f)) [0,0,1,2] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [] [1,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((-1:ℝ)) * integralMom (error f) [0,1,2] + ((1:ℝ)/2) * integralMom (error f) [0,1,3] + ((1:ℝ)/3) * integralMom (error f) [0,2,2] + ((1:ℝ)/6) * integralMom (error f) [1,1,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,1,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)) * integralMom (error f) [0,0,1,1] + ((-1:ℝ)) * integralMom (error f) [0,1,2] + ((-5:ℝ)/2) * integralMom (side (error f)) [0,1,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,1] = integralMom (error f) [0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [0,1,1,0] = integralMom (error f) [0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * integralMom (error f) [0,1,3] + ((4:ℝ)/7) * integralMom (error f) [0,1,4] + ((2:ℝ)/7) * integralMom (error f) [0,2,3] + ((1:ℝ)/7) * integralMom (error f) [1,1,3] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,1,3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)/2) * integralMom (error f) [0,0,1,3] + ((1:ℝ)/2) * integralMom (error f) [0,1,1,2] + ((-1:ℝ)) * integralMom (error f) [0,1,4] + ((-7:ℝ)/4) * integralMom (side (error f)) [0,3,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [1] [] 3
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,3] = integralMom (error f) [0,0,1,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [0,1,2,1] = integralMom (error f) [0,1,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p2 : integralMom (error f) [0,1,3,0] = integralMom (error f) [0,0,1,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * integralMom (error f) [0,2] + ((3:ℝ)/4) * integralMom (error f) [0,3] + ((1:ℝ)/4) * integralMom (error f) [1,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * integralMom (error f) [0,0,1] + ((-1:ℝ)) * integralMom (error f) [0,2] + ((-3:ℝ)/2) * integralMom (side (error f)) [0,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0] = integralMom (error f) [0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (error f) [0,2,2] + ((6:ℝ)/7) * integralMom (error f) [0,2,3] + ((1:ℝ)/7) * integralMom (error f) [1,2,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,2,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,3,2] = integralMom (error f) [0,2,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  linear_combination ((-1121:ℝ)/630) * row0 + ((20:ℝ)) * row1 + ((-43:ℝ)/6) * row2 + ((-2263:ℝ)/840) * row3 + ((1321:ℝ)/378) * row4 + ((-803:ℝ)/90) * row5 + ((911:ℝ)/90) * row6 + ((6197:ℝ)/360) * row7 + ((-73:ℝ)/63) * row8 + ((145:ℝ)/6) * row9 + ((1:ℝ)) * row10 + ((-7961:ℝ)/1080) * row11

#print axioms third_block_07
end
end EHReflect.Moments

/- replay source K91ThirdBlock08 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_08 : ((4:ℝ)) * integralMom (error f) [0,0] + ((-7:ℝ)/72) * integralMom (error f) [0,0,0,0,0,0,0] + ((1:ℝ)/18) * integralMom (error f) [0,0,0,0,0,0,1] + ((145:ℝ)/12) * integralMom (error f) [0,0,2] + ((-213:ℝ)/20) * integralMom (error f) [0,0,3] + ((4:ℝ)/3) * integralMom (error f) [0,0,5] + ((145:ℝ)/24) * integralMom (error f) [0,1,1] + ((-213:ℝ)/20) * integralMom (error f) [0,1,2] + ((4:ℝ)/3) * integralMom (error f) [0,1,4] + ((4:ℝ)/3) * integralMom (error f) [0,2,3] + ((-145:ℝ)/8) * integralMom (error f) [0,3] + ((133:ℝ)/10) * integralMom (error f) [0,4] + ((2:ℝ)) * integralMom (error f) [0,5] + ((-1:ℝ)) * integralMom (error f) [1] + ((-3:ℝ)) * integralMom (error f) [1,0] + ((-43:ℝ)/6) * integralMom (error f) [1,0,0,0] + ((-1:ℝ)) * integralMom (error f) [1,0,0,0,0] + ((7:ℝ)/72) * integralMom (error f) [1,0,0,0,0,0] + ((-1:ℝ)/18) * integralMom (error f) [1,0,0,0,0,1] + ((2:ℝ)/3) * integralMom (error f) [1,0,0,0,1] + ((43:ℝ)/10) * integralMom (error f) [1,0,0,1] + ((1:ℝ)) * integralMom (error f) [1,1] + ((4:ℝ)/3) * integralMom (error f) [1,4] + ((2:ℝ)/3) * integralMom (error f) [1,5] + ((-3:ℝ)) * integralMom (error f) [2] + ((2:ℝ)) * integralMom (error f) [2,0] + ((43:ℝ)/15) * integralMom (error f) [2,0,0,0] + ((1:ℝ)/3) * integralMom (error f) [2,0,0,0,0] + ((-4:ℝ)) * integralMom (error (error f)) [0] + ((7:ℝ)/12) * integralMom (error (error f)) [0,0,0,0,0,0] + ((-7:ℝ)/18) * integralMom (error (error f)) [0,0,0,0,0,1] + ((-145:ℝ)/6) * integralMom (side (error f)) [0,2] + ((213:ℝ)/8) * integralMom (side (error f)) [0,3] + ((-14:ℝ)/3) * integralMom (side (error f)) [0,5] ≤ ((0:ℝ))*δ := by
  have row0 : ((2:ℝ)/3) * integralMom (error f) [0,0,2] + ((1:ℝ)/3) * integralMom (error f) [0,1,1] + ((-1:ℝ)) * integralMom (error f) [0,3] + ((-4:ℝ)/3) * integralMom (side (error f)) [0,2] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [] [] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,2,0] = integralMom (error f) [0,0,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (error f) [0,4] + ((5:ℝ)/6) * integralMom (error f) [0,5] + ((1:ℝ)/6) * integralMom (error f) [1,4] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,4]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)/2) * integralMom (error f) [0,0,3] + ((1:ℝ)/2) * integralMom (error f) [0,1,2] + ((-1:ℝ)) * integralMom (error f) [0,4] + ((-5:ℝ)/4) * integralMom (side (error f)) [0,3] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [] [] 3
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,2,1] = integralMom (error f) [0,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [0,3,0] = integralMom (error f) [0,0,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row3 : ((-1:ℝ)) * integralMom (error f) [0,5] + ((6:ℝ)/7) * integralMom (error f) [0,6] + ((1:ℝ)/7) * integralMom (error f) [1,5] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,5]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)/3) * integralMom (error f) [0,0,5] + ((1:ℝ)/3) * integralMom (error f) [0,1,4] + ((1:ℝ)/3) * integralMom (error f) [0,2,3] + ((-1:ℝ)) * integralMom (error f) [0,6] + ((-7:ℝ)/6) * integralMom (side (error f)) [0,5] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [] [] 5
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,3,2] = integralMom (error f) [0,2,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [0,4,1] = integralMom (error f) [0,1,4] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p2 : integralMom (error f) [0,5,0] = integralMom (error f) [0,0,5] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row5 : ((-1:ℝ)) * integralMom (error f) [1] + ((1:ℝ)) * integralMom (error f) [2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)) * integralMom (error f) [0,0] + ((-1:ℝ)) * integralMom (error f) [1] + ((-1:ℝ)) * integralMom (error (error f)) [0] = 0 := by
    have hv := source_marked_head91 hf.error_all [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * integralMom (error f) [1,0] + ((1:ℝ)/3) * integralMom (error f) [1,1] + ((2:ℝ)/3) * integralMom (error f) [2,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * integralMom (error f) [1,0,0,0] + ((3:ℝ)/5) * integralMom (error f) [1,0,0,1] + ((2:ℝ)/5) * integralMom (error f) [2,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,0,1,0] = integralMom (error f) [1,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p1 : integralMom (error f) [1,1,0,0] = integralMom (error f) [1,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * integralMom (error f) [1,0,0,0,0] + ((2:ℝ)/3) * integralMom (error f) [1,0,0,0,1] + ((1:ℝ)/3) * integralMom (error f) [2,0,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,0,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,0,0,1,0] = integralMom (error f) [1,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p1 : integralMom (error f) [1,0,1,0,0] = integralMom (error f) [1,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p2 : integralMom (error f) [1,1,0,0,0] = integralMom (error f) [1,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [1,0,0,0,0,0] + ((-6:ℝ)) * integralMom (error (error f)) [0,0,0,0,0,0] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0,0,0] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row11 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [1,0,0,0,0,1] + ((-7:ℝ)) * integralMom (error (error f)) [0,0,0,0,0,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0,0,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((145:ℝ)/8) * row0 + ((8:ℝ)) * row1 + ((-213:ℝ)/10) * row2 + ((14:ℝ)/3) * row3 + ((4:ℝ)) * row4 + ((-3:ℝ)) * row5 + ((4:ℝ)) * row6 + ((3:ℝ)) * row7 + ((43:ℝ)/6) * row8 + ((1:ℝ)) * row9 + ((-7:ℝ)/72) * row10 + ((1:ℝ)/18) * row11

#print axioms third_block_08
end
end EHReflect.Moments

/- replay source K91ThirdBlock09 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_09 : ((-1:ℝ)/6) * integralMom (error f) [0,0,0,0,0,1] + ((46:ℝ)/105) * integralMom (error f) [0,0,0,0,0,2] + ((-409:ℝ)/180) * integralMom (error f) [0,0,0,0,2] + ((8:ℝ)/15) * integralMom (error f) [0,0,0,0,3] + ((343:ℝ)/360) * integralMom (error f) [0,0,0,1,2] + ((-79:ℝ)/36) * integralMom (error f) [1,0,0,0,0] + ((-76:ℝ)/135) * integralMom (error f) [1,0,0,0,0,0] + ((-863:ℝ)/3780) * integralMom (error f) [1,0,0,0,0,0,0] + ((1003:ℝ)/3780) * integralMom (error f) [1,0,0,0,0,1] + ((17:ℝ)/30) * integralMom (error f) [1,0,0,0,1] + ((-2:ℝ)/315) * integralMom (error f) [1,0,0,0,2] + ((79:ℝ)/36) * integralMom (error f) [1,0,0,1] + ((259:ℝ)/180) * integralMom (error f) [1,0,0,1,1] + ((-83:ℝ)/90) * integralMom (error f) [1,0,0,2] + ((-8:ℝ)/15) * integralMom (error f) [1,0,0,3] + ((-233:ℝ)/504) * integralMom (error f) [1,0,1,2] + ((259:ℝ)/270) * integralMom (error f) [2,0,0,0,1] + ((1:ℝ)) * integralMom (error (error f)) [0,0,0,0,1] + ((-46:ℝ)/15) * integralMom (error (error f)) [0,0,0,0,2] + ((409:ℝ)/30) * integralMom (error (error f)) [0,0,0,2] + ((-56:ℝ)/15) * integralMom (error (error f)) [0,0,0,3] + ((-2401:ℝ)/360) * integralMom (error (error f)) [0,0,1,2] + ((395:ℝ)/36) * integralMom (side (error f)) [0,1,0,0] + ((152:ℝ)/45) * integralMom (side (error f)) [0,1,0,0,0] + ((863:ℝ)/540) * integralMom (side (error f)) [0,1,0,0,0,0] + ((103:ℝ)/30) * integralMom (side (error f)) [0,1,0,2] + ((-115:ℝ)/12) * integralMom (side (error f)) [1,1,0,0] + ((-7:ℝ)/54) * integralMom (side (error f)) [1,1,0,0,0] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * integralMom (error f) [1,0,0,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [1,0,0,0,0,1] + ((-7:ℝ)) * integralMom (side (error f)) [0,1,0,0,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0,0,0,0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,0,0,0,0] = integralMom (side (error f)) [0,1,0,0,0,0] := by
      calc
        _ = integralMom (side (error f)) [1,0,0,0,0,0] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [0,0,0,0]
    simp only [p0] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (error f) [1,0,0,0,1] + ((2:ℝ)/7) * integralMom (error f) [1,0,0,0,2] + ((3:ℝ)/7) * integralMom (error f) [1,0,0,1,1] + ((2:ℝ)/7) * integralMom (error f) [2,0,0,0,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,0,0,0,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,0,1,0,1] = integralMom (error f) [1,0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p1 : integralMom (error f) [1,1,0,0,1] = integralMom (error f) [1,0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [1,0,0,0,1] + ((-6:ℝ)) * integralMom (error (error f)) [0,0,0,0,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * integralMom (error f) [1,0,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [1,0,0,0,1] + ((-6:ℝ)) * integralMom (side (error f)) [0,1,0,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0,0,0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,0,0,0] = integralMom (side (error f)) [0,1,0,0,0] := by
      calc
        _ = integralMom (side (error f)) [1,0,0,0,0] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [0,0,0]
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,0,2] + ((-1:ℝ)) * integralMom (error f) [1,0,0,0,2] + ((-7:ℝ)) * integralMom (error (error f)) [0,0,0,0,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)) * integralMom (error f) [1,0,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [1,0,0,0,2] + ((-7:ℝ)/2) * integralMom (side (error f)) [1,1,0,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0,0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,0,0,0,1,0] = integralMom (error f) [1,0,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)) * integralMom (error f) [1,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [1,0,0,1] + ((-5:ℝ)) * integralMom (side (error f)) [0,1,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0,0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,0,0] = integralMom (side (error f)) [0,1,0,0] := by
      calc
        _ = integralMom (side (error f)) [1,0,0,0] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [0,0]
    simp only [p0] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,2] + ((-1:ℝ)) * integralMom (error f) [1,0,0,2] + ((-6:ℝ)) * integralMom (error (error f)) [0,0,0,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)) * integralMom (error f) [1,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [1,0,0,2] + ((-3:ℝ)) * integralMom (side (error f)) [1,1,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,0,0,1,0] = integralMom (error f) [1,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,3] + ((-1:ℝ)) * integralMom (error f) [1,0,0,3] + ((-7:ℝ)) * integralMom (error (error f)) [0,0,0,3] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,3] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * integralMom (error f) [0,0,0,1,2] + ((-1:ℝ)) * integralMom (error f) [1,0,1,2] + ((-7:ℝ)) * integralMom (error (error f)) [0,0,1,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,1,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row11 : ((1:ℝ)) * integralMom (error f) [1,0,0,0,2] + ((-1:ℝ)) * integralMom (error f) [1,0,1,2] + ((-7:ℝ)) * integralMom (side (error f)) [0,1,0,2] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,0,2] = integralMom (side (error f)) [0,1,0,2] := by
      calc
        _ = integralMom (side (error f)) [1,0,0,2] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [0,2]
    simp only [p0] at hv
    linarith only [hv]
  linear_combination ((-863:ℝ)/3780) * row0 + ((1813:ℝ)/540) * row1 + ((-1:ℝ)/6) * row2 + ((-76:ℝ)/135) * row3 + ((46:ℝ)/105) * row4 + ((1:ℝ)/27) * row5 + ((-79:ℝ)/36) * row6 + ((-409:ℝ)/180) * row7 + ((115:ℝ)/36) * row8 + ((8:ℝ)/15) * row9 + ((343:ℝ)/360) * row10 + ((-103:ℝ)/210) * row11

#print axioms third_block_09
end
end EHReflect.Moments

/- replay source K91ThirdBlock10 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_10 : ((-49:ℝ)/90) * integralMom (error f) [0,0,0,2] + ((-2:ℝ)/45) * integralMom (error f) [0,0,0,3] + ((-31:ℝ)/45) * integralMom (error f) [0,0,1,1] + ((-13:ℝ)/168) * integralMom (error f) [0,0,1,1,1] + ((-1:ℝ)/2) * integralMom (error f) [1,0,0] + ((-18:ℝ)/5) * integralMom (error f) [1,0,0,1] + ((-163:ℝ)/126) * integralMom (error f) [1,0,0,1,1] + ((-1:ℝ)/15) * integralMom (error f) [1,0,0,3] + ((773:ℝ)/630) * integralMom (error f) [1,0,1,2] + ((-4:ℝ)) * integralMom (error f) [1,0,2] + ((2:ℝ)/15) * integralMom (error f) [1,0,4] + ((157:ℝ)/18) * integralMom (error f) [1,1] + ((-3:ℝ)/20) * integralMom (error f) [1,1,1] + ((13:ℝ)/168) * integralMom (error f) [1,1,1,1] + ((181:ℝ)/30) * integralMom (error f) [1,1,2] + ((-37:ℝ)/9) * integralMom (error f) [1,2] + ((-4:ℝ)/135) * integralMom (error f) [2,0,2] + ((-37:ℝ)/9) * integralMom (error f) [2,1] + ((1633:ℝ)/540) * integralMom (error f) [2,1,1] + ((49:ℝ)/18) * integralMom (error (error f)) [0,0,2] + ((4:ℝ)/15) * integralMom (error (error f)) [0,0,3] + ((31:ℝ)/9) * integralMom (error (error f)) [0,1,1] + ((13:ℝ)/24) * integralMom (error (error f)) [0,1,1,1] + ((3:ℝ)/2) * integralMom (side (error f)) [0,1] + ((247:ℝ)/6) * integralMom (side (error f)) [0,1,1] + ((-139:ℝ)/12) * integralMom (side (error f)) [1,1,0] + ((163:ℝ)/36) * integralMom (side (error f)) [1,1,0,1] + ((7:ℝ)/30) * integralMom (side (error f)) [1,3,0] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * integralMom (error f) [1,0,0,1,1] + ((-1:ℝ)) * integralMom (error f) [1,0,1,2] + ((-7:ℝ)/2) * integralMom (side (error f)) [1,1,0,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0,1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,0,1,0,1] = integralMom (error f) [1,0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p1 : integralMom (error f) [1,0,1,1,0] = integralMom (error f) [1,0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (error f) [1,0,2] + ((1:ℝ)/2) * integralMom (error f) [1,0,3] + ((1:ℝ)/6) * integralMom (error f) [1,1,2] + ((1:ℝ)/3) * integralMom (error f) [2,0,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,0,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * integralMom (error f) [0,0,0,2] + ((-1:ℝ)) * integralMom (error f) [1,0,2] + ((-5:ℝ)) * integralMom (error (error f)) [0,0,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * integralMom (error f) [1,0,0,1] + ((-1:ℝ)) * integralMom (error f) [1,0,2] + ((-5:ℝ)/2) * integralMom (side (error f)) [1,1,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,0,1,0] = integralMom (error f) [1,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * integralMom (error f) [0,0,0,3] + ((-1:ℝ)) * integralMom (error f) [1,0,3] + ((-6:ℝ)) * integralMom (error (error f)) [0,0,3] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,3] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)/2) * integralMom (error f) [1,0,0,3] + ((1:ℝ)/2) * integralMom (error f) [1,0,1,2] + ((-1:ℝ)) * integralMom (error f) [1,0,4] + ((-7:ℝ)/4) * integralMom (side (error f)) [1,3,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0] [] 3
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,0,2,1] = integralMom (error f) [1,0,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p1 : integralMom (error f) [1,0,3,0] = integralMom (error f) [1,0,0,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * integralMom (error f) [1,1] + ((1:ℝ)/2) * integralMom (error f) [1,2] + ((1:ℝ)/2) * integralMom (error f) [2,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)) * integralMom (error f) [1,0,0] + ((-1:ℝ)) * integralMom (error f) [1,1] + ((-3:ℝ)) * integralMom (side (error f)) [0,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0] = integralMom (side (error f)) [0,1] := by
      calc
        _ = integralMom (side (error f)) [1,0] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 []
    simp only [p0] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * integralMom (error f) [1,1,1] + ((2:ℝ)/3) * integralMom (error f) [1,1,2] + ((1:ℝ)/3) * integralMom (error f) [2,1,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,2,1] = integralMom (error f) [1,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)) * integralMom (error f) [0,0,1,1] + ((-1:ℝ)) * integralMom (error f) [1,1,1] + ((-5:ℝ)) * integralMom (error (error f)) [0,1,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [1,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * integralMom (error f) [1,0,0,1] + ((-1:ℝ)) * integralMom (error f) [1,1,1] + ((-5:ℝ)) * integralMom (side (error f)) [0,1,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [] [1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,1] = integralMom (side (error f)) [0,1,1] := by
      calc
        _ = integralMom (side (error f)) [1,0,1] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [1]
    simp only [p0] at hv
    linarith only [hv]
  have row11 : ((1:ℝ)) * integralMom (error f) [0,0,1,1,1] + ((-1:ℝ)) * integralMom (error f) [1,1,1,1] + ((-7:ℝ)) * integralMom (error (error f)) [0,1,1,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [1,1,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((-163:ℝ)/126) * row0 + ((-4:ℝ)/45) * row1 + ((-49:ℝ)/90) * row2 + ((139:ℝ)/30) * row3 + ((-2:ℝ)/45) * row4 + ((-2:ℝ)/15) * row5 + ((-74:ℝ)/9) * row6 + ((-1:ℝ)/2) * row7 + ((1633:ℝ)/180) * row8 + ((-31:ℝ)/45) * row9 + ((-247:ℝ)/30) * row10 + ((-13:ℝ)/168) * row11

#print axioms third_block_10
end
end EHReflect.Moments

/- replay source K91ThirdBlock11 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_11 : ((31:ℝ)/90) * integralMom (error f) [0,0,1,2] + ((-2263:ℝ)/840) * integralMom (error f) [0,0,2,2] + ((11:ℝ)/4) * integralMom (error f) [0,0,3] + ((-4:ℝ)/3) * integralMom (error f) [0,0,5] + ((37:ℝ)/126) * integralMom (error f) [1,0,0,1,1] + ((-43:ℝ)/12) * integralMom (error f) [1,0,1] + ((-413:ℝ)/432) * integralMom (error f) [1,0,1,1] + ((4:ℝ)/15) * integralMom (error f) [1,0,4] + ((-37:ℝ)/126) * integralMom (error f) [1,1,1,1] + ((-15001:ℝ)/2160) * integralMom (error f) [1,1,2] + ((8833:ℝ)/2520) * integralMom (error f) [1,1,3] + ((43:ℝ)/12) * integralMom (error f) [1,2] + ((37697:ℝ)/7560) * integralMom (error f) [1,2,2] + ((41:ℝ)/20) * integralMom (error f) [1,3] + ((-4:ℝ)/3) * integralMom (error f) [1,4] + ((-2:ℝ)/3) * integralMom (error f) [1,5] + ((3:ℝ)) * integralMom (error f) [2] + ((8161:ℝ)/3780) * integralMom (error f) [2,1,2] + ((-8:ℝ)/5) * integralMom (error f) [2,3] + ((-8:ℝ)/15) * integralMom (error f) [2,4] + ((-3:ℝ)) * integralMom (error f) [3] + ((-31:ℝ)/15) * integralMom (error (error f)) [0,1,2] + ((2263:ℝ)/120) * integralMom (error (error f)) [0,2,2] + ((-55:ℝ)/4) * integralMom (error (error f)) [0,3] + ((28:ℝ)/3) * integralMom (error (error f)) [0,5] + ((-37:ℝ)/18) * integralMom (side (error f)) [0,1,1,1] + ((43:ℝ)/6) * integralMom (side (error f)) [1,1] + ((413:ℝ)/144) * integralMom (side (error f)) [1,1,1] + ((-14:ℝ)/15) * integralMom (side (error f)) [1,4] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * integralMom (error f) [1,0,0,1,1] + ((-1:ℝ)) * integralMom (error f) [1,1,1,1] + ((-7:ℝ)) * integralMom (side (error f)) [0,1,1,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [] [1,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,1,1] = integralMom (side (error f)) [0,1,1,1] := by
      calc
        _ = integralMom (side (error f)) [1,0,1,1] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [1,1]
    simp only [p0] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (error f) [1,1,2] + ((3:ℝ)/7) * integralMom (error f) [1,1,3] + ((2:ℝ)/7) * integralMom (error f) [1,2,2] + ((2:ℝ)/7) * integralMom (error f) [2,1,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,1,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * integralMom (error f) [0,0,1,2] + ((-1:ℝ)) * integralMom (error f) [1,1,2] + ((-6:ℝ)) * integralMom (error (error f)) [0,1,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [1,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * integralMom (error f) [1,0,1,1] + ((-1:ℝ)) * integralMom (error f) [1,1,2] + ((-3:ℝ)) * integralMom (side (error f)) [1,1,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,1,0,1] = integralMom (error f) [1,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p1 : integralMom (error f) [1,1,1,0] = integralMom (error f) [1,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * integralMom (error f) [1,0,1] + ((-1:ℝ)) * integralMom (error f) [1,2] + ((-2:ℝ)) * integralMom (side (error f)) [1,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,1,0] = integralMom (error f) [1,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)) * integralMom (error f) [0,0,2,2] + ((-1:ℝ)) * integralMom (error f) [1,2,2] + ((-7:ℝ)) * integralMom (error (error f)) [0,2,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [2,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * integralMom (error f) [1,3] + ((2:ℝ)/3) * integralMom (error f) [1,4] + ((1:ℝ)/3) * integralMom (error f) [2,3] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)) * integralMom (error f) [0,0,3] + ((-1:ℝ)) * integralMom (error f) [1,3] + ((-5:ℝ)) * integralMom (error (error f)) [0,3] = 0 := by
    have hv := source_marked_head91 hf.error_all [3] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * integralMom (error f) [1,4] + ((5:ℝ)/7) * integralMom (error f) [1,5] + ((2:ℝ)/7) * integralMom (error f) [2,4] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,4]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)) * integralMom (error f) [0,0,5] + ((-1:ℝ)) * integralMom (error f) [1,5] + ((-7:ℝ)) * integralMom (error (error f)) [0,5] = 0 := by
    have hv := source_marked_head91 hf.error_all [5] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row10 : ((2:ℝ)/5) * integralMom (error f) [1,0,4] + ((2:ℝ)/5) * integralMom (error f) [1,1,3] + ((1:ℝ)/5) * integralMom (error f) [1,2,2] + ((-1:ℝ)) * integralMom (error f) [1,5] + ((-7:ℝ)/5) * integralMom (side (error f)) [1,4] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [] [] 4
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,3,1] = integralMom (error f) [1,1,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p1 : integralMom (error f) [1,4,0] = integralMom (error f) [1,0,4] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (error f) [2] + ((1:ℝ)) * integralMom (error f) [3] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((37:ℝ)/126) * row0 + ((8161:ℝ)/1080) * row1 + ((31:ℝ)/90) * row2 + ((-413:ℝ)/432) * row3 + ((-43:ℝ)/12) * row4 + ((-2263:ℝ)/840) * row5 + ((-24:ℝ)/5) * row6 + ((11:ℝ)/4) * row7 + ((-28:ℝ)/15) * row8 + ((-4:ℝ)/3) * row9 + ((2:ℝ)/3) * row10 + ((-3:ℝ)) * row11

#print axioms third_block_11
end
end EHReflect.Moments

/- replay source K91ThirdBlock12 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_12 : ((5:ℝ)/72) * integralMom (error f) [0,0,0,0,0,1] + ((2:ℝ)/3) * integralMom (error f) [0,0,0,0,1] + ((-1:ℝ)/21) * integralMom (error f) [0,0,0,0,1,1] + ((43:ℝ)/6) * integralMom (error f) [0,0,0,1] + ((-137:ℝ)/60) * integralMom (error f) [0,0,0,1,1] + ((463:ℝ)/630) * integralMom (error f) [0,0,0,1,2] + ((1:ℝ)/2) * integralMom (error f) [0,0,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0] + ((43:ℝ)/6) * integralMom (error f) [1,0,0,0] + ((2:ℝ)/3) * integralMom (error f) [1,0,0,0,0] + ((5:ℝ)/72) * integralMom (error f) [1,0,0,0,0,0] + ((-1:ℝ)/21) * integralMom (error f) [1,0,0,0,0,1] + ((-137:ℝ)/60) * integralMom (error f) [1,0,0,0,1] + ((463:ℝ)/630) * integralMom (error f) [1,0,0,0,2] + ((139:ℝ)/18) * integralMom (error f) [2,0] + ((-9:ℝ)/8) * integralMom (error f) [2,0,0] + ((43:ℝ)/9) * integralMom (error f) [2,0,0,0] + ((-83:ℝ)/60) * integralMom (error f) [2,0,0,0,0] + ((-433:ℝ)/315) * integralMom (error f) [2,0,0,0,1] + ((124:ℝ)/45) * integralMom (error f) [2,0,0,1] + ((-317:ℝ)/60) * integralMom (error f) [2,0,1] + ((-157:ℝ)/72) * integralMom (error f) [2,1] + ((-157:ℝ)/24) * integralMom (error f) [3,0] + ((-317:ℝ)/40) * integralMom (error f) [3,0,0] + ((-55:ℝ)/18) * integralMom (error f) [3,0,0,0] + ((-3:ℝ)/2) * integralMom (error (error f)) [1,0] + ((-86:ℝ)/3) * integralMom (error (error f)) [1,0,0] + ((-10:ℝ)/3) * integralMom (error (error f)) [1,0,0,0] + ((-5:ℝ)/12) * integralMom (error (error f)) [1,0,0,0,0] + ((1:ℝ)/3) * integralMom (error (error f)) [1,0,0,0,1] + ((137:ℝ)/10) * integralMom (error (error f)) [1,0,0,1] + ((-463:ℝ)/90) * integralMom (error (error f)) [1,0,0,2] + ((112:ℝ)/15) * integralMom (side (error f)) [0,2,0,0] + ((463:ℝ)/90) * integralMom (side (error f)) [1,2,0,0] ≤ ((0:ℝ))*δ := by
  have row0 : ((-1:ℝ)) * integralMom (error f) [2,0] + ((1:ℝ)/4) * integralMom (error f) [2,1] + ((3:ℝ)/4) * integralMom (error f) [3,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[2,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row1 : ((1:ℝ)/2) * integralMom (error f) [0,0,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0] + ((-1:ℝ)) * integralMom (error f) [2,0] + ((-3:ℝ)/2) * integralMom (error (error f)) [1,0] = 0 := by
    have hv := source_marked_head91 hf.error_all [0] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0] = integralMom (error f) [0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row2 : ((-1:ℝ)) * integralMom (error f) [2,0,0] + ((2:ℝ)/5) * integralMom (error f) [2,0,1] + ((3:ℝ)/5) * integralMom (error f) [3,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[2,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [2,1,0] = integralMom (error f) [2,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)/2) * integralMom (error f) [0,0,0,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0,0] + ((-1:ℝ)) * integralMom (error f) [2,0,0] + ((-2:ℝ)) * integralMom (error (error f)) [1,0,0] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,0] = integralMom (error f) [0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * integralMom (error f) [2,0,0,0] + ((1:ℝ)/2) * integralMom (error f) [2,0,0,1] + ((1:ℝ)/2) * integralMom (error f) [3,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[2,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [2,0,1,0] = integralMom (error f) [2,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    have p1 : integralMom (error f) [2,1,0,0] = integralMom (error f) [2,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)/2) * integralMom (error f) [0,0,0,0,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [2,0,0,0] + ((-5:ℝ)/2) * integralMom (error (error f)) [1,0,0,0] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,0,0] = integralMom (error f) [0,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)/2) * integralMom (error f) [0,0,0,0,0,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [2,0,0,0,0] + ((-3:ℝ)) * integralMom (error (error f)) [1,0,0,0,0] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0,0] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,0,0,0] = integralMom (error f) [0,0,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)/2) * integralMom (error f) [0,0,0,0,1,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [2,0,0,0,1] + ((-7:ℝ)/2) * integralMom (error (error f)) [1,0,0,0,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0,1] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,0,0,1] = integralMom (error f) [0,0,0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)/2) * integralMom (error f) [0,0,0,1,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [2,0,0,1] + ((-3:ℝ)) * integralMom (error (error f)) [1,0,0,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,1] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,0,1] = integralMom (error f) [0,0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)) * integralMom (error f) [2,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [2,0,0,1] + ((-6:ℝ)) * integralMom (side (error f)) [0,2,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 2 [0,0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [2,0,0,0] = integralMom (side (error f)) [0,2,0,0] := by
      calc
        _ = integralMom (side (error f)) [2,0,0,0] := secondDistinct_tail_perm91 hf hs 2 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 0 [0,0]
    simp only [p0] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)/2) * integralMom (error f) [0,0,0,1,2] + ((1:ℝ)/2) * integralMom (error f) [1,0,0,0,2] + ((-1:ℝ)) * integralMom (error f) [2,0,0,2] + ((-7:ℝ)/2) * integralMom (error (error f)) [1,0,0,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,2] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,0,2] = integralMom (error f) [0,0,0,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row11 : ((1:ℝ)) * integralMom (error f) [2,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [2,0,0,2] + ((-7:ℝ)/2) * integralMom (side (error f)) [1,2,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 2 [0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [2,0,0,1,0] = integralMom (error f) [2,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    have p1 : integralMom (side (error f)) [2,1,0,0] = integralMom (side (error f)) [1,2,0,0] := by
      calc
        _ = integralMom (side (error f)) [2,1,0,0] := secondDistinct_tail_perm91 hf hs 2 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 1 [0,0]
    simp only [p0,p1] at hv
    linarith only [hv]
  linear_combination ((-157:ℝ)/18) * row0 + ((1:ℝ)) * row1 + ((-317:ℝ)/24) * row2 + ((43:ℝ)/3) * row3 + ((-55:ℝ)/9) * row4 + ((4:ℝ)/3) * row5 + ((5:ℝ)/36) * row6 + ((-2:ℝ)/21) * row7 + ((-137:ℝ)/30) * row8 + ((-56:ℝ)/45) * row9 + ((463:ℝ)/315) * row10 + ((-463:ℝ)/315) * row11

#print axioms third_block_12
end
end EHReflect.Moments

/- replay source K91ThirdBlock13 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_13 : ((-23:ℝ)/180) * integralMom (error f) [0,0,1,1] + ((403:ℝ)/840) * integralMom (error f) [0,0,1,1,1] + ((169:ℝ)/126) * integralMom (error f) [0,1,1,2] + ((-23:ℝ)/180) * integralMom (error f) [1,0,0,1] + ((403:ℝ)/840) * integralMom (error f) [1,0,0,1,1] + ((169:ℝ)/126) * integralMom (error f) [1,0,1,2] + ((9:ℝ)/8) * integralMom (error f) [2,0,0] + ((-439:ℝ)/90) * integralMom (error f) [2,0,0,0] + ((1793:ℝ)/1890) * integralMom (error f) [2,0,0,0,1] + ((-103:ℝ)/90) * integralMom (error f) [2,0,0,1] + ((77:ℝ)/15) * integralMom (error f) [2,0,1] + ((4:ℝ)/135) * integralMom (error f) [2,0,2] + ((151:ℝ)/24) * integralMom (error f) [2,1] + ((-1633:ℝ)/540) * integralMom (error f) [2,1,1] + ((-8413:ℝ)/3780) * integralMom (error f) [2,1,2] + ((-157:ℝ)/30) * integralMom (error f) [2,2] + ((17:ℝ)/15) * integralMom (error f) [2,3] + ((-89:ℝ)/20) * integralMom (error f) [3,1] + ((149:ℝ)/84) * integralMom (error f) [3,1,1] + ((17:ℝ)/15) * integralMom (error f) [3,2] + ((23:ℝ)/36) * integralMom (error (error f)) [1,0,1] + ((-403:ℝ)/120) * integralMom (error (error f)) [1,0,1,1] + ((-169:ℝ)/18) * integralMom (error (error f)) [1,1,2] + ((-9:ℝ)/2) * integralMom (side (error f)) [0,2] + ((439:ℝ)/18) * integralMom (side (error f)) [0,2,0] + ((-1793:ℝ)/270) * integralMom (side (error f)) [0,2,0,1] + ((301:ℝ)/45) * integralMom (side (error f)) [0,2,1] + ((4:ℝ)/45) * integralMom (side (error f)) [1,2,0] + ((-7213:ℝ)/1080) * integralMom (side (error f)) [1,2,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)/2) * integralMom (error f) [0,0,1,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0,1] + ((-1:ℝ)) * integralMom (error f) [2,0,1] + ((-5:ℝ)/2) * integralMom (error (error f)) [1,0,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,1] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,1] = integralMom (error f) [0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row1 : ((1:ℝ)) * integralMom (error f) [2,0,0,0] + ((-1:ℝ)) * integralMom (error f) [2,0,1] + ((-5:ℝ)) * integralMom (side (error f)) [0,2,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 2 [0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [2,0,0] = integralMom (side (error f)) [0,2,0] := by
      calc
        _ = integralMom (side (error f)) [2,0,0] := secondDistinct_tail_perm91 hf hs 2 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 0 [0]
    simp only [p0] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)/2) * integralMom (error f) [0,0,1,1,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0,1,1] + ((-1:ℝ)) * integralMom (error f) [2,0,1,1] + ((-7:ℝ)/2) * integralMom (error (error f)) [1,0,1,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,1,1] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,1,1] = integralMom (error f) [0,0,1,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * integralMom (error f) [2,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [2,0,1,1] + ((-7:ℝ)) * integralMom (side (error f)) [0,2,0,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 2 [0,1] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [2,0,1,0,0] = integralMom (error f) [2,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    have p1 : integralMom (side (error f)) [2,0,0,1] = integralMom (side (error f)) [0,2,0,1] := by
      calc
        _ = integralMom (side (error f)) [2,0,0,1] := secondDistinct_tail_perm91 hf hs 2 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 0 [0,1]
    simp only [p0,p1] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * integralMom (error f) [2,0,0,1] + ((-1:ℝ)) * integralMom (error f) [2,0,2] + ((-3:ℝ)) * integralMom (side (error f)) [1,2,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 2 [0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [2,0,1,0] = integralMom (error f) [2,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    have p1 : integralMom (side (error f)) [2,1,0] = integralMom (side (error f)) [1,2,0] := by
      calc
        _ = integralMom (side (error f)) [2,1,0] := secondDistinct_tail_perm91 hf hs 2 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 1 [0]
    simp only [p0,p1] at hv
    linarith only [hv]
  have row5 : ((-1:ℝ)) * integralMom (error f) [2,1] + ((2:ℝ)/5) * integralMom (error f) [2,2] + ((3:ℝ)/5) * integralMom (error f) [3,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[2,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)) * integralMom (error f) [2,0,0] + ((-1:ℝ)) * integralMom (error f) [2,1] + ((-4:ℝ)) * integralMom (side (error f)) [0,2] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 2 [] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [2,0] = integralMom (side (error f)) [0,2] := by
      calc
        _ = integralMom (side (error f)) [2,0] := secondDistinct_tail_perm91 hf hs 2 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 0 []
    simp only [p0] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * integralMom (error f) [2,1,1] + ((4:ℝ)/7) * integralMom (error f) [2,1,2] + ((3:ℝ)/7) * integralMom (error f) [3,1,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[2,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [2,2,1] = integralMom (error f) [2,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)) * integralMom (error f) [2,0,0,1] + ((-1:ℝ)) * integralMom (error f) [2,1,1] + ((-6:ℝ)) * integralMom (side (error f)) [0,2,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 2 [1] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [2,1,0,0] = integralMom (error f) [2,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    have p1 : integralMom (side (error f)) [2,0,1] = integralMom (side (error f)) [0,2,1] := by
      calc
        _ = integralMom (side (error f)) [2,0,1] := secondDistinct_tail_perm91 hf hs 2 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 0 [1]
    simp only [p0,p1] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)/2) * integralMom (error f) [0,1,1,2] + ((1:ℝ)/2) * integralMom (error f) [1,0,1,2] + ((-1:ℝ)) * integralMom (error f) [2,1,2] + ((-7:ℝ)/2) * integralMom (error (error f)) [1,1,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [1,2] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * integralMom (error f) [2,0,1,1] + ((-1:ℝ)) * integralMom (error f) [2,1,2] + ((-7:ℝ)/2) * integralMom (side (error f)) [1,2,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 2 [1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [2,1,0,1] = integralMom (error f) [2,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    have p1 : integralMom (error f) [2,1,1,0] = integralMom (error f) [2,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    have p2 : integralMom (side (error f)) [2,1,1] = integralMom (side (error f)) [1,2,1] := by
      calc
        _ = integralMom (side (error f)) [2,1,1] := secondDistinct_tail_perm91 hf hs 2 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 1 [1]
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (error f) [2,2] + ((1:ℝ)/2) * integralMom (error f) [2,3] + ((1:ℝ)/2) * integralMom (error f) [3,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[2,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((-23:ℝ)/90) * row0 + ((-439:ℝ)/90) * row1 + ((403:ℝ)/420) * row2 + ((1793:ℝ)/1890) * row3 + ((-4:ℝ)/135) * row4 + ((-89:ℝ)/12) * row5 + ((9:ℝ)/8) * row6 + ((149:ℝ)/36) * row7 + ((-301:ℝ)/270) * row8 + ((169:ℝ)/63) * row9 + ((7213:ℝ)/3780) * row10 + ((34:ℝ)/15) * row11

#print axioms third_block_13
end
end EHReflect.Moments

/- replay source K91ThirdBlock14 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_14 : ((21:ℝ)/20) * integralMom (error f) [0,0,0,0,2] + ((-83:ℝ)/30) * integralMom (error f) [0,0,0,2] + ((-103:ℝ)/135) * integralMom (error f) [0,0,1,2] + ((-2:ℝ)/5) * integralMom (error f) [0,1,4] + ((-175:ℝ)/18) * integralMom (error f) [0,2] + ((21:ℝ)/20) * integralMom (error f) [1,0,0,0,1] + ((-83:ℝ)/30) * integralMom (error f) [1,0,0,1] + ((-103:ℝ)/135) * integralMom (error f) [1,0,1,1] + ((-2:ℝ)/5) * integralMom (error f) [1,0,4] + ((-175:ℝ)/18) * integralMom (error f) [1,1] + ((-175:ℝ)/18) * integralMom (error f) [2,0] + ((-83:ℝ)/30) * integralMom (error f) [2,0,0,0] + ((21:ℝ)/20) * integralMom (error f) [2,0,0,0,0] + ((-103:ℝ)/135) * integralMom (error f) [2,0,0,1] + ((7:ℝ)/15) * integralMom (error f) [2,3] + ((8:ℝ)/15) * integralMom (error f) [2,4] + ((3:ℝ)) * integralMom (error f) [3] + ((157:ℝ)/24) * integralMom (error f) [3,0] + ((83:ℝ)/10) * integralMom (error f) [3,0,0] + ((55:ℝ)/18) * integralMom (error f) [3,0,0,0] + ((8:ℝ)/15) * integralMom (error f) [3,0,0,0,0] + ((-149:ℝ)/84) * integralMom (error f) [3,0,0,1] + ((-13:ℝ)/15) * integralMom (error f) [3,0,1] + ((-1:ℝ)/15) * integralMom (error f) [3,0,2] + ((-157:ℝ)/120) * integralMom (error f) [3,1] + ((-1:ℝ)/5) * integralMom (error f) [3,3] + ((157:ℝ)/6) * integralMom (error f) [4] + ((-157:ℝ)/30) * integralMom (error f) [4,0] + ((-61:ℝ)/35) * integralMom (error f) [4,0,0,0] + ((14:ℝ)/5) * integralMom (error (error f)) [1,4] + ((175:ℝ)/6) * integralMom (error (error f)) [2] + ((83:ℝ)/6) * integralMom (error (error f)) [2,0,0] + ((-63:ℝ)/10) * integralMom (error (error f)) [2,0,0,0] + ((206:ℝ)/45) * integralMom (error (error f)) [2,0,1] + ((-284:ℝ)/15) * integralMom (side (error f)) [0,3,0] + ((-56:ℝ)/15) * integralMom (side (error f)) [0,3,0,0] + ((-7:ℝ)/30) * integralMom (side (error f)) [1,3,0] ≤ ((0:ℝ))*δ := by
  have row0 : ((-1:ℝ)) * integralMom (error f) [2,3] + ((4:ℝ)/7) * integralMom (error f) [2,4] + ((3:ℝ)/7) * integralMom (error f) [3,3] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[2,3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row1 : ((1:ℝ)/2) * integralMom (error f) [0,1,4] + ((1:ℝ)/2) * integralMom (error f) [1,0,4] + ((-1:ℝ)) * integralMom (error f) [2,4] + ((-7:ℝ)/2) * integralMom (error (error f)) [1,4] = 0 := by
    have hv := source_marked_head91 hf.error_all [4] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((-1:ℝ)) * integralMom (error f) [3] + ((1:ℝ)) * integralMom (error f) [4] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)/3) * integralMom (error f) [0,2] + ((1:ℝ)/3) * integralMom (error f) [1,1] + ((1:ℝ)/3) * integralMom (error f) [2,0] + ((-1:ℝ)) * integralMom (error f) [3] + ((-1:ℝ)) * integralMom (error (error f)) [2] = 0 := by
    have hv := source_marked_head91 hf.error_all [] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * integralMom (error f) [3,0] + ((1:ℝ)/5) * integralMom (error f) [3,1] + ((4:ℝ)/5) * integralMom (error f) [4,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[3,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)/3) * integralMom (error f) [0,0,0,2] + ((1:ℝ)/3) * integralMom (error f) [1,0,0,1] + ((1:ℝ)/3) * integralMom (error f) [2,0,0,0] + ((-1:ℝ)) * integralMom (error f) [3,0,0] + ((-5:ℝ)/3) * integralMom (error (error f)) [2,0,0] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,2,0,0] = integralMom (error f) [0,0,0,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [1,1,0,0] = integralMom (error f) [1,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * integralMom (error f) [3,0,0,0] + ((3:ℝ)/7) * integralMom (error f) [3,0,0,1] + ((4:ℝ)/7) * integralMom (error f) [4,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[3,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [3,0,1,0] = integralMom (error f) [3,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 3 (by decide)
    have p1 : integralMom (error f) [3,1,0,0] = integralMom (error f) [3,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 3 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)/3) * integralMom (error f) [0,0,0,0,2] + ((1:ℝ)/3) * integralMom (error f) [1,0,0,0,1] + ((1:ℝ)/3) * integralMom (error f) [2,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [3,0,0,0] + ((-2:ℝ)) * integralMom (error (error f)) [2,0,0,0] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,2,0,0,0] = integralMom (error f) [0,0,0,0,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [1,1,0,0,0] = integralMom (error f) [1,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)) * integralMom (error f) [3,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [3,0,0,1] + ((-7:ℝ)) * integralMom (side (error f)) [0,3,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 3 [0,0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [3,0,0,0] = integralMom (side (error f)) [0,3,0,0] := by
      calc
        _ = integralMom (side (error f)) [3,0,0,0] := secondDistinct_tail_perm91 hf hs 3 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 3 0 [0,0]
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)/3) * integralMom (error f) [0,0,1,2] + ((1:ℝ)/3) * integralMom (error f) [1,0,1,1] + ((1:ℝ)/3) * integralMom (error f) [2,0,0,1] + ((-1:ℝ)) * integralMom (error f) [3,0,1] + ((-2:ℝ)) * integralMom (error (error f)) [2,0,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,1] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,2,0,1] = integralMom (error f) [0,0,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [1,1,0,1] = integralMom (error f) [1,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * integralMom (error f) [3,0,0,0] + ((-1:ℝ)) * integralMom (error f) [3,0,1] + ((-6:ℝ)) * integralMom (side (error f)) [0,3,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 3 [0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [3,0,0] = integralMom (side (error f)) [0,3,0] := by
      calc
        _ = integralMom (side (error f)) [3,0,0] := secondDistinct_tail_perm91 hf hs 3 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 3 0 [0]
    simp only [p0] at hv
    linarith only [hv]
  have row11 : ((1:ℝ)) * integralMom (error f) [3,0,0,1] + ((-1:ℝ)) * integralMom (error f) [3,0,2] + ((-7:ℝ)/2) * integralMom (side (error f)) [1,3,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 3 [0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [3,0,1,0] = integralMom (error f) [3,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 3 (by decide)
    have p1 : integralMom (side (error f)) [3,1,0] = integralMom (side (error f)) [1,3,0] := by
      calc
        _ = integralMom (side (error f)) [3,1,0] := secondDistinct_tail_perm91 hf hs 3 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 3 1 [0]
    simp only [p0,p1] at hv
    linarith only [hv]
  linear_combination ((-7:ℝ)/15) * row0 + ((-4:ℝ)/5) * row1 + ((157:ℝ)/6) * row2 + ((-175:ℝ)/6) * row3 + ((-157:ℝ)/24) * row4 + ((-83:ℝ)/10) * row5 + ((-61:ℝ)/20) * row6 + ((63:ℝ)/20) * row7 + ((8:ℝ)/15) * row8 + ((-103:ℝ)/45) * row9 + ((142:ℝ)/45) * row10 + ((1:ℝ)/15) * row11

#print axioms third_block_14
end
end EHReflect.Moments

/- replay source K91ThirdBlock15 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_15 : ((-8:ℝ)/15) * integralMom (error f) [0,0,0,0,3] + ((3:ℝ)/20) * integralMom (error f) [0,1,2] + ((1:ℝ)/15) * integralMom (error f) [0,2,3] + ((157:ℝ)/30) * integralMom (error f) [0,4] + ((-8:ℝ)/15) * integralMom (error f) [1,0,0,0,2] + ((3:ℝ)/20) * integralMom (error f) [1,1,1] + ((1:ℝ)/15) * integralMom (error f) [1,2,2] + ((157:ℝ)/30) * integralMom (error f) [1,3] + ((-8:ℝ)/15) * integralMom (error f) [2,0,0,0,1] + ((3:ℝ)/20) * integralMom (error f) [2,0,1] + ((1:ℝ)/15) * integralMom (error f) [2,1,2] + ((157:ℝ)/30) * integralMom (error f) [2,2] + ((-3:ℝ)/8) * integralMom (error f) [3,0,0] + ((-8:ℝ)/15) * integralMom (error f) [3,0,0,0,0] + ((149:ℝ)/84) * integralMom (error f) [3,0,0,1] + ((7:ℝ)/15) * integralMom (error f) [3,0,1] + ((1:ℝ)/15) * integralMom (error f) [3,0,2] + ((691:ℝ)/120) * integralMom (error f) [3,1] + ((-149:ℝ)/84) * integralMom (error f) [3,1,1] + ((-17:ℝ)/15) * integralMom (error f) [3,2] + ((1:ℝ)/5) * integralMom (error f) [3,3] + ((-157:ℝ)/6) * integralMom (error f) [4] + ((157:ℝ)/30) * integralMom (error f) [4,0] + ((32:ℝ)/15) * integralMom (error f) [4,0,0,0] + ((-2:ℝ)/5) * integralMom (error f) [4,1] + ((4:ℝ)) * integralMom (error (error f)) [0] + ((-7:ℝ)/12) * integralMom (error (error f)) [0,0,0,0,0,0] + ((35:ℝ)/72) * integralMom (error (error f)) [0,0,0,0,0,1] + ((-4:ℝ)) * integralMom (error (error f)) [1] + ((7:ℝ)/72) * integralMom (error (error f)) [1,0,0,0,0,0] + ((-3:ℝ)/4) * integralMom (error (error f)) [2,1] + ((56:ℝ)/15) * integralMom (error (error f)) [3,0,0,0] + ((-7:ℝ)/15) * integralMom (error (error f)) [3,2] + ((-157:ℝ)/6) * integralMom (error (error f)) [4] + ((15:ℝ)/8) * integralMom (side (error f)) [0,3] + ((-149:ℝ)/12) * integralMom (side (error f)) [0,3,1] + ((-7:ℝ)/5) * integralMom (side (error f)) [1,3] ≤ ((0:ℝ))*δ := by
  have row0 : ((-1:ℝ)) * integralMom (error f) [3,1] + ((1:ℝ)/3) * integralMom (error f) [3,2] + ((2:ℝ)/3) * integralMom (error f) [4,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[3,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row1 : ((1:ℝ)/3) * integralMom (error f) [0,1,2] + ((1:ℝ)/3) * integralMom (error f) [1,1,1] + ((1:ℝ)/3) * integralMom (error f) [2,0,1] + ((-1:ℝ)) * integralMom (error f) [3,1] + ((-5:ℝ)/3) * integralMom (error (error f)) [2,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [1] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,2,1] = integralMom (error f) [0,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * integralMom (error f) [3,0,0] + ((-1:ℝ)) * integralMom (error f) [3,1] + ((-5:ℝ)) * integralMom (side (error f)) [0,3] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 3 [] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [3,0] = integralMom (side (error f)) [0,3] := by
      calc
        _ = integralMom (side (error f)) [3,0] := secondDistinct_tail_perm91 hf hs 3 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 3 0 []
    simp only [p0] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * integralMom (error f) [3,0,0,1] + ((-1:ℝ)) * integralMom (error f) [3,1,1] + ((-7:ℝ)) * integralMom (side (error f)) [0,3,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 3 [1] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [3,1,0,0] = integralMom (error f) [3,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 3 (by decide)
    have p1 : integralMom (side (error f)) [3,0,1] = integralMom (side (error f)) [0,3,1] := by
      calc
        _ = integralMom (side (error f)) [3,0,1] := secondDistinct_tail_perm91 hf hs 3 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 3 0 [1]
    simp only [p0,p1] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * integralMom (error f) [3,2] + ((3:ℝ)/7) * integralMom (error f) [3,3] + ((4:ℝ)/7) * integralMom (error f) [4,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[3,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)) * integralMom (error f) [3,0,1] + ((-1:ℝ)) * integralMom (error f) [3,2] + ((-3:ℝ)) * integralMom (side (error f)) [1,3] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 3 [] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [3,1,0] = integralMom (error f) [3,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 3 (by decide)
    have p1 : integralMom (side (error f)) [3,1] = integralMom (side (error f)) [1,3] := by
      calc
        _ = integralMom (side (error f)) [3,1] := secondDistinct_tail_perm91 hf hs 3 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 3 1 []
    simp only [p0,p1] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * integralMom (error f) [4] + ((1:ℝ)) * integralMom (error f) [5] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[4]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)/4) * integralMom (error f) [0,0,0,0,3] + ((1:ℝ)/4) * integralMom (error f) [1,0,0,0,2] + ((1:ℝ)/4) * integralMom (error f) [2,0,0,0,1] + ((1:ℝ)/4) * integralMom (error f) [3,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [4,0,0,0] + ((-7:ℝ)/4) * integralMom (error (error f)) [3,0,0,0] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0] 3
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,3,0,0,0] = integralMom (error f) [0,0,0,0,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [1,2,0,0,0] = integralMom (error f) [1,0,0,0,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p2 : integralMom (error f) [2,1,0,0,0] = integralMom (error f) [2,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)/4) * integralMom (error f) [0,2,3] + ((1:ℝ)/4) * integralMom (error f) [1,2,2] + ((1:ℝ)/4) * integralMom (error f) [2,1,2] + ((1:ℝ)/4) * integralMom (error f) [3,0,2] + ((-1:ℝ)) * integralMom (error f) [4,2] + ((-7:ℝ)/4) * integralMom (error (error f)) [3,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [2] 3
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,3,2] = integralMom (error f) [0,2,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)/5) * integralMom (error f) [0,4] + ((1:ℝ)/5) * integralMom (error f) [1,3] + ((1:ℝ)/5) * integralMom (error f) [2,2] + ((1:ℝ)/5) * integralMom (error f) [3,1] + ((1:ℝ)/5) * integralMom (error f) [4,0] + ((-1:ℝ)) * integralMom (error f) [5] + ((-1:ℝ)) * integralMom (error (error f)) [4] = 0 := by
    have hv := source_marked_head91 hf.error_all [] 4
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row10 : ((-1:ℝ)) * integralMom (error (error f)) [0] + ((1:ℝ)) * integralMom (error (error f)) [1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,0,0,0,0] + ((5:ℝ)/6) * integralMom (error (error f)) [0,0,0,0,0,1] + ((1:ℝ)/6) * integralMom (error (error f)) [1,0,0,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[0,0,0,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,0,0,0,1,0] = integralMom (error (error f)) [0,0,0,0,0,1] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    have p1 : integralMom (error (error f)) [0,0,0,1,0,0] = integralMom (error (error f)) [0,0,0,0,0,1] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    have p2 : integralMom (error (error f)) [0,0,1,0,0,0] = integralMom (error (error f)) [0,0,0,0,0,1] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    have p3 : integralMom (error (error f)) [0,1,0,0,0,0] = integralMom (error (error f)) [0,0,0,0,0,1] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    simp only [p0,p1,p2,p3] at hv
    linarith only [hv]
  linear_combination ((-3:ℝ)/5) * row0 + ((9:ℝ)/20) * row1 + ((-3:ℝ)/8) * row2 + ((149:ℝ)/84) * row3 + ((7:ℝ)/15) * row4 + ((7:ℝ)/15) * row5 + ((157:ℝ)/6) * row6 + ((-32:ℝ)/15) * row7 + ((4:ℝ)/15) * row8 + ((157:ℝ)/6) * row9 + ((-4:ℝ)) * row10 + ((7:ℝ)/12) * row11

#print axioms third_block_15
end
end EHReflect.Moments

/- replay source K91ThirdBlock16 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_16 : ((-229:ℝ)/30) * integralMom (error (error f)) [0,0,0,2] + ((229:ℝ)/60) * integralMom (error (error f)) [0,0,0,3] + ((13:ℝ)/4) * integralMom (error (error f)) [0,0,1,1] + ((17:ℝ)/45) * integralMom (error (error f)) [0,0,1,2] + ((-4:ℝ)/15) * integralMom (error (error f)) [0,0,3] + ((8:ℝ)/45) * integralMom (error (error f)) [0,0,4] + ((-31:ℝ)/12) * integralMom (error (error f)) [0,1,1] + ((-13:ℝ)/24) * integralMom (error (error f)) [0,1,1,1] + ((31:ℝ)/15) * integralMom (error (error f)) [0,1,2] + ((2:ℝ)/45) * integralMom (error (error f)) [0,1,3] + ((55:ℝ)/4) * integralMom (error (error f)) [0,3] + ((-55:ℝ)/6) * integralMom (error (error f)) [0,5] + ((4:ℝ)) * integralMom (error (error f)) [1] + ((3:ℝ)/2) * integralMom (error (error f)) [1,0] + ((86:ℝ)/3) * integralMom (error (error f)) [1,0,0] + ((10:ℝ)/3) * integralMom (error (error f)) [1,0,0,0] + ((5:ℝ)/12) * integralMom (error (error f)) [1,0,0,0,0] + ((-5:ℝ)/18) * integralMom (error (error f)) [1,0,0,0,1] + ((-147:ℝ)/10) * integralMom (error (error f)) [1,0,0,1] + ((991:ℝ)/180) * integralMom (error (error f)) [1,0,0,2] + ((-43:ℝ)/3) * integralMom (error (error f)) [1,0,1] + ((443:ℝ)/120) * integralMom (error (error f)) [1,0,1,1] + ((2:ℝ)/45) * integralMom (error (error f)) [1,0,3] + ((-1:ℝ)/2) * integralMom (error (error f)) [1,1] + ((31:ℝ)/60) * integralMom (error (error f)) [1,1,1] + ((-11:ℝ)/4) * integralMom (error (error f)) [1,3] + ((-11:ℝ)/6) * integralMom (error (error f)) [1,4] + ((-4:ℝ)) * integralMom (error (error f)) [2] + ((-1:ℝ)) * integralMom (error (error f)) [2,0] + ((-43:ℝ)/3) * integralMom (error (error f)) [2,0,0] + ((-4:ℝ)/3) * integralMom (error (error f)) [2,0,0,0] + ((-5:ℝ)/36) * integralMom (error (error f)) [2,0,0,0,0] + ((127:ℝ)/30) * integralMom (error (error f)) [2,0,0,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,0,2] + ((1:ℝ)/2) * integralMom (error (error f)) [0,0,0,3] + ((1:ℝ)/3) * integralMom (error (error f)) [0,0,1,2] + ((1:ℝ)/6) * integralMom (error (error f)) [1,0,0,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[0,0,0,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,1,0,2] = integralMom (error (error f)) [0,0,1,2] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,1,1] + ((2:ℝ)/3) * integralMom (error (error f)) [0,0,1,2] + ((1:ℝ)/6) * integralMom (error (error f)) [0,1,1,1] + ((1:ℝ)/6) * integralMom (error (error f)) [1,0,1,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[0,0,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,0,2,1] = integralMom (error (error f)) [0,0,1,2] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row2 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,3] + ((2:ℝ)/3) * integralMom (error (error f)) [0,0,4] + ((1:ℝ)/6) * integralMom (error (error f)) [0,1,3] + ((1:ℝ)/6) * integralMom (error (error f)) [1,0,3] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[0,0,3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((-1:ℝ)) * integralMom (error (error f)) [0,1,1] + ((4:ℝ)/5) * integralMom (error (error f)) [0,1,2] + ((1:ℝ)/5) * integralMom (error (error f)) [1,1,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[0,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,2,1] = integralMom (error (error f)) [0,1,2] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * integralMom (error (error f)) [0,3] + ((4:ℝ)/5) * integralMom (error (error f)) [0,4] + ((1:ℝ)/5) * integralMom (error (error f)) [1,3] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[0,3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((-1:ℝ)) * integralMom (error (error f)) [0,4] + ((5:ℝ)/6) * integralMom (error (error f)) [0,5] + ((1:ℝ)/6) * integralMom (error (error f)) [1,4] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[0,4]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * integralMom (error (error f)) [1] + ((1:ℝ)) * integralMom (error (error f)) [2] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * integralMom (error (error f)) [1,0] + ((1:ℝ)/3) * integralMom (error (error f)) [1,1] + ((2:ℝ)/3) * integralMom (error (error f)) [2,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * integralMom (error (error f)) [1,0,0] + ((1:ℝ)/2) * integralMom (error (error f)) [1,0,1] + ((1:ℝ)/2) * integralMom (error (error f)) [2,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [1,1,0] = integralMom (error (error f)) [1,0,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * integralMom (error (error f)) [1,0,0,0] + ((3:ℝ)/5) * integralMom (error (error f)) [1,0,0,1] + ((2:ℝ)/5) * integralMom (error (error f)) [2,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [1,0,1,0] = integralMom (error (error f)) [1,0,0,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    have p1 : integralMom (error (error f)) [1,1,0,0] = integralMom (error (error f)) [1,0,0,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row10 : ((-1:ℝ)) * integralMom (error (error f)) [1,0,0,0,0] + ((2:ℝ)/3) * integralMom (error (error f)) [1,0,0,0,1] + ((1:ℝ)/3) * integralMom (error (error f)) [2,0,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,0,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [1,0,0,1,0] = integralMom (error (error f)) [1,0,0,0,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    have p1 : integralMom (error (error f)) [1,0,1,0,0] = integralMom (error (error f)) [1,0,0,0,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    have p2 : integralMom (error (error f)) [1,1,0,0,0] = integralMom (error (error f)) [1,0,0,0,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (error (error f)) [1,0,0,1] + ((1:ℝ)/3) * integralMom (error (error f)) [1,0,0,2] + ((1:ℝ)/3) * integralMom (error (error f)) [1,0,1,1] + ((1:ℝ)/3) * integralMom (error (error f)) [2,0,0,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,0,0,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [1,1,0,1] = integralMom (error (error f)) [1,0,1,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  linear_combination ((229:ℝ)/30) * row0 + ((-13:ℝ)/4) * row1 + ((4:ℝ)/15) * row2 + ((31:ℝ)/12) * row3 + ((-55:ℝ)/4) * row4 + ((-11:ℝ)) * row5 + ((-4:ℝ)) * row6 + ((-3:ℝ)/2) * row7 + ((-86:ℝ)/3) * row8 + ((-10:ℝ)/3) * row9 + ((-5:ℝ)/12) * row10 + ((127:ℝ)/10) * row11

#print axioms third_block_16
end
end EHReflect.Moments

/- replay source K91ThirdBlock17 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_17 : ((131:ℝ)/9) * integralMom (error (error f)) [1,0,1] + ((-6:ℝ)) * integralMom (error (error f)) [1,0,2] + ((4:ℝ)/45) * integralMom (error (error f)) [1,0,3] + ((1:ℝ)/2) * integralMom (error (error f)) [1,1] + ((-113:ℝ)/30) * integralMom (error (error f)) [1,1,1] + ((3:ℝ)/5) * integralMom (error (error f)) [1,1,2] + ((-49:ℝ)/18) * integralMom (error (error f)) [1,2] + ((11:ℝ)/4) * integralMom (error (error f)) [1,3] + ((-38:ℝ)/45) * integralMom (error (error f)) [1,4] + ((-151:ℝ)/6) * integralMom (error (error f)) [2] + ((1:ℝ)) * integralMom (error (error f)) [2,0] + ((1:ℝ)/2) * integralMom (error (error f)) [2,0,0] + ((229:ℝ)/30) * integralMom (error (error f)) [2,0,0,0] + ((-229:ℝ)/60) * integralMom (error (error f)) [2,0,0,1] + ((-206:ℝ)/45) * integralMom (error (error f)) [2,0,1] + ((-19:ℝ)/45) * integralMom (error (error f)) [2,0,2] + ((-35:ℝ)/36) * integralMom (error (error f)) [2,1] + ((2:ℝ)/45) * integralMom (error (error f)) [2,1,1] + ((53:ℝ)/45) * integralMom (error (error f)) [2,2] + ((-19:ℝ)/45) * integralMom (error (error f)) [2,3] + ((151:ℝ)/6) * integralMom (error (error f)) [3] + ((-3:ℝ)/4) * integralMom (error (error f)) [3,0] + ((-3:ℝ)/10) * integralMom (error (error f)) [3,0,0] + ((-229:ℝ)/60) * integralMom (error (error f)) [3,0,0,0] + ((-13:ℝ)/18) * integralMom (error (error f)) [3,0,1] + ((17:ℝ)/60) * integralMom (error (error f)) [3,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((-1:ℝ)) * integralMom (error (error f)) [1,0,1] + ((2:ℝ)/5) * integralMom (error (error f)) [1,0,2] + ((1:ℝ)/5) * integralMom (error (error f)) [1,1,1] + ((2:ℝ)/5) * integralMom (error (error f)) [2,0,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,0,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (error (error f)) [1,0,2] + ((1:ℝ)/2) * integralMom (error (error f)) [1,0,3] + ((1:ℝ)/6) * integralMom (error (error f)) [1,1,2] + ((1:ℝ)/3) * integralMom (error (error f)) [2,0,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,0,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((-1:ℝ)) * integralMom (error (error f)) [1,1] + ((1:ℝ)/2) * integralMom (error (error f)) [1,2] + ((1:ℝ)/2) * integralMom (error (error f)) [2,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((-1:ℝ)) * integralMom (error (error f)) [1,1,1] + ((2:ℝ)/3) * integralMom (error (error f)) [1,1,2] + ((1:ℝ)/3) * integralMom (error (error f)) [2,1,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [1,2,1] = integralMom (error (error f)) [1,1,2] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * integralMom (error (error f)) [1,2] + ((3:ℝ)/5) * integralMom (error (error f)) [1,3] + ((2:ℝ)/5) * integralMom (error (error f)) [2,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((-1:ℝ)) * integralMom (error (error f)) [1,3] + ((2:ℝ)/3) * integralMom (error (error f)) [1,4] + ((1:ℝ)/3) * integralMom (error (error f)) [2,3] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * integralMom (error (error f)) [2] + ((1:ℝ)) * integralMom (error (error f)) [3] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * integralMom (error (error f)) [2,0] + ((1:ℝ)/4) * integralMom (error (error f)) [2,1] + ((3:ℝ)/4) * integralMom (error (error f)) [3,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[2,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * integralMom (error (error f)) [2,0,0] + ((2:ℝ)/5) * integralMom (error (error f)) [2,0,1] + ((3:ℝ)/5) * integralMom (error (error f)) [3,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[2,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [2,1,0] = integralMom (error (error f)) [2,0,1] := by
      exact secondSame_perm91 hf hs 2 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * integralMom (error (error f)) [2,0,0,0] + ((1:ℝ)/2) * integralMom (error (error f)) [2,0,0,1] + ((1:ℝ)/2) * integralMom (error (error f)) [3,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[2,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [2,0,1,0] = integralMom (error (error f)) [2,0,0,1] := by
      exact secondSame_perm91 hf hs 2 (by decide)
    have p1 : integralMom (error (error f)) [2,1,0,0] = integralMom (error (error f)) [2,0,0,1] := by
      exact secondSame_perm91 hf hs 2 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row10 : ((-1:ℝ)) * integralMom (error (error f)) [2,0,1] + ((1:ℝ)/3) * integralMom (error (error f)) [2,0,2] + ((1:ℝ)/6) * integralMom (error (error f)) [2,1,1] + ((1:ℝ)/2) * integralMom (error (error f)) [3,0,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[2,0,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (error (error f)) [2,1] + ((2:ℝ)/5) * integralMom (error (error f)) [2,2] + ((3:ℝ)/5) * integralMom (error (error f)) [3,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[2,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((-131:ℝ)/9) * row0 + ((8:ℝ)/45) * row1 + ((-1:ℝ)/2) * row2 + ((77:ℝ)/90) * row3 + ((89:ℝ)/36) * row4 + ((-19:ℝ)/15) * row5 + ((151:ℝ)/6) * row6 + ((-1:ℝ)) * row7 + ((-1:ℝ)/2) * row8 + ((-229:ℝ)/30) * row9 + ((-13:ℝ)/9) * row10 + ((17:ℝ)/36) * row11

#print axioms third_block_17
end
end EHReflect.Moments

/- replay source K91ThirdBlock18 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_18 : ((-53:ℝ)/45) * integralMom (error (error f)) [2,2] + ((53:ℝ)/90) * integralMom (error (error f)) [2,3] + ((-151:ℝ)/6) * integralMom (error (error f)) [3] + ((3:ℝ)/4) * integralMom (error (error f)) [3,0] + ((3:ℝ)/10) * integralMom (error (error f)) [3,0,0] + ((-1:ℝ)/10) * integralMom (error (error f)) [3,0,1] + ((-17:ℝ)/60) * integralMom (error (error f)) [3,1] + ((19:ℝ)/30) * integralMom (error (error f)) [3,2] + ((157:ℝ)/6) * integralMom (error (error f)) [4] + ((-1:ℝ)/5) * integralMom (error (error f)) [4,0,0] + ((-1:ℝ)/90) * integralMom (error (error f)) [4,1] + ((-1:ℝ)/2) * integralMom (error (error f)) [5,0] + ((-1:ℝ)) * integralMom (error (error f)) [6] + ((7:ℝ)/12) * integralMom (side (error f)) [0,0,0,0,0,0] + ((-7:ℝ)/18) * integralMom (side (error f)) [0,0,0,0,0,1] + ((-91:ℝ)/30) * integralMom (side (error f)) [0,0,0,0,1] + ((91:ℝ)/90) * integralMom (side (error f)) [0,0,0,0,2] + ((91:ℝ)/90) * integralMom (side (error f)) [0,0,0,1,1] + ((-35:ℝ)/6) * integralMom (side (error f)) [0,0,1,1] + ((35:ℝ)/9) * integralMom (side (error f)) [0,0,1,2] + ((-43:ℝ)/3) * integralMom (side (error f)) [0,1,0] + ((-7:ℝ)/36) * integralMom (side (error f)) [0,1,0,0,0,0] + ((91:ℝ)/90) * integralMom (side (error f)) [0,1,0,0,1] + ((43:ℝ)/12) * integralMom (side (error f)) [0,1,1] + ((35:ℝ)/18) * integralMom (side (error f)) [0,1,1,1] + ((43:ℝ)/6) * integralMom (side (error f)) [0,2,0] + ((43:ℝ)/12) * integralMom (side (error f)) [1,1,0] ≤ ((0:ℝ))*δ := by
  have row0 : ((-1:ℝ)) * integralMom (error (error f)) [2,2] + ((1:ℝ)/2) * integralMom (error (error f)) [2,3] + ((1:ℝ)/2) * integralMom (error (error f)) [3,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[2,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (error (error f)) [3] + ((1:ℝ)) * integralMom (error (error f)) [4] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((-1:ℝ)) * integralMom (error (error f)) [3,0] + ((1:ℝ)/5) * integralMom (error (error f)) [3,1] + ((4:ℝ)/5) * integralMom (error (error f)) [4,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[3,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((-1:ℝ)) * integralMom (error (error f)) [3,0,0] + ((1:ℝ)/3) * integralMom (error (error f)) [3,0,1] + ((2:ℝ)/3) * integralMom (error (error f)) [4,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[3,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [3,1,0] = integralMom (error (error f)) [3,0,1] := by
      exact secondSame_perm91 hf hs 3 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * integralMom (error (error f)) [3,1] + ((1:ℝ)/3) * integralMom (error (error f)) [3,2] + ((2:ℝ)/3) * integralMom (error (error f)) [4,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[3,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((-1:ℝ)) * integralMom (error (error f)) [4] + ((1:ℝ)) * integralMom (error (error f)) [5] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[4]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * integralMom (error (error f)) [4,0] + ((1:ℝ)/6) * integralMom (error (error f)) [4,1] + ((5:ℝ)/6) * integralMom (error (error f)) [5,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[4,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * integralMom (error (error f)) [5] + ((1:ℝ)) * integralMom (error (error f)) [6] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[5]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * integralMom (side (error f)) [0,0,0,0,0,0] + ((2:ℝ)/3) * integralMom (side (error f)) [0,0,0,0,0,1] + ((1:ℝ)/3) * integralMom (side (error f)) [0,1,0,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,0,0,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [0,0,0,0,1,0] = integralMom (side (error f)) [0,0,0,0,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 0 (by decide)
    have p1 : integralMom (side (error f)) [0,0,0,1,0,0] = integralMom (side (error f)) [0,0,0,0,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 0 (by decide)
    have p2 : integralMom (side (error f)) [0,0,1,0,0,0] = integralMom (side (error f)) [0,0,0,0,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 0 (by decide)
    have p3 : integralMom (side (error f)) [1,0,0,0,0,0] = integralMom (side (error f)) [0,1,0,0,0,0] := by
      calc
        _ = integralMom (side (error f)) [1,0,0,0,0,0] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [0,0,0,0]
    simp only [p0,p1,p2,p3] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * integralMom (side (error f)) [0,0,0,0,1] + ((1:ℝ)/3) * integralMom (side (error f)) [0,0,0,0,2] + ((1:ℝ)/3) * integralMom (side (error f)) [0,0,0,1,1] + ((1:ℝ)/3) * integralMom (side (error f)) [0,1,0,0,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,0,0,0,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [0,0,1,0,1] = integralMom (side (error f)) [0,0,0,1,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 0 (by decide)
    have p1 : integralMom (side (error f)) [1,0,0,0,1] = integralMom (side (error f)) [0,1,0,0,1] := by
      calc
        _ = integralMom (side (error f)) [1,0,0,0,1] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [0,0,1]
    simp only [p0,p1] at hv
    linarith only [hv]
  have row10 : ((-1:ℝ)) * integralMom (side (error f)) [0,0,1,1] + ((2:ℝ)/3) * integralMom (side (error f)) [0,0,1,2] + ((1:ℝ)/3) * integralMom (side (error f)) [0,1,1,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,0,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [0,0,2,1] = integralMom (side (error f)) [0,0,1,2] := by
      exact secondDistinct_tail_perm91 hf hs 0 0 (by decide)
    have p1 : integralMom (side (error f)) [1,0,1,1] = integralMom (side (error f)) [0,1,1,1] := by
      calc
        _ = integralMom (side (error f)) [1,0,1,1] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [1,1]
    simp only [p0,p1] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (side (error f)) [0,1,0] + ((1:ℝ)/4) * integralMom (side (error f)) [0,1,1] + ((1:ℝ)/2) * integralMom (side (error f)) [0,2,0] + ((1:ℝ)/4) * integralMom (side (error f)) [1,1,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,1,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((53:ℝ)/45) * row0 + ((151:ℝ)/6) * row1 + ((-3:ℝ)/4) * row2 + ((-3:ℝ)/10) * row3 + ((2:ℝ)/15) * row4 + ((-1:ℝ)) * row5 + ((-3:ℝ)/5) * row6 + ((-1:ℝ)) * row7 + ((-7:ℝ)/12) * row8 + ((91:ℝ)/30) * row9 + ((35:ℝ)/6) * row10 + ((43:ℝ)/3) * row11

#print axioms third_block_18
end
end EHReflect.Moments

/- replay source K91ThirdBlock19 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_19 : ((-7:ℝ)/9) * integralMom (side (error f)) [0,1,0,0,0] + ((7:ℝ)/18) * integralMom (side (error f)) [0,1,0,0,1] + ((-175:ℝ)/9) * integralMom (side (error f)) [0,1,1] + ((70:ℝ)/9) * integralMom (side (error f)) [0,1,2] + ((86:ℝ)/3) * integralMom (side (error f)) [0,2] + ((-284:ℝ)/9) * integralMom (side (error f)) [0,2,0] + ((-112:ℝ)/15) * integralMom (side (error f)) [0,2,0,0] + ((7:ℝ)/27) * integralMom (side (error f)) [0,2,0,0,0] + ((112:ℝ)/45) * integralMom (side (error f)) [0,2,0,1] + ((-301:ℝ)/45) * integralMom (side (error f)) [0,2,1] + ((187:ℝ)/27) * integralMom (side (error f)) [0,2,2] + ((-57:ℝ)/2) * integralMom (side (error f)) [0,3] + ((284:ℝ)/15) * integralMom (side (error f)) [0,3,0] + ((56:ℝ)/15) * integralMom (side (error f)) [0,3,0,0] + ((187:ℝ)/18) * integralMom (side (error f)) [0,3,1] + ((14:ℝ)/3) * integralMom (side (error f)) [0,5] + ((-43:ℝ)/6) * integralMom (side (error f)) [1,1] + ((8:ℝ)) * integralMom (side (error f)) [1,1,0] + ((115:ℝ)/12) * integralMom (side (error f)) [1,1,0,0] + ((7:ℝ)/54) * integralMom (side (error f)) [1,1,0,0,0] + ((-115:ℝ)/36) * integralMom (side (error f)) [1,1,0,1] + ((-413:ℝ)/144) * integralMom (side (error f)) [1,1,1] + ((3713:ℝ)/2160) * integralMom (side (error f)) [1,1,2] + ((-4:ℝ)/45) * integralMom (side (error f)) [1,2,0] + ((-463:ℝ)/90) * integralMom (side (error f)) [1,2,0,0] + ((7453:ℝ)/1080) * integralMom (side (error f)) [1,2,1] + ((7:ℝ)/5) * integralMom (side (error f)) [1,3] + ((14:ℝ)/15) * integralMom (side (error f)) [1,4] ≤ ((0:ℝ))*δ := by
  have row0 : ((-1:ℝ)) * integralMom (side (error f)) [0,1,0,0,0] + ((1:ℝ)/2) * integralMom (side (error f)) [0,1,0,0,1] + ((1:ℝ)/3) * integralMom (side (error f)) [0,2,0,0,0] + ((1:ℝ)/6) * integralMom (side (error f)) [1,1,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,1,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [0,1,0,1,0] = integralMom (side (error f)) [0,1,0,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 1 (by decide)
    have p1 : integralMom (side (error f)) [0,1,1,0,0] = integralMom (side (error f)) [0,1,0,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (side (error f)) [0,1,1] + ((2:ℝ)/5) * integralMom (side (error f)) [0,1,2] + ((2:ℝ)/5) * integralMom (side (error f)) [0,2,1] + ((1:ℝ)/5) * integralMom (side (error f)) [1,1,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((-1:ℝ)) * integralMom (side (error f)) [0,2] + ((3:ℝ)/4) * integralMom (side (error f)) [0,3] + ((1:ℝ)/4) * integralMom (side (error f)) [1,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((-1:ℝ)) * integralMom (side (error f)) [0,2,0] + ((1:ℝ)/5) * integralMom (side (error f)) [0,2,1] + ((3:ℝ)/5) * integralMom (side (error f)) [0,3,0] + ((1:ℝ)/5) * integralMom (side (error f)) [1,2,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,2,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * integralMom (side (error f)) [0,2,0,0] + ((1:ℝ)/3) * integralMom (side (error f)) [0,2,0,1] + ((1:ℝ)/2) * integralMom (side (error f)) [0,3,0,0] + ((1:ℝ)/6) * integralMom (side (error f)) [1,2,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,2,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [0,2,1,0] = integralMom (side (error f)) [0,2,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 2 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row5 : ((-1:ℝ)) * integralMom (side (error f)) [0,2,1] + ((1:ℝ)/3) * integralMom (side (error f)) [0,2,2] + ((1:ℝ)/2) * integralMom (side (error f)) [0,3,1] + ((1:ℝ)/6) * integralMom (side (error f)) [1,2,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,2,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * integralMom (side (error f)) [0,3] + ((4:ℝ)/5) * integralMom (side (error f)) [0,4] + ((1:ℝ)/5) * integralMom (side (error f)) [1,3] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * integralMom (side (error f)) [0,4] + ((5:ℝ)/6) * integralMom (side (error f)) [0,5] + ((1:ℝ)/6) * integralMom (side (error f)) [1,4] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,4]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * integralMom (side (error f)) [1,1] + ((1:ℝ)) * integralMom (side (error f)) [1,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [2,1] = integralMom (side (error f)) [1,2] := by
      calc
        _ = integralMom (side (error f)) [2,1] := secondDistinct_tail_perm91 hf hs 2 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 1 []
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * integralMom (side (error f)) [1,1,0] + ((1:ℝ)/5) * integralMom (side (error f)) [1,1,1] + ((4:ℝ)/5) * integralMom (side (error f)) [1,2,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[1,1,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [2,1,0] = integralMom (side (error f)) [1,2,0] := by
      calc
        _ = integralMom (side (error f)) [2,1,0] := secondDistinct_tail_perm91 hf hs 2 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 1 [0]
    simp only [p0] at hv
    linarith only [hv]
  have row10 : ((-1:ℝ)) * integralMom (side (error f)) [1,1,0,0] + ((1:ℝ)/3) * integralMom (side (error f)) [1,1,0,1] + ((2:ℝ)/3) * integralMom (side (error f)) [1,2,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[1,1,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,1,1,0] = integralMom (side (error f)) [1,1,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 1 1 (by decide)
    have p1 : integralMom (side (error f)) [2,1,0,0] = integralMom (side (error f)) [1,2,0,0] := by
      calc
        _ = integralMom (side (error f)) [2,1,0,0] := secondDistinct_tail_perm91 hf hs 2 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 1 [0,0]
    simp only [p0,p1] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (side (error f)) [1,1,1] + ((1:ℝ)/3) * integralMom (side (error f)) [1,1,2] + ((2:ℝ)/3) * integralMom (side (error f)) [1,2,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[1,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [2,1,1] = integralMom (side (error f)) [1,2,1] := by
      calc
        _ = integralMom (side (error f)) [2,1,1] := secondDistinct_tail_perm91 hf hs 2 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 1 [1]
    simp only [p0] at hv
    linarith only [hv]
  linear_combination ((7:ℝ)/9) * row0 + ((175:ℝ)/9) * row1 + ((-86:ℝ)/3) * row2 + ((284:ℝ)/9) * row3 + ((112:ℝ)/15) * row4 + ((187:ℝ)/9) * row5 + ((7:ℝ)) * row6 + ((28:ℝ)/5) * row7 + ((43:ℝ)/6) * row8 + ((-8:ℝ)) * row9 + ((-115:ℝ)/12) * row10 + ((3713:ℝ)/720) * row11

#print axioms third_block_19
end
end EHReflect.Moments

/- replay source K91ThirdBlock20 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_20 : ((-7:ℝ)/72) * integralMom (error (error f)) [0,0,0,0,0,1] + ((-1:ℝ)) * integralMom (error (error f)) [0,0,0,0,1] + ((46:ℝ)/15) * integralMom (error (error f)) [0,0,0,0,2] + ((-6:ℝ)) * integralMom (error (error f)) [0,0,0,2] + ((-13:ℝ)/4) * integralMom (error (error f)) [0,0,1,1] + ((53:ℝ)/8) * integralMom (error (error f)) [0,0,1,2] + ((-49:ℝ)/18) * integralMom (error (error f)) [0,0,2] + ((-2:ℝ)/45) * integralMom (error (error f)) [0,0,4] + ((-31:ℝ)/36) * integralMom (error (error f)) [0,1,1] + ((-2263:ℝ)/120) * integralMom (error (error f)) [0,2,2] + ((-7:ℝ)/72) * integralMom (error (error f)) [1,0,0,0,0,0] + ((-1:ℝ)/18) * integralMom (error (error f)) [1,0,0,0,1] + ((1:ℝ)) * integralMom (error (error f)) [1,0,0,1] + ((-5:ℝ)/18) * integralMom (error (error f)) [1,0,0,2] + ((-31:ℝ)/36) * integralMom (error (error f)) [1,0,1] + ((6:ℝ)) * integralMom (error (error f)) [1,0,2] + ((13:ℝ)/4) * integralMom (error (error f)) [1,1,1] + ((53:ℝ)/6) * integralMom (error (error f)) [1,1,2] + ((49:ℝ)/18) * integralMom (error (error f)) [1,2] + ((2:ℝ)/45) * integralMom (error (error f)) [1,4] + ((5:ℝ)/36) * integralMom (error (error f)) [2,0,0,0,0] + ((5:ℝ)/9) * integralMom (error (error f)) [2,0,2] + ((31:ℝ)/18) * integralMom (error (error f)) [2,1] + ((1:ℝ)/6) * integralMom (error (error f)) [3,0,0,0] ≤ ((23609:ℝ)/120)*δ := by
  have row0 : ((1:ℝ)) * integralMom (error (error f)) [0,0,0,0,2] + ((-1:ℝ)) * integralMom (error (error f)) [0,0,1,2] ≤ ((6:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [0,0] [2] 0 (hS 3 2 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  have row1 : ((1:ℝ)) * integralMom (error (error f)) [0,0,1,2] + ((-1:ℝ)) * integralMom (error (error f)) [0,2,2] ≤ ((3:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [0] [2] 1 (hS 2 1 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,1,0,2] = integralMom (error (error f)) [0,0,1,2] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    simp only [p0] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  have row2 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,0,0,1] + ((1:ℝ)) * integralMom (error (error f)) [1,0,0,1] ≤ ((5:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [0,0,1] 0 (hS 3 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row3 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,0,2] + ((1:ℝ)) * integralMom (error (error f)) [1,0,2] ≤ ((5:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [0,2] 0 (hS 2 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row4 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,1,1] + ((1:ℝ)) * integralMom (error (error f)) [1,1,1] ≤ ((5:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [1,1] 0 (hS 2 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row5 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,1,2] + ((1:ℝ)) * integralMom (error (error f)) [1,1,2] ≤ ((6:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [1,2] 0 (hS 2 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row6 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,2] + ((1:ℝ)) * integralMom (error (error f)) [1,2] ≤ ((4:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [2] 0 (hS 1 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row7 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,4] + ((1:ℝ)) * integralMom (error (error f)) [1,4] ≤ ((6:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [4] 0 (hS 1 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row8 : ((-1:ℝ)/2) * integralMom (error (error f)) [0,0,0,0,0,1] + ((-1:ℝ)/2) * integralMom (error (error f)) [1,0,0,0,0,0] + ((1:ℝ)) * integralMom (error (error f)) [2,0,0,0,0] ≤ ((3:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [0,0,0,0] 1 (hS 4 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,1,0,0,0,0] = integralMom (error (error f)) [0,0,0,0,0,1] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    simp only [p0] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row9 : ((-1:ℝ)/2) * integralMom (error (error f)) [0,0,1,2] + ((-1:ℝ)/2) * integralMom (error (error f)) [1,0,0,2] + ((1:ℝ)) * integralMom (error (error f)) [2,0,2] ≤ ((3:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [0,2] 1 (hS 2 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,1,0,2] = integralMom (error (error f)) [0,0,1,2] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    simp only [p0] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row10 : ((-1:ℝ)/2) * integralMom (error (error f)) [0,1,1] + ((-1:ℝ)/2) * integralMom (error (error f)) [1,0,1] + ((1:ℝ)) * integralMom (error (error f)) [2,1] ≤ ((2:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [1] 1 (hS 1 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row11 : ((-1:ℝ)/3) * integralMom (error (error f)) [0,0,0,0,2] + ((-1:ℝ)/3) * integralMom (error (error f)) [1,0,0,0,1] + ((-1:ℝ)/3) * integralMom (error (error f)) [2,0,0,0,0] + ((1:ℝ)) * integralMom (error (error f)) [3,0,0,0] ≤ ((2:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [0,0,0] 2 (hS 3 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,2,0,0,0] = integralMom (error (error f)) [0,0,0,0,2] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    have p1 : integralMom (error (error f)) [1,1,0,0,0] = integralMom (error (error f)) [1,0,0,0,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    simp only [p0,p1] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  linear_combination ((281:ℝ)/90) * row0 + ((2263:ℝ)/120) * row1 + ((1:ℝ)) * row2 + ((6:ℝ)) * row3 + ((13:ℝ)/4) * row4 + ((53:ℝ)/6) * row5 + ((49:ℝ)/18) * row6 + ((2:ℝ)/45) * row7 + ((7:ℝ)/36) * row8 + ((5:ℝ)/9) * row9 + ((31:ℝ)/18) * row10 + ((1:ℝ)/6) * row11

#print axioms third_block_20
end
end EHReflect.Moments

/- replay source K91ThirdBlock21 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_21 : ((-1:ℝ)/12) * integralMom (error (error f)) [0,0,0,3] + ((-1:ℝ)/3) * integralMom (error (error f)) [0,0,1,2] + ((-2:ℝ)/15) * integralMom (error (error f)) [0,0,4] + ((-2:ℝ)/45) * integralMom (error (error f)) [0,1,3] + ((-1:ℝ)/6) * integralMom (error (error f)) [0,5] + ((-1:ℝ)/12) * integralMom (error (error f)) [1,0,0,2] + ((-1:ℝ)/3) * integralMom (error (error f)) [1,0,1,1] + ((-2:ℝ)/15) * integralMom (error (error f)) [1,0,3] + ((-2:ℝ)/45) * integralMom (error (error f)) [1,1,2] + ((-1:ℝ)/6) * integralMom (error (error f)) [1,4] + ((-5:ℝ)/12) * integralMom (error (error f)) [2,0,0,1] + ((-2:ℝ)/15) * integralMom (error (error f)) [2,0,2] + ((-2:ℝ)/45) * integralMom (error (error f)) [2,1,1] + ((-1:ℝ)/6) * integralMom (error (error f)) [2,3] + ((-1:ℝ)/12) * integralMom (error (error f)) [3,0,0,0] + ((37:ℝ)/45) * integralMom (error (error f)) [3,0,1] + ((-1:ℝ)/6) * integralMom (error (error f)) [3,2] + ((1:ℝ)/5) * integralMom (error (error f)) [4,0,0] + ((1:ℝ)/90) * integralMom (error (error f)) [4,1] + ((1:ℝ)/2) * integralMom (error (error f)) [5,0] + ((1:ℝ)) * integralMom (error (error f)) [6] + ((7:ℝ)/54) * integralMom (side (error f)) [0,0,0,0,0,1] + ((-35:ℝ)/6) * integralMom (side (error f)) [0,0,0,0,1] + ((-91:ℝ)/90) * integralMom (side (error f)) [0,0,0,0,2] + ((70:ℝ)/9) * integralMom (side (error f)) [0,0,0,2] + ((35:ℝ)/6) * integralMom (side (error f)) [0,0,1,1] + ((1111:ℝ)/54) * integralMom (side (error f)) [0,0,1,2] + ((7:ℝ)/54) * integralMom (side (error f)) [0,1,0,0,0,0] + ((35:ℝ)/18) * integralMom (side (error f)) [0,1,0,0,1] + ((-3937:ℝ)/270) * integralMom (side (error f)) [0,1,0,2] + ((-70:ℝ)/9) * integralMom (side (error f)) [0,1,2] + ((-7:ℝ)/27) * integralMom (side (error f)) [0,2,0,0,0] + ((-187:ℝ)/27) * integralMom (side (error f)) [0,2,2] ≤ ((5387:ℝ)/18)*δ := by
  have row0 : ((-1:ℝ)/3) * integralMom (error (error f)) [0,0,1,2] + ((-1:ℝ)/3) * integralMom (error (error f)) [1,0,1,1] + ((-1:ℝ)/3) * integralMom (error (error f)) [2,0,0,1] + ((1:ℝ)) * integralMom (error (error f)) [3,0,1] ≤ ((2:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [0,1] 2 (hS 2 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,2,0,1] = integralMom (error (error f)) [0,0,1,2] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    have p1 : integralMom (error (error f)) [1,1,0,1] = integralMom (error (error f)) [1,0,1,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    simp only [p0,p1] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row1 : ((-1:ℝ)/4) * integralMom (error (error f)) [0,0,0,3] + ((-1:ℝ)/4) * integralMom (error (error f)) [1,0,0,2] + ((-1:ℝ)/4) * integralMom (error (error f)) [2,0,0,1] + ((-1:ℝ)/4) * integralMom (error (error f)) [3,0,0,0] + ((1:ℝ)) * integralMom (error (error f)) [4,0,0] ≤ ((3:ℝ)/2)*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [0,0] 3 (hS 2 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,3,0,0] = integralMom (error (error f)) [0,0,0,3] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    have p1 : integralMom (error (error f)) [1,2,0,0] = integralMom (error (error f)) [1,0,0,2] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    have p2 : integralMom (error (error f)) [2,1,0,0] = integralMom (error (error f)) [2,0,0,1] := by
      exact secondSame_perm91 hf hs 2 (by decide)
    simp only [p0,p1,p2] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row2 : ((-1:ℝ)/4) * integralMom (error (error f)) [0,1,3] + ((-1:ℝ)/4) * integralMom (error (error f)) [1,1,2] + ((-1:ℝ)/4) * integralMom (error (error f)) [2,1,1] + ((-1:ℝ)/4) * integralMom (error (error f)) [3,0,1] + ((1:ℝ)) * integralMom (error (error f)) [4,1] ≤ ((3:ℝ)/2)*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [1] 3 (hS 1 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,3,1] = integralMom (error (error f)) [0,1,3] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    have p1 : integralMom (error (error f)) [1,2,1] = integralMom (error (error f)) [1,1,2] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    simp only [p0,p1] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row3 : ((-1:ℝ)/5) * integralMom (error (error f)) [0,0,4] + ((-1:ℝ)/5) * integralMom (error (error f)) [1,0,3] + ((-1:ℝ)/5) * integralMom (error (error f)) [2,0,2] + ((-1:ℝ)/5) * integralMom (error (error f)) [3,0,1] + ((-1:ℝ)/5) * integralMom (error (error f)) [4,0,0] + ((1:ℝ)) * integralMom (error (error f)) [5,0] ≤ ((6:ℝ)/5)*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [0] 4 (hS 1 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,4,0] = integralMom (error (error f)) [0,0,4] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    have p1 : integralMom (error (error f)) [1,3,0] = integralMom (error (error f)) [1,0,3] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    have p2 : integralMom (error (error f)) [2,2,0] = integralMom (error (error f)) [2,0,2] := by
      exact secondSame_perm91 hf hs 2 (by decide)
    have p3 : integralMom (error (error f)) [3,1,0] = integralMom (error (error f)) [3,0,1] := by
      exact secondSame_perm91 hf hs 3 (by decide)
    simp only [p0,p1,p2,p3] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row4 : ((-1:ℝ)/6) * integralMom (error (error f)) [0,5] + ((-1:ℝ)/6) * integralMom (error (error f)) [1,4] + ((-1:ℝ)/6) * integralMom (error (error f)) [2,3] + ((-1:ℝ)/6) * integralMom (error (error f)) [3,2] + ((-1:ℝ)/6) * integralMom (error (error f)) [4,1] + ((-1:ℝ)/6) * integralMom (error (error f)) [5,0] + ((1:ℝ)) * integralMom (error (error f)) [6] ≤ ((1:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [] 5 (hS 0 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row5 : ((-1:ℝ)) * integralMom (side (error f)) [0,0,0,0,1] + ((1:ℝ)) * integralMom (side (error f)) [0,0,1,1] ≤ ((5:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [0,0] [1] 0 (hD 3 2 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row6 : ((-1:ℝ)) * integralMom (side (error f)) [0,0,0,0,2] + ((1:ℝ)) * integralMom (side (error f)) [0,0,1,2] ≤ ((6:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [0,0] [2] 0 (hD 3 2 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row7 : ((1:ℝ)) * integralMom (side (error f)) [0,0,0,0,2] + ((-1:ℝ)) * integralMom (side (error f)) [0,1,0,2] ≤ ((6:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [0] [0,2] 0 (hD 3 1 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  have row8 : ((1:ℝ)) * integralMom (side (error f)) [0,1,0,0,1] + ((-1:ℝ)) * integralMom (side (error f)) [0,1,0,2] ≤ ((3:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [0,1,0] [] 1 (hD 3 3 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [0,1,0,1,0] = integralMom (side (error f)) [0,1,0,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 1 (by decide)
    simp only [p0] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  have row9 : ((1:ℝ)) * integralMom (side (error f)) [0,0,0,2] + ((-1:ℝ)) * integralMom (side (error f)) [0,1,2] ≤ ((5:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [0] [2] 0 (hD 2 1 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  have row10 : ((1:ℝ)/2) * integralMom (side (error f)) [0,0,0,0,0,1] + ((1:ℝ)/2) * integralMom (side (error f)) [0,1,0,0,0,0] + ((-1:ℝ)) * integralMom (side (error f)) [0,2,0,0,0] ≤ ((3:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [0] [0,0,0] 1 (hD 4 1 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [0,0,1,0,0,0] = integralMom (side (error f)) [0,0,0,0,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 0 (by decide)
    simp only [p0] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  have row11 : ((1:ℝ)/2) * integralMom (side (error f)) [0,0,1,2] + ((1:ℝ)/2) * integralMom (side (error f)) [0,1,0,2] + ((-1:ℝ)) * integralMom (side (error f)) [0,2,2] ≤ ((3:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [0] [2] 1 (hD 2 1 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  linear_combination ((1:ℝ)) * row0 + ((1:ℝ)/3) * row1 + ((8:ℝ)/45) * row2 + ((2:ℝ)/3) * row3 + ((1:ℝ)) * row4 + ((35:ℝ)/6) * row5 + ((154:ℝ)/9) * row6 + ((161:ℝ)/10) * row7 + ((35:ℝ)/18) * row8 + ((70:ℝ)/9) * row9 + ((7:ℝ)/27) * row10 + ((187:ℝ)/27) * row11

#print axioms third_block_21
end
end EHReflect.Moments

/- replay source K91ThirdBlock22 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_22 : ((13:ℝ)/9) * integralMom (side (error f)) [0,1,0,0,1] + ((3713:ℝ)/2160) * integralMom (side (error f)) [0,1,0,2] + ((1:ℝ)/9) * integralMom (side (error f)) [0,1,1,1] + ((-4:ℝ)/3) * integralMom (side (error f)) [1,1,0,1] + ((-3713:ℝ)/2160) * integralMom (side (error f)) [1,1,2] + ((-2:ℝ)/9) * integralMom (side (error f)) [1,2,1] ≤ ((7073:ℝ)/360)*δ := by
  have row0 : ((1:ℝ)) * integralMom (side (error f)) [0,1,0,0,1] + ((-1:ℝ)) * integralMom (side (error f)) [1,1,0,1] ≤ ((6:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [1] [0,1] 0 (hD 3 1 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,0,0,1] = integralMom (side (error f)) [0,1,0,0,1] := by
      calc
        _ = integralMom (side (error f)) [1,0,0,0,1] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [0,0,1]
    simp only [p0] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  have row1 : ((1:ℝ)) * integralMom (side (error f)) [0,1,0,2] + ((-1:ℝ)) * integralMom (side (error f)) [1,1,2] ≤ ((6:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [1] [2] 0 (hD 2 1 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,0,2] = integralMom (side (error f)) [0,1,0,2] := by
      calc
        _ = integralMom (side (error f)) [1,0,0,2] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [0,2]
    simp only [p0] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  have row2 : ((1:ℝ)/2) * integralMom (side (error f)) [0,1,1,1] + ((1:ℝ)/2) * integralMom (side (error f)) [1,1,0,1] + ((-1:ℝ)) * integralMom (side (error f)) [1,2,1] ≤ ((3:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [1] [1] 1 (hD 2 1 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,1,1] = integralMom (side (error f)) [0,1,1,1] := by
      calc
        _ = integralMom (side (error f)) [1,0,1,1] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [1,1]
    simp only [p0] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  linear_combination ((13:ℝ)/9) * row0 + ((3713:ℝ)/2160) * row1 + ((2:ℝ)/9) * row2

#print axioms third_block_22
end
end EHReflect.Moments

/- replay source K91ThirdLP -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_grade9_lower : -thirdF91 f [2,2,2]≤(1547/3:ℝ)*δ := by
  have b0 := third_block_00 hf hs hδ hS hD
  have b1 := third_block_01 hf hs hδ hS hD
  have b2 := third_block_02 hf hs hδ hS hD
  have b3 := third_block_03 hf hs hδ hS hD
  have b4 := third_block_04 hf hs hδ hS hD
  have b5 := third_block_05 hf hs hδ hS hD
  have b6 := third_block_06 hf hs hδ hS hD
  have b7 := third_block_07 hf hs hδ hS hD
  have b8 := third_block_08 hf hs hδ hS hD
  have b9 := third_block_09 hf hs hδ hS hD
  have b10 := third_block_10 hf hs hδ hS hD
  have b11 := third_block_11 hf hs hδ hS hD
  have b12 := third_block_12 hf hs hδ hS hD
  have b13 := third_block_13 hf hs hδ hS hD
  have b14 := third_block_14 hf hs hδ hS hD
  have b15 := third_block_15 hf hs hδ hS hD
  have b16 := third_block_16 hf hs hδ hS hD
  have b17 := third_block_17 hf hs hδ hS hD
  have b18 := third_block_18 hf hs hδ hS hD
  have b19 := third_block_19 hf hs hδ hS hD
  have b20 := third_block_20 hf hs hδ hS hD
  have b21 := third_block_21 hf hs hδ hS hD
  have b22 := third_block_22 hf hs hδ hS hD
  linear_combination b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 + b13 + b14 + b15 + b16 + b17 + b18 + b19 + b20 + b21 + b22
#print axioms third_grade9_lower
end
end EHReflect.Moments

/- replay source K91ThirdNeg -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section

theorem allTests_neg91 {f : Parts→ℝ} (hf : AllTests f) : AllTests (-f) := by
  intro k
  obtain ⟨B,hB,h⟩ := (hf k).bd
  exact ⟨(hf k).meas.neg,B,hB,fun l hl hb => by simpa only [Pi.neg_apply,abs_neg] using h l hl hb⟩

theorem symmetric_neg91 {f : Parts→ℝ} (hs : SymmetricTest f) : SymmetricTest (-f) := by
  intro l k h
  simp only [Pi.neg_apply,hs l k h]

theorem defect_neg91 (i : ℕ) (f : Parts→ℝ) : defect i (-f) = -defect i f := by
  funext l
  simp only [defect,branch,mark,Pi.neg_apply,intervalIntegral.integral_neg,mul_neg]
  ring

theorem error_neg91 (f : Parts→ℝ) : error (-f) = -error f := defect_neg91 0 f
theorem side_neg91 (f : Parts→ℝ) : side (-f) = -side f := defect_neg91 1 f

theorem integralMom_neg91 (f : Parts→ℝ) (w : Word) : integralMom (-f) w = -integralMom f w := by
  simp only [integralMom,raw,Pi.neg_apply,mul_neg,integral_neg]

theorem thirdF_neg91 (f : Parts→ℝ) (w : Word) : thirdF91 (-f) w = -thirdF91 f w := by
  simp only [thirdF91,integralMom_neg91,Pi.neg_apply]
  ring

#print axioms defect_neg91
#print axioms thirdF_neg91
end
end EHReflect.Moments

/- replay source K91ThirdExact222 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0

theorem third_grade9_abs {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ) :
    |thirdF91 f [2,2,2]|≤(1547/3:ℝ)*δ := by
  have h1 := third_grade9_lower hf hs hδ hS hD
  have h2 := third_grade9_lower (f := -f) (allTests_neg91 hf) (symmetric_neg91 hs) hδ
    (by simpa only [error_neg91,defect_neg91,Pi.neg_apply,abs_neg] using hS)
    (by simpa only [error_neg91,side_neg91,defect_neg91,Pi.neg_apply,abs_neg] using hD)
  rw [thirdF_neg91,neg_neg] at h2
  exact abs_le.mpr ⟨by linarith only [h1],h2⟩

#print axioms third_grade9_abs
end
end EHReflect.Moments

/- replay source K91ThirdDensity222 -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0

theorem density_grade9_222 {a : Parts→ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    (M : ℝ) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error (signed M a))) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error (signed M a))) t|≤δ)
    (h0 : a [1]=0) :
    |integralMom a [2,2,2]| ≤ (1547/3:ℝ)*δ := by
  have h := third_grade9_abs (signed_all ha M) (signed_sym hs M) hδ hS hD
  have h' := odd_moment ha M (w:=[2,2,2]) (by decide) (by decide)
  rw [h0,sub_zero] at h'
  rw [h']
  exact h

theorem density_grade9_raw222 {a : Parts→ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    (M : ℝ) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error (signed M a))) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error (signed M a))) t|≤δ)
    (h0 : a [1]=0) :
    |∫ t, (t.getD 0 0 * t.getD 1 0 * t.getD 2 0)^2 * a t ∂simplex 2 1| ≤ (1547/(3*5040):ℝ)*δ := by
  have h := density_grade9_222 ha hs M hδ hS hD h0
  have he : integralMom a [2,2,2] =
      5040*(∫ t, (t.getD 0 0 * t.getD 1 0 * t.getD 2 0)^2 * a t ∂simplex 2 1) := by
    unfold integralMom raw weight grade
    norm_num
    simp only [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [simplex_ae 2 1] with t ht
    rcases t with _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩
    · simp at ht
    · simp at ht
    · simp at ht
    · simp only [mon,term,List.getD_cons_zero,List.getD_cons_succ,List.tail_cons]
      norm_num [Nat.factorial]
      ring
  rw [he,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤5040)] at h
  linarith only [h]

#print axioms density_grade9_raw222
end
end EHReflect.Moments

/- replay source K91ThirdRecurrence -/
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset
set_option maxHeartbeats 0

/-- Abstract solution of the actual three-jump identity. The potential is certified
    by a pointwise supersolution inequality, not by bounding individual jumps. -/
theorem compare_third_potential {F : Word→ℝ} {N : ℕ} {V J : ℕ→ℕ→ℕ→ℝ}
    (h : ∀ l r a b, grade (node l r (a+b+1))≤N →
      |jump F l (b::r) a + jump F (l++[a]) r b - jump F l r (a+b+1)| ≤
      J (node l r (a+b+1)).length a b)
    (hV : ∀ r a b, J r a b +
      (∑ j∈range a, V (r+1) (a-1-j) b) +
      (∑ j∈range b, V (r+1) a j) ≤ (a+b+1:ℕ)*V r a b)
    (l r : Word) (a b : ℕ) (hg : grade (node l r (a+b+1))≤N) :
    |span F l r a b| ≤ V (node l r (a+b+1)).length a b := by
  have aux (n : ℕ) : ∀ (l r : Word) (a b : ℕ), a+b+1=n →
      grade (node l r n)≤N → |span F l r a b|≤V (node l r n).length a b := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l r a b he hg
      subst n
      let k := (node l r (a+b+1)).length
      have hleft : |∑ j∈range a, lhs F l r a b j| ≤ ∑ j∈range a, V (k+1) (a-1-j) b := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        have hh : grade (node (l++[j]) r (a-1-j+b+1)) ≤ N := by
          rw [node_grade] at hg ⊢
          simp only [grade,List.sum_append,List.length_append,List.sum_cons,
            List.length_cons,List.sum_nil,List.length_nil] at hg ⊢
          omega
        have hr : (node (l++[j]) r (a-1-j+b+1)).length = k+1 := by
          dsimp [k]
          simp only [node_len,List.length_append,List.length_cons,List.length_nil]
          omega
        simpa only [lhs,hr] using ih _ (by omega) (l++[j]) r (a-1-j) b rfl hh
      have hright : |∑ j∈range b, rhs F l r a b j| ≤ ∑ j∈range b, V (k+1) a j := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        have hh : grade (node l ((b-1-j)::r) (a+j+1)) ≤ N := by
          rw [node_grade] at hg ⊢
          simp only [grade,List.sum_cons,List.length_cons] at hg ⊢
          omega
        have hr : (node l ((b-1-j)::r) (a+j+1)).length = k+1 := by
          dsimp [k]
          simp only [node_len,List.length_cons]
          omega
        simpa only [rhs,hr] using ih _ (by omega) l ((b-1-j)::r) a j rfl hh
      have hp : 0 < (a:ℝ)+b+1 := by positivity
      apply le_of_mul_le_mul_left _ hp
      rw [←abs_of_pos hp,←abs_mul,identity,abs_of_pos hp]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
      have hjump := h l r a b hg
      have hv := hV k a b
      push_cast at hv
      change _ ≤ J k a b at hjump
      change _ ≤ ((a:ℝ)+b+1)*V k a b
      linarith only [hleft,hright,hjump,hv]
  exact aux _ l r a b rfl hg

#print axioms compare_third_potential
end EHReflect.Moments.Coupled

/- replay source K91SharpFirst -/
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset
set_option maxHeartbeats 0

def sharpTau (a b : ℕ) : ℝ := if a=0 then (if b=0 then 1 else 3/2) else (if b=0 then 3/2 else 2)
def sharpJumpCount (a b : ℕ) : ℝ := 1 + (if a=0 then 0 else 1) + (if b=0 then 0 else 1)

theorem sharpTau_upper (a b : ℕ) : sharpTau a b≤2 := by
  unfold sharpTau
  split <;> split <;> norm_num

theorem sharpTau_sum (a b : ℕ) :
    sharpJumpCount a b +
      (∑ j∈range a, sharpTau j b) + (∑ j∈range b, sharpTau a j) =
      ((a:ℝ)+b+1)*sharpTau a b := by
  cases a with
  | zero =>
    cases b with
    | zero => norm_num [sharpTau,sharpJumpCount]
    | succ b =>
      rw [sum_range_succ']
      simp [sharpTau,sharpJumpCount,sum_const]
      ring
  | succ a =>
    cases b with
    | zero =>
      rw [sum_range_succ']
      simp [sharpTau,sharpJumpCount,sum_const]
      ring
    | succ b =>
      rw [sum_range_succ',sum_range_succ']
      simp [sharpTau,sharpJumpCount,sum_const]
      ring

theorem sharpTau_step (A : ℝ) (r a b : ℕ) :
    A*sharpJumpCount a b + (∑ j∈range a, A*sharpTau (a-1-j) b) +
      (∑ j∈range b, A*sharpTau a j) = (a+b+1:ℕ)*(A*sharpTau a b) := by
  rw [show (∑ j∈range a, A*sharpTau (a-1-j) b) =
      ∑ j∈range a, A*sharpTau j b by rw [sum_range_reflect (f:=fun j=>A*sharpTau j b)]]
  simp only [←mul_sum,Nat.cast_add,Nat.cast_one]
  linear_combination A*sharpTau_sum a b

theorem sharp_first_span {F : Word→ℝ} {N : ℕ} {A : ℝ} (hA : 0≤A)
    (h : Bounded F N A 0) (l r : Word) (a b : ℕ)
    (hg : grade (node l r (a+b+1))≤N) : |span F l r a b|≤2*A := by
  have hjump : ∀ l r a b, grade (node l r (a+b+1))≤N →
      |jump F l (b::r) a + jump F (l++[a]) r b - jump F l r (a+b+1)|≤A*sharpJumpCount a b := by
    intro l r a b hg
    have he : node (l++[a]) r b = pair l r a b := by simp [node,pair]
    have h1 := h l (b::r) a (by change grade (pair l r a b)≤N; rw [pair_grade]; exact hg)
    have h2 := h (l++[a]) r b (by rw [he,pair_grade]; exact hg)
    have h3 := h l r (a+b+1) hg
    simp only [zero_mul,add_zero] at h1 h2 h3
    cases a <;> cases b <;> simp only [sharpJumpCount,Nat.succ_ne_zero,if_false,if_true,jump_zero,zero_add,add_zero] at h3 ⊢
    · simpa only [zero_sub,abs_neg,mul_one,Nat.zero_add,Nat.add_zero] using h3
    · exact (abs_sub _ _).trans (by linarith only [h2,h3])
    · exact (abs_sub _ _).trans (by linarith only [h1,h3])
    · exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith only [h1,h2,h3])
  refine (compare_third_potential (V:=fun _ a b=>A*sharpTau a b)
    (J:=fun _ a b=>A*sharpJumpCount a b) hjump (fun r a b=>(sharpTau_step A r a b).le) l r a b hg).trans ?_
  exact (mul_le_mul_of_nonneg_left (sharpTau_upper a b) hA).trans_eq (by ring)

#print axioms sharp_first_span
end EHReflect.Moments.Coupled

/- replay source K91MarkedStability -/
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0

theorem word_grade_ge_length (w : Word) : w.length≤grade w := by unfold grade; omega

theorem boundS91 {f : Parts→ℝ} (hf : AllTests f) {δ : ℝ} (hδ : 0≤δ) (N : ℕ)
    (hS : ∀ (k i : ℕ), i≤k → k+1≤N → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ) :
    Bounded (thirdS91 f) N ((N:ℝ)*δ) 0 := by
  intro l r p hg
  rw [zero_mul,add_zero]
  cases p with
  | zero => rw [jump_zero,abs_zero]; positivity
  | succ n =>
    rw [jump_succ]
    have hr : l.length+r.length+1≤N := by
      have hh := word_grade_ge_length (node l r (n+1))
      rw [node_len] at hh
      omega
    exact scale hg (gap_bound_marked hf.error_all.error_all hδ l r n
      (hS _ _ (by omega) hr)) hδ

theorem boundD91 {f : Parts→ℝ} (hf : AllTests f) {δ : ℝ} (hδ : 0≤δ) (N a : ℕ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i≤k → k+1≤N+(a+1) →
      ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ) :
    Bounded (fun w=>thirdD91 f (a::w)) N ((N+a+1:ℕ)*δ) 0 := by
  intro l r p hg
  rw [zero_mul,add_zero]
  cases p with
  | zero => rw [jump_zero,abs_zero]; positivity
  | succ n =>
    have hsame : jump (fun w=>thirdD91 f (a::w)) l r (n+1)=
      jump (thirdD91 f) (a::l) r (n+1) := rfl
    rw [hsame,jump_succ]
    have he : grade (parent (a::l) r n) = grade (node l r (n+1))+a+1 := by
      unfold parent node grade
      simp only [List.cons_append,List.length_cons,List.length_append,List.sum_cons,List.sum_append]
      omega
    have hg' : grade (parent (a::l) r n)≤N+a+1 := by omega
    have hh := word_grade_ge_length (parent (a::l) r n)
    have hlen : (parent (a::l) r n).length = l.length+r.length+2 := by simp [parent]; omega
    rw [hlen] at hh
    have hr : (a::l).length+r.length+1≤N+(a+1) := by simp only [List.length_cons]; omega
    exact scale hg' (gap_bound_marked hf.error_all.side_all91 hδ (a::l) r n
      (hD _ _ (by simp) (by omega) hr)) hδ

theorem same_anchor91 {f : Parts→ℝ} (hf : AllTests f) {δ : ℝ} (hδ : 0≤δ) (N : ℕ)
    (hS : ∀ (k i : ℕ), i≤k → k+1≤N → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (w : Word) (hw : 0<w.length) (hg : grade w≤N) :
    |thirdS91 f w-thirdS91 f [0]| ≤ 2*(N:ℝ)*δ*(w.length-1:ℕ) := by
  have h := telescope_tight (anchor (error (error f))) (T:=2*((N:ℝ)*δ)) (by positivity)
    (N:=N) (fun z a b hg => sharp_first_span (by positivity) (boundS91 hf hδ N hS) [] z a b hg)
    w hw hg
  exact h.trans_eq (by ring)

theorem distinct_span_fixed91 {f : Parts→ℝ} (hf : AllTests f) {δ : ℝ} (hδ : 0≤δ) (N a : ℕ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i≤k → k+1≤N+(a+1) →
      ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
    (l r : Word) (b c : ℕ) (hg : grade (node l r (b+c+1))≤N) :
    |thirdD91 f (a::node l r (b+c+1))-thirdD91 f (a::pair l r b c)|≤2*(N+a+1:ℕ)*δ := by
  have h := sharp_first_span (F:=fun w=>thirdD91 f (a::w)) (by positivity) (boundD91 hf hδ N a hD) l r b c hg
  exact h.trans_eq (by ring)

#print axioms same_anchor91
#print axioms distinct_span_fixed91
end EHReflect.Moments

/- replay source K91MarkedAnchor -/
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0

theorem telescope_grade91 {F : Word→ℝ} {N : ℕ} {T : ℝ} (hT : 0≤T)
    (hs : ∀ z a b, grade (node [] z (a+b+1))≤N → |span F [] z a b|≤T)
    (w : Word) (hl : 0<w.length) (hg : grade w≤N) :
    |F w-F [grade w-1]|≤(w.length-1:ℕ)*T := by
  have aux (n : ℕ) : ∀ w : Word, w.length=n → 0<w.length → grade w≤N →
      |F w-F [grade w-1]|≤(w.length-1:ℕ)*T := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro (_|⟨a,(_|⟨b,z⟩)⟩) hn hl hg
      · simp at hl
      · have he : grade [a]-1=a := by simp [grade]
        rw [he,sub_self,abs_zero]
        simp
      · let t := node [] z (a+b+1)
        have he : (a::b::z).length=t.length+1 := pair_len [] z a b
        have hgt : grade t≤N := by rw [←pair_grade]; exact hg
        have ht := ih t.length (by omega) t rfl (by simp [t,node]) hgt
        have hu := hs z a b hgt
        rw [span,abs_sub_comm] at hu
        have hg_eq : grade t=grade (a::b::z) := (pair_grade [] z a b).symm
        rw [hg_eq] at ht
        refine (abs_sub_le (F (a::b::z)) (F t) (F [grade (a::b::z)-1])).trans ?_
        rw [he,Nat.add_sub_cancel]
        have ht' : (t.length:ℝ)=(t.length-1:ℕ)+1 := by
          exact_mod_cast (by simp [t,node] : t.length=(t.length-1)+1)
        rw [ht',add_mul,one_mul]
        change |F (a::b::z)-F t|≤T at hu
        exact (add_le_add hu ht).trans_eq (by ring)
  exact aux _ w rfl hl hg

theorem distinct_rank2_anchor91 {f : Parts→ℝ} (hf : AllTests f) {δ : ℝ} (hδ : 0≤δ)
    (N a : ℕ) (hD : ∀ (k i : ℕ), 1 ≤ i → i≤k → k+1≤N+(a+1) →
      ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
    (w : Word) (hw : 0<w.length) (hg : grade w≤N) :
    |thirdD91 f (a::w)-thirdD91 f [a,grade w-1]| ≤ (w.length-1:ℕ)*(2*(N+a+1:ℕ)*δ) := by
  exact telescope_grade91 (F:=fun w=>thirdD91 f (a::w)) (T:=2*(N+a+1:ℕ)*δ) (by positivity)
    (fun z b c hgt=>distinct_span_fixed91 hf hδ N a hD [] z b c hgt) w hw hg

theorem distinct_rank2_diameter91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (N : ℕ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i≤k → k+1≤N →
      ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
    (a b c d : ℕ) (hgrade : a+b+2=c+d+2) (hg : a+b+2≤N) :
    |thirdD91 f [a,b]-thirdD91 f [c,d]|≤4*(N:ℝ)*δ := by
  have hab : ∀ (a b c d : ℕ), c<a → a+b+2=c+d+2 → a+b+2≤N →
      |thirdD91 f [a,b]-thirdD91 f [c,d]|≤4*(N:ℝ)*δ := by
    intro a b c d hc he hg
    let t := a-c-1
    have ht1 : c+t+1=a := by dsimp [t]; omega
    have ht2 : b+t+1=d := by dsimp [t]; omega
    have hb : N-b-1+b+1=N := by omega
    have hcc : N-c-1+c+1=N := by omega
    have h1 := distinct_span_fixed91 hf hδ (N-b-1) b
      (fun k i hi hk hn=>hD k i hi hk (by omega)) [] [] c t
      (by rw [node_grade,ht1]; simp [grade]; omega)
    have h2 := distinct_span_fixed91 hf hδ (N-c-1) c
      (fun k i hi hk hn=>hD k i hi hk (by omega)) [] [] b t
      (by rw [node_grade,ht2]; simp [grade]; omega)
    simp only [node,pair,List.nil_append,ht1,ht2,hb,hcc] at h1 h2
    have hswap : thirdD91 f [b,c,t]=thirdD91 f [c,b,t] := secondDistinct_swap91 hf hs b c [t]
    have ha : thirdD91 f [a,b]=thirdD91 f [b,a] := secondDistinct_swap91 hf hs a b []
    rw [hswap] at h1
    rw [ha]
    have h := abs_sub_le (thirdD91 f [b,a]) (thirdD91 f [c,b,t]) (thirdD91 f [c,d])
    rw [abs_sub_comm (thirdD91 f [c,b,t])] at h
    exact h.trans (by linarith only [h1,h2])
  rcases lt_trichotomy c a with hc|hc|hc
  · exact hab a b c d hc hgrade hg
  · have hbd : b=d := by omega
    subst c
    subst d
    rw [sub_self,abs_zero]
    positivity
  · rw [abs_sub_comm]
    exact hab c d a b hc hgrade.symm (by omega)

#print axioms distinct_rank2_anchor91
#print axioms distinct_rank2_diameter91
end EHReflect.Moments

/- replay source K91MarkedMidpoint -/
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0

theorem midpoint_of_diameter91 (S : Set ℝ) (hne : S.Nonempty) {R : ℝ} (hR : 0≤R)
    (hdiam : ∀ x∈S, ∀ y∈S, |x-y|≤2*R) :
    ∃ m : ℝ, ∀ x∈S, |x-m|≤R := by
  obtain ⟨y,hy⟩ := hne
  have hne : S.Nonempty := ⟨y,hy⟩
  have hbA : BddAbove S := ⟨y+2*R,fun x hx=>(abs_le.mp (hdiam x hx y hy)).2 |> (fun h=>by linarith)⟩
  have hbB : BddBelow S := ⟨y-2*R,fun x hx=>(abs_le.mp (hdiam x hx y hy)).1 |> (fun h=>by linarith)⟩
  have hh : sSup S ≤ sInf S+2*R := by
    apply csSup_le hne
    intro x hx
    have h : x-2*R≤sInf S := le_csInf hne (fun z hz=>by
      have h := (abs_le.mp (hdiam x hx z hz)).2
      linarith)
    linarith
  refine ⟨(sSup S+sInf S)/2,?_⟩
  intro x hx
  have h1 := le_csSup hbA hx
  have h2 := csInf_le hbB hx
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem distinct_midpoint91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (N : ℕ) (hN : 2≤N)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i≤k → k+1≤N →
      ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ) :
    ∃ gD : ℝ, ∀ w : Word, 2≤w.length → grade w=N →
      |thirdD91 f w-gD|≤2*(N:ℝ)*δ*(w.length-1:ℕ) := by
  let S : Set ℝ := {x | ∃ a b : ℕ, a+b+2=N ∧ x=thirdD91 f [a,b]}
  have hne : S.Nonempty := ⟨thirdD91 f [0,N-2],0,N-2,by omega,rfl⟩
  have hdiam : ∀ x∈S, ∀ y∈S, |x-y|≤2*(2*(N:ℝ)*δ) := by
    rintro x ⟨a,b,hab,rfl⟩ y ⟨c,d,hcd,rfl⟩
    exact (distinct_rank2_diameter91 hf hs hδ N hD a b c d (by omega) (by omega)).trans_eq (by ring)
  obtain ⟨m,hm⟩ := midpoint_of_diameter91 S hne (show 0≤2*(N:ℝ)*δ by positivity) hdiam
  refine ⟨m,?_⟩
  rintro (_|⟨a,w⟩) hw hg
  · simp at hw
  have hw' : 0<w.length := by simp only [List.length_cons] at hw; omega
  have hg' : grade w+a+1=N := by simp [grade] at hg ⊢; omega
  have hr : grade w≥1 := (word_grade_ge_length w).trans' hw'
  have h1 := distinct_rank2_anchor91 hf hδ (grade w) a
    (fun k i hi hk hn=>hD k i hi hk (by omega)) w hw' le_rfl
  have h2 := hm (thirdD91 f [a,grade w-1]) (show thirdD91 f [a,grade w-1]∈S from
    ⟨a,grade w-1,by omega,rfl⟩)
  rw [hg'] at h1
  refine (abs_sub_le (thirdD91 f (a::w)) (thirdD91 f [a,grade w-1]) m).trans ?_
  simp only [List.length_cons,Nat.add_sub_cancel]
  have hl : (w.length:ℝ)=(w.length-1:ℕ)+1 := by exact_mod_cast (by omega : w.length=(w.length-1)+1)
  rw [hl]
  linarith only [h1,h2]

#print axioms distinct_midpoint91
end EHReflect.Moments

/- replay source K91ThirdFaceE -/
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

/- replay source K91ThirdDepth -/
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset
set_option maxHeartbeats 0

def depthMean : ℕ→ℝ
  | 0 => 0
  | n+1 => depthMean n + 1/((n:ℝ)+2)

def depthSq : ℕ→ℝ
  | 0 => 0
  | n+1 => depthSq n + (2*depthMean n+1)/((n:ℝ)+2)

theorem depthMean_nn (n : ℕ) : 0≤depthMean n := by
  induction n with
  | zero => norm_num [depthMean,depthSq]
  | succ n ih => simp only [depthMean]; positivity

theorem depthSq_nn (n : ℕ) : 0≤depthSq n := by
  induction n with
  | zero => norm_num [depthMean,depthSq]
  | succ n ih => simp only [depthSq]; have := depthMean_nn n; positivity

theorem depthSq_bound (n : ℕ) : depthSq n≤depthMean n^2+depthMean n := by
  induction n with
  | zero => norm_num [depthSq,depthMean]
  | succ n ih => 
    simp only [depthSq,depthMean]
    have hp : 0< (n:ℝ)+2 := by positivity
    have he : (2*depthMean n+1)/((n:ℝ)+2)=(2*depthMean n+1)*(1/((n:ℝ)+2)) := by ring
    rw [he]
    nlinarith only [ih,sq_nonneg (1/((n:ℝ)+2))]

theorem depthMean_sum (n : ℕ) : (∑ j∈range n, depthMean j) = ((n:ℝ)+1)*depthMean n-n := by
  induction n with
  | zero => norm_num [depthMean]
  | succ n ih => 
    rw [sum_range_succ,ih,depthMean]
    push_cast
    field_simp
    <;> ring

theorem depthSq_sum (n : ℕ) : (∑ j∈range n, depthSq j) =
    ((n:ℝ)+1)*depthSq n - 2*((n:ℝ)+1)*depthMean n+n := by
  induction n with
  | zero => norm_num [depthMean,depthSq]
  | succ n ih => 
    rw [sum_range_succ,ih,depthSq,depthMean]
    push_cast
    field_simp
    <;> ring

def jointMean (a b : ℕ) := depthMean a + depthMean b
def jointSq (a b : ℕ) := depthSq a + depthSq b + 2*depthMean a*depthMean b

theorem jointSq_bound (a b : ℕ) : jointSq a b ≤ (jointMean a b+1)^2 := by
  have ha := depthSq_bound a
  have hb := depthSq_bound b
  have h1 := depthMean_nn a
  have h2 := depthMean_nn b
  unfold jointSq jointMean
  nlinarith only [ha,hb,h1,h2]

theorem jointMean_sum (a b : ℕ) :
    (∑ j∈range a, jointMean j b)+(∑ j∈range b, jointMean a j) =
      ((a:ℝ)+b+1)*jointMean a b-((a:ℝ)+b) := by
  unfold jointMean
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [depthMean_sum,depthMean_sum]
  ring

theorem jointSq_sum (a b : ℕ) :
    (∑ j∈range a, jointSq j b)+(∑ j∈range b, jointSq a j) =
      ((a:ℝ)+b+1)*jointSq a b-2*((a:ℝ)+b+1)*jointMean a b+((a:ℝ)+b)+2*depthMean a*depthMean b := by
  unfold jointSq jointMean
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←sum_mul,←mul_sum]
  rw [depthSq_sum,depthSq_sum,depthMean_sum,depthMean_sum]
  ring

theorem depthMean_linear (n : ℕ) : depthMean n≤(n:ℝ)/2 := by
  induction n with
  | zero => norm_num [depthMean]
  | succ n ih =>
    rw [depthMean,Nat.cast_succ]
    have h : 1/((n:ℝ)+2)≤1/2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith only [h,ih]

theorem depthMean_square (n : ℕ) : depthMean n^2≤n := by
  induction n with
  | zero => norm_num [depthMean]
  | succ n ih =>
    rw [depthMean,Nat.cast_succ]
    have hn : 0≤(n:ℝ) := Nat.cast_nonneg _
    have hm : depthMean n≤(n:ℝ)/2 := depthMean_linear n
    have hp : 0 ≤ 1/((n:ℝ)+2) := by positivity
    have hq : 1/((n:ℝ)+2)≤1 := by apply div_le_one_of_le₀ <;> linarith
    have h2 : 2*depthMean n*(1/((n:ℝ)+2))≤(n:ℝ)*(1/((n:ℝ)+2)) :=
      mul_le_mul_of_nonneg_right (by linarith) hp
    have h3 : (1/((n:ℝ)+2))^2≤1/((n:ℝ)+2) := by nlinarith only [mul_le_mul_of_nonneg_left hq hp]
    have h4 : ((n:ℝ)+1)*(1/((n:ℝ)+2))≤1 := by
      rw [mul_one_div,div_le_one (by positivity)]; linarith
    nlinarith only [ih,h2,h3,h4]

theorem depthMean_cross (a b : ℕ) : 2*depthMean a*depthMean b ≤ (a:ℝ)+b := by
  nlinarith only [depthMean_square a,depthMean_square b,sq_nonneg (depthMean a-depthMean b)]

def jointSqPrice (a b : ℕ) := jointSq a b + jointMean a b + 1/2
theorem jointSqPrice_bound (a b : ℕ) : jointSqPrice a b≤(jointMean a b+1)^2 := by
  unfold jointSqPrice jointSq jointMean
  nlinarith only [depthSq_bound a,depthSq_bound b]

def depthPrice (c B : ℝ) (r a b : ℕ) :=
  B*((r:ℝ)^2+3*r+2+(2*r+3)*jointMean a b+jointSqPrice a b+c*(r+1+jointMean a b))

theorem depthPrice_step (c B : ℝ) (hB : 0≤B) (r a b : ℕ) :
    B*((r:ℝ)+1)*(r+2+c) +
      (∑ j∈range a, depthPrice c B (r+1) (a-1-j) b) +
      (∑ j∈range b, depthPrice c B (r+1) a j) ≤ (a+b+1:ℕ)*depthPrice c B r a b := by
  rw [show (∑ j∈range a, depthPrice c B (r+1) (a-1-j) b) =
      ∑ j∈range a, depthPrice c B (r+1) j b by
    rw [sum_range_reflect (f:=fun j=>depthPrice c B (r+1) j b)]]
  have hm := jointMean_sum a b
  have hs := jointSq_sum a b
  have hc := mul_le_mul_of_nonneg_left (depthMean_cross a b) hB
  have hB2 := mul_nonneg hB (show (0:ℝ)≤1/2 by norm_num)
  unfold depthPrice jointSqPrice
  push_cast
  simp only [mul_add,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum]
  have h0 : B * ((a:ℝ)+b+1) * (jointMean a b) =
      B * ((∑ j∈range a, jointMean j b)+(∑ j∈range b, jointMean a j)+((a:ℝ)+b)) := by rw [hm]; ring
  have h1 : B*((r:ℝ)+1)*((r:ℝ)+2+c) ≤ B*((r:ℝ)+1)*((r:ℝ)+2+c) := le_rfl
  -- normalize all coefficients of joint first and second sums.
  nlinarith only [hc,hB2,congrArg (fun x:ℝ=>B*x) hs,
      congrArg (fun x:ℝ=>B*x) hm,
      congrArg (fun x:ℝ=>B*r*x) hm,
      congrArg (fun x:ℝ=>B*c*x) hm]

#print axioms jointSq_sum
#print axioms depthPrice_step
end EHReflect.Moments.Coupled

/- replay source K91ThirdPotential -/
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset
set_option maxHeartbeats 0

theorem depthPrice_bound (c B : ℝ) (hB : 0≤B) (r a b : ℕ) :
    depthPrice c B r a b ≤
      B*((r:ℝ)^2+3*r+2+(2*r+3)*jointMean a b+(jointMean a b+1)^2+c*(r+1+jointMean a b)) := by
  unfold depthPrice
  apply mul_le_mul_of_nonneg_left _ hB
  linarith only [jointSqPrice_bound a b]

theorem third_span_depth {F : Word→ℝ} {N : ℕ} {c B : ℝ} (hB : 0≤B)
    (h : ∀ l r a b, grade (node l r (a+b+1))≤N →
      |jump F l (b::r) a + jump F (l++[a]) r b - jump F l r (a+b+1)| ≤
      B*((node l r (a+b+1)).length+1)*((node l r (a+b+1)).length+2+c))
    (l r : Word) (a b : ℕ) (hg : grade (node l r (a+b+1))≤N) :
    |span F l r a b| ≤
      B*(((node l r (a+b+1)).length:ℝ)^2+3*(node l r (a+b+1)).length+2+
        (2*(node l r (a+b+1)).length+3)*jointMean a b+(jointMean a b+1)^2+
        c*((node l r (a+b+1)).length+1+jointMean a b)) := by
  refine (compare_third_potential (V:=depthPrice c B)
    (J:=fun r _ _=>B*((r:ℝ)+1)*(r+2+c)) h (depthPrice_step c B hB) l r a b hg).trans ?_
  exact depthPrice_bound c B hB _ _ _

#print axioms third_span_depth
end EHReflect.Moments.Coupled

/- replay source K91GradeRestrict -/
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset
set_option maxHeartbeats 0

def fixedGrade91 (F : Word→ℝ) (N : ℕ) (w : Word) := if grade w=N then F w else 0

theorem fixedGrade_piece91 (F : Word→ℝ) (N : ℕ) (l r : Word) (p j : ℕ) (hj : j<p) :
    piece (fixedGrade91 F N) l r p j = if grade (node l r p)=N then piece F l r p j else 0 := by
  have h : j+(p-1-j)+1=p := by omega
  unfold piece fixedGrade91
  rw [pair_grade,h]
  split <;> simp

theorem fixedGrade_jump91 (F : Word→ℝ) (N : ℕ) (l r : Word) (p : ℕ) :
    jump (fixedGrade91 F N) l r p = if grade (node l r p)=N then jump F l r p else 0 := by
  unfold jump
  rw [sum_congr rfl (fun j hj=>fixedGrade_piece91 F N l r p j (mem_range.mp hj))]
  split <;> simp

theorem fixedGrade_span91 (F : Word→ℝ) (N : ℕ) (l r : Word) (a b : ℕ) :
    span (fixedGrade91 F N) l r a b =
      if grade (node l r (a+b+1))=N then span F l r a b else 0 := by
  unfold span fixedGrade91
  rw [pair_grade]
  split <;> simp

theorem fixedGrade_triple91 (F : Word→ℝ) (N : ℕ) (l r : Word) (a b : ℕ) :
    jump (fixedGrade91 F N) l (b::r) a +
    jump (fixedGrade91 F N) (l++[a]) r b - jump (fixedGrade91 F N) l r (a+b+1)
      = if grade (node l r (a+b+1))=N then
        jump F l (b::r) a + jump F (l++[a]) r b - jump F l r (a+b+1) else 0 := by
  have he : node (l++[a]) r b=pair l r a b := by simp [node,pair]
  rw [fixedGrade_jump91,fixedGrade_jump91,fixedGrade_jump91,
    show node l (b::r) a=pair l r a b by rfl,he,pair_grade]
  split <;> simp

#print axioms fixedGrade_triple91
end EHReflect.Moments.Coupled

/- replay source K91CorrectedEJump -/
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0

theorem correctedE_jump91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (N G : ℕ) (hGN : G≤N) (gS gD : ℝ)
    (hS : ∀ w : Word, 0<w.length → grade w=G-1 →
      |thirdS91 f w-gS|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (hD : ∀ w : Word, 2≤w.length → grade w=G-1 →
      |thirdD91 f w-gD|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (l r : Word) (p : ℕ) (hg : grade (node l r p)=G) :
    |jump (correctedE91 f gS gD) l r p|≤2*(N:ℝ)^2*δ*((node l r p).length-1:ℕ) := by
  cases p with
  | zero => rw [jump_zero,abs_zero]; positivity
  | succ n =>
    rw [jump_succ]
    have hscale : ∀ (x:ℝ), |x|≤2*(N:ℝ)*δ*((node l r (n+1)).length-1:ℕ) →
        |((n:ℝ)+1)*(coeff l r n*x)| ≤ 2*(N:ℝ)^2*δ*((node l r (n+1)).length-1:ℕ) := by
      intro x hx
      have h := scale (N:=N) (show grade (parent l r n)≤N from hg.trans_le hGN)
        (y:=coeff l r n*x) (z:=2*(N:ℝ)*δ*((node l r (n+1)).length-1:ℕ))
        (by rw [abs_mul,abs_of_nonneg (coeff_bounds l r n N (hg.trans_le hGN)).1]; exact mul_le_mul_of_nonneg_left hx (coeff_bounds l r n N (hg.trans_le hGN)).1)
        (by positivity)
      exact h.trans_eq (by ring)
    cases l with
    | nil =>
      rw [correctedE_head91 hf]
      apply hscale
      have hr : grade (n::r)=G-1 := by
        rw [←hg,node_grade]
        simp only [grade,List.length_cons,List.sum_cons,List.length_nil,List.sum_nil]
        omega
      have h := hS (n::r) (by simp) hr
      exact h
    | cons a l =>
      rw [correctedE_tail91 hf hs]
      apply hscale
      have hr : grade (a::n::(l++r))=G-1 := by
        rw [←hg,node_grade]
        simp only [grade,List.length_cons,List.sum_cons,List.length_append,List.sum_append]
        omega
      have h := hD (a::n::(l++r)) (by simp) hr
      have he : (a::n::(l++r)).length = (node (a::l) r (n+1)).length := by simp [node_len]; omega
      rwa [he] at h

#print axioms correctedE_jump91
end EHReflect.Moments

/- replay source K91SharpSecond -/
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset
set_option maxHeartbeats 0

def sharpSigma (a b : ℕ) : ℝ :=
  if a=0 then (if b=0 then -1 else (3/2)*depthMean b-5/4)
  else if b=0 then (3/2)*depthMean a-5/4 else 2*depthMean (a-1)+2*depthMean (b-1)+1/3

theorem sharpSigma_sym (a b : ℕ) : sharpSigma a b=sharpSigma b a := by
  unfold sharpSigma
  split_ifs <;> ring

theorem sharpSigma_step (a b : ℕ) :
    (∑ j∈range a, sharpSigma j b) + (∑ j∈range b, sharpSigma a j) +
      ((a:ℝ)+b+1)*sharpTau a b-sharpJumpCount a b-1 ≤
      ((a:ℝ)+b+1)*sharpSigma a b := by
  cases a with
  | zero =>
    cases b with
    | zero => norm_num [sharpSigma,sharpTau,sharpJumpCount]
    | succ b =>
      rw [sum_range_succ']
      simp only [sharpSigma,sharpTau,sharpJumpCount,Nat.succ_ne_zero,if_true,if_false,sum_range_zero,
        zero_add,Nat.cast_zero,Nat.cast_succ,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
      have h := depthMean_sum (b+1)
      rw [sum_range_succ',depthMean] at h
      simp only [depthMean] at h
      push_cast at h
      have he : (∑ j∈range b, depthMean (j+1))=(∑ j∈range (b+1),depthMean j) := by rw [sum_range_succ']; simp [depthMean]
      rw [he,depthMean_sum]
      push_cast
      ring_nf
      push_cast
      linarith
  | succ a =>
    cases b with
    | zero =>
      rw [show (∑ j∈range (a+1), sharpSigma j 0)=(∑ j∈range (a+1),sharpSigma 0 j) by
        apply sum_congr rfl
        intro j hj
        exact sharpSigma_sym _ _]
      rw [sum_range_succ']
      simp only [sharpSigma,sharpTau,sharpJumpCount,Nat.succ_ne_zero,if_true,if_false,sum_range_zero,
        add_zero,Nat.cast_zero,Nat.cast_succ,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
      have he : (∑ j∈range a, depthMean (j+1))=(∑ j∈range (a+1),depthMean j) := by rw [sum_range_succ']; simp [depthMean]
      rw [he,depthMean_sum]
      push_cast
      ring_nf
      push_cast
      linarith
    | succ b =>
      rw [sum_range_succ',sum_range_succ']
      simp only [sharpSigma,sharpTau,sharpJumpCount,Nat.succ_ne_zero,if_true,if_false,Nat.add_sub_cancel,
        Nat.cast_succ,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
      rw [depthMean_sum,depthMean_sum]
      simp only [depthMean]
      have ha : 1/((a:ℝ)+2)≤1/2 := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        linarith [Nat.cast_nonneg (α:=ℝ) a]
      have hb : 1/((b:ℝ)+2)≤1/2 := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        linarith [Nat.cast_nonneg (α:=ℝ) b]
      have h1 := depthMean_nn a
      have h2 := depthMean_nn b
      nlinarith only [ha,hb,h1,h2]

def sharpSecondPrice (B : ℝ) (r a b : ℕ) : ℝ := B*(sharpTau a b*r+sharpSigma a b)

theorem sharpSecondPrice_step (B : ℝ) (hB : 0≤B) (r a b : ℕ) :
    B*(sharpJumpCount a b*r-1)+
      (∑ j∈range a, sharpSecondPrice B (r+1) (a-1-j) b)+
      (∑ j∈range b, sharpSecondPrice B (r+1) a j) ≤
      (a+b+1:ℕ)*sharpSecondPrice B r a b := by
  rw [show (∑ j∈range a, sharpSecondPrice B (r+1) (a-1-j) b) =
      ∑ j∈range a, sharpSecondPrice B (r+1) j b by
    rw [sum_range_reflect (f:=fun j=>sharpSecondPrice B (r+1) j b)]]
  have ht := sharpTau_sum a b
  have hs := sharpSigma_step a b
  have h := mul_le_mul_of_nonneg_left hs hB
  unfold sharpSecondPrice
  push_cast
  simp only [←mul_sum,mul_add,sum_add_distrib,←sum_mul]
  nlinarith only [h,congrArg (fun x:ℝ=> B*x) ht,congrArg (fun x:ℝ=> B*r*x) ht]

#print axioms sharpSigma_step
#print axioms sharpSecondPrice_step
end EHReflect.Moments.Coupled

/- replay source K91SharpSecondSpan -/
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset
set_option maxHeartbeats 0

theorem depthMean_log (n : ℕ) : depthMean n≤Real.log ((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [depthMean]
  | succ n ih =>
    rw [depthMean,Nat.cast_succ]
    have t : 0< (n:ℝ)+1 := by positivity
    have u : 0< (n:ℝ)+2 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos t u)
    rw [Real.log_div t.ne' u.ne'] at h
    have he : ((n:ℝ)+1)/((n:ℝ)+2)-1 = -(1/((n:ℝ)+2)) := by field_simp; ring
    rw [he] at h
    convert (show depthMean n + 1/((n:ℝ)+2)≤Real.log ((n:ℝ)+2) by linarith only [ih,h]) using 1 <;> ring

theorem sharpSigma_log {a b N : ℕ} (hN : 1≤N) (hab : a+b+1≤N) :
    sharpSigma a b≤1/3+4*Real.log (N:ℝ) := by
  have hlog : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have ha : depthMean a≤Real.log (N:ℝ) :=
    (depthMean_log a).trans (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a+1≤N)))
  have hb : depthMean b≤Real.log (N:ℝ) :=
    (depthMean_log b).trans (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : b+1≤N)))
  have ha' : depthMean (a-1)≤Real.log (N:ℝ) :=
    (depthMean_log (a-1)).trans (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a-1+1≤N)))
  have hb' : depthMean (b-1)≤Real.log (N:ℝ) :=
    (depthMean_log (b-1)).trans (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : b-1+1≤N)))
  unfold sharpSigma
  split_ifs <;> linarith only [hlog,ha,hb,ha',hb']

theorem sharp_second_span {F : Word→ℝ} {G N : ℕ} {B : ℝ} (hB : 0≤B) (hGN : G≤N)
    (h : ∀ l r p, grade (node l r p)=G → |jump F l r p|≤B*((node l r p).length-1:ℕ))
    (l r : Word) (a b : ℕ) (hg : grade (node l r (a+b+1))=G) :
    |span F l r a b|≤ B*(2*(node l r (a+b+1)).length+1/3+4*Real.log (N:ℝ)) := by
  have hjump : ∀ l r a b, grade (node l r (a+b+1))≤G →
      |jump (fixedGrade91 F G) l (b::r) a + jump (fixedGrade91 F G) (l++[a]) r b -
        jump (fixedGrade91 F G) l r (a+b+1)| ≤
        B*(sharpJumpCount a b*(node l r (a+b+1)).length-1) := by
    intro l r a b hg'
    rw [fixedGrade_triple91]
    let k := (node l r (a+b+1)).length
    have hk : 0<k := by simp [k,node_len]
    have hk' : (1:ℝ)≤k := by exact_mod_cast hk
    by_cases heq : grade (node l r (a+b+1))=G
    · rw [if_pos heq]
      have he : node (l++[a]) r b=pair l r a b := by simp [node,pair]
      have h1 := h l (b::r) a (by change grade (pair l r a b)=G; rw [pair_grade]; exact heq)
      have h2 := h (l++[a]) r b (by rw [he,pair_grade]; exact heq)
      have h3 := h l r (a+b+1) heq
      rw [show node l (b::r) a=pair l r a b by rfl,pair_len,Nat.add_sub_cancel] at h1
      rw [he,pair_len,Nat.add_sub_cancel] at h2
      have hlen : ((node l r (a+b+1)).length:ℝ)=((node l r (a+b+1)).length-1:ℕ)+1 := by exact_mod_cast (by omega : k=(k-1)+1)
      rw [show (((node l r (a+b+1)).length - 1 : ℕ):ℝ)=(k:ℝ)-1 by change ((k-1:ℕ):ℝ)=_; change (k:ℝ)=((k-1:ℕ):ℝ)+1 at hlen; linarith only [hlen]] at h3
      change |jump F l (b::r) a|≤B*k at h1
      change |jump F (l++[a]) r b|≤B*k at h2
      change |jump F l r (a+b+1)|≤B*((k:ℝ)-1) at h3
      change _≤B*(sharpJumpCount a b*k-1)
      cases a <;> cases b <;> simp only [sharpJumpCount,Nat.succ_ne_zero,if_false,if_true,jump_zero,zero_add,add_zero] at h3 ⊢
      · simpa only [zero_sub,abs_neg,one_mul,Nat.zero_add,Nat.add_zero] using h3
      · exact (abs_sub _ _).trans (by linarith only [h2,h3])
      · exact (abs_sub _ _).trans (by linarith only [h1,h3])
      · exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith only [h1,h2,h3])
    · rw [if_neg heq,abs_zero]
      apply mul_nonneg hB
      change 0≤sharpJumpCount a b*k-1
      unfold sharpJumpCount
      split_ifs <;> linarith only [hk']
  have hv := compare_third_potential (V:=sharpSecondPrice B)
    (J:=fun r a b=>B*(sharpJumpCount a b*r-1)) hjump (sharpSecondPrice_step B hB) l r a b hg.le
  rw [fixedGrade_span91,if_pos hg] at hv
  refine hv.trans ?_
  unfold sharpSecondPrice
  apply mul_le_mul_of_nonneg_left _ hB
  have hsize : a+b+1≤N := by rw [node_grade] at hg; omega
  have hsig := sharpSigma_log (show 1≤N by omega) hsize
  have htau := mul_le_mul_of_nonneg_right (sharpTau_upper a b)
    (Nat.cast_nonneg (α:=ℝ) (node l r (a+b+1)).length)
  linarith only [hsig,htau]

#print axioms sharp_second_span
end EHReflect.Moments.Coupled

/- replay source K91CorrectedEAnchor -/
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

/- replay source K91ThirdFaceFCounts -/
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0

def Z91 (w : Word) : ℝ := w.count 0
def O91 (w : Word) : ℝ := w.count 1
def chooseZ91 (w : Word) : ℝ := Z91 w*(Z91 w-1)/2

theorem Z91_parent (l r : Word) (n : ℕ) : Z91 (parent l r n)=Z91 (l++r) := by
  simp [Z91,parent,List.count_append,List.count_cons,Nat.succ_ne_zero]
theorem O91_parent (l r : Word) (n : ℕ) : O91 (parent l r n)=O91 (l++r)+(if n=0 then 1 else 0) := by
  unfold O91 parent
  simp only [List.count_append,List.count_cons,beq_iff_eq,Nat.succ_eq_add_one,add_left_inj,Nat.add_right_cancel_iff]
  split_ifs <;> push_cast <;> first | omega | ring
theorem countZ_child91 (l r : Word) (n i : ℕ) (hi : i∈range (n+1)) :
    Z91 (child l r n i)=Z91 (l++r)+(if i=0 then 1 else 0)+(if i=n then 1 else 0) := by
  have hi' := Finset.mem_range.mp hi
  have he : n-i=0 ↔ i=n := by omega
  unfold Z91 child
  simp only [List.count_append,List.count_cons,beq_iff_eq,he]
  split_ifs <;> push_cast <;> ring
theorem countO_child91 (l r : Word) (n i : ℕ) (hi : i∈range (n+1)) :
    O91 (child l r n i)=O91 (l++r)+(if i=1 then 1 else 0)+(if n-i=1 then 1 else 0) := by
  unfold O91 child
  simp only [List.count_append,List.count_cons,beq_iff_eq]
  split_ifs <;> push_cast <;> ring

theorem chooseZ_child91 (l r : Word) (n i : ℕ) (hi : i∈range (n+1)) :
    chooseZ91 (child l r n i)=chooseZ91 (parent l r n)+
      Z91 (l++r)*((if i=0 then 1 else 0)+(if i=n then 1 else 0))+
      (if i=0 ∧ n=0 then 1 else 0) := by
  unfold chooseZ91
  rw [countZ_child91 l r n i hi,Z91_parent]
  split_ifs <;> first | omega | ring

theorem sum_chooseZ91 (l r : Word) (n : ℕ) :
    ∑ i∈range (n+1), chooseZ91 (child l r n i) =
      ((n:ℝ)+1)*chooseZ91 (parent l r n)+2*Z91 (l++r)+(if n=0 then 1 else 0) := by
  rw [sum_congr rfl (fun i hi=>chooseZ_child91 l r n i hi)]
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,←mul_sum]
  rw [show (∑ i∈range (n+1), if i=0 ∧ n=0 then (1:ℝ) else 0)=
      if n=0 then 1 else 0 by
    by_cases h : n=0
    · simp [h]
    · simp [h]]
  simp only [sum_ite_eq',Finset.mem_range,Nat.zero_lt_succ,Nat.lt_succ_self,if_true]
  ring

theorem sum_OZ91 (l r : Word) (n : ℕ) :
    ∑ i∈range (n+1), (O91 (child l r n i)-Z91 (child l r n i)) =
      ((n:ℝ)+1)*(O91 (parent l r n)-Z91 (parent l r n)) - 3*(if n=0 then 1 else 0) := by
  rw [sum_congr rfl (fun i hi=>by rw [countO_child91 l r n i hi,countZ_child91 l r n i hi]),O91_parent,Z91_parent]
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  rw [show (∑ i∈range (n+1), if n-i=1 then (1:ℝ) else 0) =
      if n=0 then 0 else 1 by
    rw [show (∑ i∈range (n+1), if n-i=1 then (1:ℝ) else 0)=
        ∑ i∈range (n+1), if i=1 then (1:ℝ) else 0 by
      simpa only [Nat.add_sub_cancel] using (sum_range_reflect (f:=fun i=>if i=1 then (1:ℝ) else 0) (n+1))]
    simp only [sum_ite_eq',Finset.mem_range]
    cases n <;> simp]
  simp only [sum_ite_eq',Finset.mem_range,Nat.zero_lt_succ,Nat.lt_succ_self,if_true]
  cases n <;> simp <;> ring

#print axioms sum_chooseZ91
#print axioms sum_OZ91
end EHReflect.Moments

/- replay source K91ThirdFaceF -/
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

/- replay source K91ThirdForce -/
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0

theorem jump_correctedF91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (gS gD : ℝ) (l r : Word) (n : ℕ) :
    jump (correctedF91 f gS gD) l r (n+1)=
      ((grade (parent l r n):ℝ)-1)*(correctedE91 f gS gD (n::(l++r))-thirdE91 f [0]) := by
  rw [jump_succ,correctedF_split91 hf hs,coeff,←mul_assoc,mul_div_cancel₀]
  positivity

theorem correctedE_cut91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (N G : ℕ) (hGN : G≤N) (gS gD : ℝ)
    (hS : ∀ w : Word, 0<w.length → grade w=G-1 →
      |thirdS91 f w-gS|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (hD : ∀ w : Word, 2≤w.length → grade w=G-1 →
      |thirdD91 f w-gD|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (l r : Word) (a b : ℕ) (hg : grade (node [] (l++r) (a+b+1))=G) :
    |correctedE91 f gS gD (a::(l++b::r))-correctedE91 f gS gD ((a+b+1)::(l++r))|≤
      2*(N:ℝ)^2*δ*(2*(node [] (l++r) (a+b+1)).length+1/3+4*Real.log (N:ℝ)) := by
  rw [correctedE_tail_perm91 hf hs gS gD a List.perm_middle]
  have h := correctedE_span91 hf hs hδ N G hGN gS gD hS hD [] (l++r) a b hg
  rw [span,abs_sub_comm] at h
  exact h

theorem third_triple_force91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (N : ℕ) (hN : 3≤N) (gS gD : ℝ)
    (hS : ∀ w : Word, 0<w.length → grade w=N-2 →
      |thirdS91 f w-gS|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (hD : ∀ w : Word, 2≤w.length → grade w=N-2 →
      |thirdD91 f w-gD|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (l r : Word) (a b : ℕ) (hg : grade (node l r (a+b+1))=N) :
    |jump (correctedF91 f gS gD) l (b::r) a + jump (correctedF91 f gS gD) (l++[a]) r b -
        jump (correctedF91 f gS gD) l r (a+b+1)| ≤
      2*(N:ℝ)^3*δ*((node l r (a+b+1)).length+1)*
        ((node l r (a+b+1)).length+2+(1/3+4*Real.log (N:ℝ))) := by
  let R := (node l r (a+b+1)).length
  let B := 2*(N:ℝ)^2*δ
  let c := (1/3:ℝ)+4*Real.log (N:ℝ)
  let E := fun w=>correctedE91 f gS gD w-thirdE91 f [0]
  have hB : 0≤B := by dsimp [B]; positivity
  have hc : 0≤c := by dsimp [c]; have := Real.log_nonneg (show 1≤(N:ℝ) by exact_mod_cast (by omega : 1≤N)); linarith
  have hR : (1:ℝ)≤R := by exact_mod_cast (by simp [R,node_len] : 1≤R)
  have hgn : (N:ℝ)-1≤N := by linarith
  have hg0 : 0≤(N:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1≤N))
  have hmul : ∀ x:ℝ, |x|≤B*((R:ℝ)+1)*(R+2+c) →
      |((N:ℝ)-1)*x|≤2*(N:ℝ)^3*δ*(R+1)*(R+2+c) := by
    intro x hx
    rw [abs_mul,abs_of_nonneg hg0]
    refine (mul_le_mul_of_nonneg_left hx hg0).trans ?_
    refine (mul_le_mul_of_nonneg_right hgn (by positivity : 0≤B*((R:ℝ)+1)*(R+2+c))).trans_eq ?_
    dsimp [B]; ring
  have hSS : ∀ w : Word, 0<w.length → grade w=N-1-1 →
      |thirdS91 f w-gS|≤2*(N:ℝ)*δ*(w.length-1:ℕ) := by
    intro w hw hg; exact hS w hw (by omega)
  have hDD : ∀ w : Word, 2≤w.length → grade w=N-1-1 →
      |thirdD91 f w-gD|≤2*(N:ℝ)*δ*(w.length-1:ℕ) := by
    intro w hw hg; exact hD w hw (by omega)
  have anchorE : ∀ w : Word, 0<w.length → grade w=N-1 →
      |E w|≤B*((w.length:ℝ)-1)*(w.length+c) := by
    intro w hw hg
    exact (correctedE_anchor91 hf hs hδ N (N-1) (by omega) gS gD hSS hDD w hw hg).trans_eq (by dsimp [B,c]; ring)
  have cutE : ∀ (u v : Word) (a b : ℕ), grade (node [] (u++v) (a+b+1))=N-1 →
      |E (a::(u++b::v))-E ((a+b+1)::(u++v))| ≤
      B*(2*(node [] (u++v) (a+b+1)).length+c) := by
    intro u v a b hgg
    have h := correctedE_cut91 hf hs hδ N (N-1) (by omega) gS gD hSS hDD u v a b hgg
    exact (by
      dsimp [E]
      rw [show correctedE91 f gS gD (a::(u++b::v))-thirdE91 f [0] -
        (correctedE91 f gS gD ((a+b+1)::(u++v))-thirdE91 f [0]) =
        correctedE91 f gS gD (a::(u++b::v))-correctedE91 f gS gD ((a+b+1)::(u++v)) by ring]
      exact h.trans_eq (by dsimp [B,c];ring))
  have hR' : ((node [] (l++r) 0).length:ℝ)=R := by dsimp [R]; simp [node_len] <;> ring
  rw [node_grade] at hg
  cases a with
  | zero =>
    cases b with
    | zero =>
      rw [jump_zero,jump_zero,zero_add,jump_correctedF91 hf hs,zero_sub,abs_neg]
      have hg' : grade (parent l r 0)=N := by rw [←hg]; exact (node_grade l r 1)
      rw [hg']
      apply hmul
      have hgrade : grade (0::(l++r))=N-1 := by simp only [grade,List.length_cons,List.sum_cons,List.length_append,List.sum_append] at hg ⊢; omega
      have h0 := anchorE (0::(l++r)) (by simp) hgrade
      have hl : ((0::(l++r)).length:ℝ)=R := by dsimp [R]; simp [node_len] <;> ring
      rw [hl] at h0
      exact h0.trans (by nlinarith only [mul_nonneg hB (by linarith only [hR,hc] : 0≤4*(R:ℝ)+2+2*c)])
    | succ b =>
      rw [jump_zero,zero_add,jump_correctedF91 hf hs,jump_correctedF91 hf hs]
      have hge : grade (parent (l++[0]) r b)=N := by
        change grade (node (l++[0]) r (b+1))=N
        rw [show node (l++[0]) r (b+1)=pair l r 0 (b+1) by simp [node,pair],pair_grade,node_grade]
        exact hg
      have hge' : grade (parent l r (0+(b+1)))=N := by rw [←hg]; exact node_grade _ _ _
      rw [hge,hge',←mul_sub]
      apply hmul
      have hgr : grade (node [] (l++r) (b+0+1))=N-1 := by
        rw [node_grade]
        simp only [grade,List.length_append,List.sum_append,List.length_nil,List.sum_nil] at hg ⊢
        omega
      have hc' := cutE l r b 0 hgr
      rw [show (l++[0])++r=l++0::r by simp]
      simp only [Nat.zero_add,Nat.add_zero] at hc' ⊢
      have he : (node [] (l++r) (b+1)).length=R := by dsimp [R]; simp [node_len] <;> omega
      rw [he] at hc'
      exact hc'.trans (by nlinarith only [mul_nonneg hB (by positivity : 0≤(R:ℝ)^2+R+2+c*R)])
  | succ a =>
    cases b with
    | zero =>
      rw [jump_zero,add_zero,jump_correctedF91 hf hs,jump_correctedF91 hf hs]
      have hge : grade (parent l (0::r) a)=N := by
        change grade (pair l r (a+1) 0)=N
        rw [pair_grade,node_grade]
        exact hg
      have hge' : grade (parent l r ((a+1)+0))=N := by rw [←hg]; exact node_grade _ _ _
      rw [hge,hge',←mul_sub]
      apply hmul
      have hgr : grade (node [] (l++r) (a+0+1))=N-1 := by
        rw [node_grade]
        simp only [grade,List.length_append,List.sum_append,List.length_nil,List.sum_nil] at hg ⊢
        omega
      have hc' := cutE l r a 0 hgr
      have he : (node [] (l++r) (a+0+1)).length=R := by dsimp [R]; simp [node_len] <;> omega
      rw [he] at hc'
      exact hc'.trans (by nlinarith only [mul_nonneg hB (by positivity : 0≤(R:ℝ)^2+R+2+c*R)])
    | succ b =>
      rw [jump_correctedF91 hf hs,jump_correctedF91 hf hs,jump_correctedF91 hf hs]
      have hg1 : grade (parent l ((b+1)::r) a)=N := by
        change grade (pair l r (a+1) (b+1))=N
        rw [pair_grade,node_grade]; exact hg
      have hg2 : grade (parent (l++[a+1]) r b)=N := by
        change grade (node (l++[a+1]) r (b+1))=N
        rw [show node (l++[a+1]) r (b+1)=pair l r (a+1) (b+1) by simp [node,pair],pair_grade,node_grade]; exact hg
      have hg3 : grade (parent l r ((a+1)+(b+1)))=N := by rw [←hg]; exact node_grade _ _ _
      rw [hg1,hg2,hg3,←mul_add,←mul_sub]
      apply hmul
      have hgr : grade (node [] (l++r) (a+(b+1)+1))=N-1 := by
        rw [node_grade]
        simp only [grade,List.length_append,List.sum_append,List.length_nil,List.sum_nil] at hg ⊢
        omega
      have hc' := cutE l r a (b+1) hgr
      have hgr' : grade (b::((l++[a+1])++r))=N-1 := by
        simp only [node_grade,grade,List.length_cons,List.length_append,List.sum_append,List.sum_cons,List.length_nil,List.sum_nil] at hg ⊢
        omega
      have hb := anchorE (b::((l++[a+1])++r)) (by simp) hgr'
      have hl : ((b::((l++[a+1])++r)).length:ℝ)=(R:ℝ)+1 := by dsimp [R]; simp [node_len] <;> ring
      rw [hl] at hb
      have he : (node [] (l++r) (a+(b+1)+1)).length=R := by dsimp [R]; simp [node_len] <;> omega
      rw [he] at hc'
      have hc'' : |E (a::(l++(b+1)::r))-E (((a+1)+(b+1))::(l++r))|≤B*(2*R+c) := by
        simpa only [show a+(b+1)+1=(a+1)+(b+1) by omega] using hc'
      change |E (a::(l++(b+1)::r))+E (b::((l++[a+1])++r))-E (((a+1)+(b+1))::(l++r))|≤_
      rw [show E (a::(l++(b+1)::r))+E (b::((l++[a+1])++r))-E (((a+1)+(b+1))::(l++r)) =
        (E (a::(l++(b+1)::r))-E (((a+1)+(b+1))::(l++r)))+E (b::((l++[a+1])++r)) by ring]
      exact ((abs_add_le _ _).trans (add_le_add hc'' hb)).trans (by nlinarith only [hB])

#print axioms third_triple_force91
end EHReflect.Moments

/- replay source K91ThirdGeneral -/
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def phi91 (r m c : ℝ) := r^2+3*r+2+(2*r+3)*m+(m+1)^2+c*(r+1+m)

theorem correctedF_single91 (f : Parts→ℝ) (gS gD : ℝ) (n : ℕ) :
    correctedF91 f gS gD [n]=0 := by
  unfold correctedF91 thirdF91 corrF91
  rw [anchor f n,value_single]
  rcases n with _|_|n
  · norm_num [face,grade,chooseZ91,Z91,O91]
  · norm_num [face,grade,chooseZ91,Z91,O91]
  · simp [face,grade,chooseZ91,Z91,O91]

theorem corrF_interior91 (e gS gD : ℝ) (w : Word) (h0 : 0∉w) (h1 : 1∉w) :
    corrF91 e gS gD w=0 := by
  unfold corrF91 face chooseZ91 Z91 O91
  rw [List.count_eq_zero_of_not_mem h0,List.count_eq_zero_of_not_mem h1]
  ring

theorem third_span_fixed91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (N : ℕ) (hN : 3≤N) (gS gD : ℝ)
    (hS : ∀ w : Word, 0<w.length → grade w=N-2 →
      |thirdS91 f w-gS|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (hD : ∀ w : Word, 2≤w.length → grade w=N-2 →
      |thirdD91 f w-gD|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (l r : Word) (a b : ℕ) (hg : grade (node l r (a+b+1))=N) :
    |span (correctedF91 f gS gD) l r a b| ≤ 2*(N:ℝ)^3*δ*
      phi91 (node l r (a+b+1)).length (jointMean a b) (1/3+4*Real.log (N:ℝ)) := by
  let B := 2*(N:ℝ)^3*δ
  let c := (1/3:ℝ)+4*Real.log (N:ℝ)
  have hc : 0≤c := by dsimp [c]; have := Real.log_nonneg (show 1≤(N:ℝ) by exact_mod_cast (by omega : 1≤N)); linarith
  have h : ∀ l r a b, grade (node l r (a+b+1))≤N →
      |jump (fixedGrade91 (correctedF91 f gS gD) N) l (b::r) a +
      jump (fixedGrade91 (correctedF91 f gS gD) N) (l++[a]) r b -
      jump (fixedGrade91 (correctedF91 f gS gD) N) l r (a+b+1)| ≤
      B*((node l r (a+b+1)).length+1)*((node l r (a+b+1)).length+2+c) := by
    intro l r a b hgr
    rw [fixedGrade_triple91]
    by_cases he : grade (node l r (a+b+1))=N
    · rw [if_pos he]
      exact third_triple_force91 hf hs hδ N hN gS gD hS hD l r a b he
    · rw [if_neg he,abs_zero]
      have : 0≤B := by dsimp [B]; positivity
      positivity
  have h' := third_span_depth (show 0≤B by dsimp [B]; positivity) h l r a b hg.le
  rw [fixedGrade_span91,if_pos hg] at h'
  exact h'

theorem third_general_22n {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (n : ℕ) (hn : 2≤n)
    (hS : ∀ (k i : ℕ), i≤k → k+1≤n+5 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i≤k → k+1≤n+5 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ) :
    |thirdF91 f [2,2,n]|≤
      2*((n:ℝ)+7)^3*δ*
      (phi91 2 (5/3) (1/3+4*Real.log ((n:ℝ)+7))+
       phi91 1 (29/20+depthMean n) (1/3+4*Real.log ((n:ℝ)+7))) := by
  let N := n+7
  have hN : 3≤N := by dsimp [N]; omega
  have hS' : ∀ w : Word, 0<w.length → grade w=N-2 →
      |thirdS91 f w-thirdS91 f [0]|≤2*(N:ℝ)*δ*(w.length-1:ℕ) := by
    intro w hw hg
    have he : N-2=n+5 := by dsimp [N]; omega
    have h := same_anchor91 hf hδ (n+5) hS w hw (by omega)
    refine h.trans ?_
    have hl : (n+5:ℕ)≤N := by dsimp [N]; omega
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by norm_num : (0:ℝ)≤2)) hδ) (Nat.cast_nonneg _)
  obtain ⟨gD,hD0⟩ := distinct_midpoint91 hf hs hδ (n+5) (by omega) hD
  have hD' : ∀ w : Word, 2≤w.length → grade w=N-2 →
      |thirdD91 f w-gD|≤2*(N:ℝ)*δ*(w.length-1:ℕ) := by
    intro w hw hg
    have he : N-2=n+5 := by dsimp [N]; omega
    have h := hD0 w hw (by omega)
    refine h.trans ?_
    have hl : (n+5:ℕ)≤N := by dsimp [N]; omega
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by norm_num : (0:ℝ)≤2)) hδ) (Nat.cast_nonneg _)
  let gS := thirdS91 f [0]
  have hm1 : jointMean 2 2=5/3 := by norm_num [jointMean,depthMean]
  have hm2 : jointMean 5 n=29/20+depthMean n := by norm_num [jointMean,depthMean]
  have h1 := third_span_fixed91 hf hs hδ N hN gS gD hS' hD' [] [n] 2 2 (by simp [node,grade,N]; omega)
  have h2 := third_span_fixed91 hf hs hδ N hN gS gD hS' hD' [] [] 5 n (by simp [node,grade,N]; omega)
  rw [span,abs_sub_comm,hm1] at h1
  rw [span,abs_sub_comm,hm2] at h2
  change |correctedF91 f gS gD [2,2,n]-correctedF91 f gS gD [5,n]| ≤ _ at h1
  change |correctedF91 f gS gD [5,n]-correctedF91 f gS gD [5+n+1]| ≤ _ at h2
  rw [correctedF_single91] at h2
  have hb := (abs_sub_le (correctedF91 f gS gD [2,2,n]) (correctedF91 f gS gD [5,n]) 0).trans (add_le_add h1 h2)
  rw [sub_zero] at hb
  unfold correctedF91 at hb
  rw [corrF_interior91 _ _ _ _ (by simp; omega) (by simp; omega),sub_zero] at hb
  exact hb.trans_eq (by simp [node,N]; ring)

#print axioms third_general_22n
end EHReflect.Moments

/- replay source K91ThirdDensityGeneral -/
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset Coupled
noncomputable section
set_option maxHeartbeats 0

def slabNorm91 (n : ℕ) : ℝ :=
  ((n:ℝ)+1)*(n+2)*(n+3)*(n+4)*(n+5)*(n+6)/4

theorem normalized_slab91 (a : Parts→ℝ) (n : ℕ) :
    integralMom a [2,2,n] =
      slabNorm91 n * ∫ t, (t.getD 0 0)^2*(t.getD 1 0)^2*(t.getD 2 0)^n*a t ∂simplex 2 1 := by
  have hgrade : grade [2,2,n]-1=n+6 := by simp [grade]; omega
  unfold integralMom raw weight
  rw [hgrade]
  change ((n+6).factorial:ℝ)*(∫ l,mon [2,2,n] l*a l ∂simplex 2 1)=_
  simp only [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [simplex_ae 2 1] with t ht
  rcases t with _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩
  · simp at ht
  · simp at ht
  · simp at ht
  · simp only [mon,term,List.getD_cons_zero,List.getD_cons_succ,List.tail_cons]
    norm_num [Nat.factorial]
    have hfact : (n+6).factorial=(n+6)*(n+5)*(n+4)*(n+3)*(n+2)*(n+1)*n.factorial := by
      simp only [show n+6=(n+5)+1 by omega, Nat.factorial_succ]
      ring_nf
    have hf : (n.factorial:ℝ)≠0 := by positivity
    push_cast
    unfold slabNorm91
    field_simp [hf]
    ring

theorem density_general_22n91 {a : Parts→ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    (M : ℝ) {δ : ℝ} (hδ : 0≤δ) (n : ℕ) (hn : 2≤n)
    (hS : ∀ (k i : ℕ), i≤k → k+1≤n+5 → ∀ᵐ t ∂simplex k 1, |defect i (error (error (signed M a))) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i≤k → k+1≤n+5 → ∀ᵐ t ∂simplex k 1, |defect i (side (error (signed M a))) t|≤δ)
    (h0 : a [1]=0) :
    |integralMom a [2,2,n]|≤2*((n:ℝ)+7)^3*δ*
      (phi91 2 (5/3) (1/3+4*Real.log ((n:ℝ)+7))+
       phi91 1 (29/20+depthMean n) (1/3+4*Real.log ((n:ℝ)+7))) := by
  have h := third_general_22n (signed_all ha M) (signed_sym hs M) hδ n hn hS hD
  have h' := odd_moment ha M (w:=[2,2,n]) (by simp) (by simpa using (by decide : Odd 3))
  rw [h0,sub_zero] at h'
  rw [h']
  exact h

#print axioms normalized_slab91
#print axioms density_general_22n91
end
end EHReflect.Moments
