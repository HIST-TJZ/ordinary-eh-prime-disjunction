import EHReflect.K224MomentCanonical
import EHReflect.EverySplit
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
