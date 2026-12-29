import EHReflect.MomentControl
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section

def wordBump : Word→ℕ→Word
  | [], _=>[]
  | n::w,0=>(n+1)::w
  | n::w,i+1=>n::wordBump w i

theorem bump_len (w : Word) (i : ℕ) : (wordBump w i).length=w.length := by
  induction w generalizing i with
  | nil=>simp [wordBump]
  | cons n w ih=>cases i <;> simp [wordBump,ih]

theorem bump_grade {w : Word} {i : ℕ} (hi : i<w.length) : grade (wordBump w i)=grade w+1 := by
  induction w generalizing i with
  | nil=>simp at hi
  | cons n w ih=>
    cases i with
    | zero=>simp [wordBump,grade];omega
    | succ i=>
      have h := ih (show i<w.length by simpa using hi)
      simp only [wordBump,grade,List.length_cons,List.sum_cons] at h ⊢
      omega

theorem mon_bump_mass (w : Word) (l : Parts) (hl : l.length=w.length) :
    (∑ i∈range w.length, ((w.getD i 0:ℝ)+1)*mon (wordBump w i) l)=mon w l*l.sum := by
  induction w generalizing l with
  | nil=>
    have h : l=[] := List.length_eq_zero_iff.mp hl
    subst l
    simp [mon]
  | cons n w ih=>
    cases l with
    | nil=>simp at hl
    | cons x l=>
      have hlen : l.length=w.length := by simpa using hl
      simp only [List.length_cons,sum_range_succ',List.getD_cons_zero,List.getD_cons_succ,
        wordBump,mon_cons,List.sum_cons]
      have hterm := term_succ n x
      rw [show (∑ i∈range w.length, ((w.getD i 0:ℝ)+1)*(term n x*mon (wordBump w i) l))=
        term n x * ∑ i∈range w.length, ((w.getD i 0:ℝ)+1)*mon (wordBump w i) l by
          rw [mul_sum];apply sum_congr rfl;intro i hi;ring,ih l hlen]
      rw [←mul_assoc ((n:ℝ)+1),←hterm]
      ring

theorem generalized_moment_mass {f : Parts→ℝ} (hf : AllTests f) {w : Word} (hw : 0<w.length) :
    (∑ i∈range w.length, ((w.getD i 0:ℝ)+1)*integralMom f (wordBump w i)) =
      (grade w:ℝ)*integralMom f w := by
  have hg : 0<grade w := by unfold grade;omega
  have he (i : ℕ) (hi : i∈range w.length) :
      weight (wordBump w i)=(grade w:ℝ)*weight w := by
    have h := bump_grade (mem_range.mp hi)
    have hh : (grade w).factorial=grade w*(grade w-1).factorial := by
      simpa [Nat.sub_add_cancel hg] using Nat.factorial_succ (grade w-1)
    unfold weight
    rw [h,Nat.add_sub_cancel,hh,Nat.cast_mul]
  have hi (i : ℕ) (hi : i∈range w.length) :
      Integrable (fun l=>mon (wordBump w i) l*f l) (simplex (w.length-1) 1) := by
    apply raw_int hf
    rw [bump_len,Nat.sub_add_cancel (by omega : 1≤w.length)]
    exact le_rfl
  have hscale (i : ℕ) (hi' : i∈range w.length) :
      Integrable (fun l=>((w.getD i 0:ℝ)+1)*(mon (wordBump w i) l*f l)) (simplex (w.length-1) 1) :=
    (hi i hi').const_mul _
  unfold integralMom
  rw [show (∑ i∈range w.length, ((w.getD i 0:ℝ)+1)*(weight (wordBump w i)*raw f (wordBump w i)))=
    ((grade w:ℝ)*weight w)*(∑ i∈range w.length, ((w.getD i 0:ℝ)+1)*raw f (wordBump w i)) by
      rw [mul_sum];apply sum_congr rfl;intro i hi;rw [he i hi];ring]
  have hraw : (∑ i∈range w.length, ((w.getD i 0:ℝ)+1)*raw f (wordBump w i))=raw f w := by
    unfold raw
    simp_rw [bump_len,←integral_const_mul]
    rw [←integral_finset_sum _ hscale]
    apply integral_congr_ae
    filter_upwards [simplex_ae (w.length-1) 1] with l hl
    have hl' : l.length=w.length := by rw [hl.1,Nat.sub_add_cancel (by omega : 1≤w.length)]
    simp_rw [←mul_assoc]
    rw [←sum_mul,mon_bump_mass w l hl',hl.2.2,mul_one]
  rw [hraw]
  ring

#print axioms generalized_moment_mass
end
end EHReflect.Moments
