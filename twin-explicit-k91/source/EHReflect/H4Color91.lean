import EHReflect.Eliminate
import EHReflect.CubeBasic
noncomputable section
namespace EHReflect.H4Color91
open MeasureTheory Set Filter
set_option maxHeartbeats 200000

def countSmall (b : ℝ) (l : Parts) : ℝ := wordSum (below b) l

def restrictCount (b : ℝ) (m : ℕ) (f : Parts→ℝ) (l : Parts) : ℝ :=
  if countSmall b l = m then f l else 0

theorem count_cons (b x : ℝ) (l : Parts) : countSmall b (x::l)=below b x+countSmall b l :=
  wordSum_cons _ _ _

theorem count_nn (b : ℝ) (l : Parts) : 0≤countSmall b l := (wordSum_below b l).1

theorem count_sym (b : ℝ) : SymmetricTest (countSmall b) := by
  intro l t ht
  exact (ht.map (below b)).sum_eq

theorem count_meas (b : ℝ) : Measurable (countSmall b) := ((below_test b).sum 0).meas

theorem restrict_test {f : Parts→ℝ} {n : ℕ} (hf : STest n f) (b : ℝ) (m : ℕ) :
    STest n (restrictCount b m f) := by
  obtain ⟨B,hB,hbound⟩:=hf.bd
  refine ⟨Measurable.ite (measurableSet_eq_fun (count_meas b) measurable_const) hf.meas measurable_const,B,hB,?_⟩
  intro l hl hb
  unfold restrictCount
  split
  · exact hbound l hl hb
  · simpa using hB

theorem restrict_sym {f : Parts→ℝ} (hf : SymmetricTest f) (b : ℝ) (m : ℕ) :
    SymmetricTest (restrictCount b m f) := by
  intro l t ht
  unfold restrictCount
  rw [count_sym b l t ht,hf l t ht]

theorem count_select (b : ℝ) (m : ℕ) (f : Parts→ℝ) (l : Parts) :
    wordSum (below b) l*restrictCount b m f l=(m:ℝ)*restrictCount b m f l := by
  unfold restrictCount
  split
  · next h=>rw [show wordSum (below b) l=(m:ℝ) from h]
  · ring

theorem count_selected_cons {b x : ℝ} (hx : x≤b) (m : ℕ) (f : Parts→ℝ) (l : Parts) :
    restrictCount b (m+1) f (x::l)=restrictCount b m (fun t=>f (x::t)) l := by
  unfold restrictCount
  rw [count_cons,below,if_pos hx,Nat.cast_succ]
  have h : 1+countSmall b l=(m:ℝ)+1 ↔ countSmall b l=(m:ℝ) := by constructor <;> intro hh <;> linarith only [hh]
  simp only [h]

theorem mark_small_exact {n m : ℕ} {u b s : ℝ} (hu : 0<u) (hs : 0≤s) (hs' : s≤1)
    {f : Parts→ℝ} (hf : STest (n+2) f) (hy : SymmetricTest f) :
    ((m:ℝ)+1)*natInt (n+1) u s (restrictCount b (m+1) f)=
      ∫ x in (0:ℝ)..s, densityAtom u x*below b x*
        natInt n u (s-x) (restrictCount b m (fun t=>f (x::t))) := by
  have h:=natInt_chosen (restrict_sym hy b (m+1)) (below_test b) (restrict_test hf b (m+1)) hu hs hs'
  simp_rw [count_select,Nat.cast_succ,natInt_const_mul] at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro x hx
  by_cases hxb : x≤b
  · have hh : natInt n u (s-x) (fun l=>restrictCount b (m+1) f (x::l)) =
        natInt n u (s-x) (restrictCount b m (fun l=>f (x::l))) :=
      natInt_congr fun l _ _ _=>count_selected_cons hxb m f l
    exact congrArg (fun q=>densityAtom u x*below b x*q) hh
  · simp [below,hxb]

theorem density_no_small {u b : ℝ} (hub : u≤b) (l : Parts) (h : countSmall b l=0) :
    density u l=density b l := by
  induction l with
  | nil=>simp [density]
  | cons x l ih=>
    rw [count_cons] at h
    have hx : b<x := by
      by_contra! hh
      rw [below,if_pos hh] at h
      linarith [count_nn b l]
    have h' : countSmall b l=0 := by simpa [below,not_le.mpr hx] using h
    rw [density_cons,density_cons,ih h']
    rw [densityAtom,sieveGate,if_pos (hub.trans_lt hx),densityAtom,sieveGate,if_pos hx]

theorem density_small_zero (b : ℝ) (l : Parts) (h : countSmall b l≠0) : density b l=0 := by
  induction l with
  | nil=>simp [countSmall,wordSum] at h
  | cons x l ih=>
    rw [density_cons]
    by_cases hx : x≤b
    · simp [densityAtom,sieveGate,not_lt_of_ge hx]
    · have h' : countSmall b l≠0 := by simpa [count_cons,below,hx] using h
      rw [ih h',mul_zero]

theorem color_zero {n : ℕ} {u b s : ℝ} (hub : u≤b) (f : Parts→ℝ) :
    natInt n u s (restrictCount b 0 f)=natInt n b s f := by
  unfold natInt
  congr 1
  apply integral_congr_ae
  filter_upwards with l
  unfold restrictCount
  split
  · next h=>rw [Nat.cast_zero] at h;rw [density_no_small hub l h]
  · next h=>rw [Nat.cast_zero] at h;rw [density_small_zero b l h,mul_zero,zero_mul]

#print axioms mark_small_exact
#print axioms color_zero
end EHReflect.H4Color91
