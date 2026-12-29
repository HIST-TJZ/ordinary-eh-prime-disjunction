import EHReflect.K91FaceGeometry
import EHReflect.K91FaceRectVolume
noncomputable section
namespace EHReflect.Resolution.K91Hybrid
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments

theorem rectTest_nn91 (d r : ℝ) (i : ℕ) (l : Parts) : 0≤rectTest91 d r i l :=
  (rectUpper_bounds91 1 d r i l).1

theorem face_rect_cover91 {d t e r : ℝ} (hd : 0<d) (ht : 0≤t) (he : 0≤e)
    (hs : 0<1-2*d-e) (hsmall : t<d*(2/9)*(1-2*d-e)^2)
    (hr : 3*t/(2*d*(1-2*d-e))≤r)
    (w : Pair) (hunit : |(first w).sum-1|≤e) (hw : w∈orientedFace d t) :
    1≤rectTest91 d r 1 (first w)+rectTest91 d r 2 (first w) := by
  obtain ⟨x,y,z,hl⟩ := List.length_eq_three.mp hw.1.1
  have hp : posList (first w) := w.1.2
  have hb : firstVal (first w)∈Ioc d (2*d) := hw.1.2
  have hp' : (first w).prod≤t := hw.2
  rw [hl] at hp hb hp' hunit ⊢
  simp only [List.sum_cons,List.sum_nil,add_zero,List.prod_cons,List.prod_nil,mul_one] at hunit hp'
  have hy : 0<y := hp y (by simp)
  have hz : 0<z := hp z (by simp)
  have hb' : x∈Ioc d (2*d) := hb
  have hh := face_small_side91 hd ht he hs hsmall hb'.1.le hb'.2 hy.le hz.le
    (by simpa only [add_assoc] using hunit) (by simpa only [mul_assoc] using hp')
  have h1 : ¬2*d<x := not_lt.mpr hb'.2
  have h2 : d<x := hb'.1
  rcases hh with hh|hh
  · have hy' := hh.trans hr
    have hrect : rectTest91 d r 1 [x,y,z]=1 := by
      simp [rectTest91,coordStep91,stepAt,firstVal,bring,h1,h2,not_lt.mpr hy']
    rw [hrect]
    exact le_add_of_nonneg_right (rectTest_nn91 d r 2 _)
  · have hz' := hh.trans hr
    have hrect : rectTest91 d r 2 [x,y,z]=1 := by
      simp [rectTest91,coordStep91,stepAt,firstVal,bring,h1,h2,not_lt.mpr hz']
    rw [hrect]
    exact le_add_of_nonneg_left (rectTest_nn91 d r 1 _)

theorem face_column_le91 {β : Type*} {R : Row β Pair} (hR : R.Pos)
    {F : ℝ→ℝ} {b d t e r : ℝ} (hd : 0<d) (ht : 0≤t) (he : 0≤e)
    (hs : 0<1-2*d-e) (hsmall : t<d*(2/9)*(1-2*d-e)^2)
    (hr : 3*t/(2*d*(1-2*d-e))≤r)
    (hunit : Holds R (fun w=> |(first w).sum-1|≤e)) :
    R.eval ((orientedFace d t).indicator (coarsePayload F b)) ≤
      (coarseColumn91 R F b).eval (rectTest91 d r 1)+
      (coarseColumn91 R F b).eval (rectTest91 d r 2) := by
  rw [←Row.add]
  unfold Row.eval
  apply sum_le_sum
  intro j hj
  by_cases hw : R.w j=0
  · simp [coarseColumn91,hw]
  let w := R.point j
  change R.w j*((orientedFace d t).indicator (coarsePayload F b) w)≤
    (R.w j*(if (first w).length=3 then coarsePayload F b w else 0))*
      (rectTest91 d r 1 (first w)+rectTest91 d r 2 (first w))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hR j hj)
  by_cases hf : w∈orientedFace d t
  · rw [indicator_of_mem hf,if_pos hf.1.1]
    exact le_mul_of_one_le_right (coarsePayload_nn F b w)
      (face_rect_cover91 hd ht he hs hsmall hr w (hunit j hj hw) hf)
  · rw [indicator_of_not_mem hf]
    apply mul_nonneg _ (add_nonneg (rectTest_nn91 d r 1 _) (rectTest_nn91 d r 2 _))
    split
    · exact coarsePayload_nn F b _
    · rfl

theorem rect_dual_upper_mass91 {a : Parts→ℝ} {C d r : ℝ} (ha : STest 3 a)
    (hC : 0≤C) (hbound : ∀ᵐ l ∂simplex 2 1,a l≤C)
    (hd : 0≤d) (hu : 2*d≤1) (hr : 0≤r) :
    (dual 2 a (rectTest91 d r 1)≤C*d*r) ∧
    (dual 2 a (rectTest91 d r 2)≤C*d*r) := by
  have hh (i : ℕ) (hv : (∫ t,rectTest91 d r i t ∂simplex 2 1)≤d*r) :
      dual 2 a (rectTest91 d r i)≤C*d*r := by
    unfold dual
    have hf := rectTest_STest91 d r i
    have hi := (ha.mul hf).integrable le_rfl
    have hj := (hf.integrable le_rfl).const_mul C
    have hle : (fun t=>a t*rectTest91 d r i t)≤ᵐ[simplex 2 1]
        (fun t=>C*rectTest91 d r i t) := by
      filter_upwards [hbound] with t ht
      exact mul_le_mul_of_nonneg_right ht (rectTest_nn91 d r i t)
    refine (integral_mono_ae hi hj hle).trans ?_
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hv hC
  exact ⟨hh 1 (rectTest_volume_one91 hd hu hr),hh 2 (rectTest_volume_two91 hd hu hr)⟩

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
theorem face_eventual_fixed91 {a : Parts→ℝ} {F : ℝ→ℝ} {b C d t e r ε : ℝ}
    (h : Realizes u (fun i=>coarseColumn91 (R i) F b) 2 a) (ha : AllTests a)
    (hC : 0≤C) (hbound : ∀ᵐ l ∂simplex 2 1,a l≤C)
    (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos) (hunit : unitRows u R first)
    (hd : 0<d) (hu : 2*d≤1) (ht : 0≤t) (he : 0<e) (hr0 : 0≤r)
    (hs : 0<1-2*d-e) (hsmall : t<d*(2/9)*(1-2*d-e)^2)
    (hr : 3*t/(2*d*(1-2*d-e))≤r) (hε : 0<ε) :
    ∀ᶠ i in (u:Filter ι),(R i).eval ((orientedFace d t).indicator (coarsePayload F b))≤
      2*C*d*r+ε := by
  have hc : ∀ᶠ i in (u:Filter ι),(coarseColumn91 (R i) F b).Pos :=
    hp.mono fun i hi=>coarseColumn_pos91 hi F b
  have hv := rect_dual_upper_mass91 (ha 3) hC hbound hd.le hu hr0
  have h1 := rect_eventual_upper91 h (ha 3) hc (show 1≤2 by decide) d r (ε/2) (half_pos hε)
  have h2 := rect_eventual_upper91 h (ha 3) hc (show 2≤2 by decide) d r (ε/2) (half_pos hε)
  filter_upwards [hp,hunit e he,h1,h2] with i hi hu' h1' h2'
  have hh := face_column_le91 (F:=F) (b:=b) hi hd ht he.le hs hsmall hr hu'
  linarith only [hh,h1',h2',hv.1,hv.2]
#print axioms face_column_le91
#print axioms face_eventual_fixed91
end EHReflect.Resolution.K91Hybrid
