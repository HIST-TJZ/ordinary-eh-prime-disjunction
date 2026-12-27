import EHReflect.CrossRect

/-! Exact commutation for a marked error. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set

def after (u : ℝ) (t : Parts) : Parts := hold 1 (fork 0 u t)
def cross (f : Parts → ℝ) (t : Parts) :=
  (∫ u in (0:ℝ)..t.getD 0 0, f (after u t))-t.getD 0 0*f t

@[simp] theorem after_eq (u y x : ℝ) (l : Parts) :
    after u (y::x::l) = u::x::(y-u)::l := by simp [after,skipAt]

theorem cross_eq (f : Parts → ℝ) (y x : ℝ) (l : Parts) :
    cross f (y::x::l) = (∫ u in (0:ℝ)..y, f (u::x::(y-u)::l))-y*f (y::x::l) := by
  simp only [cross,List.getD_cons_zero,after_eq]

theorem AllTests.cons {f : Parts → ℝ} (hf : AllTests f) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    AllTests (fun t => f (x::t)) := fun k => (hf (k+1)).cons hx

theorem side_commute {f : Parts → ℝ} (hf : AllTests f) (hs : TailSym f) {y x : ℝ} {l : Parts}
    (hy : y ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) (hl : inBox l) :
    side (error f) (y::x::l) = cross (side f) (y::x::l) := by
  let F := fun u v => f (v::(y-v)::u::(x-u)::l)
  let g := fun u => f (y::u::(x-u)::l)
  let h := fun v => f (v::(y-v)::x::l)
  have hi : Integrable (Function.uncurry F) ((boxMeasure x).prod (boxMeasure y)) := by
    obtain ⟨B,_,hb⟩ := (hf (l.length+4)).bd
    apply rect_int (C:=B)
    · exact (hf 0).meas.comp (mcons measurable_snd (mcons (measurable_const.sub measurable_snd)
        (mcons measurable_fst (mcons (measurable_const.sub measurable_fst) measurable_const))))
    intro u hu v hv
    exact hb _ rfl (inBox.two (inBox.two hl hu hx) hv hy)
  have hg : IntervalIntegrable g volume 0 x := (hf.cons hy).slice_test hx hl
  have hh : IntervalIntegrable h volume 0 y := hf.slice_test hy (hl.cons hx)
  have he := rect_commute hx.1 hy.1 F g h (f (y::x::l)) hi hg hh
  simp only [side_eq,error_eq,cross_eq]
  have hi' : ∀ v u, f (v::(y-v)::u::(x-u)::l) = f (v::u::(x-u)::(y-v)::l) :=
    fun v u => hs v _ _ (pair_perm u (x-u) (y-v) l).symm
  have hh' : ∀ v, f (v::(y-v)::x::l) = f (v::x::(y-v)::l) :=
    fun v => hs v _ _ (List.Perm.swap _ _ _)
  simp only [F,g,h,hi',hh'] at he
  simp only [hi',hh']
  exact he

theorem side_turn {f : Parts → ℝ} (hs : SymmetricTest f) (x y : ℝ) (l : Parts) :
    side f (y::x::l) = error f (x::y::l) := by
  rw [side_eq,error_eq,hs (y::x::l) _ (List.Perm.swap x y l)]
  congr 1
  exact intervalIntegral.integral_congr fun u _ => hs _ _ (pair_perm u (x-u) y l).symm

theorem side_exchange {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {y x : ℝ} {l : Parts} (hy : y ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) (hl : inBox l) :
    side (error f) (y::x::l) = side (error f) (x::y::l) := by
  rw [side_commute hf (fun t => hs.cons t) hy hx hl,cross_eq,side_eq (error f)]
  simp only [side_turn hs]

#print axioms side_commute
#print axioms side_exchange
end EHReflect.Moments
