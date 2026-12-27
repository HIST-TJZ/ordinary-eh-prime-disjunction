import EHReflect.FractionAverage
import EHReflect.FractionMoments
import EHReflect.FractionIdentity

/-! The positive probability kernel on a simplex with two marked pieces. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

def mix (x y r t : ℝ) := x*U r+y*V t
def pay (x y r t : ℝ) := x*U r+y*(1-V t)
def integrand (g : ℝ → ℝ) (x y r t : ℝ) := pay x y r t*g (mix x y r t)
def kernel (g : ℝ → ℝ) (x y : ℝ) := joint (integrand g x y)/(x+y)

def form (s : ℝ) (f g : ℝ → ℝ) := ∫ x in (0:ℝ)..s, f x*kernel g x (s-x)

variable {s : ℝ} {g f : ℝ → ℝ}

theorem mixRange {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (r t : ℝ) :
    mix x y r t ∈ Icc 0 (x+y) ∧ pay x y r t ∈ Icc 0 (x+y) := by
  have ha := mul_nonneg hx (boundsU r).1
  have hb := mul_nonneg hy (bounds t).1
  have hc := mul_nonneg hy (boundsU t).1
  have hu := mul_le_of_le_one_right hx (boundsU r).2
  have hv := mul_le_of_le_one_right hy (bounds t).2
  have hw := mul_le_of_le_one_right hy (boundsU t).2
  exact ⟨⟨add_nonneg ha hb,add_le_add hu hv⟩,⟨add_nonneg ha hc,add_le_add hu hw⟩⟩

theorem intCont {α : Type*} [TopologicalSpace α] {x y r t : α → ℝ}
    (hg : Continuous g) (hx : Continuous x) (hy : Continuous y)
    (hr : Continuous r) (ht : Continuous t) :
    Continuous (fun a => integrand g (x a) (y a) (r a) (t a)) := by
  exact ((hx.mul (Ucont.comp hr)).add (hy.mul (Ucont.comp ht))).mul
    (hg.comp ((hx.mul (Ucont.comp hr)).add (hy.mul (Vcont.comp ht))))

theorem intPair (hg : Continuous g) (x y : ℝ) :
    Continuous (Function.uncurry (integrand g x y)) :=
  intCont hg continuous_const continuous_const continuous_fst continuous_snd

theorem along (hg : Continuous g) (s : ℝ) :
    Continuous (fun x => kernel g x (s-x)) := by
  unfold kernel
  simp_rw [add_sub_cancel]
  refine (joint_param (F:=fun x => integrand g x (s-x)) ?_).div_const s
  exact intCont hg (continuous_fst.comp continuous_fst)
    (continuous_const.sub (continuous_fst.comp continuous_fst))
    (continuous_snd.comp continuous_fst) continuous_snd

theorem kernel_add (hf : Continuous f) (hg : Continuous g) (x y : ℝ) :
    kernel (fun z => f z + g z) x y = kernel f x y + kernel g x y := by
  have hh : integrand (fun z => f z+g z) x y =
      (fun r t => integrand f x y r t + integrand g x y r t) := by
    funext r t
    exact mul_add _ _ _
  rw [kernel,hh,joint_add (intPair hf x y) (intPair hg x y),add_div]
  rfl

theorem kernel_mul (c : ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    kernel (fun z => c*f z) x y = c*kernel f x y := by
  have hh : integrand (fun z => c*f z) x y = fun r t => c*integrand f x y r t := by
    funext r t
    exact mul_left_comm _ _ _
  rw [kernel,hh,joint_mul,mul_div_assoc]
  rfl

theorem kernel_zero (x y : ℝ) : kernel (fun _ => 0) x y = 0 := by
  simpa only [zero_mul] using kernel_mul 0 (fun _ => 0) x y

theorem form_add (hf : Continuous f) {p : ℝ → ℝ} (hp : Continuous p)
    (hg : Continuous g) (s : ℝ) :
    form s f (fun z => p z+g z) = form s f p + form s f g := by
  unfold form
  simp_rw [kernel_add hp hg,mul_add]
  exact intervalIntegral.integral_add ((hf.mul (along hp s)).intervalIntegrable _ _)
    ((hf.mul (along hg s)).intervalIntegrable _ _)

theorem form_mul (s c : ℝ) (f g : ℝ → ℝ) :
    form s f (fun z => c*g z) = c*form s f g := by
  unfold form
  simp_rw [kernel_mul,mul_left_comm (f _) c,intervalIntegral.integral_const_mul]

#print axioms mixRange
#print axioms intCont
#print axioms intPair
#print axioms along
#print axioms kernel_add
#print axioms kernel_mul
#print axioms kernel_zero
#print axioms form_add
#print axioms form_mul
end EHReflect.Fractional
