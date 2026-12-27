import EHReflect.RadiusFastGlue
import EHReflect.RadiusFastSupport
import EHReflect.Radius47Jet

/-! The true profiles have one or two dyadic transition bands. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Set Grid Four Mirror Moments
open scoped ContDiff

theorem approx_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (approximant n) (-deriv turn (location (width n) x)) x := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp turn_smooth
  have he := ((hd (location (width n) x)).hasDerivAt.comp x
    (loc_deriv (width n) x)).const_mul (width n)
  convert he using 1
  have := width_pos n
  field_simp
  ring

theorem approx_second (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (approximant n))
      (deriv (deriv turn) (location (width n) x) / width n) x := by
  have he : deriv (approximant n) = fun x => -deriv turn (location (width n) x) :=
    funext fun x => (approx_deriv n x).deriv
  rw [he]
  obtain ⟨_,hc⟩ := contDiff_infty_iff_deriv.mp turn_smooth
  obtain ⟨hd',_⟩ := contDiff_infty_iff_deriv.mp hc
  convert (((hd' (location (width n) x)).hasDerivAt.comp x
      (loc_deriv (width n) x))).neg using 1
  ring

theorem approx_range (n : ℕ) (x : ℝ) :
    -7/2 ≤ deriv (approximant n) x ∧ deriv (approximant n) x ≤ 0 := by
  rw [(approx_deriv n x).deriv]
  have h := turn_small (location (width n) x)
  constructor <;> linarith only [h.1,h.2.1]

theorem approx_bend (n : ℕ) : Bend (approximant n) (52/width n) := by
  refine ⟨fun x => by rw [(approx_deriv n x).deriv];exact approx_deriv n x,
    ⟨fun x => by rw [(approx_second n x).deriv];exact approx_second n x,?_⟩⟩
  intro x hx
  rw [(approx_second n x).deriv,abs_div,abs_of_pos (width_pos n)]
  exact div_le_div_of_nonneg_right (turn_small _).2.2 (width_pos n).le

theorem approx_deriv_zero {n : ℕ} {x : ℝ} (hx : 1/2-width n/2 ≤ x) :
    deriv (approximant n) x = 0 := by
  rw [(approx_deriv n x).deriv,(Sharp.turn_d _).deriv]
  have hp : location (width n) x ≤ 1/2 :=
    (div_le_iff₀ (width_pos n)).mpr (by linarith)
  have h := flat_left (location (width n) x-1/2) (by linarith)
  rw [h.1,Real.smoothTransition.zero_of_nonpos (by linarith : location (width n) x-1/2≤0)]
  ring

theorem approx_curvature_zero_right {n : ℕ} {x : ℝ} (hx : 1/2-width n/2 ≤ x) :
    deriv (deriv (approximant n)) x = 0 := by
  rw [(approx_second n x).deriv,(Sharp.turn_dd _).deriv]
  have hp : location (width n) x ≤ 1/2 :=
    (div_le_iff₀ (width_pos n)).mpr (by linarith)
  have h := flat_left (location (width n) x-1/2) (by linarith)
  rw [h.1,h.2]
  ring

theorem sym_first (n : ℕ) (x : ℝ) :
    HasDerivAt (sym n) ((1/2:ℝ)*(deriv (approximant n) x-1-deriv (approximant n) (1-x))) x := by
  have f (t : ℝ) : HasDerivAt (approximant n) (deriv (approximant n) t) t :=
    (approx_bend n).first t
  have h := ((f x).add (((hasDerivAt_id' x).const_sub (1/2:ℝ)).add
    ((f (1-x)).comp x ((hasDerivAt_id' x).const_sub (1:ℝ))))).const_mul (1/2:ℝ)
  convert h using 1 <;> ring

theorem sym_second (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (sym n)) ((1/2:ℝ)*(deriv (deriv (approximant n)) x+
      deriv (deriv (approximant n)) (1-x))) x := by
  have he : deriv (sym n) = fun x => (1/2:ℝ)*(deriv (approximant n) x-1-deriv (approximant n) (1-x)) :=
    funext fun x => (sym_first n x).deriv
  rw [he]
  have h (t : ℝ) : HasDerivAt (deriv (approximant n)) (deriv (deriv (approximant n)) t) t :=
    (approx_bend n).second.1 t
  convert (((h x).sub_const 1).sub ((h (1-x)).comp x
    ((hasDerivAt_id' x).const_sub (1:ℝ)))).const_mul (1/2:ℝ) using 1
  ring

theorem sym_bend_small (n : ℕ) : Bend (sym n) (26/width n) := by
  refine ⟨fun x => by rw [(sym_first n x).deriv];exact sym_first n x,
    ⟨fun x => by rw [(sym_second n x).deriv];exact sym_second n x,?_⟩⟩
  intro x hx
  rw [(sym_second n x).deriv]
  have hp := width_pos n
  have h1 := (approx_bend n).second.2 x hx
  have h2 := (approx_bend n).second.2 (1-x) (by constructor <;> linarith [hx.1,hx.2])
  rcases le_total (1/2:ℝ) x with hu|hu
  · rw [approx_curvature_zero_right (by linarith : 1/2-width n/2 ≤ x),zero_add,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring)
  · rw [approx_curvature_zero_right (by linarith : 1/2-width n/2 ≤ 1-x),add_zero,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring)

theorem sym_range (n : ℕ) (x : ℝ) :
    -9/4 ≤ deriv (sym n) x ∧ deriv (sym n) x ≤ 5/4 := by
  rw [(sym_first n x).deriv]
  obtain ⟨h1,h2⟩ := approx_range n x
  obtain ⟨h3,h4⟩ := approx_range n (1-x)
  constructor <;> linarith only [h1,h2,h3,h4]

theorem sym_range_left {n : ℕ} {x : ℝ} (hx : x ≤ 1/2+width n/2) :
    -9/4 ≤ deriv (sym n) x ∧ deriv (sym n) x ≤ -1/2 := by
  rw [(sym_first n x).deriv,approx_deriv_zero (by linarith : 1/2-width n/2 ≤ 1-x)]
  obtain ⟨h1,h2⟩ := approx_range n x
  constructor <;> linarith only [h1,h2]

theorem sym_range_right {n : ℕ} {x : ℝ} (hx : 1/2-width n/2 ≤ x) :
    -1/2 ≤ deriv (sym n) x ∧ deriv (sym n) x ≤ 5/4 := by
  rw [(sym_first n x).deriv,approx_deriv_zero hx]
  obtain ⟨h1,h2⟩ := approx_range n (1-x)
  constructor <;> linarith only [h1,h2]

#print axioms approx_range
#print axioms sym_bend_small
#print axioms sym_range_left
#print axioms sym_range_right
end EHReflect.Resolution.Radius

namespace EHReflect.Resolution.Radius
open Finset Set Grid Four Mirror Moments

theorem sampled_range {D j : ℕ} (hd : 0 < D) {F : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (deriv F x) x) {lo hi : ℝ}
    (h : ∀ x ∈ Icc ((j:ℝ)/D) (((j+1:ℕ):ℝ)/D), lo≤deriv F x ∧ deriv F x≤hi) :
    lo ≤ changeBy D (sample D F) j ∧ changeBy D (sample D F) j ≤ hi := by
  have hd' : 0 < (D:ℝ) := by positivity
  have hlt : (j:ℝ)/D < ((j+1:ℕ):ℝ)/D := by
    apply div_lt_div_of_pos_right _ hd'
    exact_mod_cast Nat.lt_succ_self j
  obtain ⟨z,hz,he⟩ := slope_between hF hlt
  have hlen : (((j+1:ℕ):ℝ)/D-(j:ℝ)/D)=1/D := by push_cast;ring
  have he' : changeBy D (sample D F) j = deriv F z := by
    rw [hlen] at he
    unfold changeBy sample
    rw [he]
    field_simp
  rw [he']
  exact h z ⟨hz.1.le,hz.2.le⟩

theorem sampled_pair_range {D i j : ℕ} (hd : 0 < D) {F : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (deriv F x) x) {lo hi : ℝ}
    (h : ∀ x ∈ Icc ((j:ℝ)/D) (((j+i+1:ℕ):ℝ)/D), lo≤deriv F x ∧ deriv F x≤hi) :
    |(D:ℝ)*step (step (sample D F) i) 1 j| ≤ hi-lo := by
  rw [change_step]
  have hd' : 0 < (D:ℝ) := by positivity
  have h1 := sampled_range (j:=j+i) hd hF (lo:=lo) (hi:=hi)
    (fun x hx => h x ⟨(div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right j i) hd'.le).trans hx.1,hx.2⟩)
  have h2 := sampled_range (j:=j) hd hF (lo:=lo) (hi:=hi)
    (fun x hx => h x ⟨hx.1,hx.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast (show j+1≤j+i+1 by omega)) hd'.le)⟩)
  exact abs_le.mpr ⟨by linarith only [h1.1,h2.2],by linarith only [h1.2,h2.1]⟩

theorem sampled_affine_pair {D i j : ℕ} (hd : 0 < D) {F : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ Icc ((j:ℝ)/D) (((j+i+1:ℕ):ℝ)/D), F x=a*x+b) :
    (D:ℝ)*step (step (sample D F) i) 1 j = 0 := by
  have hd' : 0 < (D:ℝ) := by positivity
  have hh (t : ℕ) (ht : j≤t ∧ t≤j+i+1) :
      F ((t:ℝ)/D)=a*((t:ℝ)/D)+b := h _ ⟨
      div_le_div_of_nonneg_right (by exact_mod_cast ht.1) hd'.le,
      div_le_div_of_nonneg_right (by exact_mod_cast ht.2) hd'.le⟩
  simp only [step,sample]
  rw [hh j (by omega),hh (j+i) (by omega),hh (j+1) (by omega),hh (j+1+i) (by omega)]
  push_cast
  ring

#print axioms sampled_range
#print axioms sampled_pair_range
#print axioms sampled_affine_pair
end EHReflect.Resolution.Radius

namespace EHReflect.Resolution.Radius
open Finset Set Grid Four Mirror Moments

def fastD : ℕ := 2^81
def rightA : ℕ := 13*2^76
def rightB : ℕ := 15*2^76
def leftA : ℕ := 61*2^74
def leftB : ℕ := 63*2^74
def leftC : ℕ := 65*2^74
def leftE : ℕ := 67*2^74

theorem approx_piece_zero {n : ℕ} {x : ℝ} (h : 1/2-width n/2 ≤ x) :
    approximant n x = 0 := profile_zero (width_pos n) h

theorem approx_piece_linear {n : ℕ} {x : ℝ} (h : x ≤ 1/2-3*width n/2) :
    approximant n x = 1/2-x := profile_linear (width_pos n) h

theorem sym_piece_left {n : ℕ} {x : ℝ} (h : x ≤ 1/2-3*width n/2) :
    sym n x = 1/2-x := by
  have hp := width_pos n
  rw [sym,dual,approx_piece_linear h,approx_piece_zero (by linarith : 1/2-width n/2≤1-x)]
  ring

theorem sym_piece_mid {n : ℕ} {x : ℝ} (h1 : 1/2-width n/2 ≤ x)
    (h2 : x ≤ 1/2+width n/2) : sym n x = (1/2-x)/2 := by
  rw [sym,dual,approx_piece_zero h1,approx_piece_zero (by linarith : 1/2-width n/2≤1-x)]
  ring

theorem sym_piece_right {n : ℕ} {x : ℝ} (h : 1/2+3*width n/2 ≤ x) :
    sym n x = 0 := by
  have hp := width_pos n
  rw [sym,dual,approx_piece_zero (by linarith : 1/2-width n/2≤x),
    approx_piece_linear (by linarith : 1-x≤1/2-3*width n/2)]
  ring

theorem right_support (i j : ℕ) (hj : j ∈ range (fastD-i))
    (h : j ∉ activeBand fastD i rightA rightB) :
    (fastD:ℝ)*step (step (sample fastD (approximant 0)) i) 1 j = 0 := by
  have hh : ¬(j≤rightB ∧ rightA≤j+i+1) := fun he => h (mem_filter.mpr ⟨hj,he⟩)
  have hd : 0 < fastD := by decide
  by_cases hB : j≤rightB
  · have hA : j+i+1<rightA := by omega
    apply sampled_affine_pair hd (a:=-1) (b:=1/2)
    intro x hx
    have h₁ : x ≤ (rightA:ℝ)/fastD := hx.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hA.le) (by positivity))
    have h₂ : (rightA:ℝ)/fastD=1/2-3*width 0/2 := by norm_num [rightA,fastD,width,dy]
    rw [h₂] at h₁
    rw [approx_piece_linear h₁]
    ring
  · have hB' : rightB≤j := by omega
    apply sampled_affine_pair hd (a:=0) (b:=0)
    intro x hx
    have h₁ : (rightB:ℝ)/fastD≤x :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hB') (by positivity)).trans hx.1
    have h₂ : (rightB:ℝ)/fastD=1/2-width 0/2 := by norm_num [rightB,fastD,width,dy]
    rw [h₂] at h₁
    simp [approx_piece_zero h₁]

theorem left_support (i j : ℕ) (hj : j ∈ range (fastD-i))
    (h : j ∉ (activeBand fastD i leftA leftB ∪ activeBand fastD i leftC leftE)) :
    (fastD:ℝ)*step (step (sample fastD (sym 2)) i) 1 j = 0 := by
  have h1 : ¬(j≤leftB ∧ leftA≤j+i+1) := fun he => h (mem_union_left _ (mem_filter.mpr ⟨hj,he⟩))
  have h2 : ¬(j≤leftE ∧ leftC≤j+i+1) := fun he => h (mem_union_right _ (mem_filter.mpr ⟨hj,he⟩))
  have hd : 0 < fastD := by decide
  by_cases hB : j≤leftB
  · have hA : j+i+1<leftA := by omega
    apply sampled_affine_pair hd (a:=-1) (b:=1/2)
    intro x hx
    have h₁ : x ≤ (leftA:ℝ)/fastD := hx.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hA.le) (by positivity))
    have h₂ : (leftA:ℝ)/fastD=1/2-3*width 2/2 := by norm_num [leftA,fastD,width,dy]
    rw [h₂] at h₁
    rw [sym_piece_left h₁]
    ring
  by_cases hE : j≤leftE
  · have hC : j+i+1<leftC := by omega
    have hB' : leftB≤j := by omega
    apply sampled_affine_pair hd (a:=-1/2) (b:=1/4)
    intro x hx
    have h₁ : (leftB:ℝ)/fastD≤x :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hB') (by positivity)).trans hx.1
    have h₂ : x≤(leftC:ℝ)/fastD := hx.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hC.le) (by positivity))
    rw [show (leftB:ℝ)/fastD=1/2-width 2/2 by norm_num [leftB,fastD,width,dy]] at h₁
    rw [show (leftC:ℝ)/fastD=1/2+width 2/2 by norm_num [leftC,fastD,width,dy]] at h₂
    rw [sym_piece_mid h₁ h₂]
    ring
  · have hE' : leftE≤j := by omega
    apply sampled_affine_pair hd (a:=0) (b:=0)
    intro x hx
    have h₁ : (leftE:ℝ)/fastD≤x :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hE') (by positivity)).trans hx.1
    rw [show (leftE:ℝ)/fastD=1/2+3*width 2/2 by norm_num [leftE,fastD,width,dy]] at h₁
    simp [sym_piece_right h₁]

#print axioms right_support
#print axioms left_support
end EHReflect.Resolution.Radius
