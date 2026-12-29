import EHReflect.SmoothJoin91
noncomputable section
namespace EHReflect.Arithmetic.Quartic91
open Set MeasureTheory Filter Topology
open scoped ContDiff

def corr (R : ℝ→ℝ) (c e o x : ℝ) := (x-c)^2*R x*Real.smoothTransition ((x-c)/e+o)
def baseD (R : ℝ→ℝ) (c x : ℝ) := 2*(x-c)*R x+(x-c)^2*deriv R x
def baseDD (R : ℝ→ℝ) (c x : ℝ) := 2*R x+4*(x-c)*deriv R x+(x-c)^2*deriv (deriv R) x
def corrD (R : ℝ→ℝ) (c e o x : ℝ) :=
  baseD R c x*Real.smoothTransition ((x-c)/e+o)+(x-c)^2*R x*deriv Real.smoothTransition ((x-c)/e+o)/e
def corrDD (R : ℝ→ℝ) (c e o x : ℝ) :=
  baseDD R c x*Real.smoothTransition ((x-c)/e+o)+
  2*baseD R c x*deriv Real.smoothTransition ((x-c)/e+o)/e+
  (x-c)^2*R x*deriv (deriv Real.smoothTransition) ((x-c)/e+o)/e^2

theorem corr_deriv {R : ℝ→ℝ} (hR : ContDiff ℝ ∞ R) (c e o x : ℝ) :
    HasDerivAt (corr R c e o) (corrD R c e o x) x := by
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h := (hσ.differentiable (by simp) _).hasDerivAt.comp x
    ((((hasDerivAt_id x).sub_const c).div_const e).add_const o)
  have hh := (((hasDerivAt_id x).sub_const c).pow 2).mul ((hR.differentiable (by simp) x).hasDerivAt)
  convert hh.mul h using 1 <;> simp [corr,corrD,baseD,Function.comp_def,div_eq_mul_inv] <;> ring

theorem corr_deriv2 {R : ℝ→ℝ} (hR : ContDiff ℝ ∞ R) (c e o x : ℝ) :
    HasDerivAt (corrD R c e o) (corrDD R c e o x) x := by
  have hR' := (contDiff_infty_iff_deriv.mp hR).2
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hσ' := (contDiff_infty_iff_deriv.mp hσ).2
  have h := (hσ.differentiable (by simp) _).hasDerivAt.comp x
    ((((hasDerivAt_id x).sub_const c).div_const e).add_const o)
  have h' := (hσ'.differentiable (by simp) _).hasDerivAt.comp x
    ((((hasDerivAt_id x).sub_const c).div_const e).add_const o)
  have h1 := (hR.differentiable (by simp) x).hasDerivAt
  have h2 := (hR'.differentiable (by simp) x).hasDerivAt
  have hh := (((hasDerivAt_id x).sub_const c).pow 2).mul h1
  have hD := ((((hasDerivAt_id x).sub_const c).const_mul 2).mul h1).add
    ((((hasDerivAt_id x).sub_const c).pow 2).mul h2)
  convert (hD.mul h).add ((hh.mul h').div_const e) using 1 <;>
    simp [corrD,corrDD,baseD,baseDD,Function.comp_def,div_eq_mul_inv] <;> ring

theorem corr_smooth {R : ℝ→ℝ} (hR : ContDiff ℝ ∞ R) (c e o : ℝ) : ContDiff ℝ ∞ (corr R c e o) :=
  (((contDiff_id.sub contDiff_const).pow 2).mul hR).mul
    (Real.smoothTransition.contDiff.comp (((contDiff_id.sub contDiff_const).div_const _).add contDiff_const))

theorem abs_term {e z : ℝ} (he : 0<e) (he' : e≤1) (hz : |z|≤1) :
    |e*z|≤1 := by
  rw [abs_mul,abs_of_pos he]
  exact mul_le_one₀ he' (abs_nonneg _) hz

/-- Uniform first and second derivative caps, independent of smoothing width. -/
theorem corr_bounded {R : ℝ→ℝ} (hR : ContDiff ℝ ∞ R) {c o : ℝ}
    (ho : 0≤o) (ho' : o≤1) :
    ∃ B,0≤B ∧ ∀ e,0<e → e≤1 → ∀ x∈Icc (0:ℝ) L,
      |corrD R c e o x|≤B ∧ |corrDD R c e o x|≤B := by
  have hR' := (contDiff_infty_iff_deriv.mp hR).2
  have hR'' := (contDiff_infty_iff_deriv.mp hR').2
  obtain ⟨A,hA,hA'⟩ := compact_bound hR.continuous 0 L
  obtain ⟨A1,hA1,hA1'⟩ := compact_bound hR'.continuous 0 L
  obtain ⟨A2,hA2,hA2'⟩ := compact_bound hR''.continuous 0 L
  obtain ⟨B,hB,hB'⟩ := sigma_bounds
  have hbd : Continuous (baseD R c) := (continuous_const.mul (continuous_id.sub continuous_const)).mul hR.continuous |>.add
    (((continuous_id.sub continuous_const).pow 2).mul hR'.continuous)
  have hbdd : Continuous (baseDD R c) :=
    ((continuous_const.mul hR.continuous).add ((continuous_const.mul (continuous_id.sub continuous_const)).mul hR'.continuous)).add
      (((continuous_id.sub continuous_const).pow 2).mul hR''.continuous)
  obtain ⟨D,hD,hD'⟩ := compact_bound hbd 0 L
  obtain ⟨E,hE,hE'⟩ := compact_bound hbdd 0 L
  let M := D+E+A*B+(4*A+2*A1)*B+A*B
  refine ⟨M,by unfold M;positivity,fun e he he' x hx=>?_⟩
  let q := (x-c)/e+o
  by_cases hq : q∈Icc (0:ℝ) 1
  · have hz : |(x-c)/e|≤1 := by
      apply abs_le.mpr
      change 0≤(x-c)/e+o ∧ (x-c)/e+o≤1 at hq
      constructor <;> linarith only [hq.1,hq.2,ho,ho']
    let z := (x-c)/e
    have hze : x-c=e*z := by unfold z;rw [mul_comm,div_mul_cancel₀ _ he.ne']
    have hz' : |z|≤1 := hz
    have hxx : |x-c|≤1 := by rw [hze];exact abs_term he he' hz'
    have hs : |Real.smoothTransition q|≤1 := by rw [abs_of_nonneg (Real.smoothTransition.nonneg _)];exact Real.smoothTransition.le_one _
    have hZ : |z^2|≤1 := by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) hz'
    have hterm : |(x-c)^2*R x*deriv Real.smoothTransition q/e|≤A*B := by
      have heq : (x-c)^2*R x*deriv Real.smoothTransition q/e=e*z^2*R x*deriv Real.smoothTransition q := by
        rw [hze];field_simp [he.ne'];ring
      rw [heq,abs_mul,abs_mul,abs_mul,abs_of_pos he]
      exact mul_le_mul ((mul_le_mul (mul_le_one₀ he' (abs_nonneg _) hZ) (hA' _ hx) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) (hB' q).1 (abs_nonneg _) hA
    have hterm2 : |2*baseD R c x*deriv Real.smoothTransition q/e|≤(4*A+2*A1)*B := by
      have heq : 2*baseD R c x*deriv Real.smoothTransition q/e=
          (4*z*R x+2*e*z^2*deriv R x)*deriv Real.smoothTransition q := by
        unfold baseD;rw [hze];field_simp [he.ne'];ring
      rw [heq,abs_mul]
      apply mul_le_mul _ (hB' q).1 (abs_nonneg _) (by positivity)
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(4:ℝ)),
        abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_of_pos he]
      have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hz' (show 0≤(4:ℝ) by norm_num)) (hA' _ hx) (abs_nonneg _) (by norm_num)
      have h₂ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he' (show 0≤(2:ℝ) by norm_num)) hZ (abs_nonneg _) (by norm_num)) (hA1' _ hx) (abs_nonneg _) (by norm_num)
      linarith only [h₁,h₂]
    have hterm3 : |(x-c)^2*R x*deriv (deriv Real.smoothTransition) q/e^2|≤A*B := by
      have heq : (x-c)^2*R x*deriv (deriv Real.smoothTransition) q/e^2=
          z^2*R x*deriv (deriv Real.smoothTransition) q := by rw [hze];field_simp [he.ne'];ring
      rw [heq,abs_mul,abs_mul]
      exact mul_le_mul ((mul_le_mul hZ (hA' _ hx) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) (hB' q).2 (abs_nonneg _) (by simpa using hA)
    have h0 : |baseD R c x*Real.smoothTransition q|≤D :=
      (abs_mul _ _).le.trans ((mul_le_mul (hD' _ hx) hs (abs_nonneg _) hD).trans_eq (mul_one _))
    have h0' : |baseDD R c x*Real.smoothTransition q|≤E :=
      (abs_mul _ _).le.trans ((mul_le_mul (hE' _ hx) hs (abs_nonneg _) hE).trans_eq (mul_one _))
    change |baseD R c x*Real.smoothTransition q+(x-c)^2*R x*deriv Real.smoothTransition q/e|≤M ∧
      |baseDD R c x*Real.smoothTransition q+2*baseD R c x*deriv Real.smoothTransition q/e+(x-c)^2*R x*deriv (deriv Real.smoothTransition) q/e^2|≤M
    constructor
    · exact ((abs_add_le _ _).trans (add_le_add h0 hterm)).trans (by unfold M; linarith only [hD,hE,mul_nonneg hA hB,mul_nonneg (show 0≤4*A+2*A1 by positivity) hB])
    · exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h0' hterm2)) hterm3)).trans
        (by unfold M; linarith only [hD,hE,mul_nonneg hA hB,mul_nonneg (show 0≤4*A+2*A1 by positivity) hB])
  · have hh : q<0 ∨ 1<q := by simpa only [mem_Icc,not_and_or,not_le] using hq
    rcases hh with hh|hh
    · simp [corrD,corrDD,show (x-c)/e+o=q from rfl,Real.smoothTransition.zero_of_nonpos hh.le,sigma_d_left hh,sigma_dd_left hh,show 0≤M by unfold M;positivity]
    · simp only [corrD,corrDD,show (x-c)/e+o=q from rfl,Real.smoothTransition.one_of_one_le hh.le,sigma_d_right hh,sigma_dd_right hh,mul_zero,zero_div,add_zero,mul_one]
      exact ⟨(hD' _ hx).trans (by unfold M; linarith only [hD,hE,mul_nonneg hA hB,mul_nonneg (show 0≤4*A+2*A1 by positivity) hB]),(hE' _ hx).trans (by unfold M; linarith only [hD,hE,mul_nonneg hA hB,mul_nonneg (show 0≤4*A+2*A1 by positivity) hB])⟩

#print axioms corr_bounded
end EHReflect.Arithmetic.Quartic91
