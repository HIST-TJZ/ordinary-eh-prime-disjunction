import EHReflect.Almost
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic
import EHReflect.K91ThirdSharedBase
import EHReflect.CutsFork
import EHReflect.CutsBound
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/- replay source K91MarkedForks -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter
set_option maxHeartbeats 0

theorem fork_disjoint91 (i j : ℕ) (hij : i<j) (x y : ℝ) (l : Parts)
    (hj : j<l.length) :
    fork (j+1) y (fork i x l)=fork i x (fork j y l) := by
  induction i generalizing j l with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      cases l with
      | nil => simp at hj
      | cons z l => simp [fork]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases l with
      | nil => simp at hj
      | cons z l =>
        simp only [fork_cons]
        rw [ih j (by omega) l (by simp at hj;omega)]

theorem fork_coord_before91 (i j : ℕ) (hij : i<j) (x : ℝ) (l : Parts)
    (hj : j<l.length) :
    (fork j x l).getD i 0=l.getD i 0 := by
  induction i generalizing j l with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      cases l with
      | nil => simp at hj
      | cons z l => simp [fork]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases l with
      | nil => simp at hj
      | cons z l =>
        simp only [fork,List.getD_cons_succ]
        exact ih j (by omega) l (by simp at hj;omega)

theorem fork_coord_after91 (i j : ℕ) (hij : i<j) (x : ℝ) (l : Parts)
    (hj : j<l.length) :
    (fork i x l).getD (j+1) 0=l.getD j 0 := by
  induction i generalizing j l with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      cases l with
      | nil => simp at hj
      | cons z l => simp [fork]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases l with
      | nil => simp at hj
      | cons z l =>
        simp only [fork,List.getD_cons_succ]
        exact ih j (by omega) l (by simp at hj;omega)

theorem fork_coord_self91 (i : ℕ) (x : ℝ) (l : Parts) (hi : i<l.length) :
    (fork i x l).getD i 0=x := by
  induction i generalizing l with
  | zero => simp [fork]
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons z l => simp only [fork,List.getD_cons_succ]; exact ih l (by simp at hi;omega)

#print axioms fork_disjoint91
#print axioms fork_coord_after91
end EHReflect.K91Mixed

/- replay source K91MarkStateBase -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter
open scoped ENNReal
set_option maxHeartbeats 1000000

abbrev Shape := ℕ×ℕ×ℕ
abbrev State := Parts × Shape
def rank91 (b : ℕ) (c : Shape) := b+c.1+c.2.1+c.2.2
def idx91 (c : Shape) (i : Fin 3) : ℕ :=
  if i.val=0 then 0 else if i.val=1 then c.1+1 else c.1+c.2.1+2
def bump91 (c : Shape) (i : Fin 3) : Shape :=
  if i.val=0 then (c.1+1,c.2) else if i.val=1 then (c.1,c.2.1+1,c.2.2)
  else (c.1,c.2.1,c.2.2+1)

theorem rank_bump91 (b : ℕ) (c : Shape) (i : Fin 3) : rank91 b (bump91 c i)=rank91 b c+1 := by
  unfold rank91 bump91
  split_ifs <;> (try simp) <;> omega

theorem idx_le_rank91 (b : ℕ) (c : Shape) (i : Fin 3) (hi : i.val≤b) : idx91 c i≤rank91 b c := by
  unfold idx91 rank91
  split_ifs <;> omega

theorem idx_order91 (c : Shape) (i j : Fin 3) (hij : i<j) :
    idx91 c i < idx91 c j := by
  have h : i.val<j.val := hij
  unfold idx91
  split_ifs <;> omega

theorem idx_bump_low91 (c : Shape) (i j : Fin 3) (hij : i<j) :
    idx91 (bump91 c j) i=idx91 c i := by
  have h : i.val<j.val := hij
  unfold idx91 bump91
  split_ifs <;> (try simp) <;> omega

theorem idx_bump_high91 (c : Shape) (i j : Fin 3) (hij : i<j) :
    idx91 (bump91 c i) j=idx91 c j+1 := by
  have h : i.val<j.val := hij
  unfold idx91 bump91
  split_ifs <;> (try simp) <;> omega

theorem idx_bump_self91 (c : Shape) (i : Fin 3) :
    idx91 (bump91 c i) i=idx91 c i := by
  unfold idx91 bump91
  split_ifs <;> simp

theorem bump_commute91 (c : Shape) (i j : Fin 3) (hij : i<j) :
    bump91 (bump91 c i) j=bump91 (bump91 c j) i := by
  have h : i.val<j.val := hij
  unfold bump91
  split_ifs <;> (try simp) <;> omega

def splitState91 (i : Fin 3) (x : ℝ) (st : State) : State :=
  (fork (idx91 st.2 i) x st.1,bump91 st.2 i)

def markerVal91 (i : Fin 3) (st : State) : ℝ := st.1.getD (idx91 st.2 i) 0

theorem splitState_commute91 (st : State) (i j : Fin 3) (hij : i<j) (x y : ℝ)
    (hj : idx91 st.2 j<st.1.length) :
    splitState91 j y (splitState91 i x st)=splitState91 i x (splitState91 j y st) := by
  unfold splitState91
  simp only [idx_bump_high91 _ _ _ hij,idx_bump_low91 _ _ _ hij,bump_commute91 _ _ _ hij]
  rw [fork_disjoint91 _ _ (idx_order91 _ _ _ hij) _ _ _ hj]

theorem markerVal_split_low91 (st : State) (i j : Fin 3) (hij : i<j) (x : ℝ)
    (hj : idx91 st.2 j<st.1.length) :
    markerVal91 i (splitState91 j x st)=markerVal91 i st := by
  unfold markerVal91 splitState91
  simp only [idx_bump_low91 _ _ _ hij]
  exact fork_coord_before91 _ _ (idx_order91 _ _ _ hij) _ _ hj

theorem markerVal_split_high91 (st : State) (i j : Fin 3) (hij : i<j) (x : ℝ)
    (hj : idx91 st.2 j<st.1.length) :
    markerVal91 j (splitState91 i x st)=markerVal91 j st := by
  unfold markerVal91 splitState91
  simp only [idx_bump_high91 _ _ _ hij]
  exact fork_coord_after91 _ _ (idx_order91 _ _ _ hij) _ _ hj

theorem markerVal_split_self91 (st : State) (i : Fin 3) (x : ℝ)
    (hi : idx91 st.2 i<st.1.length) :
    markerVal91 i (splitState91 i x st)=x := by
  unfold markerVal91 splitState91
  simp only [idx_bump_self91]
  exact fork_coord_self91 _ _ _ hi


#print axioms splitState_commute91
end EHReflect.K91Mixed

/- replay source K91MarkState -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter
open scoped ENNReal
set_option maxHeartbeats 1000000
def markMeasure91 (b : ℕ) : Measure State :=
  Measure.sum fun c : Shape => (simplex (rank91 b c) 1).map (fun l=> (l,c))

theorem markMeasure_ae_iff91 {b : ℕ} {P : State→Prop} :
    (∀ᵐ st ∂markMeasure91 b, P st) ↔ ∀ c : Shape, ∀ᵐ l ∂simplex (rank91 b c) 1, P (l,c) := by
  unfold markMeasure91
  rw [Measure.ae_sum_iff]
  constructor
  · intro h c
    exact (measurableEmbedding_prod_mk_right c).ae_map_iff.mp (h c)
  · intro h c
    exact (measurableEmbedding_prod_mk_right c).ae_map_iff.mpr (h c)

theorem markMeasure_fork91 {b : ℕ} (i : Fin 3) (hi : i.val≤b) {P : State→Prop}
    (hP : ∀ᵐ st ∂markMeasure91 b, P st) :
    ∀ᵐ st ∂markMeasure91 b, ∀ᵐ x ∂volume.restrict (Ioc 0 (markerVal91 i st)), P (splitState91 i x st) := by
  apply markMeasure_ae_iff91.mpr
  intro c
  have h : ∀ᵐ l ∂simplex (rank91 b c+1) 1, P (l,bump91 c i) := by
    rw [←rank_bump91]
    exact markMeasure_ae_iff91.mp hP (bump91 c i)
  change ∀ᵐ l ∂simplex (rank91 b c) 1, ∀ᵐ x ∂volume.restrict (Ioc 0 (l.getD (idx91 c i) 0)), P (fork (idx91 c i) x l,bump91 c i)
  exact ae_fork (n:=rank91 b c) (i:=idx91 c i) (s:=1) (P:=fun l=>P (l,bump91 c i)) (idx_le_rank91 b c i hi) zero_le_one le_rfl h

#print axioms splitState_commute91
#print axioms markMeasure_fork91
end EHReflect.K91Mixed

/- replay source K91MarkOperatorBase -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Moments
open scoped ENNReal
set_option maxHeartbeats 1000000

def markBranch91 (i : Fin 3) (f : State→ℝ) (st : State) : ℝ :=
  ∫ x in (0:ℝ)..markerVal91 i st, f (splitState91 i x st)

def markU91 (i : Fin 3) (f : State→ℝ) (st : State) : ℝ :=
  (1-markerVal91 i st)*f st+markBranch91 i f st

def markD91 (i : Fin 3) (f : State→ℝ) (st : State) : ℝ :=
  markBranch91 i f st-markerVal91 i st*f st

theorem markU_sub_id91 (i : Fin 3) (f : State→ℝ) :
    markU91 i f-f=markD91 i f := by
  funext st
  simp only [Pi.sub_apply,markU91,markD91]
  ring

theorem markMeasure_good91 (b : ℕ) :
    ∀ᵐ st ∂markMeasure91 b, st.1.length=rank91 b st.2+1 ∧ inBox st.1 := by
  exact (markMeasure_ae_iff91 (b:=b) (P:=fun st=>st.1.length=rank91 b st.2+1 ∧ inBox st.1)).mpr (fun c=>simplex_box (rank91 b c) le_rfl)

theorem markerVal_box91 (i : Fin 3) (st : State) (h : inBox st.1) :
    markerVal91 i st∈Icc (0:ℝ) 1 := h.coord _


#print axioms markMeasure_good91
end EHReflect.K91Mixed

/- replay source K91MarkOperatorMeas -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Moments
set_option maxHeartbeats 100000
theorem markBranch_meas91 (i : Fin 3) {f : State→ℝ} (hf : Measurable f) : Measurable (markBranch91 i f) := by
  apply measurable_from_prod_countable (f:=markBranch91 i f)
  intro c
  have h : Measurable (fun l : Parts=>f (l,bump91 c i)) := hf.comp (measurable_prodMk_right (y:=bump91 c i))
  have h' := branch_meas h (idx91 c i)
  simpa only [markBranch91,markerVal91,splitState91,branch] using h'

theorem markerVal_meas91 (i : Fin 3) : Measurable (markerVal91 i) := by
  apply measurable_from_prod_countable (f:=markerVal91 i)
  intro c
  change Measurable (fun l : Parts=>l.getD (idx91 c i) 0)
  exact coord_meas (idx91 c i)

theorem markU_meas91 (i : Fin 3) {f : State→ℝ} (hf : Measurable f) : Measurable (markU91 i f) :=
  ((measurable_const.sub (markerVal_meas91 i)).mul hf).add (markBranch_meas91 i hf)



#print axioms markU_meas91
end EHReflect.K91Mixed

/- replay source K91MarkOperator -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Moments
open scoped ENNReal
set_option maxHeartbeats 1000000
theorem markBranch_bound_ae91 {b : ℕ} (i : Fin 3) (hi : i.val≤b) {f : State→ℝ} {M : ℝ}
    (h : ∀ᵐ st ∂markMeasure91 b, |f st|≤M) :
    ∀ᵐ st ∂markMeasure91 b, |markBranch91 i f st|≤M*markerVal91 i st := by
  filter_upwards [markMeasure_fork91 (P:=fun st=>|f st|≤M) i hi h,markMeasure_good91 b] with st h1 h2
  exact integral_limit_ae (markerVal_box91 i st h2.2).1 h1

theorem markU_bound_ae91 {b : ℕ} (i : Fin 3) (hi : i.val≤b) {f : State→ℝ} {M : ℝ}
    (h : ∀ᵐ st ∂markMeasure91 b, |f st|≤M) :
    ∀ᵐ st ∂markMeasure91 b, |markU91 i f st|≤M := by
  filter_upwards [h,markBranch_bound_ae91 i hi h,markMeasure_good91 b] with st h1 h2 h3
  have hy := markerVal_box91 i st h3.2
  have h4 : |(1-markerVal91 i st)*f st|≤(1-markerVal91 i st)*M := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hy.2)]
    exact mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hy.2)
  unfold markU91
  exact (abs_add_le _ _).trans (by linarith only [h2,h4])

theorem markU_congr_ae91 {b : ℕ} (i : Fin 3) (hi : i.val≤b) {f g : State→ℝ}
    (h : f=ᵐ[markMeasure91 b] g) : markU91 i f=ᵐ[markMeasure91 b] markU91 i g := by
  filter_upwards [h,markMeasure_fork91 (P:=fun st=>f st=g st) i hi h,markMeasure_good91 b] with st h1 h2 h3
  unfold markU91 markBranch91
  rw [h1]
  congr 1
  rw [intervalIntegral.integral_of_le (markerVal_box91 i st h3.2).1,
    intervalIntegral.integral_of_le (markerVal_box91 i st h3.2).1]
  exact integral_congr_ae h2

#print axioms markU_bound_ae91
#print axioms markU_congr_ae91
end EHReflect.K91Mixed

/- replay source K91LpInfTools -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter
open scoped ENNReal
set_option maxHeartbeats 1000000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem lpInf_ae_bound91 (f : Lp ℝ ∞ μ) : ∀ᵐ x ∂μ, |f x|≤‖f‖ := by
  have h := enorm_ae_le_eLpNormEssSup f μ
  rw [← eLpNorm_exponent_top,← Lp.enorm_def] at h
  filter_upwards [h] with x hx
  have ht := ENNReal.toReal_mono (by rw [Lp.enorm_def]; exact Lp.eLpNorm_ne_top f) hx
  simpa only [toReal_enorm,Real.norm_eq_abs] using ht

theorem lpInf_norm_of_ae_bound91 (f : Lp ℝ ∞ μ) {M : ℝ} (hM : 0≤M)
    (h : ∀ᵐ x ∂μ, |f x|≤M) : ‖f‖≤M := by
  have h' : ∀ᵐ x ∂μ, ‖f x‖≤M := by simpa only [Real.norm_eq_abs] using h
  have he := eLpNormEssSup_le_of_ae_bound h'
  rw [← eLpNorm_exponent_top,← Lp.enorm_def] at he
  exact (by simpa [ENNReal.toReal_ofReal hM] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he)

def lpRep91 (f : Lp ℝ ∞ μ) : X→ℝ := fun x => max (-‖f‖) (min ‖f‖ ((Lp.aestronglyMeasurable f).mk f x))

theorem lpRep_meas91 (f : Lp ℝ ∞ μ) : Measurable (lpRep91 f) :=
  measurable_const.max (measurable_const.min (Lp.aestronglyMeasurable f).measurable_mk)

theorem lpRep_point91 (f : Lp ℝ ∞ μ) (x : X) : |lpRep91 f x|≤‖f‖ := by
  unfold lpRep91
  have h : 0≤‖f‖ := norm_nonneg _
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem lpRep_ae91 (f : Lp ℝ ∞ μ) : lpRep91 f =ᵐ[μ] f := by
  filter_upwards [lpInf_ae_bound91 f,(Lp.aestronglyMeasurable f).ae_eq_mk] with x h1 h2
  unfold lpRep91
  rw [←h2,min_eq_right (abs_le.mp h1).2,max_eq_right (abs_le.mp h1).1]

#print axioms lpRep_ae91
end EHReflect.K91Mixed

/- replay source K91MarkLinear -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Moments
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem markBranch_integrable91 (i : Fin 3) (st : State) {f : State→ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ st, |f st|≤M) (hy : 0≤markerVal91 i st) :
    IntervalIntegrable (fun x=>f (splitState91 i x st)) volume 0 (markerVal91 i st) := by
  apply interval_bd (C:=M) _ (fun x hx=>hM _) hy
  exact hf.comp ((fork_meas (idx91 st.2 i) measurable_id measurable_const).prodMk measurable_const)

theorem markU_add91 (i : Fin 3) {f g : State→ℝ} (hf : Measurable f) (hg : Measurable g)
    {M N : ℝ} (hM : ∀ st, |f st|≤M) (hN : ∀ st, |g st|≤N)
    (st : State) (hy : 0≤markerVal91 i st) :
    markU91 i (f+g) st=markU91 i f st+markU91 i g st := by
  unfold markU91 markBranch91
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (markBranch_integrable91 i st hf hM hy) (markBranch_integrable91 i st hg hN hy)]
  ring

theorem markU_smul91 (i : Fin 3) (f : State→ℝ) (c : ℝ) :
    markU91 i (c • f)=c • markU91 i f := by
  funext st
  unfold markU91 markBranch91
  simp only [Pi.smul_apply,smul_eq_mul,intervalIntegral.integral_const_mul]
  ring

abbrev MarkLp (b : ℕ) := Lp ℝ ∞ (markMeasure91 b)

def markULp_mem91 {b : ℕ} (i : Fin 3) (hi : i.val≤b) (f : MarkLp b) :
    MemLp (markU91 i (lpRep91 f)) ∞ (markMeasure91 b) :=
  memLp_top_of_bound (markU_meas91 i (lpRep_meas91 f)).aestronglyMeasurable ‖f‖
    (by simpa only [Real.norm_eq_abs] using
      markU_bound_ae91 i hi (ae_of_all _ (lpRep_point91 f)))

def markULp91 {b : ℕ} (i : Fin 3) (hi : i.val≤b) (f : MarkLp b) : MarkLp b :=
  (markULp_mem91 i hi f).toLp (markU91 i (lpRep91 f))

theorem markULp_coe91 {b : ℕ} (i : Fin 3) (hi : i.val≤b) (f : MarkLp b) :
    markULp91 i hi f =ᵐ[markMeasure91 b] markU91 i f := by
  exact (markULp_mem91 i hi f).coeFn_toLp.trans (markU_congr_ae91 i hi (lpRep_ae91 f))

theorem markULp_norm91 {b : ℕ} (i : Fin 3) (hi : i.val≤b) (f : MarkLp b) :
    ‖markULp91 i hi f‖≤‖f‖ := by
  apply lpInf_norm_of_ae_bound91 _ (norm_nonneg _)
  filter_upwards [markULp_coe91 i hi f,markU_bound_ae91 i hi (lpInf_ae_bound91 f)] with st h1 h2
  simpa only [h1] using h2

theorem markULp_add91 {b : ℕ} (i : Fin 3) (hi : i.val≤b) (f g : MarkLp b) :
    markULp91 i hi (f+g)=markULp91 i hi f+markULp91 i hi g := by
  apply Lp.ext
  have hleft : markULp91 i hi (f+g)=ᵐ[markMeasure91 b] markU91 i (lpRep91 f+lpRep91 g) :=
    (markULp_coe91 i hi (f+g)).trans (markU_congr_ae91 i hi
      ((Lp.coeFn_add f g).trans ((lpRep_ae91 f).symm.add (lpRep_ae91 g).symm)))
  have hright : markULp91 i hi f+markULp91 i hi g=ᵐ[markMeasure91 b]
      markU91 i (lpRep91 f)+markU91 i (lpRep91 g) :=
    (Lp.coeFn_add _ _).trans
      (((markULp_mem91 i hi f).coeFn_toLp).add ((markULp_mem91 i hi g).coeFn_toLp))
  filter_upwards [hleft,hright,markMeasure_good91 b] with st h1 h2 hg
  rw [h1,h2]
  exact markU_add91 i (lpRep_meas91 f) (lpRep_meas91 g) (lpRep_point91 f) (lpRep_point91 g) st
    (markerVal_box91 i st hg.2).1

theorem markULp_smul91 {b : ℕ} (i : Fin 3) (hi : i.val≤b) (f : MarkLp b) (c : ℝ) :
    markULp91 i hi (c • f)=c • markULp91 i hi f := by
  apply Lp.ext
  have hleft := (markULp_coe91 i hi (c • f)).trans (markU_congr_ae91 i hi (Lp.coeFn_smul c f))
  have hright := (Lp.coeFn_smul c (markULp91 i hi f)).trans ((markULp_coe91 i hi f).const_smul c)
  have hmid : markU91 i (c • (f : State→ℝ)) =ᵐ[markMeasure91 b] c • markU91 i f := ae_of_all _ (fun st=>congrFun (markU_smul91 i f c) st)
  exact hleft.trans (hmid.trans hright.symm)

def markUCLM91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) : MarkLp b →L[ℝ] MarkLp b :=
  LinearMap.mkContinuous
    { toFun := markULp91 i hi
      map_add' := markULp_add91 i hi
      map_smul' := fun c f=>markULp_smul91 i hi f c } 1 (by
      intro f
      simpa using markULp_norm91 i hi f)

theorem markUCLM_norm91 (b : ℕ) (i : Fin 3) (hi : i.val≤b) : ‖markUCLM91 b i hi‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using markULp_norm91 i hi f

#print axioms markUCLM_norm91
end EHReflect.K91Mixed

/- replay source K91MixedSemigroup -/
noncomputable section
namespace EHReflect.K91Mixed
open NormedSpace
open scoped Topology
set_option maxHeartbeats 0

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem norm_exp_bound (x : A) : ‖NormedSpace.exp ℝ x‖≤Real.exp ‖x‖ := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) x
  rw [←h1.tsum_eq]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂:=ℝ) x)).trans ?_
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) ‖x‖
  rw [Real.exp_eq_exp_ℝ,←hs.tsum_eq]
  apply tsum_le_tsum
  · intro n
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)
  · exact NormedSpace.norm_expSeries_summable' (𝕂:=ℝ) x
  · exact hs.summable

theorem exp_algebraMap_real (t : ℝ) :
    NormedSpace.exp ℝ (algebraMap ℝ A t)=algebraMap ℝ A (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.algebraMap_exp_comm]

theorem exp_markov_contraction (U : A) (hU : ‖U‖≤1) (t : ℝ) (ht : 0≤t) :
    ‖NormedSpace.exp ℝ (t • (U-1))‖≤1 := by
  have he : t • (U-1)=t • U + algebraMap ℝ A (-t) := by
    rw [Algebra.algebraMap_eq_smul_one,neg_smul,smul_sub,sub_eq_add_neg]
  rw [he,NormedSpace.exp_add_of_commute (Algebra.commute_algebraMap_right _ _),exp_algebraMap_real]
  refine (norm_mul_le _ _).trans ?_
  have hx : ‖t • U‖≤t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht hU
  have hn : ‖NormedSpace.exp ℝ (t • U)‖≤Real.exp t :=
    (norm_exp_bound _).trans (Real.exp_le_exp.mpr hx)
  have hh : ‖algebraMap ℝ A (Real.exp (-t))‖≤Real.exp (-t) := by
    rw [Algebra.algebraMap_eq_smul_one,norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul hn hh (norm_nonneg _) (Real.exp_nonneg _)).trans_eq
    (by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero])

#print axioms exp_markov_contraction
end EHReflect.K91Mixed

/- replay source K91GammaNorm -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Finset
set_option maxHeartbeats 0

def gammaMon (n : ℕ) (x : ℝ) := Real.exp (-x)*x^n

theorem gammaMon_integrable (n : ℕ) : IntegrableOn (gammaMon n) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (show 0<(n:ℝ)+1 by positivity)
  simpa [gammaMon,Real.rpow_natCast] using h

theorem gammaMon_integral (n : ℕ) : ∫ x in Ioi 0, gammaMon n x = (n.factorial:ℝ) := by
  have h := Real.Gamma_eq_integral (show 0<(n:ℝ)+1 by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  simpa [gammaMon,Real.rpow_natCast] using h.symm

def gammaPoly (c : List ℝ) (x : ℝ) : ℝ := ∑ i∈Finset.range c.length, c.getD i 0 * gammaMon i x
def gammaEval (c : List ℝ) : ℝ := ∑ i∈Finset.range c.length, c.getD i 0 * (i.factorial:ℝ)

theorem gammaPoly_integrable (c : List ℝ) : IntegrableOn (gammaPoly c) (Ioi 0) := by
  unfold gammaPoly
  exact integrable_finset_sum _ (fun i _ => (gammaMon_integrable i).const_mul _)

theorem gammaPoly_integral (c : List ℝ) : ∫ x in Ioi 0, gammaPoly c x = gammaEval c := by
  unfold gammaPoly gammaEval
  rw [integral_finset_sum _ (fun i _=>(gammaMon_integrable i).const_mul _)]
  apply sum_congr rfl
  intro i hi
  rw [integral_const_mul,gammaMon_integral]

theorem p1_L2 : ∫ x in Ioi (0:ℝ), Real.exp (-x)*(3-3*x+x^2/2)^2 = 3 := by
  have h : (fun x : ℝ=>Real.exp (-x)*(3-3*x+x^2/2)^2) = gammaPoly [9,-18,12,-3,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  rw [h,gammaPoly_integral]
  norm_num [gammaEval,sum_range_succ,Nat.factorial]

theorem p2_L2 : ∫ x in Ioi (0:ℝ), Real.exp (-x)*(6*x-4*x^2+x^3/2)^2 = 12 := by
  have h : (fun x : ℝ=>Real.exp (-x)*(6*x-4*x^2+x^3/2)^2) = gammaPoly [0,0,36,-48,22,-4,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  rw [h,gammaPoly_integral]
  norm_num [gammaEval,sum_range_succ,Nat.factorial]

theorem dp1_L2 : ∫ x in Ioi (0:ℝ), Real.exp (-x)*(-6+4*x-x^2/2)^2 = 14 := by
  have h : (fun x : ℝ=>Real.exp (-x)*(-6+4*x-x^2/2)^2) = gammaPoly [36,-48,22,-4,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  rw [h,gammaPoly_integral]
  norm_num [gammaEval,sum_range_succ,Nat.factorial]

theorem d2p2_L2 : ∫ x in Ioi (0:ℝ), Real.exp (-x)*(-20+25*x-7*x^2+x^3/2)^2 = 106 := by
  have h : (fun x : ℝ=>Real.exp (-x)*(-20+25*x-7*x^2+x^3/2)^2) = gammaPoly [400,-1000,905,-370,74,-7,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  rw [h,gammaPoly_integral]
  norm_num [gammaEval,sum_range_succ,Nat.factorial]

theorem d2r3_L2 : ∫ x in Ioi (0:ℝ), Real.exp (-x)*(1-2*x+x^2/2)^2 = 1 := by
  have h : (fun x : ℝ=>Real.exp (-x)*(1-2*x+x^2/2)^2) = gammaPoly [1,-4,5,-2,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  rw [h,gammaPoly_integral]
  norm_num [gammaEval,sum_range_succ,Nat.factorial]

#print axioms p1_L2
#print axioms p2_L2
#print axioms dp1_L2
#print axioms d2p2_L2
#print axioms d2r3_L2
end EHReflect.K91Mixed

/- replay source K91GammaAbs -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Finset
set_option maxHeartbeats 0

theorem gammaAbs_le {p : ℝ→ℝ} (hp : Measurable p) {K C : ℝ} (hC : 0<C)
    (hI : IntegrableOn (fun x=>Real.exp (-x)*(p x)^2) (Ioi 0))
    (hK : ∫ x in Ioi 0, Real.exp (-x)*(p x)^2=K)
    (hKC : K≤C^2) :
    IntegrableOn (fun x=>Real.exp (-x)*|p x|) (Ioi 0) ∧
      (∫ x in Ioi 0, Real.exp (-x)*|p x|)≤C := by
  have hG : IntegrableOn (fun x=>Real.exp (-x)) (Ioi 0) := by convert gammaMon_integrable 0 using 1; funext x; simp [gammaMon]
  have hG1 : ∫ x in Ioi 0, Real.exp (-x)=1 := by simpa [gammaMon] using gammaMon_integral 0
  let b := fun x : ℝ=> Real.exp (-x)*(p x)^2/(2*C)+(C/2)*Real.exp (-x)
  have hb : IntegrableOn b (Ioi 0) := (hI.div_const _).add (hG.const_mul _)
  have hpoint : ∀ x, Real.exp (-x)*|p x|≤b x := by
    intro x
    have h : |p x|≤(p x)^2/(2*C)+C/2 := by
      have he : (p x)^2/(2*C)+C/2=((p x)^2+C^2)/(2*C) := by field_simp;ring
      rw [he]
      apply (le_div_iff₀ (by positivity)).2
      nlinarith only [sq_nonneg (|p x|-C),sq_abs (p x)]
    unfold b
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-x))
    linarith only [hh,show Real.exp (-x)*((p x)^2/(2*C)+C/2) =
      Real.exp (-x)*(p x)^2/(2*C)+C/2*Real.exp (-x) by ring]
  have ha : IntegrableOn (fun x=>Real.exp (-x)*|p x|) (Ioi 0) := by
    apply hb.mono' ((Real.measurable_exp.comp measurable_neg).mul (continuous_abs.measurable.comp hp)).aestronglyMeasurable
    filter_upwards with x
    change ‖Real.exp (-x)*|p x|‖≤b x
    rw [Real.norm_of_nonneg (show 0≤Real.exp (-x)*|p x| by positivity)]
    exact hpoint x
  refine ⟨ha,?_⟩
  have h := integral_mono_ae ha hb (ae_of_all _ hpoint)
  unfold b at h
  rw [integral_add (hI.div_const _) (hG.const_mul _),integral_div,integral_const_mul,hK,hG1,mul_one] at h
  have hh : K/(2*C)≤C/2 := (div_le_iff₀ (by positivity)).2 (by nlinarith only [hKC])
  linarith only [h,hh]

#print axioms gammaAbs_le
end EHReflect.K91Mixed

/- replay source K91MixedKernelBase -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option maxHeartbeats 1000000

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

def kernelOp (U : A) (t : ℝ) (k : ℝ→ℝ) : A :=
  ∫ s in Ioi 0, k s • NormedSpace.exp ℝ (s • (t • (U-1)))

theorem kernelOp_integrable (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t)
    {k : ℝ→ℝ} (hk : IntegrableOn k (Ioi 0)) :
    IntegrableOn (fun s=>k s • NormedSpace.exp ℝ (s • (t • (U-1)))) (Ioi 0) := by
  apply hk.norm.mono' (hk.aestronglyMeasurable.smul ((exp_continuous.comp (continuous_id.smul continuous_const)).aestronglyMeasurable))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change ‖k s • NormedSpace.exp ℝ (s • (t • (U-1)))‖≤‖k s‖
  rw [norm_smul,Real.norm_eq_abs,smul_smul]
  exact mul_le_of_le_one_right (abs_nonneg _) (exp_markov_contraction U hU (s*t) (mul_nonneg hs.le ht))

theorem kernelOp_bound (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t)
    {k : ℝ→ℝ} (hk : IntegrableOn k (Ioi 0)) :
    ‖kernelOp U t k‖≤∫ s in Ioi 0, |k s| := by
  unfold kernelOp
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae (kernelOp_integrable U hU ht hk).norm hk.abs
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_smul,Real.norm_eq_abs,smul_smul]
  exact mul_le_of_le_one_right (abs_nonneg _) (exp_markov_contraction U hU (s*t) (mul_nonneg hs.le ht))


#print axioms kernelOp_bound
end EHReflect.K91Mixed

/- replay source K91MixedKernelDeriv -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option maxHeartbeats 500000
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem kernel_deriv91 (D : A) {k k' : ℝ→ℝ} (hd : ∀ x, HasDerivAt k (k' x) x) (s : ℝ) :
    HasDerivAt (fun x=>k x • NormedSpace.exp ℝ (x • D))
      (k' s • NormedSpace.exp ℝ (s • D)+D*(k s • NormedSpace.exp ℝ (s • D))) s := by
  have h := (hd s).smul (hasDerivAt_exp_smul_const' D s)
  rw [mul_smul_comm,add_comm]
  -- commute scalar multiplication through left multiplication
  exact h

theorem kernel_tendsto91 (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) {k : ℝ→ℝ}
    (hl : Tendsto k atTop (𝓝 0)) :
    Tendsto (fun s=>k s • NormedSpace.exp ℝ (s • (t • (U-1)))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _)
    (g:=fun s=>‖k s‖) ?_ (by simpa using hl.norm)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  rw [norm_smul,smul_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (exp_markov_contraction U hU (s*t) (mul_nonneg hs ht))

#print axioms kernel_deriv91
#print axioms kernel_tendsto91
end EHReflect.K91Mixed

/- replay source K91MixedKernel -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option maxHeartbeats 500000
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem kernelOp_ibp (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t)
    {k k' : ℝ→ℝ} (hk : IntegrableOn k (Ioi 0)) (hk' : IntegrableOn k' (Ioi 0))
    (hd : ∀ x, HasDerivAt k (k' x) x) (hl : Tendsto k atTop (𝓝 0)) :
    (t • (U-1))*kernelOp U t k = -(k 0 • (1:A))-kernelOp U t k' := by
  let D := t • (U-1)
  let S := fun s : ℝ => NormedSpace.exp ℝ (s • D)
  have hI : IntegrableOn (fun s=>k s • S s) (Ioi 0) := kernelOp_integrable U hU ht hk
  have hI' : IntegrableOn (fun s=>k' s • S s) (Ioi 0) := kernelOp_integrable U hU ht hk'
  have hm : IntegrableOn (fun s=>D*(k s • S s)) (Ioi 0) := hI.const_mul _
  have hlim : Tendsto (fun s=>k s • S s) atTop (𝓝 (0:A)) :=
    kernel_tendsto91 U hU ht hl
  have hder : ∀ x ∈ Ici (0:ℝ), HasDerivAt (fun s=>k s • S s)
    (k' x • S x + D*(k x • S x)) x := by intro x hx; exact kernel_deriv91 D hd x
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hder (hI'.add hm) hlim
  rw [integral_add hI' hm,integral_const_mul_of_integrable hI,zero_sub] at h
  have hS0 : S 0=1 := by simp [S,NormedSpace.exp_zero]
  rw [hS0] at h
  have h' : kernelOp U t k' + (t • (U-1))*kernelOp U t k = -(k 0 • (1:A)) := h
  apply eq_sub_iff_add_eq.mpr
  rwa [add_comm]

#print axioms kernelOp_ibp
end EHReflect.K91Mixed

/- replay source K91MixedResolver -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option maxHeartbeats 1000000
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem kernelOp_add91 (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t)
    {k h : ℝ→ℝ} (hk : IntegrableOn k (Ioi 0)) (hh : IntegrableOn h (Ioi 0)) :
    kernelOp U t (k+h)=kernelOp U t k+kernelOp U t h := by
  unfold kernelOp
  simp only [Pi.add_apply,add_smul]
  exact integral_add (kernelOp_integrable U hU ht hk) (kernelOp_integrable U hU ht hh)

theorem kernelOp_smul91 (U : A) (t a : ℝ) (k : ℝ→ℝ) :
    kernelOp U t (a • k)=a • kernelOp U t k := by
  unfold kernelOp
  simp only [Pi.smul_apply,smul_smul,smul_eq_mul]
  simp only [←smul_smul,integral_smul]

theorem kernelOp_neg91 (U : A) (t : ℝ) (k : ℝ→ℝ) : kernelOp U t (-k)= -kernelOp U t k := by
  unfold kernelOp
  simp only [Pi.neg_apply,neg_smul,integral_neg]

theorem kernelOp_sub91 (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t)
    {k h : ℝ→ℝ} (hk : IntegrableOn k (Ioi 0)) (hh : IntegrableOn h (Ioi 0)) :
    kernelOp U t (k-h)=kernelOp U t k-kernelOp U t h := by
  rw [sub_eq_add_neg,kernelOp_add91 U hU ht hk hh.neg,kernelOp_neg91,sub_eq_add_neg]

theorem kernelOp_commute91 (U X : A) (hU : ‖U‖≤1) (hX : Commute X U)
    {t : ℝ} (ht : 0≤t) {k : ℝ→ℝ} (hk : IntegrableOn k (Ioi 0)) :
    Commute X (kernelOp U t k) := by
  unfold Commute SemiconjBy kernelOp
  rw [←integral_const_mul_of_integrable (kernelOp_integrable U hU ht hk),
    ←integral_mul_const_of_integrable (kernelOp_integrable U hU ht hk)]
  apply integral_congr_ae
  filter_upwards with s
  have hD : Commute X (s • (t • (U-1))) :=
    ((hX.sub_right (Commute.one_right X)).smul_right t).smul_right s
  have he := hD.exp_right ℝ
  exact ((he.smul_right (k s)).eq)

def gammaKernel91 (n : ℕ) (s : ℝ) : ℝ := gammaMon n s / n.factorial

theorem gammaKernel_int91 (n : ℕ) : ∫ s in Ioi 0, gammaKernel91 n s=1 := by
  unfold gammaKernel91
  rw [integral_div,gammaMon_integral]
  exact div_self (by positivity)

theorem gammaKernel_integrable91 (n : ℕ) : IntegrableOn (gammaKernel91 n) (Ioi 0) :=
  (gammaMon_integrable n).div_const _

theorem gammaKernel_lim91 (n : ℕ) : Tendsto (gammaKernel91 n) atTop (𝓝 0) := by
  have h : Tendsto (gammaMon n) atTop (𝓝 0) := by
    change Tendsto (fun x : ℝ=>Real.exp (-x)*x^n) atTop (𝓝 0)
    simpa only [mul_comm] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  simpa only [gammaKernel91,zero_div] using h.div_const (n.factorial:ℝ)

theorem gammaKernel_nonneg91 (n : ℕ) {s : ℝ} (hs : 0≤s) : 0≤gammaKernel91 n s := by
  unfold gammaKernel91 gammaMon
  positivity

theorem gammaKernel_deriv_zero91 (s : ℝ) :
    HasDerivAt (gammaKernel91 0) (-gammaKernel91 0 s) s := by
  convert (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s) using 1
  · funext x; simp [gammaKernel91,gammaMon,Function.comp_apply]
  · simp [gammaKernel91,gammaMon]

theorem gammaKernel_deriv_succ91 (n : ℕ) (s : ℝ) :
    HasDerivAt (gammaKernel91 (n+1)) (gammaKernel91 n s-gammaKernel91 (n+1) s) s := by
  have h := (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).mul
    (hasDerivAt_pow (n+1) s)).div_const ((n+1).factorial:ℝ)
  convert h using 1
  simp only [gammaKernel91,gammaMon,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.add_sub_cancel,neg_one_mul]
  have hn : (n.factorial:ℝ)≠0 := by positivity
  rw [pow_succ]
  field_simp
  ring

def R91 (U : A) (t : ℝ) : A := kernelOp U t (gammaKernel91 0)

theorem R91_bound (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) : ‖R91 U t‖≤1 := by
  refine (kernelOp_bound U hU ht (gammaKernel_integrable91 0)).trans ?_
  rw [show (∫ s in Ioi 0, |gammaKernel91 0 s|)=(∫ s in Ioi 0,gammaKernel91 0 s) by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    exact abs_of_nonneg (gammaKernel_nonneg91 0 hs.le),gammaKernel_int91]

theorem R91_inverse_left (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) :
    (1-t • (U-1))*R91 U t=1 := by
  have h := kernelOp_ibp U hU ht (gammaKernel_integrable91 0) (gammaKernel_integrable91 0).neg
    gammaKernel_deriv_zero91 (gammaKernel_lim91 0)
  rw [kernelOp_neg91] at h
  have h0 : gammaKernel91 0 0=1 := by norm_num [gammaKernel91,gammaMon]
  rw [h0,one_smul,sub_neg_eq_add] at h
  unfold R91
  rw [sub_mul,one_mul,h]
  abel

theorem R91_inverse_right (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) :
    R91 U t*(1-t • (U-1))=1 := by
  have h := kernelOp_commute91 U U hU (Commute.refl U) ht (gammaKernel_integrable91 0)
  have h' : Commute (1-t • (U-1)) (R91 U t) :=
    (Commute.one_left _).sub_left ((h.sub_left (Commute.one_left _)).smul_left t)
  rw [←h'.eq,R91_inverse_left U hU ht]

theorem R91_pow_kernel (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) (n : ℕ) :
    kernelOp U t (gammaKernel91 n)=R91 U t^(n+1) := by
  induction n with
  | zero => simp [R91]
  | succ n ih =>
    have hd := kernelOp_ibp U hU ht (gammaKernel_integrable91 (n+1))
      ((gammaKernel_integrable91 n).sub (gammaKernel_integrable91 (n+1)))
      (gammaKernel_deriv_succ91 n) (gammaKernel_lim91 (n+1))
    rw [kernelOp_sub91 U hU ht (gammaKernel_integrable91 n) (gammaKernel_integrable91 (n+1))] at hd
    have h0 : gammaKernel91 (n+1) 0=0 := by simp [gammaKernel91,gammaMon]
    rw [h0,zero_smul,neg_zero,zero_sub,neg_sub] at hd
    have he : (1-t • (U-1))*kernelOp U t (gammaKernel91 (n+1))=kernelOp U t (gammaKernel91 n) := by
      rw [sub_mul,one_mul,hd]
      abel
    calc
      _ = R91 U t*((1-t • (U-1))*kernelOp U t (gammaKernel91 (n+1))) := by
        rw [←mul_assoc,R91_inverse_right U hU ht,one_mul]
      _ = _ := by rw [he,ih,←pow_succ']

#print axioms R91_pow_kernel
end EHReflect.K91Mixed

/- replay source K91GammaAbsBounds -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Finset
set_option maxHeartbeats 0

theorem p1_L1 : IntegrableOn (fun x : ℝ=>Real.exp (-x)*|3-3*x+x^2/2|) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), Real.exp (-x)*|3-3*x+x^2/2|)≤(7/4:ℝ) := by
  have h : (fun x : ℝ=>Real.exp (-x)*(3-3*x+x^2/2)^2) = gammaPoly [9,-18,12,-3,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  exact gammaAbs_le (p:=fun x=>3-3*x+x^2/2) (by fun_prop) (by norm_num)
    (h.symm ▸ gammaPoly_integrable [9,-18,12,-3,1/4]) p1_L2 (by norm_num)

theorem p2_L1 : IntegrableOn (fun x : ℝ=>Real.exp (-x)*|6*x-4*x^2+x^3/2|) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), Real.exp (-x)*|6*x-4*x^2+x^3/2|)≤(7/2:ℝ) := by
  have h : (fun x : ℝ=>Real.exp (-x)*(6*x-4*x^2+x^3/2)^2) = gammaPoly [0,0,36,-48,22,-4,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  exact gammaAbs_le (p:=fun x=>6*x-4*x^2+x^3/2) (by fun_prop) (by norm_num)
    (h.symm ▸ gammaPoly_integrable [0,0,36,-48,22,-4,1/4]) p2_L2 (by norm_num)

theorem dp1_L1 : IntegrableOn (fun x : ℝ=>Real.exp (-x)*|-6+4*x-x^2/2|) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), Real.exp (-x)*|-6+4*x-x^2/2|)≤(4:ℝ) := by
  have h : (fun x : ℝ=>Real.exp (-x)*(-6+4*x-x^2/2)^2) = gammaPoly [36,-48,22,-4,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  exact gammaAbs_le (p:=fun x=>-6+4*x-x^2/2) (by fun_prop) (by norm_num)
    (h.symm ▸ gammaPoly_integrable [36,-48,22,-4,1/4]) dp1_L2 (by norm_num)

theorem d2p2_L1 : IntegrableOn (fun x : ℝ=>Real.exp (-x)*|-20+25*x-7*x^2+x^3/2|) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), Real.exp (-x)*|-20+25*x-7*x^2+x^3/2|)≤(11:ℝ) := by
  have h : (fun x : ℝ=>Real.exp (-x)*(-20+25*x-7*x^2+x^3/2)^2) = gammaPoly [400,-1000,905,-370,74,-7,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  exact gammaAbs_le (p:=fun x=>-20+25*x-7*x^2+x^3/2) (by fun_prop) (by norm_num)
    (h.symm ▸ gammaPoly_integrable [400,-1000,905,-370,74,-7,1/4]) d2p2_L2 (by norm_num)

theorem d2r3_L1 : IntegrableOn (fun x : ℝ=>Real.exp (-x)*|1-2*x+x^2/2|) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), Real.exp (-x)*|1-2*x+x^2/2|)≤(1:ℝ) := by
  have h : (fun x : ℝ=>Real.exp (-x)*(1-2*x+x^2/2)^2) = gammaPoly [1,-4,5,-2,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  exact gammaAbs_le (p:=fun x=>1-2*x+x^2/2) (by fun_prop) (by norm_num)
    (h.symm ▸ gammaPoly_integrable [1,-4,5,-2,1/4]) d2r3_L2 (by norm_num)

#print axioms p1_L1
#print axioms d2r3_L1
end EHReflect.K91Mixed

/- replay source K91MixedFilters -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option maxHeartbeats 1000000
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

def p1Kernel91 (x : ℝ) : ℝ := Real.exp (-x)*(3-3*x+x^2/2)
def p2Kernel91 (x : ℝ) : ℝ := Real.exp (-x)*(6*x-4*x^2+x^3/2)
def dp1Kernel91 (x : ℝ) : ℝ := Real.exp (-x)*(-6+4*x-x^2/2)
def dp2Kernel91 (x : ℝ) : ℝ := Real.exp (-x)*(6-14*x+11*x^2/2-x^3/2)
def d2p2Kernel91 (x : ℝ) : ℝ := Real.exp (-x)*(-20+25*x-7*x^2+x^3/2)
def dr3Kernel91 (x : ℝ) : ℝ := Real.exp (-x)*(x-x^2/2)
def d2r3Kernel91 (x : ℝ) : ℝ := Real.exp (-x)*(1-2*x+x^2/2)

theorem p1Kernel_combine : p1Kernel91 = (3:ℝ) • gammaKernel91 0 - (3:ℝ) • gammaKernel91 1 + gammaKernel91 2 := by
  funext x
  norm_num [p1Kernel91,gammaKernel91,gammaMon,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,Nat.factorial]
  ring

theorem p2Kernel_combine : p2Kernel91 = (6:ℝ) • gammaKernel91 1 - (8:ℝ) • gammaKernel91 2 + (3:ℝ) • gammaKernel91 3 := by
  funext x
  norm_num [p2Kernel91,gammaKernel91,gammaMon,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,Nat.factorial]
  ring

theorem dp1Kernel_combine : dp1Kernel91 = (-6:ℝ) • gammaKernel91 0 + (4:ℝ) • gammaKernel91 1 - gammaKernel91 2 := by
  funext x
  norm_num [dp1Kernel91,gammaKernel91,gammaMon,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,Nat.factorial]
  ring

theorem dp2Kernel_combine : dp2Kernel91 = (6:ℝ) • gammaKernel91 0 - (14:ℝ) • gammaKernel91 1 + (11:ℝ) • gammaKernel91 2 - (3:ℝ) • gammaKernel91 3 := by
  funext x
  norm_num [dp2Kernel91,gammaKernel91,gammaMon,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,Nat.factorial]
  ring

theorem d2p2Kernel_combine : d2p2Kernel91 = (-20:ℝ) • gammaKernel91 0 + (25:ℝ) • gammaKernel91 1 - (14:ℝ) • gammaKernel91 2 + (3:ℝ) • gammaKernel91 3 := by
  funext x
  norm_num [d2p2Kernel91,gammaKernel91,gammaMon,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,Nat.factorial]
  ring

theorem dr3Kernel_combine : dr3Kernel91 = gammaKernel91 1-gammaKernel91 2 := by
  funext x
  norm_num [dr3Kernel91,gammaKernel91,gammaMon,Pi.sub_apply,Nat.factorial]
  ring

theorem d2r3Kernel_combine : d2r3Kernel91 = gammaKernel91 0 - (2:ℝ) • gammaKernel91 1+gammaKernel91 2 := by
  funext x
  norm_num [d2r3Kernel91,gammaKernel91,gammaMon,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,Nat.factorial]
  ring

theorem p1Kernel_int : IntegrableOn p1Kernel91 (Ioi 0) := by
  rw [p1Kernel_combine]
  exact (((gammaKernel_integrable91 0).smul (3:ℝ)).sub ((gammaKernel_integrable91 1).smul (3:ℝ))).add (gammaKernel_integrable91 2)

theorem p2Kernel_int : IntegrableOn p2Kernel91 (Ioi 0) := by
  rw [p2Kernel_combine]
  exact (((gammaKernel_integrable91 1).smul (6:ℝ)).sub ((gammaKernel_integrable91 2).smul (8:ℝ))).add ((gammaKernel_integrable91 3).smul (3:ℝ))

theorem dp1Kernel_int : IntegrableOn dp1Kernel91 (Ioi 0) := by
  rw [dp1Kernel_combine]
  exact (((gammaKernel_integrable91 0).smul (-6)).add ((gammaKernel_integrable91 1).smul (4:ℝ))).sub (gammaKernel_integrable91 2)

theorem dp2Kernel_int : IntegrableOn dp2Kernel91 (Ioi 0) := by
  rw [dp2Kernel_combine]
  exact ((((gammaKernel_integrable91 0).smul (6:ℝ)).sub ((gammaKernel_integrable91 1).smul (14:ℝ))).add ((gammaKernel_integrable91 2).smul (11:ℝ))).sub ((gammaKernel_integrable91 3).smul (3:ℝ))

theorem d2p2Kernel_int : IntegrableOn d2p2Kernel91 (Ioi 0) := by
  rw [d2p2Kernel_combine]
  exact ((((gammaKernel_integrable91 0).smul (-20)).add ((gammaKernel_integrable91 1).smul (25:ℝ))).sub ((gammaKernel_integrable91 2).smul (14:ℝ))).add ((gammaKernel_integrable91 3).smul (3:ℝ))

theorem dr3Kernel_int : IntegrableOn dr3Kernel91 (Ioi 0) := by
  rw [dr3Kernel_combine]
  exact (gammaKernel_integrable91 1).sub (gammaKernel_integrable91 2)

theorem d2r3Kernel_int : IntegrableOn d2r3Kernel91 (Ioi 0) := by
  rw [d2r3Kernel_combine]
  exact ((gammaKernel_integrable91 0).sub ((gammaKernel_integrable91 1).smul (2:ℝ))).add (gammaKernel_integrable91 2)

theorem p1Kernel_lim : Tendsto p1Kernel91 atTop (𝓝 0) := by
  rw [p1Kernel_combine]
  simpa using (((tendsto_const_nhds (x:=(3:ℝ))).smul (gammaKernel_lim91 0)).sub
    ((tendsto_const_nhds (x:=(3:ℝ))).smul (gammaKernel_lim91 1))).add (gammaKernel_lim91 2)

theorem p2Kernel_lim : Tendsto p2Kernel91 atTop (𝓝 0) := by
  rw [p2Kernel_combine]
  simpa using (((tendsto_const_nhds (x:=(6:ℝ))).smul (gammaKernel_lim91 1)).sub
    ((tendsto_const_nhds (x:=(8:ℝ))).smul (gammaKernel_lim91 2))).add
    ((tendsto_const_nhds (x:=(3:ℝ))).smul (gammaKernel_lim91 3))

theorem dp2Kernel_lim : Tendsto dp2Kernel91 atTop (𝓝 0) := by
  rw [dp2Kernel_combine]
  simpa using ((((tendsto_const_nhds (x:=(6:ℝ))).smul (gammaKernel_lim91 0)).sub
    ((tendsto_const_nhds (x:=(14:ℝ))).smul (gammaKernel_lim91 1))).add
    ((tendsto_const_nhds (x:=(11:ℝ))).smul (gammaKernel_lim91 2))).sub
    ((tendsto_const_nhds (x:=(3:ℝ))).smul (gammaKernel_lim91 3))

theorem dr3Kernel_lim : Tendsto dr3Kernel91 atTop (𝓝 0) := by
  rw [dr3Kernel_combine]
  simpa using (gammaKernel_lim91 1).sub (gammaKernel_lim91 2)

theorem p1Kernel_deriv (s : ℝ) : HasDerivAt p1Kernel91 (dp1Kernel91 s) s := by
  unfold p1Kernel91 dp1Kernel91
  convert (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).mul
    ((hasDerivAt_const s (3:ℝ)).sub ((hasDerivAt_id s).const_mul 3) |>.add
    (((hasDerivAt_pow 2 s)).div_const 2))) using 1 <;> simp [Function.comp_apply] <;> ring

theorem p2Kernel_deriv (s : ℝ) : HasDerivAt p2Kernel91 (dp2Kernel91 s) s := by
  unfold p2Kernel91 dp2Kernel91
  convert (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).mul
    (((hasDerivAt_id s).const_mul 6).sub ((hasDerivAt_pow 2 s).const_mul 4) |>.add
    (((hasDerivAt_pow 3 s)).div_const 2))) using 1 <;> simp [Function.comp_apply] <;> ring

theorem dp2Kernel_deriv (s : ℝ) : HasDerivAt dp2Kernel91 (d2p2Kernel91 s) s := by
  unfold dp2Kernel91 d2p2Kernel91
  convert (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).mul
    ((((hasDerivAt_const s (6:ℝ)).sub ((hasDerivAt_id s).const_mul 14)).add
    (((hasDerivAt_pow 2 s).const_mul 11).div_const 2)).sub
    (((hasDerivAt_pow 3 s)).div_const 2))) using 1 <;> simp [Function.comp_apply] <;> ring

theorem dr3Kernel_deriv (s : ℝ) : HasDerivAt dr3Kernel91 (d2r3Kernel91 s) s := by
  unfold dr3Kernel91 d2r3Kernel91
  convert (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).mul
    ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2))) using 1 <;> simp [Function.comp_apply] <;> ring

def P1 (U : A) (t : ℝ) : A := (3:ℝ) • R91 U t - (3:ℝ) • R91 U t^2 + R91 U t^3
def P2 (U : A) (t : ℝ) : A := (6:ℝ) • R91 U t^2 - (8:ℝ) • R91 U t^3 + (3:ℝ) • R91 U t^4

theorem P1_kernel (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) :
    P1 U t = kernelOp U t p1Kernel91 := by
  rw [p1Kernel_combine,kernelOp_add91 U hU ht
    (((gammaKernel_integrable91 0).smul (3:ℝ)).sub ((gammaKernel_integrable91 1).smul (3:ℝ)))
    (gammaKernel_integrable91 2),kernelOp_sub91 U hU ht ((gammaKernel_integrable91 0).smul (3:ℝ)) ((gammaKernel_integrable91 1).smul (3:ℝ)),
    kernelOp_smul91,kernelOp_smul91,R91_pow_kernel U hU ht,R91_pow_kernel U hU ht,R91_pow_kernel U hU ht]
  unfold P1
  simp only [Nat.zero_add,Nat.reduceAdd,pow_one]

theorem P2_kernel (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) :
    P2 U t = kernelOp U t p2Kernel91 := by
  rw [p2Kernel_combine,kernelOp_add91 U hU ht
    (((gammaKernel_integrable91 1).smul (6:ℝ)).sub ((gammaKernel_integrable91 2).smul (8:ℝ)))
    ((gammaKernel_integrable91 3).smul (3:ℝ)),kernelOp_sub91 U hU ht ((gammaKernel_integrable91 1).smul (6:ℝ)) ((gammaKernel_integrable91 2).smul (8:ℝ)),
    kernelOp_smul91,kernelOp_smul91,kernelOp_smul91,R91_pow_kernel U hU ht,R91_pow_kernel U hU ht,R91_pow_kernel U hU ht]
  unfold P2
  rfl

#print axioms P1_kernel
#print axioms P2_kernel
end EHReflect.K91Mixed

/- replay source K91GammaDr3 -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 1000000

theorem gammaKernel2_deriv (s : ℝ) : HasDerivAt (gammaKernel91 2) (dr3Kernel91 s) s := by
  rw [dr3Kernel_combine]
  exact gammaKernel_deriv_succ91 1 s

theorem dr3_total : ∫ s in Ioi (0:ℝ), dr3Kernel91 s=0 := by
  rw [dr3Kernel_combine]
  simp only [Pi.sub_apply,integral_sub (gammaKernel_integrable91 1) (gammaKernel_integrable91 2),gammaKernel_int91,sub_self]

theorem dr3_head : ∫ s in Ioc (0:ℝ) 2, dr3Kernel91 s = 2*Real.exp (-2) := by
  rw [←intervalIntegral.integral_of_le (show (0:ℝ)≤2 by norm_num)]
  have hi : IntervalIntegrable dr3Kernel91 volume 0 2 := by
    apply Continuous.intervalIntegrable
    unfold dr3Kernel91
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx=>gammaKernel2_deriv x) hi]
  norm_num [gammaKernel91,gammaMon,Nat.factorial]
  ring

theorem dr3_abs_integral : ∫ s in Ioi (0:ℝ), |dr3Kernel91 s|=4*Real.exp (-2) := by
  have hs : Ioc (0:ℝ) 2 ∪ Ioi 2=Ioi 0 := Ioc_union_Ioi_eq_Ioi (by norm_num)
  have hd : Disjoint (Ioc (0:ℝ) 2) (Ioi 2) := Ioc_disjoint_Ioi le_rfl
  have hi1 : IntegrableOn dr3Kernel91 (Ioc 0 2) := dr3Kernel_int.mono_set (by intro x hx; exact hx.1)
  have hi2 : IntegrableOn dr3Kernel91 (Ioi 2) := dr3Kernel_int.mono_set (by intro x hx; exact (show (0:ℝ)<2 by norm_num).trans hx)
  have he : ∫ s in Ioi (0:ℝ), dr3Kernel91 s =
      (∫ s in Ioc (0:ℝ) 2, dr3Kernel91 s)+(∫ s in Ioi (2:ℝ), dr3Kernel91 s) := by
    rw [←hs,setIntegral_union hd measurableSet_Ioi hi1 hi2]
  rw [dr3_total,dr3_head] at he
  rw [←hs,setIntegral_union hd measurableSet_Ioi hi1.abs hi2.abs]
  have hpos : (∫ s in Ioc (0:ℝ) 2, |dr3Kernel91 s|)=∫ s in Ioc (0:ℝ) 2, dr3Kernel91 s := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    apply abs_of_nonneg
    unfold dr3Kernel91
    apply mul_nonneg (Real.exp_nonneg _)
    nlinarith only [mul_nonneg hs.1.le (sub_nonneg.mpr hs.2)]
  have hneg : (∫ s in Ioi (2:ℝ), |dr3Kernel91 s|)= -(∫ s in Ioi (2:ℝ), dr3Kernel91 s) := by
    rw [←integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    apply abs_of_nonpos
    unfold dr3Kernel91
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
    nlinarith only [mul_nonneg (show 0≤s by have : (2:ℝ)<s := hs; linarith) (show 0≤s-2 by have : (2:ℝ)<s := hs; linarith)]
  rw [hpos,hneg,dr3_head]
  linarith

theorem dr3_abs_bound : ∫ s in Ioi (0:ℝ), |dr3Kernel91 s|≤11/20 := by
  rw [dr3_abs_integral,Real.exp_neg,show (2:ℝ)=1+1 by norm_num,Real.exp_add]
  have hE : (80/11:ℝ)<Real.exp 1*Real.exp 1 := by nlinarith only [Real.exp_one_gt_d9,sq_nonneg (Real.exp 1-2.7182818283),Real.exp_pos 1]
  have he : 0<Real.exp 1*Real.exp 1 := by positivity
  rw [←div_eq_mul_inv]
  exact (div_le_iff₀ he).2 (by linarith)

#print axioms dr3_abs_bound
end EHReflect.K91Mixed

/- replay source K91MixedTelescope -/
noncomputable section
namespace EHReflect.K91Mixed
open Filter Finset
open scoped Topology
set_option maxHeartbeats 0

variable {E : Type*} [NormedAddCommGroup E]

theorem dyadic_large {v : ℕ→E} {L : ℕ} {A C δ : ℝ} (hδ : 0≤δ) (hA : 0≤A)
    (h : ∀ j<L, ‖v j-v (j+1)‖≤A*δ) (he : ‖v L‖≤C*δ) :
    ‖v 0‖ ≤ ((L:ℝ)*A+C)*δ := by
  have aux : ∀ k≤L, ‖v (L-k)‖≤((k:ℝ)*A+C)*δ := by
    intro k
    induction k with
    | zero =>
      intro hk
      simpa using he
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have heq : L-(k+1)+1=L-k := by omega
      have h2 := h (L-(k+1)) (by omega)
      rw [heq] at h2
      have hnorm : ‖v (L-(k+1))‖≤‖v (L-(k+1))-v (L-k)‖+‖v (L-k)‖ := by
        simpa using (norm_add_le (v (L-(k+1))-v (L-k)) (v (L-k)))
      refine hnorm.trans ((add_le_add h2 h1).trans_eq ?_)
      push_cast
      ring
  simpa using aux L le_rfl

theorem dyadic_small {v : ℕ→E} {w : E} {A δ : ℝ} (hδ : 0≤δ) (hA : 0≤A)
    (h : ∀ j, ‖v (j+1)-v j‖≤A*δ/(8:ℝ)^(j+1))
    (ht : Tendsto v atTop (𝓝 w)) :
    ‖w-v 0‖≤ A*δ/7 := by
  have hbd (n : ℕ) : ‖v n-v 0‖≤A*δ/7*(1-1/(8:ℝ)^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hnorm : ‖v (n+1)-v 0‖≤‖v (n+1)-v n‖+‖v n-v 0‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (v (n+1)-v n) (v n-v 0)
      refine hnorm.trans ((add_le_add (h n) ih).trans_eq ?_)
      rw [pow_succ]
      field_simp
      ring
  have ht' : Tendsto (fun j=>‖v j-v 0‖) atTop (𝓝 ‖w-v 0‖) := (ht.sub tendsto_const_nhds).norm
  apply le_of_tendsto ht'
  filter_upwards [] with n
  refine (hbd n).trans ?_
  have hp : 0≤1/(8:ℝ)^n := by positivity
  exact mul_le_of_le_one_right (by positivity) (by linarith)

theorem mixed3_telescope {v u : ℕ→E} {w : E} {δ : ℝ} (hδ : 0≤δ) (L : ℕ)
    (hjoin : u 0=v 0)
    (hlarge : ∀ j<L, ‖v j-v (j+1)‖≤(1617/4:ℝ)*δ)
    (hend : ‖v L‖≤343*δ)
    (hsmall : ∀ j, ‖u (j+1)-u j‖≤(1323/2:ℝ)*δ/(8:ℝ)^(j+1))
    (hlim : Tendsto u atTop (𝓝 w)) :
    ‖w‖≤512*((L:ℝ)+1)*δ := by
  have h1 := dyadic_large hδ (by norm_num : (0:ℝ)≤1617/4) hlarge hend
  have h2 := dyadic_small hδ (by norm_num : (0:ℝ)≤1323/2) hsmall hlim
  rw [hjoin] at h2
  have hnorm : ‖w‖≤‖w-v 0‖+‖v 0‖ := by simpa using norm_add_le (w-v 0) (v 0)
  refine hnorm.trans ((add_le_add h2 h1).trans ?_)
  have hn : 0≤(L:ℝ) := Nat.cast_nonneg _
  nlinarith only [hδ,mul_nonneg hn hδ]

theorem mixed21_telescope {v u : ℕ→E} {w : E} {δ : ℝ} (hδ : 0≤δ) (L : ℕ)
    (hjoin : u 0=v 0)
    (hlarge : ∀ j<L, ‖v j-v (j+1)‖≤(523/4:ℝ)*δ)
    (hend : ‖v L‖≤119*δ)
    (hsmall : ∀ j, ‖u (j+1)-u j‖≤756*δ/(8:ℝ)^(j+1))
    (hlim : Tendsto u atTop (𝓝 w)) :
    ‖w‖≤256*((L:ℝ)+1)*δ := by
  have h1 := dyadic_large hδ (by norm_num : (0:ℝ)≤523/4) hlarge hend
  have h2 := dyadic_small hδ (by norm_num : (0:ℝ)≤756) hsmall hlim
  rw [hjoin] at h2
  have hnorm : ‖w‖≤‖w-v 0‖+‖v 0‖ := by simpa using norm_add_le (w-v 0) (v 0)
  refine hnorm.trans ((add_le_add h2 h1).trans ?_)
  have hn : 0≤(L:ℝ) := Nat.cast_nonneg _
  nlinarith only [hδ,mul_nonneg hn hδ]

#print axioms mixed3_telescope
#print axioms mixed21_telescope
end EHReflect.K91Mixed

/- replay source K91MixedAggregate -/

/- source K91MarkCommutePoint -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter
open scoped ENNReal
set_option maxHeartbeats 300000

theorem markU_commute_point91 {f : State→ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ st, |f st| ≤ M) (st : State) (i j : Fin 3) (hij : i < j)
    (hj : idx91 st.2 j < st.1.length) (hb : inBox st.1) :
    markU91 i (markU91 j f) st=markU91 j (markU91 i f) st := by
  let a := markerVal91 i st
  let b := markerVal91 j st
  let F := fun x y : ℝ=>f (splitState91 j y (splitState91 i x st))
  let g := fun x : ℝ=>f (splitState91 i x st)
  let h := fun y : ℝ=>f (splitState91 j y st)
  have ha : a∈Icc (0:ℝ) 1 := markerVal_box91 i st hb
  have hb' : b∈Icc (0:ℝ) 1 := markerVal_box91 j st hb
  have hi : idx91 st.2 i < st.1.length := (idx_order91 st.2 i j hij).trans hj
  have hmeas : Measurable (Function.uncurry F) := by
    apply hf.comp
    change Measurable (fun p : ℝ×ℝ=> (fork (idx91 (bump91 st.2 i) j) p.2 (fork (idx91 st.2 i) p.1 st.1),bump91 (bump91 st.2 i) j))
    exact (fork_meas _ measurable_snd (fork_meas _ measurable_fst measurable_const)).prodMk measurable_const
  have hF : Integrable (Function.uncurry F) ((boxMeasure a).prod (boxMeasure b)) :=
    rect_int hmeas (fun x hx y hy=>hM _)
  have hg : IntervalIntegrable g volume 0 a := markBranch_integrable91 i st hf hM ha.1
  have hh : IntervalIntegrable h volume 0 b := markBranch_integrable91 j st hf hM hb'.1
  have hswap := rect_swap ha.1 hb'.1 hF
  unfold boxMeasure at hF
  have hF1 : IntervalIntegrable (fun x=>∫ y in (0:ℝ)..b,F x y) volume 0 a := by
    simp_rw [←int_Icc hb'.1]
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha.1]
    exact hF.integral_prod_left
  have hF2 : IntervalIntegrable (fun y=>∫ x in (0:ℝ)..a,F x y) volume 0 b := by
    simp_rw [←int_Icc ha.1]
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb'.1]
    exact hF.integral_prod_right
  have hL : ∀ x, markU91 j f (splitState91 i x st)=(1-b)*g x+(∫ y in (0:ℝ)..b,F x y) := by
    intro x
    unfold markU91 markBranch91
    rw [markerVal_split_high91 st i j hij x hj]
  have hR : ∀ y, markU91 i f (splitState91 j y st)=(1-a)*h y+(∫ x in (0:ℝ)..a,F x y) := by
    intro y
    unfold markU91 markBranch91
    rw [markerVal_split_low91 st i j hij y hj]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [F]
    rw [splitState_commute91 st i j hij x y hj]
  unfold markU91 markBranch91
  -- do not simplify inner applications by recursive unfolding; use exact congruence.
  change (1-a)*markU91 j f st+(∫ x in (0:ℝ)..a,markU91 j f (splitState91 i x st)) =
      (1-b)*markU91 i f st+(∫ y in (0:ℝ)..b,markU91 i f (splitState91 j y st))
  rw [intervalIntegral.integral_congr (fun x _=>hL x),intervalIntegral.integral_congr (fun y _=>hR y)]
  change (1-a)*((1-b)*f st+(∫ y in (0:ℝ)..b,h y)) +
    (∫ x in (0:ℝ)..a,(1-b)*g x+(∫ y in (0:ℝ)..b,F x y)) =
    (1-b)*((1-a)*f st+(∫ x in (0:ℝ)..a,g x)) +
    (∫ y in (0:ℝ)..b,(1-a)*h y+(∫ x in (0:ℝ)..a,F x y))
  rw [intervalIntegral.integral_add (hg.const_mul _) hF1,
    intervalIntegral.integral_add (hh.const_mul _) hF2,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hswap]
  ring


#print axioms markU_commute_point91
end EHReflect.K91Mixed

/- source K91MarkCommute -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter
open scoped ENNReal
set_option maxHeartbeats 200000
theorem markUCLM_commute91 (b : ℕ) (i j : Fin 3) (hi : i.val ≤ b) (hj : j.val ≤ b) (hij : i < j) :
    Commute (markUCLM91 b i hi) (markUCLM91 b j hj) := by
  unfold Commute SemiconjBy
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  change markULp91 i hi (markULp91 j hj f) =ᵐ[markMeasure91 b] markULp91 j hj (markULp91 i hi f)
  have hleft := (markULp_coe91 i hi (markULp91 j hj f)).trans
    (markU_congr_ae91 i hi (markULp_mem91 j hj f).coeFn_toLp)
  have hright := (markULp_coe91 j hj (markULp91 i hi f)).trans
    (markU_congr_ae91 j hj (markULp_mem91 i hi f).coeFn_toLp)
  filter_upwards [hleft,hright,markMeasure_good91 b] with st h1 h2 hgood
  rw [h1,h2]
  exact markU_commute_point91 (lpRep_meas91 f) (lpRep_point91 f) st i j hij
    (by rw [hgood.1]; exact Nat.lt_succ_of_le (idx_le_rank91 b st.2 j hj)) hgood.2

#print axioms markUCLM_commute91
end EHReflect.K91Mixed

/- source K91MarkLift -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Moments
set_option maxHeartbeats 1000000

def liftParts91 (f : Parts→ℝ) : State→ℝ := fun st=>f st.1

theorem markD_lift91 (i : Fin 3) (f : Parts→ℝ) (st : State) :
    markD91 i (liftParts91 f) st = defect (idx91 st.2 i) f st.1 := rfl

theorem markD_lift0_91 (f : Parts→ℝ) : markD91 0 (liftParts91 f)=liftParts91 (error f) := by
  funext st
  rw [markD_lift91]
  rfl

theorem markD_same2_91 (i : Fin 3) (f : Parts→ℝ) (st : State) :
    markD91 i (markD91 i (liftParts91 f)) st=defect (idx91 st.2 i) (defect (idx91 st.2 i) f) st.1 := by
  unfold markD91 markBranch91 defect mark branch markerVal91 splitState91 liftParts91
  simp only [idx_bump_self91]

theorem markD_same3_91 (i : Fin 3) (f : Parts→ℝ) (st : State) :
    markD91 i (markD91 i (markD91 i (liftParts91 f))) st=
      defect (idx91 st.2 i) (defect (idx91 st.2 i) (defect (idx91 st.2 i) f)) st.1 := by
  unfold markD91 markBranch91 defect mark branch markerVal91 splitState91 liftParts91
  simp only [idx_bump_self91]

theorem markD_mixed21_91 (f : Parts→ℝ) (i : Fin 3) (st : State) :
    markD91 i (markD91 0 (markD91 0 (liftParts91 f))) st=
      defect (idx91 st.2 i) (error (error f)) st.1 := by
  rw [markD_lift0_91,markD_lift0_91,markD_lift91]

theorem markD_01_91 (f : Parts→ℝ) (st : State) (hc : st.2.1=0) :
    markD91 1 (markD91 0 (liftParts91 f)) st=side (error f) st.1 := by
  rw [markD_lift0_91,markD_lift91]
  have hidx : idx91 st.2 1=1 := by simp [idx91,hc]
  rw [hidx]
  rfl

theorem markD_mixed111_91 (f : Parts→ℝ) (i : Fin 3) (hi : i.val≠0) (st : State) (hc : st.2.1=0) :
    markD91 i (markD91 1 (markD91 0 (liftParts91 f))) st=
      defect (idx91 st.2 i) (side (error f)) st.1 := by
  have hc' : ∀ x, (splitState91 i x st).2.1=0 := by
    intro x
    simp [splitState91,bump91,hi,hc]
    split_ifs <;> simp [hc]
  change (∫ x in (0:ℝ)..markerVal91 i st, markD91 1 (markD91 0 (liftParts91 f)) (splitState91 i x st)) -
    markerVal91 i st * markD91 1 (markD91 0 (liftParts91 f)) st = _
  rw [markD_01_91 f _ hc]
  unfold defect branch mark
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  exact markD_01_91 f _ (hc' x)

#print axioms markD_same3_91
#print axioms markD_mixed21_91
#print axioms markD_mixed111_91
end EHReflect.K91Mixed

/- source K91PureShift -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Moments Moments.Cuts
set_option maxHeartbeats 1000000

theorem pull_error91 {e : Parts→ℝ} (hs : TailSym e) (i : ℕ) (t : Parts) (hi : i < t.length) :
    error e (bring i t) = defect i (fun l=>e (bring i l)) t := by
  have h := branch_seated (i:=i) (j:=i) hs hi hi false
  simp only [seat,Nat.lt_irrefl,if_false,Bool.false_eq_true,and_false,or_false,relocate,if_true] at h
  unfold error defect mark
  rw [h]
  simp [bring]

theorem pure2_shift91 {f : Parts→ℝ} (hs : SymmetricTest f) (i : ℕ) (t : Parts) (hi : i < t.length) :
    error (error f) (bring i t)=defect i (defect i f) t := by
  rw [pull_error91 (error_tail hs) i t hi]
  change (∫ x in (0:ℝ)..t.getD i 0,error f (bring i (fork i x t))) -
    t.getD i 0 * error f (bring i t) =
    (∫ x in (0:ℝ)..t.getD i 0,defect i f (fork i x t)) - t.getD i 0 * defect i f t
  rw [bring_error hs hi]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  exact bring_error hs (by rw [fork_length hi]; omega)

theorem pure3_shift91 {f : Parts→ℝ} (hs : SymmetricTest f) (i : ℕ) (t : Parts) (hi : i < t.length) :
    error (error (error f)) (bring i t)=defect i (defect i (defect i f)) t := by
  rw [pull_error91 (error_tail_tail91 (error_tail hs)) i t hi]
  change (∫ x in (0:ℝ)..t.getD i 0,error (error f) (bring i (fork i x t))) -
    t.getD i 0 * error (error f) (bring i t) =
    (∫ x in (0:ℝ)..t.getD i 0,defect i (defect i f) (fork i x t)) - t.getD i 0 * defect i (defect i f) t
  rw [pure2_shift91 hs i t hi]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  exact pure2_shift91 hs i _ (by rw [fork_length hi]; omega)

theorem pure3_shift_ae91 {f : Parts→ℝ} (hs : SymmetricTest f) {δ : ℝ}
    (h : Almost (fun t=> |error (error (error f)) t| ≤ δ))
    (k i : ℕ) (hi : i ≤ k) :
    ∀ᵐ t ∂simplex k 1, |defect i (defect i (defect i f)) t| ≤ δ := by
  filter_upwards [ae_bring hi zero_le_one le_rfl (h k),simplex_ae k 1] with t h1 h2
  rw [←pure3_shift91 hs i t (by omega)]
  exact h1

#print axioms pure3_shift_ae91
end EHReflect.K91Mixed

/- source K91MarkLpLift -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Moments
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem liftParts_meas91 {f : Parts→ℝ} (hf : Measurable f) : Measurable (liftParts91 f) :=
  hf.comp measurable_fst

theorem lpLift_mem91 (b : ℕ) {f : Parts→ℝ} (hf : Measurable f) {M : ℝ}
    (hM : Almost (fun t=> |f t| ≤ M)) : MemLp (liftParts91 f) ∞ (markMeasure91 b) :=
  memLp_top_of_bound (liftParts_meas91 hf).aestronglyMeasurable M
    ((markMeasure_ae_iff91 (P:=fun st=>‖liftParts91 f st‖ ≤ M)).mpr
      (fun c=>by simpa only [Real.norm_eq_abs,liftParts91] using hM (rank91 b c)))

def lpLift91 (b : ℕ) {f : Parts→ℝ} (hf : Measurable f) {M : ℝ} (hM : Almost (fun t=> |f t| ≤ M)) : MarkLp b :=
  (lpLift_mem91 b hf hM).toLp (liftParts91 f)

theorem lpLift_coe91 (b : ℕ) {f : Parts→ℝ} (hf : Measurable f) {M : ℝ} (hM : Almost (fun t=> |f t| ≤ M)) :
    lpLift91 b hf hM =ᵐ[markMeasure91 b] liftParts91 f := (lpLift_mem91 b hf hM).coeFn_toLp

theorem lpLift_norm91 (b : ℕ) {f : Parts→ℝ} (hf : Measurable f) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : Almost (fun t=> |f t| ≤ M)) : ‖lpLift91 b hf hM‖ ≤ M := by
  apply lpInf_norm_of_ae_bound91 _ hM0
  filter_upwards [lpLift_coe91 b hf hM,(markMeasure_ae_iff91 (P:=fun st=> |liftParts91 f st| ≤ M)).mpr
    (fun c=>hM (rank91 b c))] with st h1 h2
  simpa only [h1] using h2

def markDCLM91 (b : ℕ) (i : Fin 3) (hi : i.val ≤ b) : MarkLp b →L[ℝ] MarkLp b :=
  markUCLM91 b i hi-1

theorem markD_congr_ae91 {b : ℕ} (i : Fin 3) (hi : i.val ≤ b) {f g : State→ℝ}
    (h : f=ᵐ[markMeasure91 b] g) : markD91 i f=ᵐ[markMeasure91 b] markD91 i g := by
  rw [←markU_sub_id91,←markU_sub_id91]
  exact (markU_congr_ae91 i hi h).sub h

theorem markDCLM_coe91 (b : ℕ) (i : Fin 3) (hi : i.val ≤ b) (f : MarkLp b) :
    markDCLM91 b i hi f =ᵐ[markMeasure91 b] markD91 i f := by
  change markULp91 i hi f-f =ᵐ[markMeasure91 b] _
  rw [←markU_sub_id91]
  exact (Lp.coeFn_sub _ _).trans ((markULp_coe91 i hi f).sub (EventuallyEq.rfl))

theorem markDCLM_coe3_91 (b : ℕ) (i : Fin 3) (hi : i.val ≤ b) (f : MarkLp b) :
    ((markDCLM91 b i hi)^3) f =ᵐ[markMeasure91 b] markD91 i (markD91 i (markD91 i f)) := by
  let D := markDCLM91 b i hi
  change (D^3) f=ᵐ[markMeasure91 b] _
  rw [show D^3=D*D*D by noncomm_ring]
  change D (D (D f)) =ᵐ[markMeasure91 b] _
  exact (markDCLM_coe91 b i hi (D (D f))).trans
    (markD_congr_ae91 i hi ((markDCLM_coe91 b i hi (D f)).trans
      (markD_congr_ae91 i hi (markDCLM_coe91 b i hi f))))

theorem lpLift_pure3_bound91 (b : ℕ) (i : Fin 3) (hi : i.val ≤ b)
    {f : Parts→ℝ} (hf : Measurable f) (hs : SymmetricTest f) {M δ : ℝ}
    (hM : Almost (fun t=> |f t| ≤ M)) (hδ : 0 ≤ δ)
    (hpure : Almost (fun t=> |error (error (error f)) t| ≤ δ)) :
    ‖((markDCLM91 b i hi)^3) (lpLift91 b hf hM)‖ ≤ δ := by
  apply lpInf_norm_of_ae_bound91 _ hδ
  have hc := (markDCLM_coe3_91 b i hi (lpLift91 b hf hM)).trans
    (markD_congr_ae91 i hi (markD_congr_ae91 i hi (markD_congr_ae91 i hi (lpLift_coe91 b hf hM))))
  have ha : ∀ᵐ st ∂markMeasure91 b, |markD91 i (markD91 i (markD91 i (liftParts91 f))) st| ≤ δ := by
    apply markMeasure_ae_iff91.mpr
    intro c
    filter_upwards [pure3_shift_ae91 hs hpure (rank91 b c) (idx91 c i) (idx_le_rank91 b c i hi)] with t ht
    rw [markD_same3_91]
    exact ht
  filter_upwards [hc,ha] with st h1 h2
  simpa only [h1] using h2

#print axioms lpLift_pure3_bound91
end EHReflect.K91Mixed

/- source K91MarkTail -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Moments
open scoped ENNReal
set_option maxHeartbeats 1000000

def GoodMark91 (b : ℕ) (st : State) : Prop := st.1.length=rank91 b st.2+1 ∧ inBox st.1

theorem goodMark_fork91 {b : ℕ} (st : State) (i : Fin 3) (hi : i.val ≤ b) (h : GoodMark91 b st) {x : ℝ}
    (hx : x∈Icc (0:ℝ) (markerVal91 i st)) : GoodMark91 b (splitState91 i x st) := by
  have hle : idx91 st.2 i < st.1.length := by rw [h.1]; exact Nat.lt_succ_of_le (idx_le_rank91 b st.2 i hi)
  have hb := fork_box hle h.2 hx
  unfold GoodMark91 splitState91
  simp only [rank_bump91]
  exact ⟨by rw [hb.1,h.1],hb.2⟩

def iterU91 (i : Fin 3) : ℕ→(State→ℝ)→(State→ℝ)
  | 0,f => f
  | n+1,f => markU91 i (iterU91 i n f)

def rankFlag91 (b T : ℕ) (st : State) : ℝ := if T ≤ rank91 b st.2 then 1 else 0

theorem iterU_meas91 (i : Fin 3) (n : ℕ) {f : State→ℝ} (hf : Measurable f) :
    Measurable (iterU91 i n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact markU_meas91 i ih

theorem rankFlag_meas91 (b T : ℕ) : Measurable (rankFlag91 b T) := by
  apply measurable_from_prod_countable
  intro c
  change Measurable (fun _ : Parts => if T ≤ rank91 b c then (1:ℝ) else 0)
  exact measurable_const

theorem iterU_prob91 {b T : ℕ} (i : Fin 3) (hi : i.val ≤ b) (n : ℕ) (st : State) (h : GoodMark91 b st) :
    0 ≤ iterU91 i n (rankFlag91 b T) st ∧ iterU91 i n (rankFlag91 b T) st ≤ 1 := by
  induction n generalizing st with
  | zero =>
    simp only [iterU91,rankFlag91]
    split <;> norm_num
  | succ n ih =>
    have hy := markerVal_box91 i st h.2
    have h0 := ih st h
    have hbranch : ∀ x∈Icc (0:ℝ) (markerVal91 i st), |iterU91 i n (rankFlag91 b T) (splitState91 i x st)| ≤ 1 := by
      intro x hx
      have h := ih _ (goodMark_fork91 st i hi h hx)
      rw [abs_of_nonneg h.1]
      exact h.2
    have hb : |markBranch91 i (iterU91 i n (rankFlag91 b T)) st| ≤ markerVal91 i st := by
      unfold markBranch91
      simpa only [sub_zero,one_mul] using interval_bound hy.1 hbranch
    have hnonneg : 0 ≤ markBranch91 i (iterU91 i n (rankFlag91 b T)) st := by
      unfold markBranch91
      apply intervalIntegral.integral_nonneg hy.1
      intro x hx
      exact (ih _ (goodMark_fork91 st i hi h hx)).1
    simp only [iterU91,markU91]
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) h0.1) hnonneg
    · have h := mul_le_mul_of_nonneg_left h0.2 (sub_nonneg.mpr hy.2)
      have hbb := (abs_le.mp hb).2
      linarith only [h,hbb]

theorem iterU_tail91 {b T : ℕ} (i : Fin 3) (hi : i.val ≤ b) (n : ℕ) (st : State) (h : GoodMark91 b st)
    (hgap : rank91 b st.2 < T) :
    iterU91 i n (rankFlag91 b T) st ≤ (n:ℝ)*markerVal91 i st/(2:ℝ)^(T-rank91 b st.2-1) := by
  induction n generalizing st with
  | zero => simp [iterU91,rankFlag91,not_le.mpr hgap]
  | succ n ih =>
    let y := markerVal91 i st
    let r := rank91 b st.2
    have hy : y∈Icc (0:ℝ) 1 := markerVal_box91 i st h.2
    have h0 := ih st h hgap
    have hnonneg : 0 ≤ iterU91 i n (rankFlag91 b T) st := (iterU_prob91 (T:=T) i hi n st h).1
    have hmul := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hy.2)
    have hself : ∀ x, markerVal91 i (splitState91 i x st)=x := by
      intro x
      exact markerVal_split_self91 st i x (by rw [h.1]; exact Nat.lt_succ_of_le (idx_le_rank91 b st.2 i hi))
    have hB : IntervalIntegrable (fun x=>iterU91 i n (rankFlag91 b T) (splitState91 i x st)) volume 0 y := by
      apply interval_bd (C:=1) _ _ hy.1
      · exact (iterU_meas91 i n (rankFlag_meas91 b T)).comp
          ((fork_meas (idx91 st.2 i) measurable_id measurable_const).prodMk measurable_const)
      · intro x hx
        have hp := iterU_prob91 (T:=T) i hi n _ (goodMark_fork91 st i hi h hx)
        rw [abs_of_nonneg hp.1]
        exact hp.2
    simp only [iterU91,markU91,markBranch91,Nat.cast_succ]
    by_cases hone : T=r+1
    · have hpow : T-r-1=0 := by omega
      have h1 : ∀ x∈Icc (0:ℝ) y, iterU91 i n (rankFlag91 b T) (splitState91 i x st) ≤ 1 := by
        intro x hx
        exact (iterU_prob91 (T:=T) i hi n _ (goodMark_fork91 st i hi h hx)).2
      have hb := intervalIntegral.integral_mono_on hy.1 hB (intervalIntegral.intervalIntegrable_const 1) h1
      rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at hb
      change _ ≤ ((n:ℝ)+1)*y/(2:ℝ)^(T-r-1)
      change (1-y)*iterU91 i n (rankFlag91 b T) st ≤ (1-y)*((n:ℝ)*y/(2:ℝ)^(T-r-1)) at hmul
      rw [hpow,pow_zero,div_one] at hmul ⊢
      exact (add_le_add hmul hb).trans (by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg y)])
    · have hgap' : r+1 < T := by omega
      let d := T-r-2
      have he : T-r-1=d+1 := by dsimp [d]; omega
      have h1 : ∀ x∈Icc (0:ℝ) y, iterU91 i n (rankFlag91 b T) (splitState91 i x st) ≤ (n:ℝ)*x/(2:ℝ)^d := by
        intro x hx
        have hh := ih _ (goodMark_fork91 st i hi h hx) (by simpa only [splitState91,rank_bump91,r] using hgap')
        rw [hself] at hh
        simpa only [splitState91,rank_bump91,show T-(rank91 b st.2+1)-1=d by dsimp [d,r]; omega] using hh
      have hb := intervalIntegral.integral_mono_on hy.1 hB (Continuous.intervalIntegrable (by fun_prop) _ _) h1
      have heq : (∫ x in (0:ℝ)..y,(n:ℝ)*x/(2:ℝ)^d)= (n:ℝ)*y^2/(2:ℝ)^(d+1) := by
        rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_id]
        rw [pow_succ]
        field_simp [show (2:ℝ)^d ≠ 0 by positivity]
        <;> ring
        <;> simp
      rw [heq] at hb
      change _ ≤ ((n:ℝ)+1)*y/(2:ℝ)^(T-r-1)
      change (1-y)*iterU91 i n (rankFlag91 b T) st ≤ (1-y)*((n:ℝ)*y/(2:ℝ)^(T-r-1)) at hmul
      rw [he] at hmul ⊢
      refine (add_le_add hmul hb).trans ?_
      have hpos : 0 ≤ y/(2:ℝ)^(d+1) := div_nonneg hy.1 (by positivity)
      have hee : (1-y)*((n:ℝ)*y/(2:ℝ)^(d+1))+(n:ℝ)*y^2/(2:ℝ)^(d+1) = (n:ℝ)*y/(2:ℝ)^(d+1) := by ring
      rw [hee]
      calc
        _ = (n:ℝ)*(y/(2:ℝ)^(d+1)) := by ring
        _ ≤ ((n:ℝ)+1)*(y/(2:ℝ)^(d+1)) := mul_le_mul_of_nonneg_right (by linarith) hpos
        _ = _ := by ring

#print axioms iterU_tail91
end EHReflect.K91Mixed

/- source K91MarkNontriv -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Moments
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem markMeasure_ne_zero91 (b : ℕ) : markMeasure91 b≠0 := by
  intro h
  have ha : ∀ᵐ st ∂markMeasure91 b, False := by simp [h]
  have hx := markMeasure_ae_iff91.mp ha ((0,0,0):Shape)
  simp only [rank91,Nat.add_zero] at hx
  have hm : simplex b 1=0 := by simpa using hx
  have hb := Cuts.unit_volume b
  rw [hm] at hb
  simp at hb

instance markLp_nontrivial91 (b : ℕ) : Nontrivial (MarkLp b) := by
  let f : MarkLp b := (memLp_top_const (μ:=markMeasure91 b) (1:ℝ)).toLp (fun _=>1)
  refine ⟨⟨f,0,?_⟩⟩
  intro he
  have hf := (memLp_top_const (μ:=markMeasure91 b) (1:ℝ)).coeFn_toLp
  change f=ᵐ[markMeasure91 b] (fun _=>1) at hf
  rw [he] at hf
  have h0 := Lp.coeFn_zero (E:=ℝ) (p:=∞) (μ:=markMeasure91 b)
  have hx := h0.symm.trans hf
  have hbad : ∀ᵐ st ∂markMeasure91 b, False := by
    filter_upwards [hx] with st ht
    exact zero_ne_one ht
  exact markMeasure_ne_zero91 b (by simpa using hbad)

#print axioms markMeasure_ne_zero91
end EHReflect.K91Mixed

/- source K91MixedTransport -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Moments
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem markDCLM_mixed21_ae91 (b : ℕ) (i j : Fin 3) (hi : i.val ≤ b) (hj : j.val ≤ b) (f : MarkLp b) :
    (markDCLM91 b i hi*(markDCLM91 b j hj)^2) f =ᵐ[markMeasure91 b]
      markD91 i (markD91 j (markD91 j f)) := by
  change markDCLM91 b i hi (markDCLM91 b j hj (markDCLM91 b j hj f)) =ᵐ[markMeasure91 b] _
  exact (markDCLM_coe91 b i hi _).trans (markD_congr_ae91 i hi
    ((markDCLM_coe91 b j hj _).trans (markD_congr_ae91 j hj (markDCLM_coe91 b j hj f))))

theorem markDCLM_mixed111_ae91 (b : ℕ) (i j k : Fin 3) (hi : i.val ≤ b) (hj : j.val ≤ b) (hk : k.val ≤ b)
    (f : MarkLp b) :
    (markDCLM91 b i hi*markDCLM91 b j hj*markDCLM91 b k hk) f =ᵐ[markMeasure91 b]
      markD91 i (markD91 j (markD91 k f)) := by
  change markDCLM91 b i hi (markDCLM91 b j hj (markDCLM91 b k hk f)) =ᵐ[markMeasure91 b] _
  exact (markDCLM_coe91 b i hi _).trans
    (markD_congr_ae91 i hi ((markDCLM_coe91 b j hj _).trans
      (markD_congr_ae91 j hj (markDCLM_coe91 b k hk f))))

theorem mixed21_transport91 {f : Parts→ℝ} (hf : Measurable f) {M ε : ℝ}
    (hM : Almost (fun t => |f t| ≤ M)) (k i : ℕ) (hi : 0 < i) (hk : i ≤ k)
    (h : ∀ b : ℕ, ∀ hb : 1 ≤ b, ‖(markDCLM91 b 1 hb * (markDCLM91 b 0 (by omega))^2)
      (lpLift91 b hf hM)‖ ≤ ε) :
    ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t| ≤ ε := by
  let b := k-(i-1)
  have hb : 1 ≤ b := by dsimp [b]; omega
  let c : Shape := (i-1,0,0)
  have hr : rank91 b c=k := by simp [rank91,b,c]; omega
  have hidx : idx91 c 1=i := by simp [idx91,c]; omega
  let F := lpLift91 b hf hM
  let T := (markDCLM91 b 1 hb * (markDCLM91 b 0 (by omega))^2) F
  have hnorm : ‖T‖ ≤ ε := h b hb
  have hco : T=ᵐ[markMeasure91 b] markD91 1 (markD91 0 (markD91 0 (liftParts91 f))) :=
    (markDCLM_mixed21_ae91 b 1 0 hb (by omega) F).trans
      (markD_congr_ae91 1 hb (markD_congr_ae91 0 (by omega) (markD_congr_ae91 0 (by omega) (lpLift_coe91 b hf hM))))
  have ha : ∀ᵐ st ∂markMeasure91 b, |markD91 1 (markD91 0 (markD91 0 (liftParts91 f))) st| ≤ ε := by
    filter_upwards [hco,lpInf_ae_bound91 T] with st h1 h2
    rw [←h1]
    exact h2.trans hnorm
  have h' := markMeasure_ae_iff91.mp ha c
  rw [hr] at h'
  filter_upwards [h'] with t ht
  rw [markD_mixed21_91,hidx] at ht
  exact ht

theorem mixed111_transport91 {f : Parts→ℝ} (hf : Measurable f) {M ε : ℝ}
    (hM : Almost (fun t => |f t| ≤ M)) (k i : ℕ) (hi : 2 ≤ i) (hk : i ≤ k)
    (h : ∀ b : ℕ, ∀ hb : 2 ≤ b, ‖(markDCLM91 b 2 hb * markDCLM91 b 1 (by omega) * markDCLM91 b 0 (by omega))
      (lpLift91 b hf hM)‖ ≤ ε) :
    ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t| ≤ ε := by
  let b := k-(i-2)
  have hb : 2 ≤ b := by dsimp [b]; omega
  let c : Shape := (0,i-2,0)
  have hr : rank91 b c=k := by simp [rank91,b,c]; omega
  have hidx : idx91 c 2=i := by simp [idx91,c]; omega
  let F := lpLift91 b hf hM
  let T := (markDCLM91 b 2 hb * markDCLM91 b 1 (by omega) * markDCLM91 b 0 (by omega)) F
  have hnorm : ‖T‖ ≤ ε := h b hb
  have hco : T=ᵐ[markMeasure91 b] markD91 2 (markD91 1 (markD91 0 (liftParts91 f))) :=
    (markDCLM_mixed111_ae91 b 2 1 0 hb (by omega) (by omega) F).trans
      (markD_congr_ae91 2 hb (markD_congr_ae91 1 (by omega) (markD_congr_ae91 0 (by omega) (lpLift_coe91 b hf hM))))
  have ha : ∀ᵐ st ∂markMeasure91 b, |markD91 2 (markD91 1 (markD91 0 (liftParts91 f))) st| ≤ ε := by
    filter_upwards [hco,lpInf_ae_bound91 T] with st h1 h2
    rw [←h1]
    exact h2.trans hnorm
  have h' := markMeasure_ae_iff91.mp ha c
  rw [hr] at h'
  filter_upwards [h'] with t ht
  rw [markD_mixed111_91 f 2 (by decide) (t,c) rfl,hidx] at ht
  exact ht

#print axioms mixed21_transport91
#print axioms mixed111_transport91
end EHReflect.K91Mixed

/- source K91LpProjection -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter
open scoped ENNReal
set_option maxHeartbeats 300000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def projectMem91 (s : Set X) (hs : MeasurableSet s) (f : Lp ℝ ∞ μ) :
    MemLp (s.indicator f) ∞ μ := (Lp.memLp f).indicator hs

def projectLp91 (s : Set X) (hs : MeasurableSet s) (f : Lp ℝ ∞ μ) : Lp ℝ ∞ μ :=
  (projectMem91 s hs f).toLp (s.indicator f)

theorem projectLp_coe91 (s : Set X) (hs : MeasurableSet s) (f : Lp ℝ ∞ μ) :
    projectLp91 s hs f =ᵐ[μ] s.indicator f := (projectMem91 s hs f).coeFn_toLp

theorem projectLp_norm91 (s : Set X) (hs : MeasurableSet s) (f : Lp ℝ ∞ μ) :
    ‖projectLp91 s hs f‖ ≤ ‖f‖ := by
  apply lpInf_norm_of_ae_bound91 _ (norm_nonneg _)
  filter_upwards [projectLp_coe91 s hs f,lpInf_ae_bound91 f] with x h1 h2
  rw [h1]
  by_cases hx : x∈s
  · simpa [Set.indicator_of_mem hx] using h2
  · simp [Set.indicator_of_not_mem hx]

theorem projectLp_add91 (s : Set X) (hs : MeasurableSet s) (f g : Lp ℝ ∞ μ) :
    projectLp91 s hs (f+g)=projectLp91 s hs f+projectLp91 s hs g := by
  apply Lp.ext
  filter_upwards [projectLp_coe91 s hs (f+g),Lp.coeFn_add f g,Lp.coeFn_add (projectLp91 s hs f) (projectLp91 s hs g),
    projectLp_coe91 s hs f,projectLp_coe91 s hs g] with x h1 h2 h3 h4 h5
  rw [h1,h3,Pi.add_apply,h4,h5]
  by_cases hx : x∈s
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,Set.indicator_of_mem hx]
    exact h2
  · simp [Set.indicator_of_not_mem hx]

theorem projectLp_smul91 (s : Set X) (hs : MeasurableSet s) (f : Lp ℝ ∞ μ) (c : ℝ) :
    projectLp91 s hs (c • f)=c • projectLp91 s hs f := by
  apply Lp.ext
  filter_upwards [projectLp_coe91 s hs (c • f),Lp.coeFn_smul c f,Lp.coeFn_smul c (projectLp91 s hs f),
    projectLp_coe91 s hs f] with x h1 h2 h3 h4
  rw [h1,h3,Pi.smul_apply,h4]
  by_cases hx : x∈s <;> simp [hx,h2]

def projectCLM91 (s : Set X) (hs : MeasurableSet s) : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ :=
  LinearMap.mkContinuous
    { toFun := projectLp91 s hs
      map_add' := projectLp_add91 s hs
      map_smul' := fun c f=>projectLp_smul91 s hs f c } 1
    (by intro f; simpa only [one_mul] using projectLp_norm91 s hs f)

theorem projectCLM_norm91 (s : Set X) (hs : MeasurableSet s) : ‖projectCLM91 (μ:=μ) s hs‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using projectLp_norm91 s hs f

theorem projectCLM_ae91 (s : Set X) (hs : MeasurableSet s) (f : Lp ℝ ∞ μ) :
    projectCLM91 s hs f =ᵐ[μ] s.indicator f := projectLp_coe91 s hs f

theorem projectCLM_split91 (s : Set X) (hs : MeasurableSet s) (f : Lp ℝ ∞ μ) :
    projectCLM91 s hs f + projectCLM91 sᶜ hs.compl f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (projectCLM91 s hs f) (projectCLM91 sᶜ hs.compl f),
    projectCLM_ae91 s hs f,projectCLM_ae91 sᶜ hs.compl f] with x h1 h2 h3
  rw [h1,Pi.add_apply,h2,h3]
  by_cases hx : x∈s <;> simp [hx]

theorem projectCLM_norm_bound91 (s : Set X) (hs : MeasurableSet s) (f : Lp ℝ ∞ μ)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ x ∂μ, x∈s → |f x| ≤ M) :
    ‖projectCLM91 s hs f‖ ≤ M := by
  apply lpInf_norm_of_ae_bound91 _ hM
  filter_upwards [projectCLM_ae91 s hs f,h] with x h1 h2
  rw [h1]
  by_cases hx : x∈s
  · simpa [hx] using h2 hx
  · simp [hx,hM]

theorem projectCLM_ae_bound91 (s : Set X) (hs : MeasurableSet s) (f : Lp ℝ ∞ μ)
    {M : ℝ} (h : ‖projectCLM91 s hs f‖ ≤ M) :
    ∀ᵐ x ∂μ, x∈s → |f x| ≤ M := by
  filter_upwards [projectCLM_ae91 s hs f,lpInf_ae_bound91 (projectCLM91 s hs f)] with x h1 h2 hx
  rw [h1,Set.indicator_of_mem hx] at h2
  exact h2.trans h

#print axioms projectCLM_split91
#print axioms projectCLM_ae_bound91
end EHReflect.K91Mixed

/- source K91MarkTailDomination -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Moments
open scoped ENNReal
set_option maxHeartbeats 300000

theorem iterU_domination91 {b T : ℕ} (i : Fin 3) (hi : i.val ≤ b) (n : ℕ)
    {f : State→ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ st, |f st| ≤ M*rankFlag91 b T st) (st : State) (hg : GoodMark91 b st) :
    |iterU91 i n f st| ≤ M*iterU91 i n (rankFlag91 b T) st := by
  induction n generalizing st with
  | zero => exact hF st
  | succ n ih =>
    have hy := markerVal_box91 i st hg.2
    have hh := ih st hg
    have hbranch : ∀ x∈Icc (0:ℝ) (markerVal91 i st),
        |iterU91 i n f (splitState91 i x st)| ≤ M*iterU91 i n (rankFlag91 b T) (splitState91 i x st) := by
      intro x hx
      exact ih _ (goodMark_fork91 st i hi hg hx)
    have hFint : IntervalIntegrable (fun x=>iterU91 i n f (splitState91 i x st)) volume 0 (markerVal91 i st) := by
      apply interval_bd (C:=M) _ _ hy.1
      · exact (iterU_meas91 i n hf).comp
          ((fork_meas (idx91 st.2 i) measurable_id measurable_const).prodMk measurable_const)
      · intro x hx
        refine (hbranch x hx).trans ?_
        exact mul_le_of_le_one_right hM (iterU_prob91 (T:=T) i hi n _ (goodMark_fork91 st i hi hg hx)).2
    have hPint : IntervalIntegrable (fun x=>iterU91 i n (rankFlag91 b T) (splitState91 i x st)) volume 0 (markerVal91 i st) := by
      apply interval_bd (C:=1) _ _ hy.1
      · exact (iterU_meas91 i n (rankFlag_meas91 b T)).comp
          ((fork_meas (idx91 st.2 i) measurable_id measurable_const).prodMk measurable_const)
      · intro x hx
        have hp := iterU_prob91 (T:=T) i hi n _ (goodMark_fork91 st i hi hg hx)
        rw [abs_of_nonneg hp.1]
        exact hp.2
    have hInt : |∫ x in (0:ℝ)..markerVal91 i st,iterU91 i n f (splitState91 i x st)| ≤ M*∫ x in (0:ℝ)..markerVal91 i st,iterU91 i n (rankFlag91 b T) (splitState91 i x st) := by
      rw [←intervalIntegral.integral_const_mul]
      refine (intervalIntegral.abs_integral_le_integral_abs hy.1).trans ?_
      exact intervalIntegral.integral_mono_on hy.1 hFint.abs (hPint.const_mul M) hbranch
    simp only [iterU91,markU91,markBranch91]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hy.2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hy.2)) hInt).trans_eq (by ring)

theorem iterU_congr_ae91 {b : ℕ} (i : Fin 3) (hi : i.val ≤ b) (n : ℕ)
    {f g : State→ℝ} (hfg : f=ᵐ[markMeasure91 b]g) :
    iterU91 i n f=ᵐ[markMeasure91 b]iterU91 i n g := by
  induction n with
  | zero => exact hfg
  | succ n ih => exact markU_congr_ae91 i hi ih

theorem markU_pow_ae91 {b : ℕ} (i : Fin 3) (hi : i.val ≤ b) (n : ℕ)
    (f : MarkLp b) :
    ((markUCLM91 b i hi)^n) f=ᵐ[markMeasure91 b]iterU91 i n f := by
  induction n with
  | zero => simp [iterU91]
  | succ n ih =>
    rw [pow_succ']
    change markULp91 i hi (((markUCLM91 b i hi)^n) f)=ᵐ[markMeasure91 b] _
    exact (markULp_coe91 i hi _).trans (markU_congr_ae91 i hi ih)

def rankLow91 (b T : ℕ) : Set State := {st|rank91 b st.2 < T}

theorem rankLow_meas91 (b T : ℕ) : MeasurableSet (rankLow91 b T) := by
  have h := rankFlag_meas91 b T
  have he : rankLow91 b T=(rankFlag91 b T) ⁻¹' {0} := by
    ext st
    simp [rankLow91,rankFlag91]
  rw [he]
  exact h (measurableSet_singleton 0)

theorem markU_pow_tail91 {b : ℕ} (i : Fin 3) (hi : i.val ≤ b) (n R g : ℕ)
    (hg : 0 < g) :
    ‖projectCLM91 (μ:=markMeasure91 b) (rankLow91 b R) (rankLow_meas91 b R) *
      (markUCLM91 b i hi)^n *
      projectCLM91 (rankLow91 b (R+g))ᶜ (rankLow_meas91 b (R+g)).compl‖ ≤ (n:ℝ)/(2:ℝ)^g := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  let fhigh := (rankLow91 b (R+g))ᶜ.indicator (lpRep91 f)
  have hF : Measurable fhigh := (lpRep_meas91 f).indicator (rankLow_meas91 b (R+g)).compl
  have hFbound (st : State) : |fhigh st| ≤ ‖f‖*rankFlag91 b (R+g) st := by
    by_cases hs : R+g ≤ rank91 b st.2
    · simpa [fhigh,rankLow91,rankFlag91,hs,not_lt.mpr hs] using lpRep_point91 f st
    · simp [fhigh,rankLow91,rankFlag91,hs,lt_of_not_ge hs]
  let fQ := projectCLM91 (rankLow91 b (R+g))ᶜ (rankLow_meas91 b (R+g)).compl f
  have hQ : fQ=ᵐ[markMeasure91 b] fhigh := by
    filter_upwards [projectCLM_ae91 (rankLow91 b (R+g))ᶜ (rankLow_meas91 b (R+g)).compl f,lpRep_ae91 f] with st h1 h2
    simp only [fQ,h1,fhigh]
    by_cases hs : st∈(rankLow91 b (R+g))ᶜ <;> simp [hs,h2]
  have hU := (markU_pow_ae91 i hi n fQ).trans (iterU_congr_ae91 i hi n hQ)
  apply lpInf_norm_of_ae_bound91 _ (by positivity)
  change ∀ᵐ st ∂markMeasure91 b, |projectCLM91 (rankLow91 b R) (rankLow_meas91 b R)
      (((markUCLM91 b i hi)^n) fQ) st| ≤ _
  filter_upwards [projectCLM_ae91 (rankLow91 b R) (rankLow_meas91 b R) (((markUCLM91 b i hi)^n) fQ),hU,markMeasure_good91 b] with st hP hU hGood
  rw [hP]
  by_cases hs : st∈rankLow91 b R
  · rw [Set.indicator_of_mem hs,hU]
    have hGood' : GoodMark91 b st := hGood
    have hs' : rank91 b st.2 < R := hs
    have htail := iterU_tail91 i hi n st hGood' (show rank91 b st.2 < R+g by omega)
    have hy := markerVal_box91 i st hGood'.2
    have hpow : (2:ℝ)^g ≤ (2:ℝ)^(R+g-rank91 b st.2-1) := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hh : (n:ℝ)*markerVal91 i st/(2:ℝ)^(R+g-rank91 b st.2-1) ≤ (n:ℝ)/(2:ℝ)^g := by
      apply div_le_div₀ (by positivity) (mul_le_of_le_one_right (by positivity) hy.2) (by positivity) hpow
    exact ((iterU_domination91 i hi n hF (norm_nonneg _) hFbound st hGood').trans
      (mul_le_mul_of_nonneg_left (htail.trans hh) (norm_nonneg _))).trans_eq (by ring)
  · simp [Set.indicator_of_not_mem hs]
    positivity

#print axioms markU_pow_tail91
end EHReflect.K91Mixed

/- source K91MixedLocalTransport -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Moments Moments.Cuts
open scoped ENNReal
set_option maxHeartbeats 300000

theorem pure3_shift_rank91 {f : Parts→ℝ} (hs : SymmetricTest f) {δ : ℝ}
    (k i : ℕ) (hi : i ≤ k)
    (h : ∀ᵐ t ∂simplex k 1, |error (error (error f)) t| ≤ δ) :
    ∀ᵐ t ∂simplex k 1, |defect i (defect i (defect i f)) t| ≤ δ := by
  filter_upwards [ae_bring hi zero_le_one le_rfl h,simplex_ae k 1] with t h1 h2
  rw [←pure3_shift91 hs i t (by omega)]
  exact h1

theorem lpLift_pure3_local91 (b R : ℕ) (i : Fin 3) (hi : i.val ≤ b)
    {f : Parts→ℝ} (hf : Measurable f) (hs : SymmetricTest f) {M δ : ℝ}
    (hM : Almost (fun t => |f t| ≤ M)) (hδ : 0 ≤ δ)
    (hpure : ∀ k < R, ∀ᵐ t ∂simplex k 1, |error (error (error f)) t| ≤ δ) :
    ‖projectCLM91 (rankLow91 b R) (rankLow_meas91 b R)
      (((markDCLM91 b i hi)^3) (lpLift91 b hf hM))‖ ≤ δ := by
  apply projectCLM_norm_bound91 _ _ _ hδ
  have hc := (markDCLM_coe3_91 b i hi (lpLift91 b hf hM)).trans
    (markD_congr_ae91 i hi (markD_congr_ae91 i hi (markD_congr_ae91 i hi (lpLift_coe91 b hf hM))))
  have ha : ∀ᵐ st ∂markMeasure91 b, st∈rankLow91 b R →
      |markD91 i (markD91 i (markD91 i (liftParts91 f))) st| ≤ δ := by
    apply markMeasure_ae_iff91.mpr
    intro c
    by_cases hc : rank91 b c < R
    · filter_upwards [pure3_shift_rank91 hs (rank91 b c) (idx91 c i) (idx_le_rank91 b c i hi) (hpure _ hc)] with t ht hmem
      rw [markD_same3_91]
      exact ht
    · filter_upwards with t ht
      exact (hc ht).elim
  filter_upwards [hc,ha] with st h1 h2 hmem
  rw [h1]
  exact h2 hmem

theorem mixed21_local_transport91 {f : Parts→ℝ} (hf : Measurable f) {M ε : ℝ}
    (hM : Almost (fun t => |f t| ≤ M)) (R k i : ℕ) (hR : k < R) (hi : 0 < i) (hk : i ≤ k)
    (h : ∀ b : ℕ, ∀ hb : 1 ≤ b,
      ‖projectCLM91 (rankLow91 b R) (rankLow_meas91 b R)
        ((markDCLM91 b 1 hb * (markDCLM91 b 0 (by omega))^2) (lpLift91 b hf hM))‖ ≤ ε) :
    ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t| ≤ ε := by
  let b := k-(i-1)
  have hb : 1 ≤ b := by dsimp [b]; omega
  let c : Shape := (i-1,0,0)
  have hr : rank91 b c=k := by simp [rank91,b,c]; omega
  have hidx : idx91 c 1=i := by simp [idx91,c]; omega
  let F := lpLift91 b hf hM
  let T := (markDCLM91 b 1 hb * (markDCLM91 b 0 (by omega))^2) F
  have hnorm := projectCLM_ae_bound91 (rankLow91 b R) (rankLow_meas91 b R) T (h b hb)
  have hco : T=ᵐ[markMeasure91 b] markD91 1 (markD91 0 (markD91 0 (liftParts91 f))) :=
    (markDCLM_mixed21_ae91 b 1 0 hb (by omega) F).trans
      (markD_congr_ae91 1 hb (markD_congr_ae91 0 (by omega) (markD_congr_ae91 0 (by omega) (lpLift_coe91 b hf hM))))
  have ha : ∀ᵐ st ∂markMeasure91 b, st∈rankLow91 b R →
      |markD91 1 (markD91 0 (markD91 0 (liftParts91 f))) st| ≤ ε := by
    filter_upwards [hco,hnorm] with st h1 h2 hs
    rw [←h1]
    exact h2 hs
  have h' := markMeasure_ae_iff91.mp ha c
  rw [hr] at h'
  filter_upwards [h'] with t ht
  have hb' : (t,c)∈rankLow91 b R := by simpa [rankLow91,hr] using hR
  have h := ht hb'
  rw [markD_mixed21_91,hidx] at h
  exact h

theorem mixed111_local_transport91 {f : Parts→ℝ} (hf : Measurable f) {M ε : ℝ}
    (hM : Almost (fun t => |f t| ≤ M)) (R k i : ℕ) (hR : k < R) (hi : 2 ≤ i) (hk : i ≤ k)
    (h : ∀ b : ℕ, ∀ hb : 2 ≤ b,
      ‖projectCLM91 (rankLow91 b R) (rankLow_meas91 b R)
        ((markDCLM91 b 2 hb * markDCLM91 b 1 (by omega) * markDCLM91 b 0 (by omega)) (lpLift91 b hf hM))‖ ≤ ε) :
    ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t| ≤ ε := by
  let b := k-(i-2)
  have hb : 2 ≤ b := by dsimp [b]; omega
  let c : Shape := (0,i-2,0)
  have hr : rank91 b c=k := by simp [rank91,b,c]; omega
  have hidx : idx91 c 2=i := by simp [idx91,c]; omega
  let F := lpLift91 b hf hM
  let T := (markDCLM91 b 2 hb * markDCLM91 b 1 (by omega) * markDCLM91 b 0 (by omega)) F
  have hnorm := projectCLM_ae_bound91 (rankLow91 b R) (rankLow_meas91 b R) T (h b hb)
  have hco : T=ᵐ[markMeasure91 b] markD91 2 (markD91 1 (markD91 0 (liftParts91 f))) :=
    (markDCLM_mixed111_ae91 b 2 1 0 hb (by omega) (by omega) F).trans
      (markD_congr_ae91 2 hb (markD_congr_ae91 1 (by omega) (markD_congr_ae91 0 (by omega) (lpLift_coe91 b hf hM))))
  have ha : ∀ᵐ st ∂markMeasure91 b, st∈rankLow91 b R →
      |markD91 2 (markD91 1 (markD91 0 (liftParts91 f))) st| ≤ ε := by
    filter_upwards [hco,hnorm] with st h1 h2 hs
    rw [←h1]
    exact h2 hs
  have h' := markMeasure_ae_iff91.mp ha c
  rw [hr] at h'
  filter_upwards [h'] with t ht
  have hb' : (t,c)∈rankLow91 b R := by simpa [rankLow91,hr] using hR
  have h := ht hb'
  rw [markD_mixed111_91 f 2 (by decide) (t,c) rfl,hidx] at h
  exact h

#print axioms mixed111_local_transport91
#print axioms lpLift_pure3_local91
#print axioms mixed21_local_transport91
end EHReflect.K91Mixed

/- source K91MixedSmoothBase -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option maxHeartbeats 100000
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem P1_norm91 (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) : ‖P1 U t‖ ≤ 7/4 := by
  have hb : ‖kernelOp U t p1Kernel91‖ ≤ ∫ s in Ioi 0, |p1Kernel91 s| := kernelOp_bound U hU ht p1Kernel_int
  have he : (∫ s in Ioi 0, |p1Kernel91 s|) = ∫ s in Ioi 0, Real.exp (-s)*|3-3*s+s^2/2| := by
    apply integral_congr_ae
    filter_upwards with s
    rw [p1Kernel91,abs_mul,abs_of_pos (Real.exp_pos _)]
  rw [P1_kernel U hU ht]
  exact hb.trans (he.trans_le p1_L1.2)

theorem P2_norm91 (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) : ‖P2 U t‖ ≤ 7/2 := by
  have hb : ‖kernelOp U t p2Kernel91‖ ≤ ∫ s in Ioi 0, |p2Kernel91 s| := kernelOp_bound U hU ht p2Kernel_int
  have he : (∫ s in Ioi 0, |p2Kernel91 s|) = ∫ s in Ioi 0, Real.exp (-s)*|6*s-4*s^2+s^3/2| := by
    apply integral_congr_ae
    filter_upwards with s
    rw [p2Kernel91,abs_mul,abs_of_pos (Real.exp_pos _)]
  rw [P2_kernel U hU ht]
  exact hb.trans (he.trans_le p2_L1.2)


#print axioms P1_norm91
#print axioms P2_norm91
end EHReflect.K91Mixed

/- source K91MixedSmooth -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option maxHeartbeats 200000
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]
theorem scaledD_P1_norm91 (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t • (U-1))*P1 U t‖ ≤ 7 := by
  rw [P1_kernel U hU ht,kernelOp_ibp U hU ht p1Kernel_int dp1Kernel_int p1Kernel_deriv p1Kernel_lim]
  have h := (kernelOp_bound U hU ht dp1Kernel_int).trans
    (by simpa only [dp1Kernel91,abs_mul,abs_of_pos (Real.exp_pos _)] using dp1_L1.2)
  have h0 : p1Kernel91 0=3 := by norm_num [p1Kernel91]
  rw [h0]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  linarith only [h]

theorem scaledD2_P2_norm91 (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t • (U-1))^2*P2 U t‖ ≤ 17 := by
  rw [pow_two,mul_assoc,P2_kernel U hU ht,
    kernelOp_ibp U hU ht p2Kernel_int dp2Kernel_int p2Kernel_deriv p2Kernel_lim]
  have h0 : p2Kernel91 0=0 := by norm_num [p2Kernel91]
  rw [h0,zero_smul,neg_zero,zero_sub,mul_neg,
    kernelOp_ibp U hU ht dp2Kernel_int d2p2Kernel_int dp2Kernel_deriv dp2Kernel_lim,
    norm_neg]
  have h := (kernelOp_bound U hU ht d2p2Kernel_int).trans
    (by simpa only [d2p2Kernel91,abs_mul,abs_of_pos (Real.exp_pos _)] using d2p2_L1.2)
  have h1 : dp2Kernel91 0=6 := by norm_num [dp2Kernel91]
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  linarith only [h]

theorem scaledD_R3_norm91 (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t • (U-1))*R91 U t^3‖ ≤ 11/20 := by
  rw [←R91_pow_kernel U hU ht 2,kernelOp_ibp U hU ht (gammaKernel_integrable91 2) dr3Kernel_int gammaKernel2_deriv (gammaKernel_lim91 2)]
  have h0 : gammaKernel91 2 0=0 := by norm_num [gammaKernel91,gammaMon]
  rw [h0,zero_smul,neg_zero,zero_sub,norm_neg]
  exact (kernelOp_bound U hU ht dr3Kernel_int).trans dr3_abs_bound

theorem scaledD2_R3_norm91 (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t • (U-1))^2*R91 U t^3‖ ≤ 1 := by
  rw [pow_two,mul_assoc,←R91_pow_kernel U hU ht 2,
    kernelOp_ibp U hU ht (gammaKernel_integrable91 2) dr3Kernel_int gammaKernel2_deriv (gammaKernel_lim91 2)]
  have h0 : gammaKernel91 2 0=0 := by norm_num [gammaKernel91,gammaMon]
  have h1 : dr3Kernel91 0=0 := by norm_num [dr3Kernel91]
  rw [h0,zero_smul,neg_zero,zero_sub,mul_neg,
    kernelOp_ibp U hU ht dr3Kernel_int d2r3Kernel_int dr3Kernel_deriv dr3Kernel_lim,
    h1,zero_smul,neg_zero,zero_sub,neg_neg]
  refine (kernelOp_bound U hU ht d2r3Kernel_int).trans ?_
  simpa only [d2r3Kernel91,abs_mul,abs_of_pos (Real.exp_pos _)] using d2r3_L1.2

#print axioms scaledD_P1_norm91
#print axioms scaledD2_P2_norm91
#print axioms scaledD_R3_norm91
#print axioms scaledD2_R3_norm91
end EHReflect.K91Mixed

/- source K91MixedContact -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option maxHeartbeats 1000000
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

def D91 (U : A) : A := U-1

theorem D91_norm (U : A) (hU : ‖U‖ ≤ 1) : ‖D91 U‖ ≤ 2 := by
  unfold D91
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  linarith

theorem D_R_commute91 (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) : Commute (D91 U) (R91 U t) :=
  (kernelOp_commute91 U U hU (Commute.refl U) ht (gammaKernel_integrable91 0)).sub_left (Commute.one_left _)

theorem W91_factor (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    1-R91 U t = -(t • (D91 U*R91 U t)) := by
  have h := R91_inverse_left U hU ht
  unfold D91
  rw [sub_mul,one_mul,smul_mul_assoc] at h
  calc
    _ = (R91 U t - t • ((U-1)*R91 U t))-R91 U t := by rw [h]
    _ = _ := by abel

theorem P1_contact91 (U : A) (t : ℝ) : 1-P1 U t = (1-R91 U t)^3 := by
  unfold P1
  simp only [ofNat_smul_eq_nsmul]
  noncomm_ring

theorem P2_contact91 (U : A) (t : ℝ) : 1-P2 U t = (1-R91 U t)^3*(1+(3:ℝ) • R91 U t) := by
  unfold P2
  simp only [ofNat_smul_eq_nsmul]
  noncomm_ring

theorem W91_cube (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (1-R91 U t)^3=-(t^3 • (R91 U t^3*D91 U^3)) := by
  rw [W91_factor U hU ht,show (-(t • (D91 U*R91 U t)))^3=-(t • (D91 U*R91 U t))^3 by rw [neg_pow]; norm_num,smul_pow]
  rw [(D_R_commute91 U hU ht).mul_pow,((D_R_commute91 U hU ht).pow_pow 3 3).eq]

theorem P1_highpass91 (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    P1 U t = 1+t^3 • (R91 U t^3*D91 U^3) := by
  have h := P1_contact91 U t
  rw [W91_cube U hU ht] at h
  have hh := congrArg Neg.neg h
  rw [neg_sub,neg_neg] at hh
  calc
    _ = (P1 U t-1)+1 := by abel
    _ = _ := by rw [hh]; abel

theorem P2_highpass91 (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    P2 U t = 1+t^3 • (((1+(3:ℝ) • R91 U t)*R91 U t^3)*D91 U^3) := by
  have h := P2_contact91 U t
  rw [W91_cube U hU ht,neg_mul,smul_mul_assoc] at h
  have hc := ((D_R_commute91 U hU ht).pow_left 3).smul_right (3:ℝ)
  have hd : Commute (D91 U^3) (1+(3:ℝ) • R91 U t) :=
    (Commute.one_right _).add_right hc
  have hR : Commute (R91 U t^3) (1+(3:ℝ) • R91 U t) :=
    (Commute.one_right _).add_right (((Commute.refl (R91 U t)).pow_left 3).smul_right 3)
  rw [mul_assoc,hd.eq,←mul_assoc,hR.eq] at h
  -- h : 1-P2 = -t³ ...
  have hh := congrArg Neg.neg h
  rw [neg_sub,neg_neg] at hh
  calc
    _ = (P2 U t-1)+1 := by abel
    _ = _ := by rw [hh]; abel

#print axioms P1_highpass91
#print axioms P2_highpass91
end EHReflect.K91Mixed

/- source K91MixedProducts -/
noncomputable section
namespace EHReflect.K91Mixed
open scoped Topology
set_option maxHeartbeats 1000000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev End91 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E→L[ℝ] E

theorem mixed_product3_identity91 (A B C A' B' C' : End91 E)
    (hAB : Commute A B) (hAC : Commute A C) (hAB' : Commute A' B) (hAC' : Commute A' C)
    (hBC : Commute B C) (hB'C : Commute B' C) :
    A*B*C-A'*B'*C' = B*C*(A-A') + A'*C*(B-B') + A'*B'*(C-C') := by
  simp only [mul_sub]
  have h1 : B*C*A=A*B*C := by rw [mul_assoc,hAC.symm.eq,←mul_assoc,hAB.symm.eq]
  have h2 : B*C*A'=A'*B*C := by rw [mul_assoc,hAC'.symm.eq,←mul_assoc,hAB'.symm.eq]
  have h3 : A'*C*B=A'*B*C := by rw [mul_assoc,hBC.symm.eq,←mul_assoc]
  have h4 : A'*C*B'=A'*B'*C := by rw [mul_assoc,hB'C.symm.eq,←mul_assoc]
  rw [h1,h2,h3,h4]
  abel

theorem mixed_product3_apply91 (A B C A' B' C' : End91 E) (f : E)
    (hAB : Commute A B) (hAC : Commute A C) (hAB' : Commute A' B) (hAC' : Commute A' C)
    (hBC : Commute B C) (hB'C : Commute B' C)
    {a b c ea eb ec : ℝ}
    (ha : ‖A'‖ ≤ a) (hb : ‖B‖ ≤ b) (hb' : ‖B'‖ ≤ b) (hc : ‖C‖ ≤ c)
    (hea : ‖(A-A') f‖ ≤ ea) (heb : ‖(B-B') f‖ ≤ eb) (hec : ‖(C-C') f‖ ≤ ec) :
    ‖(A*B*C) f-(A'*B'*C') f‖ ≤ b*c*ea+a*c*eb+a*b*ec := by
  have hdiff : (A*B*C) f-(A'*B'*C') f =
      (B*C) ((A-A') f)+(A'*C) ((B-B') f)+(A'*B') ((C-C') f) := by
    have h := congrArg (fun T : End91 E=>T f) (mixed_product3_identity91 A B C A' B' C' hAB hAC hAB' hAC' hBC hB'C)
    simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply] using h
  have ha0 := (norm_nonneg _).trans ha
  have hb0 := (norm_nonneg _).trans hb
  have hc0 := (norm_nonneg _).trans hc
  have ea0 := (norm_nonneg _).trans hea
  have eb0 := (norm_nonneg _).trans heb
  have ec0 := (norm_nonneg _).trans hec
  have h1 : ‖(B*C) ((A-A') f)‖ ≤ b*c*ea :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hb hc (norm_nonneg _) hb0)) hea (norm_nonneg _) (by positivity))
  have h2 : ‖(A'*C) ((B-B') f)‖ ≤ a*c*eb :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul ha hc (norm_nonneg _) ha0)) heb (norm_nonneg _) (by positivity))
  have h3 : ‖(A'*B') ((C-C') f)‖ ≤ a*b*ec :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul ha hb' (norm_nonneg _) ha0)) hec (norm_nonneg _) (by positivity))
  rw [hdiff]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (add_le_add (add_le_add h1 h2) h3)

theorem mixed_product2_apply91 (A B A' B' : End91 E) (f : E) (hAB : Commute A B)
    (hA'B : Commute A' B)
    {a b ea eb : ℝ} (ha : ‖A'‖ ≤ a) (hb : ‖B‖ ≤ b)
    (hea : ‖(A-A') f‖ ≤ ea) (heb : ‖(B-B') f‖ ≤ eb) :
    ‖(A*B) f-(A'*B') f‖ ≤ b*ea+a*eb := by
  have heq : A*B-A'*B'=B*(A-A')+A'*(B-B') := by
    simp only [mul_sub]
    rw [hAB.symm.eq,hA'B.symm.eq]
    abel
  have h := congrArg (fun T : End91 E=>T f) heq
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply] at h
  change ‖A (B f)-A' (B' f)‖ ≤ _
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hb hea (norm_nonneg _) ((norm_nonneg _).trans hb)))
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ha heb (norm_nonneg _) ((norm_nonneg _).trans ha))))

#print axioms mixed_product3_apply91
#print axioms mixed_product2_apply91
end EHReflect.K91Mixed

/- source K91MixedQBounds -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]

section
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]
theorem R3_norm91 (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) : ‖R91 U t^3‖ ≤ 1 := by
  exact (norm_pow_le _ _).trans (by exact pow_le_one₀ (norm_nonneg _) (R91_bound U hU ht))

theorem P2_extra_norm91 (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖1+(3:ℝ) • R91 U t‖ ≤ 4 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  linarith only [R91_bound U hU ht]

theorem D_R3_norm91 (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ‖D91 U*R91 U t^3‖ ≤ (11/20)/t := by
  have h := scaledD_R3_norm91 U hU ht.le
  change ‖(t • D91 U)*R91 U t^3‖ ≤ _ at h
  rw [smul_mul_assoc,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at h
  exact (le_div_iff₀ ht).2 (by simpa [mul_comm] using h)

theorem D2_R3_norm91 (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ‖D91 U^2*R91 U t^3‖ ≤ 1/t^2 := by
  have h := scaledD2_R3_norm91 U hU ht.le
  change ‖(t • D91 U)^2*R91 U t^3‖ ≤ _ at h
  rw [smul_pow,smul_mul_assoc,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
  exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)

theorem D_P1_norm91 (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ‖D91 U*P1 U t‖ ≤ 7/t := by
  have h := scaledD_P1_norm91 U hU ht.le
  change ‖(t • D91 U)*P1 U t‖ ≤ _ at h
  rw [smul_mul_assoc,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at h
  exact (le_div_iff₀ ht).2 (by simpa [mul_comm] using h)

theorem D2_P2_norm91 (U : A) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    ‖D91 U^2*P2 U t‖ ≤ 17/t^2 := by
  have h := scaledD2_P2_norm91 U hU ht.le
  change ‖(t • D91 U)^2*P2 U t‖ ≤ _ at h
  rw [smul_pow,smul_mul_assoc,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
  exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)

end

theorem P1_minus_id_apply91 (U : End91 E) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t)
    (f : E) {δ : ℝ} (hδ : ‖(D91 U^3) f‖ ≤ δ) :
    ‖(P1 U t-1) f‖ ≤ t^3*δ := by
  rw [P1_highpass91 U hU ht.le]
  simp only [add_sub_cancel_left,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ t^3 by positivity)]
  exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right (R3_norm91 U hU ht.le) (norm_nonneg _)).trans (by simp; exact hδ))) (by positivity)

theorem P2_minus_id_apply91 (U : End91 E) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t)
    (f : E) {δ : ℝ} (hδ : ‖(D91 U^3) f‖ ≤ δ) :
    ‖(P2 U t-1) f‖ ≤ 4*t^3*δ := by
  rw [P2_highpass91 U hU ht.le]
  simp only [add_sub_cancel_left,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ t^3 by positivity)]
  have h1 := (ContinuousLinearMap.le_opNorm (R91 U t^3) _).trans
    ((mul_le_mul_of_nonneg_right (R3_norm91 U hU ht.le) (norm_nonneg _)).trans (by simp; exact hδ))
  have h2 := (ContinuousLinearMap.le_opNorm (1+(3:ℝ) • R91 U t) _).trans
    (mul_le_mul (P2_extra_norm91 U hU ht.le) h1 (norm_nonneg _) (by norm_num))
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)

theorem DP1_minus_D_apply91 (U : End91 E) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t)
    (f : E) {δ : ℝ} (hδ : ‖(D91 U^3) f‖ ≤ δ) :
    ‖(D91 U*(P1 U t-1)) f‖ ≤ (11/20)*t^2*δ := by
  rw [P1_highpass91 U hU ht.le,add_sub_cancel_left,mul_smul_comm,←mul_assoc]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ t^3 by positivity)]
  have h := (ContinuousLinearMap.le_opNorm (D91 U*R91 U t^3) _).trans
    (mul_le_mul (D_R3_norm91 U hU ht) hδ (norm_nonneg _) (by positivity))
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp; ring)

theorem D2P2_minus_D2_apply91 (U : End91 E) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t)
    (f : E) {δ : ℝ} (hδ : ‖(D91 U^3) f‖ ≤ δ) :
    ‖((D91 U)^2*(P2 U t-1) : End91 E) f‖ ≤ 4*t*δ := by
  rw [P2_highpass91 U hU ht.le,add_sub_cancel_left,mul_smul_comm,←mul_assoc,←mul_assoc]
  have hc := ((D_R_commute91 U hU ht.le).pow_left 2).smul_right (3:ℝ)
  have he : Commute (D91 U^2) (1+(3:ℝ) • R91 U t) := (Commute.one_right _).add_right hc
  rw [he.eq,mul_assoc]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ t^3 by positivity)]
  have h := (ContinuousLinearMap.le_opNorm (D91 U^2*R91 U t^3) _).trans
    (mul_le_mul (D2_R3_norm91 U hU ht) hδ (norm_nonneg _) (by positivity))
  have h' := (ContinuousLinearMap.le_opNorm (1+(3:ℝ) • R91 U t) _).trans
    (mul_le_mul (P2_extra_norm91 U hU ht.le) h (norm_nonneg _) (by norm_num))
  exact (mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq (by field_simp; ring)

#print axioms DP1_minus_D_apply91
#print axioms D2P2_minus_D2_apply91
end EHReflect.K91Mixed

/- source K91MixedQStep -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option maxHeartbeats 1000000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]

def Q1 (U : End91 E) (t : ℝ) := P1 U t-P1 U (2*t)
def Q2 (U : End91 E) (t : ℝ) := P2 U t-P2 U (2*t)

theorem Q1_small91 (U : End91 E) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t)
    (f : E) {δ : ℝ} (hδ : ‖(D91 U^3) f‖ ≤ δ) : ‖Q1 U t f‖ ≤ 9*t^3*δ := by
  have h1 := P1_minus_id_apply91 U hU ht f hδ
  have h2 := P1_minus_id_apply91 U hU (show 0 < 2*t by positivity) f hδ
  have he : Q1 U t f=(P1 U t-1) f-(P1 U (2*t)-1) f := by
    unfold Q1
    simp only [ContinuousLinearMap.sub_apply]
    abel
  rw [he]
  exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

theorem Q2_small91 (U : End91 E) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t)
    (f : E) {δ : ℝ} (hδ : ‖(D91 U^3) f‖ ≤ δ) : ‖Q2 U t f‖ ≤ 36*t^3*δ := by
  have h1 := P2_minus_id_apply91 U hU ht f hδ
  have h2 := P2_minus_id_apply91 U hU (show 0 < 2*t by positivity) f hδ
  have he : Q2 U t f=(P2 U t-1) f-(P2 U (2*t)-1) f := by
    unfold Q2
    simp only [ContinuousLinearMap.sub_apply]
    abel
  rw [he]
  exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

theorem DQ1_large91 (U : End91 E) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t)
    (f : E) {δ : ℝ} (hδ : ‖(D91 U^3) f‖ ≤ δ) : ‖(D91 U*Q1 U t) f‖ ≤ (11/4)*t^2*δ := by
  have h1 := DP1_minus_D_apply91 U hU ht f hδ
  have h2 := DP1_minus_D_apply91 U hU (show 0 < 2*t by positivity) f hδ
  have he : D91 U*Q1 U t=D91 U*(P1 U t-1)-D91 U*(P1 U (2*t)-1) := by
    unfold Q1
    noncomm_ring
  rw [he,ContinuousLinearMap.sub_apply]
  exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

theorem D2Q2_large91 (U : End91 E) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t)
    (f : E) {δ : ℝ} (hδ : ‖(D91 U^3) f‖ ≤ δ) : ‖(D91 U^2*Q2 U t) f‖ ≤ 12*t*δ := by
  have h1 := D2P2_minus_D2_apply91 U hU ht f hδ
  have h2 := D2P2_minus_D2_apply91 U hU (show 0 < 2*t by positivity) f hδ
  have he : D91 U^2*Q2 U t=D91 U^2*(P2 U t-1)-D91 U^2*(P2 U (2*t)-1) := by
    unfold Q2
    noncomm_ring
  rw [he,ContinuousLinearMap.sub_apply]
  exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

theorem DQ1_small91 (U : End91 E) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t)
    (f : E) {δ : ℝ} (hδ : ‖(D91 U^3) f‖ ≤ δ) : ‖(D91 U*Q1 U t) f‖ ≤ 18*t^3*δ := by
  change ‖D91 U (Q1 U t f)‖ ≤ _
  exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (D91_norm U hU) (Q1_small91 U hU ht f hδ)
    (norm_nonneg _) (by norm_num))).trans_eq (by ring)

theorem D2Q2_small91 (U : End91 E) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t)
    (f : E) {δ : ℝ} (hδ : ‖(D91 U^3) f‖ ≤ δ) : ‖(D91 U^2*Q2 U t) f‖ ≤ 144*t^3*δ := by
  change ‖(D91 U^2) (Q2 U t f)‖ ≤ _
  have hd : ‖D91 U^2‖ ≤ 4 := (norm_pow_le _ _).trans (by nlinarith only [D91_norm U hU,norm_nonneg (D91 U)])
  exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hd (Q2_small91 U hU ht f hδ)
    (norm_nonneg _) (by norm_num))).trans_eq (by ring)

#print axioms DQ1_large91
#print axioms D2Q2_large91
end EHReflect.K91Mixed

/- source K91MixedSteps -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option maxHeartbeats 1000000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]

def smooth1 (U : End91 E) (t : ℝ) := D91 U*P1 U t
def smooth2 (U : End91 E) (t : ℝ) := D91 U^2*P2 U t

theorem smooth1_cross91 (U X : End91 E) (hU : ‖U‖ ≤ 1) (hX : Commute X U) {t : ℝ} (ht : 0 ≤ t) :
    Commute X (smooth1 U t) := by
  unfold smooth1
  rw [P1_kernel U hU ht]
  exact (hX.sub_right (Commute.one_right X)).mul_right (kernelOp_commute91 U X hU hX ht p1Kernel_int)

theorem smooth2_cross91 (U X : End91 E) (hU : ‖U‖ ≤ 1) (hX : Commute X U) {t : ℝ} (ht : 0 ≤ t) :
    Commute X (smooth2 U t) := by
  unfold smooth2
  rw [P2_kernel U hU ht]
  exact ((hX.sub_right (Commute.one_right X)).pow_right 2).mul_right (kernelOp_commute91 U X hU hX ht p2Kernel_int)

theorem smooth11_commute91 (U V : End91 E) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hUV : Commute U V)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Commute (smooth1 U s) (smooth1 V t) :=
  smooth1_cross91 V _ hV (smooth1_cross91 U V hU hUV.symm hs).symm ht

theorem smooth21_commute91 (U V : End91 E) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hUV : Commute U V)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Commute (smooth2 U s) (smooth1 V t) :=
  smooth1_cross91 V _ hV (smooth2_cross91 U V hU hUV.symm hs).symm ht

theorem smooth1_small_norm91 (U : End91 E) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖smooth1 U t‖ ≤ 7/2 := by
  unfold smooth1
  exact (norm_mul_le _ _).trans ((mul_le_mul (D91_norm U hU) (P1_norm91 U hU ht) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))

theorem smooth2_small_norm91 (U : End91 E) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖smooth2 U t‖ ≤ 14 := by
  unfold smooth2
  have h : ‖D91 U^2‖ ≤ 4 := (norm_pow_le (D91 U) 2).trans (by nlinarith only [D91_norm U hU,norm_nonneg (D91 U)])
  exact (norm_mul_le _ _).trans ((mul_le_mul (show ‖D91 U^2‖ ≤ 4 from h) (P2_norm91 U hU ht) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))

theorem smooth1_diff_large91 (U : End91 E) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t) (f : E) {δ : ℝ}
    (hδ : ‖(D91 U^3) f‖ ≤ δ) : ‖(smooth1 U t-smooth1 U (2*t)) f‖ ≤ (11/4)*t^2*δ := by
  rw [show smooth1 U t-smooth1 U (2*t)=D91 U*Q1 U t by unfold smooth1 Q1;noncomm_ring]
  exact DQ1_large91 U hU ht f hδ

theorem smooth1_diff_small91 (U : End91 E) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t) (f : E) {δ : ℝ}
    (hδ : ‖(D91 U^3) f‖ ≤ δ) : ‖(smooth1 U t-smooth1 U (2*t)) f‖ ≤ 18*t^3*δ := by
  rw [show smooth1 U t-smooth1 U (2*t)=D91 U*Q1 U t by unfold smooth1 Q1;noncomm_ring]
  exact DQ1_small91 U hU ht f hδ

theorem smooth2_diff_large91 (U : End91 E) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t) (f : E) {δ : ℝ}
    (hδ : ‖(D91 U^3) f‖ ≤ δ) : ‖(smooth2 U t-smooth2 U (2*t)) f‖ ≤ 12*t*δ := by
  rw [show smooth2 U t-smooth2 U (2*t)=D91 U^2*Q2 U t by unfold smooth2 Q2;noncomm_ring]
  exact D2Q2_large91 U hU ht f hδ

theorem smooth2_diff_small91 (U : End91 E) (hU : ‖U‖ ≤ 1) {t : ℝ} (ht : 0 < t) (f : E) {δ : ℝ}
    (hδ : ‖(D91 U^3) f‖ ≤ δ) : ‖(smooth2 U t-smooth2 U (2*t)) f‖ ≤ 144*t^3*δ := by
  rw [show smooth2 U t-smooth2 U (2*t)=D91 U^2*Q2 U t by unfold smooth2 Q2;noncomm_ring]
  exact D2Q2_small91 U hU ht f hδ

theorem mixed3_step_large91 (U V W : End91 E) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hW : ‖W‖ ≤ 1)
    (hUV : Commute U V) (hUW : Commute U W) (hVW : Commute V W)
    {t : ℝ} (ht : 0 < t) (f : E) {δ : ℝ}
    (h1 : ‖(D91 U^3) f‖ ≤ δ) (h2 : ‖(D91 V^3) f‖ ≤ δ) (h3 : ‖(D91 W^3) f‖ ≤ δ) :
    ‖(smooth1 U t*smooth1 V t*smooth1 W t) f-
      (smooth1 U (2*t)*smooth1 V (2*t)*smooth1 W (2*t)) f‖ ≤ (1617/4:ℝ)*δ := by
  have ht2 : 0 < 2*t := by positivity
  have hle : 7/(2*t) ≤ (7:ℝ)/t := by
    apply (div_le_div_iff₀ ht2 ht).2
    linarith
  refine (mixed_product3_apply91 _ _ _ _ _ _ f
    (smooth11_commute91 U V hU hV hUV ht.le ht.le)
    (smooth11_commute91 U W hU hW hUW ht.le ht.le)
    (smooth11_commute91 U V hU hV hUV ht2.le ht.le)
    (smooth11_commute91 U W hU hW hUW ht2.le ht.le)
    (smooth11_commute91 V W hV hW hVW ht.le ht.le)
    (smooth11_commute91 V W hV hW hVW ht2.le ht.le)
    ((D_P1_norm91 U hU ht2).trans hle) (D_P1_norm91 V hV ht)
    ((D_P1_norm91 V hV ht2).trans hle) (D_P1_norm91 W hW ht)
    (smooth1_diff_large91 U hU ht f h1) (smooth1_diff_large91 V hV ht f h2) (smooth1_diff_large91 W hW ht f h3)).trans_eq ?_
  field_simp
  ring

theorem mixed3_step_small91 (U V W : End91 E) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hW : ‖W‖ ≤ 1)
    (hUV : Commute U V) (hUW : Commute U W) (hVW : Commute V W)
    {t : ℝ} (ht : 0 < t) (f : E) {δ : ℝ}
    (h1 : ‖(D91 U^3) f‖ ≤ δ) (h2 : ‖(D91 V^3) f‖ ≤ δ) (h3 : ‖(D91 W^3) f‖ ≤ δ) :
    ‖(smooth1 U t*smooth1 V t*smooth1 W t) f-
      (smooth1 U (2*t)*smooth1 V (2*t)*smooth1 W (2*t)) f‖ ≤ (1323/2:ℝ)*t^3*δ := by
  have ht2 : 0 < 2*t := by positivity
  refine (mixed_product3_apply91 _ _ _ _ _ _ f
    (smooth11_commute91 U V hU hV hUV ht.le ht.le)
    (smooth11_commute91 U W hU hW hUW ht.le ht.le)
    (smooth11_commute91 U V hU hV hUV ht2.le ht.le)
    (smooth11_commute91 U W hU hW hUW ht2.le ht.le)
    (smooth11_commute91 V W hV hW hVW ht.le ht.le)
    (smooth11_commute91 V W hV hW hVW ht2.le ht.le)
    (smooth1_small_norm91 U hU ht2.le) (smooth1_small_norm91 V hV ht.le)
    (smooth1_small_norm91 V hV ht2.le) (smooth1_small_norm91 W hW ht.le)
    (smooth1_diff_small91 U hU ht f h1) (smooth1_diff_small91 V hV ht f h2) (smooth1_diff_small91 W hW ht f h3)).trans_eq ?_
  ring

theorem mixed21_step_large91 (U V : End91 E) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1)
    (hUV : Commute U V) {t : ℝ} (ht : 0 < t) (f : E) {δ : ℝ}
    (h1 : ‖(D91 U^3) f‖ ≤ δ) (h2 : ‖(D91 V^3) f‖ ≤ δ) :
    ‖(smooth2 U t*smooth1 V t) f-(smooth2 U (2*t)*smooth1 V (2*t)) f‖ ≤ (523/4:ℝ)*δ := by
  have ht2 : 0 < 2*t := by positivity
  have hle : 17/(2*t)^2 ≤ (17:ℝ)/t^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [sq_nonneg t]
  refine (mixed_product2_apply91 _ _ _ _ f
    (smooth21_commute91 U V hU hV hUV ht.le ht.le)
    (smooth21_commute91 U V hU hV hUV ht2.le ht.le)
    ((D2_P2_norm91 U hU ht2).trans hle) (D_P1_norm91 V hV ht)
    (smooth2_diff_large91 U hU ht f h1) (smooth1_diff_large91 V hV ht f h2)).trans_eq ?_
  field_simp
  ring

theorem mixed21_step_small91 (U V : End91 E) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1)
    (hUV : Commute U V) {t : ℝ} (ht : 0 < t) (f : E) {δ : ℝ}
    (h1 : ‖(D91 U^3) f‖ ≤ δ) (h2 : ‖(D91 V^3) f‖ ≤ δ) :
    ‖(smooth2 U t*smooth1 V t) f-(smooth2 U (2*t)*smooth1 V (2*t)) f‖ ≤ 756*t^3*δ := by
  have ht2 : 0 < 2*t := by positivity
  refine (mixed_product2_apply91 _ _ _ _ f
    (smooth21_commute91 U V hU hV hUV ht.le ht.le)
    (smooth21_commute91 U V hU hV hUV ht2.le ht.le)
    (smooth2_small_norm91 U hU ht2.le) (smooth1_small_norm91 V hV ht.le)
    (smooth2_diff_small91 U hU ht f h1) (smooth1_diff_small91 V hV ht f h2)).trans_eq ?_
  ring

#print axioms mixed3_step_large91
#print axioms mixed21_step_small91
end EHReflect.K91Mixed

/- source K91MixedGlobal -/
noncomputable section
namespace EHReflect.K91Mixed
open Filter
open scoped Topology
set_option maxHeartbeats 300000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]

theorem smooth1_limit91 (U : End91 E) (hU : ‖U‖ ≤ 1) :
    Tendsto (fun n : ℕ=>smooth1 U ((1/2:ℝ)^n)) atTop (𝓝 (D91 U)) := by
  rw [←tendsto_sub_nhds_zero_iff]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  have hh : Tendsto (fun n : ℕ=> 16*((1/2:ℝ)^n)^3) atTop (𝓝 0) := by simpa using (hl.pow 3).const_mul 16
  apply squeeze_zero (fun _=>norm_nonneg _) (fun n=>?_) hh
  have ht : 0 < (1/2:ℝ)^n := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [show smooth1 U ((1/2:ℝ)^n)-D91 U=D91 U*(P1 U ((1/2:ℝ)^n)-1) by unfold smooth1; noncomm_ring]
  change ‖D91 U ((P1 U ((1/2:ℝ)^n)-1) f)‖ ≤ _
  have hD : ‖D91 U^3‖ ≤ 8 :=
    (norm_pow_le _ _).trans (by
      have hn := D91_norm U hU
      exact (pow_le_pow_left₀ (norm_nonneg _) hn _).trans_eq (by norm_num))
  have hp : ‖(D91 U^3) f‖ ≤ 8*‖f‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (D91_norm U hU) (P1_minus_id_apply91 U hU ht f hp) (norm_nonneg _) (by norm_num))).trans_eq (by ring)

theorem smooth2_limit91 (U : End91 E) (hU : ‖U‖ ≤ 1) :
    Tendsto (fun n : ℕ=>smooth2 U ((1/2:ℝ)^n)) atTop (𝓝 (D91 U^2)) := by
  rw [←tendsto_sub_nhds_zero_iff]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  have hh : Tendsto (fun n : ℕ=> 128*((1/2:ℝ)^n)^3) atTop (𝓝 0) := by simpa using (hl.pow 3).const_mul 128
  apply squeeze_zero (fun _=>norm_nonneg _) (fun n=>?_) hh
  have ht : 0 < (1/2:ℝ)^n := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [show smooth2 U ((1/2:ℝ)^n)-D91 U^2=D91 U^2*(P2 U ((1/2:ℝ)^n)-1) by unfold smooth2; noncomm_ring]
  change ‖(D91 U^2) ((P2 U ((1/2:ℝ)^n)-1) f)‖ ≤ _
  have hD2 : ‖D91 U^2‖ ≤ 4 := (norm_pow_le _ _).trans (by nlinarith only [D91_norm U hU,norm_nonneg (D91 U)])
  have hD : ‖D91 U^3‖ ≤ 8 :=
    (norm_pow_le _ _).trans (by
      have hn := D91_norm U hU
      exact (pow_le_pow_left₀ (norm_nonneg _) hn _).trans_eq (by norm_num))
  have hp : ‖(D91 U^3) f‖ ≤ 8*‖f‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hD2 (P2_minus_id_apply91 U hU ht f hp) (norm_nonneg _) (by norm_num))).trans_eq (by ring)

theorem mixed3_global91 (U V W : End91 E) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hW : ‖W‖ ≤ 1)
    (hUV : Commute U V) (hUW : Commute U W) (hVW : Commute V W)
    (f : E) {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : ‖(D91 U^3) f‖ ≤ δ) (h2 : ‖(D91 V^3) f‖ ≤ δ) (h3 : ‖(D91 W^3) f‖ ≤ δ)
    (L : ℕ) (hL : ‖f‖ ≤ δ*(2:ℝ)^(3*L)) :
    ‖(D91 U*D91 V*D91 W) f‖ ≤ 512*((L:ℝ)+1)*δ := by
  let v := fun n : ℕ=>(smooth1 U ((2:ℝ)^n)*smooth1 V ((2:ℝ)^n)*smooth1 W ((2:ℝ)^n)) f
  let u := fun n : ℕ=>(smooth1 U ((1/2:ℝ)^n)*smooth1 V ((1/2:ℝ)^n)*smooth1 W ((1/2:ℝ)^n)) f
  apply mixed3_telescope (v:=v) (u:=u) hδ L
  · rfl
  · intro j hj
    have h := mixed3_step_large91 U V W hU hV hW hUV hUW hVW (show 0 < (2:ℝ)^j by positivity) f h1 h2 h3
    simpa [v,pow_succ,mul_comm (2:ℝ)] using h
  · let t := (2:ℝ)^L
    have ht : 0 < t := by positivity
    have hn : ‖smooth1 U t*smooth1 V t*smooth1 W t‖ ≤ (7/t)*(7/t)*(7/t) :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (D_P1_norm91 U hU ht) (D_P1_norm91 V hV ht) (norm_nonneg _) (by positivity)))
        (D_P1_norm91 W hW ht) (norm_nonneg _) (by positivity))
    change ‖(smooth1 U t*smooth1 V t*smooth1 W t) f‖ ≤ _
    have hL' : ‖f‖ ≤ δ*t^3 := by simpa [t,←pow_mul',mul_comm] using hL
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hn hL' (norm_nonneg _) (by positivity))).trans_eq (by field_simp; ring)
  · intro j
    have h := mixed3_step_small91 U V W hU hV hW hUV hUW hVW
      (show 0 < (1/2:ℝ)^(j+1) by positivity) f h1 h2 h3
    have he : 2*(1/2:ℝ)^(j+1)=(1/2:ℝ)^j := by rw [pow_succ]; ring
    rw [he] at h
    change ‖u (j+1)-u j‖ ≤ _
    refine h.trans_eq ?_
    rw [←pow_mul, Nat.mul_comm (j+1) 3, pow_mul]
    norm_num [one_div_pow]
    ring
  · exact ((ContinuousLinearMap.apply ℝ E f).continuous.tendsto _).comp
      (((smooth1_limit91 U hU).mul (smooth1_limit91 V hV)).mul (smooth1_limit91 W hW))

theorem mixed21_global91 (U V : End91 E) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1)
    (hUV : Commute U V)
    (f : E) {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : ‖(D91 U^3) f‖ ≤ δ) (h2 : ‖(D91 V^3) f‖ ≤ δ)
    (L : ℕ) (hL : ‖f‖ ≤ δ*(2:ℝ)^(3*L)) :
    ‖(D91 U^2*D91 V) f‖ ≤ 256*((L:ℝ)+1)*δ := by
  let v := fun n : ℕ=>(smooth2 U ((2:ℝ)^n)*smooth1 V ((2:ℝ)^n)) f
  let u := fun n : ℕ=>(smooth2 U ((1/2:ℝ)^n)*smooth1 V ((1/2:ℝ)^n)) f
  apply mixed21_telescope (v:=v) (u:=u) hδ L
  · rfl
  · intro j hj
    have h := mixed21_step_large91 U V hU hV hUV (show 0 < (2:ℝ)^j by positivity) f h1 h2
    simpa [v,pow_succ,mul_comm (2:ℝ)] using h
  · let t := (2:ℝ)^L
    have ht : 0 < t := by positivity
    have hn : ‖smooth2 U t*smooth1 V t‖ ≤ (17/t^2)*(7/t) :=
      (norm_mul_le _ _).trans (mul_le_mul (D2_P2_norm91 U hU ht)
        (D_P1_norm91 V hV ht) (norm_nonneg _) (by positivity))
    change ‖(smooth2 U t*smooth1 V t) f‖ ≤ _
    have hL' : ‖f‖ ≤ δ*t^3 := by simpa [t,←pow_mul',mul_comm] using hL
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hn hL' (norm_nonneg _) (by positivity))).trans_eq (by field_simp; ring)
  · intro j
    have h := mixed21_step_small91 U V hU hV hUV
      (show 0 < (1/2:ℝ)^(j+1) by positivity) f h1 h2
    have he : 2*(1/2:ℝ)^(j+1)=(1/2:ℝ)^j := by rw [pow_succ]; ring
    rw [he] at h
    change ‖u (j+1)-u j‖ ≤ _
    refine h.trans_eq ?_
    rw [←pow_mul, Nat.mul_comm (j+1) 3, pow_mul]
    norm_num [one_div_pow]
    ring
  · exact ((ContinuousLinearMap.apply ℝ E f).continuous.tendsto _).comp
      ((smooth2_limit91 U hU).mul (smooth1_limit91 V hV))

#print axioms mixed21_global91
#print axioms mixed3_global91
end EHReflect.K91Mixed

/- source K91ExpTailAbstract -/
noncomputable section
namespace EHReflect.K91Mixed
open NormedSpace Filter
open scoped Topology
set_option maxHeartbeats 300000
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem poisson_weight_sum91 (s : ℝ) :
    HasSum (fun n : ℕ => (n:ℝ)*((n.factorial:ℝ)⁻¹*s^n)) (s*Real.exp s) := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) s
  rw [←Real.exp_eq_exp_ℝ] at hs
  have hs' := hs.mul_left s
  have he : ∀ n : ℕ, ((n+1:ℕ):ℝ)*((((n+1).factorial:ℝ)⁻¹)*s^(n+1)) =
      s*((n.factorial:ℝ)⁻¹*s^n) := by
    intro n
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    have hp : (n.factorial:ℝ)≠0 := by positivity
    field_simp
    ring
  have htail : HasSum (fun n : ℕ => ((n+1:ℕ):ℝ)*((((n+1).factorial:ℝ)⁻¹)*s^(n+1))) (s*Real.exp s) := by
    simpa only [he,smul_eq_mul] using hs'
  simpa only [Finset.sum_range_one,Nat.cast_zero,zero_mul,add_zero] using
    (hasSum_nat_add_iff (f:=fun n : ℕ=>(n:ℝ)*((n.factorial:ℝ)⁻¹*s^n)) 1).mp htail

theorem exp_tail_abstract91 (U P Q : A) (s c : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (h : ∀ n : ℕ, ‖P*U^n*Q‖ ≤ (n:ℝ)*c) :
    ‖P*NormedSpace.exp ℝ (s • (U-1))*Q‖ ≤ s*c := by
  have he : s • (U-1)=s • U+algebraMap ℝ A (-s) := by
    rw [Algebra.algebraMap_eq_smul_one,neg_smul,smul_sub,sub_eq_add_neg]
  rw [he,NormedSpace.exp_add_of_commute (Algebra.commute_algebraMap_right _ _),exp_algebraMap_real]
  rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,mul_smul_comm,smul_mul_assoc,norm_smul,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) (s • U)
  have hs' := (hsum.mul_left P).mul_right Q
  rw [←hs'.tsum_eq]
  have hnorm : ∀ n : ℕ, ‖P*((n.factorial:ℝ)⁻¹ • (s • U)^n)*Q‖ ≤ (n:ℝ)*((n.factorial:ℝ)⁻¹*s^n)*c := by
    intro n
    rw [smul_pow,smul_smul,mul_smul_comm,smul_mul_assoc,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (h n) (show 0 ≤ (n.factorial:ℝ)⁻¹*s^n by positivity)
    exact hh.trans_eq (by ring)
  have hspos := (poisson_weight_sum91 s).mul_right c
  have hsn : Summable (fun n : ℕ=>‖P*((n.factorial:ℝ)⁻¹ • (s • U)^n)*Q‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hnorm hspos.summable
  refine (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsn).trans
    (Summable.tsum_le_tsum hnorm hsn hspos.summable)) (Real.exp_nonneg _)).trans_eq ?_
  rw [hspos.tsum_eq]
  calc
    _ = s*c*(Real.exp s*Real.exp (-s)) := by ring
    _ = _ := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

#print axioms exp_tail_abstract91
end EHReflect.K91Mixed

/- source K91ProjectionProduct -/
noncomputable section
namespace EHReflect.K91Mixed
set_option maxHeartbeats 200000
variable {A : Type*} [NormedRing A]

theorem local_product2_91 (P Q R Pm Qm X Y : A)
    (hsplit : Pm+Qm=1)
    {a b c d : ℝ} (ha : ‖P*X‖ ≤ a) (hb : ‖Y*R‖ ≤ b)
    (hc : ‖P*X*Qm‖ ≤ c) (hd : ‖Pm*Y*R‖ ≤ d) :
    ‖P*X*Y*R‖ ≤ a*d+c*b := by
  have h : P*X*Y*R=(P*X)*(Pm*Y*R)+(P*X*Qm)*(Y*R) := by
    calc
      _ = (P*X)*(1:A)*Y*R := by simp [mul_assoc]
      _ = _ := by rw [←hsplit]; noncomm_ring
  rw [h]
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul ha hd (norm_nonneg _) ha0))
    ((norm_mul_le _ _).trans (mul_le_mul hc hb (norm_nonneg _) hc0)))

theorem local_product3_91 (P0 P1 Q1 P2 Q2 Q3 X Y Z : A)
    (hs1 : P1+Q1=1) (hs2 : P2+Q2=1)
    {a b c ex ey ez : ℝ}
    (ha : ‖P0*X‖ ≤ a) (hb : ‖Y‖ ≤ b) (hc : ‖Z*Q3‖ ≤ c)
    (hP1 : ‖P1‖ ≤ 1) (hP2 : ‖P2‖ ≤ 1)
    (hx : ‖P0*X*Q1‖ ≤ ex) (hy : ‖P1*Y*Q2‖ ≤ ey)
    (hz : ‖P2*Z*Q3‖ ≤ ez) :
    ‖P0*X*Y*Z*Q3‖ ≤ a*b*ez+a*ey*c+ex*b*c := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have hex0 : 0 ≤ ex := (norm_nonneg _).trans hx
  have hey0 : 0 ≤ ey := (norm_nonneg _).trans hy
  have hez0 : 0 ≤ ez := (norm_nonneg _).trans hz
  have hXY : ‖P1*Y‖ ≤ b := (norm_mul_le _ _).trans
    ((mul_le_mul hP1 hb (norm_nonneg _) zero_le_one).trans_eq (one_mul b))
  have hYz : ‖(Y*Z)*Q3‖ ≤ b*c := by
    rw [mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul hb hc (norm_nonneg _) hb0)
  have hInner : ‖P1*Y*Z*Q3‖ ≤ b*ez+ey*c :=
    local_product2_91 P1 Q2 Q3 P2 Q2 Y Z hs2 hXY hc hy hz
  have h : P0*X*Y*Z*Q3 = (P0*X)*(P1*Y*Z*Q3)+(P0*X*Q1)*(Y*Z*Q3) := by
    calc
      _ = (P0*X)*(1:A)*Y*Z*Q3 := by simp [mul_assoc]
      _ = _ := by rw [←hs1]; noncomm_ring
  rw [h]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul ha hInner (norm_nonneg _) ha0))
    ((norm_mul_le _ _).trans (mul_le_mul hx hYz (norm_nonneg _) hex0))).trans_eq ?_)
  ring

#print axioms local_product3_91
end EHReflect.K91Mixed

/- source K91KernelTail -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option maxHeartbeats 300000
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem kernel_tail91 (U P Q : A) (hU : ‖U‖ ≤ 1) {t c : ℝ}
    (ht : 0 ≤ t) (hc : 0 ≤ c) {k : ℝ→ℝ}
    (hk : IntegrableOn k (Ioi 0)) (hks : IntegrableOn (fun s=>s*|k s|) (Ioi 0))
    (h : ∀ n : ℕ, ‖P*U^n*Q‖ ≤ (n:ℝ)*c) :
    ‖P*kernelOp U t k*Q‖ ≤ t*c*(∫ s in Ioi 0,s*|k s|) := by
  let F := fun s : ℝ=>k s • NormedSpace.exp ℝ (s • (t • (U-1)))
  have hF : IntegrableOn F (Ioi 0) := kernelOp_integrable U hU ht hk
  have hL : IntegrableOn (fun s=>P*F s) (Ioi 0) := hF.const_mul _
  have hR : IntegrableOn (fun s=>P*F s*Q) (Ioi 0) := hL.mul_const _
  have he : P*kernelOp U t k*Q=∫ s in Ioi 0,P*F s*Q := by
    unfold kernelOp
    rw [←integral_const_mul_of_integrable hF,←integral_mul_const_of_integrable hL]
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono_ae hR.norm (hks.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change ‖P*(k s • NormedSpace.exp ℝ (s • (t • (U-1))))*Q‖ ≤ _
  rw [mul_smul_comm,smul_mul_assoc,norm_smul,Real.norm_eq_abs,smul_smul]
  refine (mul_le_mul_of_nonneg_left (exp_tail_abstract91 U P Q (s*t) c (mul_nonneg hs.le ht) hc h) (abs_nonneg _)).trans_eq ?_
  ring

#print axioms kernel_tail91
end EHReflect.K91Mixed

/- source K91GammaMoment -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Finset
set_option maxHeartbeats 300000

theorem weightedGammaAbs91 {p : ℝ→ℝ} (hp : Measurable p)
    {K : ℝ} (hI : IntegrableOn (fun x=>Real.exp (-x)*(p x)^2) (Ioi 0))
    (hK : ∫ x in Ioi 0, Real.exp (-x)*(p x)^2=K) :
    IntegrableOn (fun x=>x*|Real.exp (-x)*p x|) (Ioi 0) ∧
      (∫ x in Ioi 0,x*|Real.exp (-x)*p x|) ≤ (K+2)/2 := by
  let major := fun x:ℝ=>(Real.exp (-x)*(p x)^2+gammaMon 2 x)/2
  have hmajor : IntegrableOn major (Ioi 0) := (hI.add (gammaMon_integrable 2)).div_const _
  have hpt : ∀ x∈Ioi (0:ℝ), x*|Real.exp (-x)*p x| ≤ major x := by
    intro x hx
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    unfold major gammaMon
    have h : x*|p x| ≤ ((p x)^2+x^2)/2 := by
      nlinarith only [sq_nonneg (|p x|-x),sq_abs (p x)]
    calc
      _ = Real.exp (-x)*(x*|p x|) := by ring
      _ ≤ Real.exp (-x)*(((p x)^2+x^2)/2) :=
        mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
      _ = _ := by ring
  have hm : IntegrableOn (fun x=>x*|Real.exp (-x)*p x|) (Ioi 0) := by
    apply hmajor.mono' (measurable_id.mul (continuous_abs.measurable.comp ((Real.measurable_exp.comp measurable_neg).mul hp))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx.le (abs_nonneg _))]
    exact hpt x hx
  refine ⟨hm,?_⟩
  have h := integral_mono_ae hm hmajor (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hpt x hx)
  unfold major at h
  rw [integral_div,integral_add hI (gammaMon_integrable 2),hK,gammaMon_integral] at h
  norm_num [Nat.factorial] at h
  exact h

theorem dr3_L2_91 : ∫ x in Ioi (0:ℝ), Real.exp (-x)*(x-x^2/2)^2=2 := by
  have he : (fun x : ℝ=>Real.exp (-x)*(x-x^2/2)^2)=gammaPoly [0,0,1,-1,1/4] := by
    funext x
    norm_num [gammaPoly,gammaMon,sum_range_succ]
    ring
  rw [he,gammaPoly_integral]
  norm_num [gammaEval,sum_range_succ,Nat.factorial]

theorem weighted_p1_91 :
    IntegrableOn (fun x=>x*|p1Kernel91 x|) (Ioi 0) ∧
      (∫ x in Ioi 0,x*|p1Kernel91 x|) ≤ 5/2 := by
  have hI : IntegrableOn (fun x:ℝ=>Real.exp (-x)*(3-3*x+x^2/2)^2) (Ioi 0) := by
    have he : (fun x : ℝ=>Real.exp (-x)*(3-3*x+x^2/2)^2)=gammaPoly [9,-18,12,-3,1/4] := by
      funext x
      norm_num [gammaPoly,gammaMon,sum_range_succ]
      ring
    rw [he]
    exact gammaPoly_integrable _
  have h := weightedGammaAbs91 (by fun_prop) hI p1_L2
  norm_num [p1Kernel91] at h ⊢
  exact h

theorem weighted_dp1_91 :
    IntegrableOn (fun x=>x*|dp1Kernel91 x|) (Ioi 0) ∧
      (∫ x in Ioi 0,x*|dp1Kernel91 x|) ≤ 8 := by
  have hI : IntegrableOn (fun x:ℝ=>Real.exp (-x)*(-6+4*x-x^2/2)^2) (Ioi 0) := by
    have he : (fun x : ℝ=>Real.exp (-x)*(-6+4*x-x^2/2)^2)=gammaPoly [36,-48,22,-4,1/4] := by
      funext x
      norm_num [gammaPoly,gammaMon,sum_range_succ]
      ring
    rw [he]
    exact gammaPoly_integrable _
  have h := weightedGammaAbs91 (by fun_prop) hI dp1_L2
  norm_num [dp1Kernel91] at h ⊢
  exact h

theorem weighted_p2_91 :
    IntegrableOn (fun x=>x*|p2Kernel91 x|) (Ioi 0) ∧
      (∫ x in Ioi 0,x*|p2Kernel91 x|) ≤ 7 := by
  have hI : IntegrableOn (fun x:ℝ=>Real.exp (-x)*(6*x-4*x^2+x^3/2)^2) (Ioi 0) := by
    have he : (fun x : ℝ=>Real.exp (-x)*(6*x-4*x^2+x^3/2)^2)=gammaPoly [0,0,36,-48,22,-4,1/4] := by
      funext x
      norm_num [gammaPoly,gammaMon,sum_range_succ]
      ring
    rw [he]
    exact gammaPoly_integrable _
  have h := weightedGammaAbs91 (by fun_prop) hI p2_L2
  norm_num [p2Kernel91] at h ⊢
  exact h

theorem weighted_d2p2_91 :
    IntegrableOn (fun x=>x*|d2p2Kernel91 x|) (Ioi 0) ∧
      (∫ x in Ioi 0,x*|d2p2Kernel91 x|) ≤ 54 := by
  have hI : IntegrableOn (fun x:ℝ=>Real.exp (-x)*(-20+25*x-7*x^2+x^3/2)^2) (Ioi 0) := by
    have he : (fun x : ℝ=>Real.exp (-x)*(-20+25*x-7*x^2+x^3/2)^2)=gammaPoly [400,-1000,905,-370,74,-7,1/4] := by
      funext x
      norm_num [gammaPoly,gammaMon,sum_range_succ]
      ring
    rw [he]
    exact gammaPoly_integrable _
  have h := weightedGammaAbs91 (by fun_prop) hI d2p2_L2
  norm_num [d2p2Kernel91] at h ⊢
  exact h

theorem weighted_dr3_91 :
    IntegrableOn (fun x=>x*|dr3Kernel91 x|) (Ioi 0) ∧
      (∫ x in Ioi 0,x*|dr3Kernel91 x|) ≤ 2 := by
  have hI : IntegrableOn (fun x:ℝ=>Real.exp (-x)*(x-x^2/2)^2) (Ioi 0) := by
    have he : (fun x : ℝ=>Real.exp (-x)*(x-x^2/2)^2)=gammaPoly [0,0,1,-1,1/4] := by
      funext x
      norm_num [gammaPoly,gammaMon,sum_range_succ]
      ring
    rw [he]
    exact gammaPoly_integrable _
  have h := weightedGammaAbs91 (by fun_prop) hI dr3_L2_91
  norm_num [dr3Kernel91] at h ⊢
  exact h

theorem weighted_d2r3_91 :
    IntegrableOn (fun x=>x*|d2r3Kernel91 x|) (Ioi 0) ∧
      (∫ x in Ioi 0,x*|d2r3Kernel91 x|) ≤ 3/2 := by
  have hI : IntegrableOn (fun x:ℝ=>Real.exp (-x)*(1-2*x+x^2/2)^2) (Ioi 0) := by
    have he : (fun x : ℝ=>Real.exp (-x)*(1-2*x+x^2/2)^2)=gammaPoly [1,-4,5,-2,1/4] := by
      funext x
      norm_num [gammaPoly,gammaMon,sum_range_succ]
      ring
    rw [he]
    exact gammaPoly_integrable _
  have h := weightedGammaAbs91 (by fun_prop) hI d2r3_L2
  norm_num [d2r3Kernel91] at h ⊢
  exact h

#print axioms weightedGammaAbs91
#print axioms weighted_d2r3_91
end EHReflect.K91Mixed

/- source K91LocalizedTelescope -/
noncomputable section
namespace EHReflect.K91Mixed
open Filter
open scoped Topology
set_option maxHeartbeats 200000
variable {E : Type*} [NormedAddCommGroup E]

theorem localized3_telescope91 {v u : ℕ→E} {w : E} {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ)
    (hjoin : u 0=v 0)
    (hlarge : ∀ j < L, ‖v j-v (j+1)‖ ≤ (1617/4+1:ℝ)*δ)
    (hend : ‖v L‖ ≤ 343*δ)
    (hsmall : ∀ j, ‖u (j+1)-u j‖ ≤ (1323/2+1:ℝ)*δ/(8:ℝ)^(j+1))
    (hlim : Tendsto u atTop (𝓝 w)) :
    ‖w‖ ≤ 513*((L:ℝ)+1)*δ := by
  have h1 := dyadic_large hδ (by norm_num : (0:ℝ) ≤ 1617/4+1) hlarge hend
  have h2 := dyadic_small hδ (by norm_num : (0:ℝ) ≤ 1323/2+1) hsmall hlim
  rw [hjoin] at h2
  have hnorm : ‖w‖ ≤ ‖w-v 0‖+‖v 0‖ := by simpa using norm_add_le (w-v 0) (v 0)
  refine hnorm.trans ((add_le_add h2 h1).trans ?_)
  nlinarith only [hδ,mul_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L) hδ]

theorem localized21_telescope91 {v u : ℕ→E} {w : E} {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ)
    (hjoin : u 0=v 0)
    (hlarge : ∀ j < L, ‖v j-v (j+1)‖ ≤ (523/4+1:ℝ)*δ)
    (hend : ‖v L‖ ≤ 119*δ)
    (hsmall : ∀ j, ‖u (j+1)-u j‖ ≤ 757*δ/(8:ℝ)^(j+1))
    (hlim : Tendsto u atTop (𝓝 w)) :
    ‖w‖ ≤ 513*((L:ℝ)+1)*δ := by
  have h1 := dyadic_large hδ (by norm_num : (0:ℝ) ≤ 523/4+1) hlarge hend
  have h2 := dyadic_small hδ (by norm_num : (0:ℝ) ≤ 757) hsmall hlim
  rw [hjoin] at h2
  have hnorm : ‖w‖ ≤ ‖w-v 0‖+‖v 0‖ := by simpa using norm_add_le (w-v 0) (v 0)
  refine hnorm.trans ((add_le_add h2 h1).trans ?_)
  nlinarith only [hδ,mul_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L) hδ]

theorem local_rank_leak_numeric91 :
    23*(2:ℝ)^20*((2:ℝ)^91+1)/(2:ℝ)^130 < 1 := by norm_num

#print axioms localized3_telescope91
#print axioms local_rank_leak_numeric91
end EHReflect.K91Mixed

/- source K91MarkKernelTail -/
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter
open scoped ENNReal
set_option maxHeartbeats 200000

def rankP91 (b r : ℕ) : MarkLp b →L[ℝ] MarkLp b :=
  projectCLM91 (rankLow91 b r) (rankLow_meas91 b r)
def rankQ91 (b r : ℕ) : MarkLp b →L[ℝ] MarkLp b :=
  projectCLM91 (rankLow91 b r)ᶜ (rankLow_meas91 b r).compl

theorem rankP_norm91 (b r : ℕ) : ‖rankP91 b r‖ ≤ 1 := projectCLM_norm91 _ _
theorem rankQ_norm91 (b r : ℕ) : ‖rankQ91 b r‖ ≤ 1 := projectCLM_norm91 _ _
theorem rankPQ_split91 (b r : ℕ) : rankP91 b r+rankQ91 b r=1 := by
  apply ContinuousLinearMap.ext
  intro f
  exact projectCLM_split91 _ _ f

theorem markedKernelTail91 (b : ℕ) (i : Fin 3) (hi : i.val ≤ b) (r g : ℕ) (hg : 0 < g)
    {t : ℝ} (ht : 0 ≤ t) {k : ℝ→ℝ} (hk : IntegrableOn k (Ioi 0))
    (hks : IntegrableOn (fun s=>s*|k s|) (Ioi 0)) :
    ‖rankP91 b r*kernelOp (markUCLM91 b i hi) t k*rankQ91 b (r+g)‖ ≤ t/(2:ℝ)^g*(∫ s in Ioi 0,s*|k s|) := by
  letI : Nontrivial (MarkLp b) := markLp_nontrivial91 b
  have h := kernel_tail91 (markUCLM91 b i hi) (rankP91 b r) (rankQ91 b (r+g))
    (markUCLM_norm91 b i hi) ht (show 0 ≤ (1:ℝ)/(2:ℝ)^g by positivity) hk hks
      (fun n=>by simpa [rankP91,rankQ91,div_eq_mul_inv,mul_assoc] using markU_pow_tail91 i hi n r g hg)
  exact h.trans_eq (by ring)

#print axioms rankPQ_split91
#print axioms markedKernelTail91
end EHReflect.K91Mixed
