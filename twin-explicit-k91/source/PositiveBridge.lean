import EHReflect.ABudgetQuarterJoin
import EHReflect.QuantBranch
import Mathlib.Analysis.SpecialFunctions.Integrals
noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Moments Moments.Completion
open scoped ContDiff
set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem branchAlmost {a : Parts → ℝ} (hp : Almost (fun t => 0≤a t)) : Almost (fun t => 0≤branch 0 a t) := by
  intro n
  filter_upwards [simplex_box n (s:=1) le_rfl, ae_fork (Nat.zero_le n) zero_le_one le_rfl (hp (n+1))] with t ht h
  rw [branch,intervalIntegral.integral_of_le (ht.2.coord 0).1]
  exact integral_nonneg_of_ae h

theorem rank3_error_upper {a : Parts → ℝ} {M C b : ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    (hp : Almost (fun t => 0≤a t)) (hCb : 0≤C*b)
    (h₂ : Almost (fun t => |error (error (signed M a)) t|≤C*b)) :
    ∀ᵐ t ∂simplex 2 1, firstVal t*error (signed M a) t≤firstVal t*a t+C*b := by
  filter_upwards [simplex_box 2 (s:=1) le_rfl,hp 2,branchAlmost (branchAlmost hp) 2,h₂ 2] with t ht hp' hbp he
  cases t with
  | nil => simp at ht
  | cons y l =>
    obtain ⟨hy,hl⟩ := List.forall_mem_cons.mp ht.2
    rw [error_signed ha M hy hl,error_twice ha hs M hy hl] at *
    have hlen : (y::l).length=3 := ht.1
    rw [hlen] at he ⊢
    simp only [firstVal,List.getD_cons_zero] at *
    norm_num at he ⊢
    have hA := (abs_le.mp he).2
    unfold quad cubic at *
    simp only [firstVal,List.getD_cons_zero] at *
    nlinarith only [hA,hbp,hCb,mul_nonneg hy.1 hp',mul_nonneg (sub_nonneg.mpr hy.2) (mul_nonneg hy.1 hp')]

theorem integral_mono_Ioc {f g : ℝ → ℝ} {x y : ℝ} (hxy : x≤y)
    (hf : IntervalIntegrable f volume x y) (hg : IntervalIntegrable g volume x y)
    (h : f≤ᵐ[volume.restrict (Ioc x y)] g) : (∫ t in x..y,f t)≤∫ t in x..y,g t := by
  rw [intervalIntegral.integral_of_le hxy,intervalIntegral.integral_of_le hxy]
  exact setIntegral_mono_ae_restrict hf.1 hg.1 h

theorem rank2_branch_upper {a : Parts → ℝ} {M C b : ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    (hp : Almost (fun t => 0≤a t)) (hb : 0<b) (hC : 0≤C)
    (he : Almost (fun t => |error (signed M a) t|≤C))
    (h₂ : Almost (fun t => |error (error (signed M a)) t|≤C*b)) :
    ∀ᵐ t ∂simplex 1 1, b≤firstVal t →
      branch 0 (error (signed M a)) t ≤ C*b*(1+Real.log (1/b)) + branch 0 a t := by
  let e := error (signed M a)
  have hE := (signed_all ha M).error_all
  have h3 := rank3_error_upper ha hs hp (mul_nonneg hC hb.le) h₂
  filter_upwards [simplex_box 1 (s:=1) le_rfl,
    ae_fork (show 0≤1 by decide) zero_le_one le_rfl h3,
    ae_fork (show 0≤1 by decide) zero_le_one le_rfl (he 2),
    ae_fork (show 0≤1 by decide) zero_le_one le_rfl (hp 2)] with t ht h3' he' hp'
  intro hbt
  cases t with
  | nil => simp at ht
  | cons y l =>
    obtain ⟨hy,hl⟩ := List.forall_mem_cons.mp ht.2
    have hby : b≤y := hbt
    have hlarg : 0<y := hb.trans_le hby
    let E := fun v : ℝ => e (v::(y-v)::l)
    let F := fun v : ℝ => a (v::(y-v)::l)
    have hEi : IntervalIntegrable E volume 0 y := by
      simpa only [E,fork_zero,List.getD_cons_zero] using (hE 3).fork_int (show 0≤1 by decide) ht.1 ht.2
    have hFi : IntervalIntegrable F volume 0 y := by
      simpa only [F,fork_zero,List.getD_cons_zero] using (ha 3).fork_int (show 0≤1 by decide) ht.1 ht.2
    have h3v : ∀ᵐ v ∂volume.restrict (Ioc 0 y), v*E v≤v*F v+C*b := by
      simpa only [E,F,e,fork_zero,List.getD_cons_zero,firstVal] using h3'
    have hEv : ∀ᵐ v ∂volume.restrict (Ioc 0 y), E v≤C := by
      filter_upwards [he'] with v hv
      exact (le_abs_self _).trans hv
    have hFv : ∀ᵐ v ∂volume.restrict (Ioc 0 y), 0≤F v := by
      simpa only [F,fork_zero,List.getD_cons_zero] using hp'
    have hsub1 : Ioo (0:ℝ) b ⊆ Ioo (0:ℝ) y := Ioo_subset_Ioo le_rfl hby
    have hsubI1 : Ioc (0:ℝ) b ⊆ Ioc (0:ℝ) y := Ioc_subset_Ioc le_rfl hby
    have hsubI2 : Ioc b y ⊆ Ioc (0:ℝ) y := Ioc_subset_Ioc hb.le le_rfl
    have hE1 := hEi.mono_set (by rw [uIcc_of_le hb.le,uIcc_of_le hy.1];exact Icc_subset_Icc le_rfl hby)
    have hF1 := hFi.mono_set (by rw [uIcc_of_le hb.le,uIcc_of_le hy.1];exact Icc_subset_Icc le_rfl hby)
    have hE2 := hEi.mono_set (by rw [uIcc_of_le hby,uIcc_of_le hy.1];exact Icc_subset_Icc hb.le le_rfl)
    have hF2 := hFi.mono_set (by rw [uIcc_of_le hby,uIcc_of_le hy.1];exact Icc_subset_Icc hb.le le_rfl)
    have hsmall : (∫ v in (0:ℝ)..b,E v)≤∫ v in (0:ℝ)..b,C+F v := by
      apply integral_mono_Ioc hb.le hE1 ((intervalIntegrable_const).add hF1)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubI1 hEv,ae_restrict_of_ae_restrict_of_subset hsubI1 hFv] with v hv₁ hv₂
      exact hv₁.trans (le_add_of_nonneg_right hv₂)
    have hdiv : IntervalIntegrable (fun v : ℝ => C*b/v) volume b y := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hby]
      refine continuousOn_const.div continuousOn_id ?_
      intro v hv
      exact (hb.trans_le hv.1).ne'
    have hlarge : (∫ v in b..y,E v)≤∫ v in b..y,F v+C*b/v := by
      apply integral_mono_Ioc hby hE2 (hF2.add hdiv)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubI2 h3v,ae_restrict_mem measurableSet_Ioc] with v hv hmem
      have hvp := hb.trans hmem.1
      apply le_of_mul_le_mul_left _ hvp
      calc
        v*E v≤v*F v+C*b := hv
        _=v*(F v+C*b/v) := by field_simp [hvp.ne'];ring
    have hlog : Real.log (y/b)≤Real.log (1/b) :=
      Real.log_le_log (div_pos hlarg hb) (div_le_div_of_nonneg_right hy.2 hb.le)
    rw [intervalIntegral.integral_add intervalIntegrable_const hF1,intervalIntegral.integral_const] at hsmall
    rw [intervalIntegral.integral_add hF2 hdiv] at hlarge
    have hediv : (∫ v in b..y,C*b/v) = C*b*Real.log (y/b) := by
      have heq : (fun v : ℝ => C*b/v) = fun v => (C*b)*(1/v) := funext fun v => div_eq_mul_one_div _ _
      rw [heq,intervalIntegral.integral_const_mul,integral_one_div_of_pos hb hlarg]
    rw [hediv] at hlarge
    simp only [sub_zero,smul_eq_mul] at hsmall
    have hEadd := intervalIntegral.integral_add_adjacent_intervals hE1 hE2
    have hFadd := intervalIntegral.integral_add_adjacent_intervals hF1 hF2
    change branch 0 e (y::l) ≤ C*b*(1+Real.log (1/b))+branch 0 a (y::l)
    rw [branch_zero,branch_zero]
    change (∫ v in (0:ℝ)..y,E v)≤C*b*(1+Real.log (1/b))+(∫ v in (0:ℝ)..y,F v)
    linarith only [hsmall,hlarge,hEadd,hFadd,mul_le_mul_of_nonneg_left hlog (mul_nonneg hC hb.le)]

theorem rank2_deficit_upper {a : Parts → ℝ} {M C b : ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    (hp : Almost (fun t => 0≤a t)) (hb : 0<b) (hC : 0≤C)
    (he : Almost (fun t => |error (signed M a) t|≤C))
    (h₂ : Almost (fun t => |error (error (signed M a)) t|≤C*b)) :
    ∀ᵐ t ∂simplex 1 1, b≤firstVal t → (firstVal t)^2*(2*M-a t)≤
      C*b*(2+Real.log (1/b))+2*branch 0 a t := by
  filter_upwards [simplex_box 1 (s:=1) le_rfl,rank2_branch_upper ha hs hp hb hC he h₂,h₂ 1,branchAlmost hp 1]
    with t ht hbranch htwice hpa
  intro hbt
  have hbnd := hbranch hbt
  cases t with
  | nil => simp at ht
  | cons y l =>
    obtain ⟨hy,hl⟩ := List.forall_mem_cons.mp ht.2
    have hlen : (y::l).length=2 := ht.1
    have hh : y*error (signed M a) (y::l) ≤ branch 0 (error (signed M a)) (y::l)+C*b := by
      have hh := (abs_le.mp htwice).1
      change -(C*b)≤branch 0 (error (signed M a)) (y::l)-mark 0 (error (signed M a)) (y::l) at hh
      simp only [mark,List.getD_cons_zero] at hh
      linarith
    rw [error_signed ha M hy hl,hlen] at hh
    unfold quad at hh
    simp only [firstVal,List.getD_cons_zero] at hh ⊢
    norm_num at hh
    change y*(2*y*M-(y*a (y::l)+branch 0 a (y::l)))≤branch 0 (error (signed M a)) (y::l)+C*b at hh
    nlinarith only [hh,hbnd,hpa,mul_nonneg (sub_nonneg.mpr hy.2) hpa]

theorem one_sided_switch {a : Parts → ℝ} {M C b d : ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    (hp : Almost (fun t => 0≤a t)) (hb : 0<b) (hb1 : b≤1/2) (hC : 0≤C)
    (hd : 0<d) (hd1 : d≤1/256)
    (he : Almost (fun t => |error (signed M a) t|≤C))
    (h₂ : Almost (fun t => |error (error (signed M a)) t|≤C*b)) :
    2*M*switchWindow d-switchMoment a d ≤ d*(C*b*(2+Real.log (1/b))) + 2*(∫ l, a l ∂simplex 2 1) := by
  have hu : 2*d≤1 := by linarith
  have hd' : d≤2*d := by linarith
  have hbase := rank2_deficit_upper ha hs hp hb hC he h₂
  have hbr := branchAlmost hp 1
  have hAE := simplex_pair_ae le_rfl (ae_bring (le_refl 1) zero_le_one le_rfl hbase)
  have hAEb := simplex_pair_ae le_rfl (ae_bring (le_refl 1) zero_le_one le_rfl hbr)
  have hsub : Ioo d (2*d)⊆Ioo (0:ℝ) 1 := Ioo_subset_Ioo hd.le hu
  have hpoint : (fun x => (2*M-a [x,1-x])*(1-2*x))≤ᵐ[volume.restrict (Ioo d (2*d))]
      (fun x => C*b*(2+Real.log (1/b))+2*branch 0 a [1-x,x]) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hAE,
      ae_restrict_of_ae_restrict_of_subset hsub hAEb,ae_restrict_mem measurableSet_Ioo] with x hx hb' hxmem
    have hy : b≤1-x := by linarith only [hb1,hxmem.2,hd1]
    have h := hx (by simpa [bring,firstVal] using hy)
    simp only [bring,firstVal,List.getD_cons_zero,List.tail_cons,List.getD_cons_succ,skip_next,skipAt] at h hb'
    have hs' := hs [1-x,x] [x,1-x] (List.Perm.swap x (1-x) [])
    rw [hs'] at h
    have hnn : 0≤C*b*(2+Real.log (1/b))+2*branch 0 a [1-x,x] := by
      have hlog := Real.log_nonneg ((one_le_div hb).mpr (by linarith : b≤1))
      positivity
    by_cases ht : 0≤2*M-a [x,1-x]
    · exact (mul_le_mul_of_nonneg_left (show 1-2*x≤(1-x)^2 by nlinarith [sq_nonneg x]) ht).trans (by simpa [mul_comm] using h)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) (by linarith only [hxmem.2,hd1])).trans hnn
  obtain ⟨h₁,hbrI,h₃,hbrM⟩ := branch_patch ha hp hd hu
  have hconst : IntervalIntegrable (fun x : ℝ => 2*M*(1-2*x)) volume d (2*d) :=
    (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id'))).intervalIntegrable _ _
  have hm := switchMoment_int ha hd hu
  have hleft : IntervalIntegrable (fun x => (2*M-a [x,1-x])*(1-2*x)) volume d (2*d) := by
    convert hconst.sub hm using 1
    funext x;ring
  have hright : IntervalIntegrable (fun x => C*b*(2+Real.log (1/b))+2*branch 0 a [1-x,x]) volume d (2*d) :=
    intervalIntegrable_const.add (hbrI.const_mul 2)
  have hint := setIntegral_mono_ae_restrict (hleft.1.mono_set Ioo_subset_Ioc_self) (hright.1.mono_set Ioo_subset_Ioc_self) hpoint
  rw [int_Ioo hd',int_Ioo hd'] at hint
  have hleftEq : (∫ x in d..2*d,(2*M-a [x,1-x])*(1-2*x)) = 2*M*switchWindow d-switchMoment a d := by
    have heq : (fun x => (2*M-a [x,1-x])*(1-2*x)) = fun x => 2*M*(1-2*x)-a [x,1-x]*(1-2*x) := funext fun x => by ring
    rw [heq,intervalIntegral.integral_sub hconst hm,intervalIntegral.integral_const_mul,← switchWindow_eq]
    rfl
  have hrightEq : (∫ x in d..2*d,C*b*(2+Real.log (1/b))+2*branch 0 a [1-x,x]) =
      d*(C*b*(2+Real.log (1/b)))+2*(∫ x in d..2*d,branch 0 a [1-x,x]) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hbrI.const_mul 2),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,smul_eq_mul]
    ring
  rw [hleftEq,hrightEq] at hint
  exact hint.trans (add_le_add_left (mul_le_mul_of_nonneg_left hbrM (by norm_num)) _)

theorem bridgePositive {a c : Parts → ℝ} {M A b d : ℝ}
    (hb : 0<b) (hb1 : b≤1/2) (hd : 0<d) (hd1 : d≤1/256) (hA : 0≤A)
    (ha : Completion a M b 0 A) (hs : c [1]*switchWindow d=switchMoment a d) :
    2*M-c [1] ≤ (256/253)*forwardBudget A*b*(2+Real.log (1/b)) +
      2*(∫ l,a l ∂simplex 2 1)/switchWindow d := by
  obtain ⟨h₁,h₂⟩ := forwardSharperGeneric hb hA ha
  have h := one_sided_switch ha.basic ha.symm ha.positive hb hb1 (forwardBudget_nn hA) hd hd1 h₁ h₂
  rw [← hs] at h
  have hJ := (switchWindow_bounds hd (by linarith only [hd1])).1
  have hJlower : (253/256:ℝ)*d≤switchWindow d := by
    unfold switchWindow
    nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  have hlog := Real.log_nonneg ((one_le_div hb).mpr (by linarith : b≤1))
  have hC : 0≤forwardBudget A := forwardBudget_nn hA
  have hE : 0≤(256/253:ℝ)*forwardBudget A*b*(2+Real.log (1/b)) := by positivity
  apply le_of_mul_le_mul_right _ hJ
  rw [add_mul,div_mul_cancel₀ _ hJ.ne']
  have hh := mul_le_mul_of_nonneg_left hJlower hE
  have he : (256/253:ℝ)*forwardBudget A*b*(2+Real.log (1/b))*((253/256:ℝ)*d)=d*(forwardBudget A*b*(2+Real.log (1/b))) := by ring
  rw [he] at hh
  nlinarith only [h,hh]


open ABudgetCalibration Tower
theorem joinedPositive {a c : Parts → ℝ} {M A b d : ℝ} {D G l : ℕ}
    (hb : 0 < b) (hb1 : b ≤ 1/2) (hd : 0 < d) (hd1 : d ≤ 1/256)
    (hbd : 4*b ≤ d)
    (hD : 1 ≤ 2^D*d) (hA : 0 ≤ A)
    (ha : Completion a M b 0 A)
    (hs : c [1]*switchWindow d = switchMoment a d)
    (hc : Completion c M b (2*d) A)
    {w : Word} (hlen : 0 < w.length) (hpos : 0 ∉ w) (ho : Even w.length)
    (hu : Up 2 (grade w:ℝ) G) (hr : w.length ≤ 2^l) (hg : G ≤ 2^l) :
    integralMom c w ≤ 64*(grade w:ℝ)^2*(2^l)^2*shiftedBudget A*(2+8*(D:ℝ))*(d^2/b) +
      (256/253)*forwardBudget A*b*(2+Real.log (1/b)) +
      2*(∫ t,a t ∂simplex 2 1)/switchWindow d := by
  obtain ⟨h₁,h₂⟩ := calibratedQuarter hc hA hb hbd
  have hf := signed_all hc.basic M
  have ht := signed_sym hc.symm M
  have hC := mul_nonneg ((show 0 ≤ shiftedBudget A by unfold shiftedBudget; positivity)) (div_nonneg hd.le hb.le)
  have hd' := Balanced.all hf ht hd hC h₁ h₂ hD
  have hx : (grade w:ℝ) ≤ 2^G := by simpa only [zpow_natCast] using hu.hi
  have ht' := scale_cap_exact (C := shiftedBudget A*(d/b)) (b := d) D
  have hh := Coupled.ranked hf ht
    ((mul_nonneg hC hd.le).trans ((show shiftedBudget A*(d/b)*d ≤ 2*(shiftedBudget A*(d/b))*d by
        linarith only [mul_nonneg hC hd.le]).trans (Balanced.increase hC hd _))) hd' hlen hpos hx hr hg
  rw [← even_moment hc.basic M hlen ho] at hh
  have hcost := (abs_le.mp hh).2.trans (mul_le_mul_of_nonneg_left ht'.le (by positivity))
  have he := bridgePositive hb hb1 hd hd1 hA ha hs
  refine (show integralMom c w ≤ _ from le_trans (le_of_eq (by ring : integralMom c w =
    (integralMom c w - (2*M-c [1])) + (2*M-c [1]))) (add_le_add hcost he)).trans_eq ?_
  ring



#print axioms rank2_deficit_upper
#print axioms one_sided_switch
#print axioms bridgePositive
#print axioms joinedPositive
end EHReflect.Resolution.ABudget
