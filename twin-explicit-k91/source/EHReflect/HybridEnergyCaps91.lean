import EHReflect.HybridG91
import EHReflect.K91HybridComponentL2
noncomputable section
namespace EHReflect.Arithmetic.Hybrid91
open Set MeasureTheory Filter Topology Short
open Resolution.Base224 (ε)
open scoped ContDiff
abbrev Kraw := EHReflect.Resolution.K91.rawComp

theorem comp_raw_eq (lam : ℝ) (j : ℕ) : rawComp lam j=Kraw lam j := rfl

theorem exp02 : Real.exp (1/50:ℝ)≤10203/10000 := by
  have hh := (EHReflect.Resolution.K91.exp_bounds2 (x:=1/50) (by norm_num) (by norm_num)).2
  have hb := (Rat.cast_le (K:=ℝ)).mpr EHReflect.Resolution.K91.expPos02_2
  unfold EHReflect.Resolution.K91.enegLo2 at hb
  push_cast at hb
  simp only [one_div,inv_inv] at hb
  have h := hh.trans (by simpa using hb)
  norm_cast at h
  convert h using 1 <;> norm_num

theorem exp04 : Real.exp (1/25:ℝ)≤10409/10000 := by
  have hh := (EHReflect.Resolution.K91.exp_bounds2 (x:=1/25) (by norm_num) (by norm_num)).2
  have hb := (Rat.cast_le (K:=ℝ)).mpr EHReflect.Resolution.K91.expPos04_2
  unfold EHReflect.Resolution.K91.enegLo2 at hb
  push_cast at hb
  simp only [one_div,inv_inv] at hb
  have h := hh.trans (by simpa using hb)
  norm_cast at h
  convert h using 1 <;> norm_num

theorem exp20ε : Real.exp (20*ε)≤10203/10000 :=
  (Real.exp_le_exp.mpr (by norm_num [ε])).trans exp02

theorem exp40ε : Real.exp (40*ε)≤10409/10000 :=
  (Real.exp_le_exp.mpr (by norm_num [ε])).trans exp04

def capA (j : ℕ) : ℝ := if j=0 then 164202/10^14 else if j=1 then 282754/10^13 else if j=2 then 100886/10^11 else 692753/10^10
def capB (j : ℕ) : ℝ := if j=0 then 181488/10^22 else if j=1 then 451804/10^21 else if j=2 then 238591/10^19 else 267939/10^17

theorem capA_pos (j : ℕ) : 0<capA j := by unfold capA;repeat' split <;> positivity
theorem capB_pos (j : ℕ) : 0<capB j := by unfold capB;repeat' split <;> positivity

theorem component20_cap {j : ℕ} (hj : j≤3) :
    Integrable (fun x=>(compD 20 j x)^2) ∧ (∫ x,(compD 20 j x)^2)≤(capA j)^2 := by
  obtain ⟨h1,h2⟩ := EHReflect.Resolution.K91.rawComp_int (lam:=20) (Or.inl rfl) hj
  norm_num at h1 h2
  change Integrable (rawComp 20 j) at h1
  change Integrable (fun x=>(rawComp 20 j x)^2) at h2
  have h := compD_energy (by norm_num : 0≤(20:ℝ)) hj h1 h2
  refine ⟨h.1,h.2.trans ?_⟩
  have hr := EHReflect.Resolution.K91.rawComp_L2_20 j hj
  change (∫ x,(rawComp 20 j x)^2)≤_ at hr
  have he : Real.exp (2*20*ε)≤(10203/10000)^2 := by
    rw [show (2*20*ε)=(20*ε)+(20*ε) by ring,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp20ε _
  have hn : 0≤∫ x,(rawComp 20 j x)^2 := integral_nonneg fun x=>sq_nonneg _
  have hu := mul_le_mul he hr hn (by positivity : 0≤(10203/10000:ℝ)^2)
  apply hu.trans
  interval_cases j <;> norm_num [capA]

theorem component40_cap {j : ℕ} (hj : j≤3) :
    Integrable (fun x=>(compD 40 j x)^2) ∧ (∫ x,(compD 40 j x)^2)≤(capB j)^2 := by
  obtain ⟨h1,h2⟩ := EHReflect.Resolution.K91.rawComp_int (lam:=40) (Or.inr rfl) hj
  norm_num at h1 h2
  change Integrable (rawComp 40 j) at h1
  change Integrable (fun x=>(rawComp 40 j x)^2) at h2
  have h := compD_energy (by norm_num : 0≤(40:ℝ)) hj h1 h2
  refine ⟨h.1,h.2.trans ?_⟩
  have hr := EHReflect.Resolution.K91.rawComp_L2_40 j hj
  change (∫ x,(rawComp 40 j x)^2)≤_ at hr
  have he : Real.exp (2*40*ε)≤(10409/10000)^2 := by
    rw [show (2*40*ε)=(40*ε)+(40*ε) by ring,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp40ε _
  have hn : 0≤∫ x,(rawComp 40 j x)^2 := integral_nonneg fun x=>sq_nonneg _
  have hu := mul_le_mul he hr hn (by positivity : 0≤(10409/10000:ℝ)^2)
  apply hu.trans
  interval_cases j <;> norm_num [capB]

theorem compD_cont {lam : ℝ} {j : ℕ} (hj : j≤3) (hi : Integrable (rawComp lam j)) :
    Continuous (compD lam j) := by rw [compD_mix lam hj];exact mix_cont hi.locallyIntegrable lam

def Hcap (j : ℕ) : ℝ := if j=0 then 1079/10^20 else if j=1 then 3198/10^18 else if j=2 then 4072/10^15 else 1920/10^11

theorem Hcap_energy {j : ℕ} (hj : j≤3) :
    Integrable (fun x=>(Hj j x)^2) ∧ (∫ x,(Hj j x)^2)≤Hcap j := by
  have ha := component20_cap hj
  have hb := component40_cap hj
  have h20 : Integrable (rawComp 20 j) := by
    rw [comp_raw_eq]
    simpa using (EHReflect.Resolution.K91.rawComp_int (lam:=20) (Or.inl rfl) hj).1
  have h40 : Integrable (rawComp 40 j) := by
    rw [comp_raw_eq]
    simpa using (EHReflect.Resolution.K91.rawComp_int (lam:=40) (Or.inr rfl) hj).1
  have h := energy_triangle (capA_pos j) (capB_pos j) (compD_cont hj h20).aestronglyMeasurable
    (compD_cont hj h40).aestronglyMeasurable ha.1 hb.1 ha.2 hb.2
  refine ⟨h.1,h.2.trans ?_⟩
  interval_cases j <;> norm_num [capA,capB,Hcap]

theorem Heven_cap {j : ℕ} (hj : j≤3) :
    Integrable (fun x=>(HjEven j x)^2) ∧ (∫ x,(HjEven j x)^2)≤2*Hcap j := by
  have h := Hcap_energy hj
  have hh := Heven_energy hj h.1
  exact ⟨hh.1,hh.2.le.trans (mul_le_mul_of_nonneg_left h.2 (by norm_num))⟩

#print axioms Hcap_energy
#print axioms Heven_cap
end EHReflect.Arithmetic.Hybrid91
