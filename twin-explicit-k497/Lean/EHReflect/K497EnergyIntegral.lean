import EHReflect.K497EnergyBoxes0
import EHReflect.K497EnergyBoxes1
import EHReflect.K497EnergyBoxes2
import EHReflect.K497EnergyBoxes3
import EHReflect.K497EnergyBoxes4
import EHReflect.K497EnergyBoxes5
import EHReflect.K497EnergyBoxes6
import EHReflect.K497SplitPulse
import EHReflect.ABudgetCurvatureFinish
set_option linter.unusedVariables false
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set MeasureTheory

theorem curve_reverse (j : ℕ) (z : ℝ) : curvaturePoly j z = revSecond j ((3-z)/4) := by
  unfold curvaturePoly revSecond
  rw [show 2*((3-z)/4)=(3-z)/2 by ring,show 3-4*((3-z)/4)=z by ring]

theorem curve_cont (j : ℕ) : Continuous (curvaturePoly j) := by
  rw [show curvaturePoly j = fun z=>revSecond j ((3-z)/4) from funext (curve_reverse j)]
  exact (revSecond_cont j).comp ((continuous_const.sub continuous_id).div_const _)

theorem segment_energy (j : ℕ) {l u C : ℝ} (hlu : l≤u) (hC : 0≤C)
    (h : ∀ z∈Icc l u, |curvaturePoly j z|≤C) :
    (∫ z in l..u,(curvaturePoly j z)^2)≤(u-l)*C^2 := by
  have hcont := (curve_cont j).pow 2
  have hi := intervalIntegral.integral_mono_on (μ:=volume) hlu (hcont.intervalIntegrable l u) (continuous_const.intervalIntegrable l u)
      (fun x hx=>by rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2)
  simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hi

theorem full_curve_energy (j : ℕ) (hj : j=2∨j=3) :
    (∫ z in (0:ℝ)..1,(curvaturePoly j z)^2)≤5980221/100 := by
  have hi (a b : ℝ) := ((curve_cont j).pow 2).intervalIntegrable (μ:=volume) a b
  have h0 : (∫ z in ((0:ℝ)/1)..((1:ℝ)/50),(curvaturePoly j z)^2)≤(1:ℝ)/50 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤1 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBoxTail z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum0 : (∫ z in (0:ℝ)..((1:ℝ)/50),(curvaturePoly j z)^2)≤(1:ℝ)/50 := by simpa using h0
  have h1 : (∫ z in ((1:ℝ)/50)..((3:ℝ)/100),(curvaturePoly j z)^2)≤(1:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤1 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox2 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum1 : (∫ z in (0:ℝ)..((3:ℝ)/100),(curvaturePoly j z)^2)≤(3:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1:ℝ)/50)) (hi ((1:ℝ)/50) ((3:ℝ)/100))]
    linarith only [hsum0,h1]
  have h2 : (∫ z in ((3:ℝ)/100)..((1:ℝ)/25),(curvaturePoly j z)^2)≤(1:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤1 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox3 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum2 : (∫ z in (0:ℝ)..((1:ℝ)/25),(curvaturePoly j z)^2)≤(1:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((3:ℝ)/100)) (hi ((3:ℝ)/100) ((1:ℝ)/25))]
    linarith only [hsum1,h2]
  have h3 : (∫ z in ((1:ℝ)/25)..((1:ℝ)/20),(curvaturePoly j z)^2)≤(1:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤1 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox4 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum3 : (∫ z in (0:ℝ)..((1:ℝ)/20),(curvaturePoly j z)^2)≤(1:ℝ)/20 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1:ℝ)/25)) (hi ((1:ℝ)/25) ((1:ℝ)/20))]
    linarith only [hsum2,h3]
  have h4 : (∫ z in ((1:ℝ)/20)..((3:ℝ)/50),(curvaturePoly j z)^2)≤(1:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤2 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox5 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum4 : (∫ z in (0:ℝ)..((3:ℝ)/50),(curvaturePoly j z)^2)≤(9:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1:ℝ)/20)) (hi ((1:ℝ)/20) ((3:ℝ)/50))]
    linarith only [hsum3,h4]
  have h5 : (∫ z in ((3:ℝ)/50)..((7:ℝ)/100),(curvaturePoly j z)^2)≤(49:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤7 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox6 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum5 : (∫ z in (0:ℝ)..((7:ℝ)/100),(curvaturePoly j z)^2)≤(29:ℝ)/50 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((3:ℝ)/50)) (hi ((3:ℝ)/50) ((7:ℝ)/100))]
    linarith only [hsum4,h5]
  have h6 : (∫ z in ((7:ℝ)/100)..((2:ℝ)/25),(curvaturePoly j z)^2)≤(441:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤21 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox7 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum6 : (∫ z in (0:ℝ)..((2:ℝ)/25),(curvaturePoly j z)^2)≤(499:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((7:ℝ)/100)) (hi ((7:ℝ)/100) ((2:ℝ)/25))]
    linarith only [hsum5,h6]
  have h7 : (∫ z in ((2:ℝ)/25)..((9:ℝ)/100),(curvaturePoly j z)^2)≤(2209:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤47 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox8 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum7 : (∫ z in (0:ℝ)..((9:ℝ)/100),(curvaturePoly j z)^2)≤(677:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((2:ℝ)/25)) (hi ((2:ℝ)/25) ((9:ℝ)/100))]
    linarith only [hsum6,h7]
  have h8 : (∫ z in ((9:ℝ)/100)..((1:ℝ)/10),(curvaturePoly j z)^2)≤(7569:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤87 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox9 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum8 : (∫ z in (0:ℝ)..((1:ℝ)/10),(curvaturePoly j z)^2)≤(10277:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((9:ℝ)/100)) (hi ((9:ℝ)/100) ((1:ℝ)/10))]
    linarith only [hsum7,h8]
  have h9 : (∫ z in ((1:ℝ)/10)..((11:ℝ)/100),(curvaturePoly j z)^2)≤(19321:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤139 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox10 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum9 : (∫ z in (0:ℝ)..((11:ℝ)/100),(curvaturePoly j z)^2)≤(14799:ℝ)/50 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1:ℝ)/10)) (hi ((1:ℝ)/10) ((11:ℝ)/100))]
    linarith only [hsum8,h9]
  have h10 : (∫ z in ((11:ℝ)/100)..((3:ℝ)/25),(curvaturePoly j z)^2)≤(9801:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤198 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox11 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum10 : (∫ z in (0:ℝ)..((3:ℝ)/25),(curvaturePoly j z)^2)≤(34401:ℝ)/50 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((11:ℝ)/100)) (hi ((11:ℝ)/100) ((3:ℝ)/25))]
    linarith only [hsum9,h10]
  have h11 : (∫ z in ((3:ℝ)/25)..((13:ℝ)/100),(curvaturePoly j z)^2)≤(68121:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤261 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox12 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum11 : (∫ z in (0:ℝ)..((13:ℝ)/100),(curvaturePoly j z)^2)≤(136923:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((3:ℝ)/25)) (hi ((3:ℝ)/25) ((13:ℝ)/100))]
    linarith only [hsum10,h11]
  have h12 : (∫ z in ((13:ℝ)/100)..((7:ℝ)/50),(curvaturePoly j z)^2)≤(103041:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤321 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox13 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum12 : (∫ z in (0:ℝ)..((7:ℝ)/50),(curvaturePoly j z)^2)≤(59991:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((13:ℝ)/100)) (hi ((13:ℝ)/100) ((7:ℝ)/50))]
    linarith only [hsum11,h12]
  have h13 : (∫ z in ((7:ℝ)/50)..((3:ℝ)/20),(curvaturePoly j z)^2)≤(35344:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤376 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox14 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum13 : (∫ z in (0:ℝ)..((3:ℝ)/20),(curvaturePoly j z)^2)≤(19067:ℝ)/5 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((7:ℝ)/50)) (hi ((7:ℝ)/50) ((3:ℝ)/20))]
    linarith only [hsum12,h13]
  have h14 : (∫ z in ((3:ℝ)/20)..((4:ℝ)/25),(curvaturePoly j z)^2)≤(178929:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤423 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox15 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum14 : (∫ z in (0:ℝ)..((4:ℝ)/25),(curvaturePoly j z)^2)≤(560269:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((3:ℝ)/20)) (hi ((3:ℝ)/20) ((4:ℝ)/25))]
    linarith only [hsum13,h14]
  have h15 : (∫ z in ((4:ℝ)/25)..((17:ℝ)/100),(curvaturePoly j z)^2)≤(2116:ℝ)/1 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤460 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox16 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum15 : (∫ z in (0:ℝ)..((17:ℝ)/100),(curvaturePoly j z)^2)≤(771869:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((4:ℝ)/25)) (hi ((4:ℝ)/25) ((17:ℝ)/100))]
    linarith only [hsum14,h15]
  have h16 : (∫ z in ((17:ℝ)/100)..((9:ℝ)/50),(curvaturePoly j z)^2)≤(237169:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤487 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox17 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum16 : (∫ z in (0:ℝ)..((9:ℝ)/50),(curvaturePoly j z)^2)≤(504519:ℝ)/50 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((17:ℝ)/100)) (hi ((17:ℝ)/100) ((9:ℝ)/50))]
    linarith only [hsum15,h16]
  have h17 : (∫ z in ((9:ℝ)/50)..((19:ℝ)/100),(curvaturePoly j z)^2)≤(253009:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤503 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox18 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum17 : (∫ z in (0:ℝ)..((19:ℝ)/100),(curvaturePoly j z)^2)≤(1262047:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((9:ℝ)/50)) (hi ((9:ℝ)/50) ((19:ℝ)/100))]
    linarith only [hsum16,h17]
  have h18 : (∫ z in ((19:ℝ)/100)..((1:ℝ)/5),(curvaturePoly j z)^2)≤(259081:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤509 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox19 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum18 : (∫ z in (0:ℝ)..((1:ℝ)/5),(curvaturePoly j z)^2)≤(380282:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((19:ℝ)/100)) (hi ((19:ℝ)/100) ((1:ℝ)/5))]
    linarith only [hsum17,h18]
  have h19 : (∫ z in ((1:ℝ)/5)..((21:ℝ)/100),(curvaturePoly j z)^2)≤(10201:ℝ)/4 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤505 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox20 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum19 : (∫ z in (0:ℝ)..((21:ℝ)/100),(curvaturePoly j z)^2)≤(1776153:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1:ℝ)/5)) (hi ((1:ℝ)/5) ((21:ℝ)/100))]
    linarith only [hsum18,h19]
  have h20 : (∫ z in ((21:ℝ)/100)..((11:ℝ)/50),(curvaturePoly j z)^2)≤(61009:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤494 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox21 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum20 : (∫ z in (0:ℝ)..((11:ℝ)/50),(curvaturePoly j z)^2)≤(2020189:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((21:ℝ)/100)) (hi ((21:ℝ)/100) ((11:ℝ)/50))]
    linarith only [hsum19,h20]
  have h21 : (∫ z in ((11:ℝ)/50)..((23:ℝ)/100),(curvaturePoly j z)^2)≤(56644:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤476 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox22 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum21 : (∫ z in (0:ℝ)..((23:ℝ)/100),(curvaturePoly j z)^2)≤(449353:ℝ)/20 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((11:ℝ)/50)) (hi ((11:ℝ)/50) ((23:ℝ)/100))]
    linarith only [hsum20,h21]
  have h22 : (∫ z in ((23:ℝ)/100)..((6:ℝ)/25),(curvaturePoly j z)^2)≤(51076:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤452 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox23 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum22 : (∫ z in (0:ℝ)..((6:ℝ)/25),(curvaturePoly j z)^2)≤(2451069:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((23:ℝ)/100)) (hi ((23:ℝ)/100) ((6:ℝ)/25))]
    linarith only [hsum21,h22]
  have h23 : (∫ z in ((6:ℝ)/25)..((1:ℝ)/4),(curvaturePoly j z)^2)≤(44944:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤424 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox24 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum23 : (∫ z in (0:ℝ)..((1:ℝ)/4),(curvaturePoly j z)^2)≤(526169:ℝ)/20 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((6:ℝ)/25)) (hi ((6:ℝ)/25) ((1:ℝ)/4))]
    linarith only [hsum22,h23]
  have h24 : (∫ z in ((1:ℝ)/4)..((13:ℝ)/50),(curvaturePoly j z)^2)≤(38416:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤392 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox25 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum24 : (∫ z in (0:ℝ)..((13:ℝ)/50),(curvaturePoly j z)^2)≤(2784509:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1:ℝ)/4)) (hi ((1:ℝ)/4) ((13:ℝ)/50))]
    linarith only [hsum23,h24]
  have h25 : (∫ z in ((13:ℝ)/50)..((27:ℝ)/100),(curvaturePoly j z)^2)≤(128881:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤359 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox26 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum25 : (∫ z in (0:ℝ)..((27:ℝ)/100),(curvaturePoly j z)^2)≤(291339:ℝ)/10 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((13:ℝ)/50)) (hi ((13:ℝ)/50) ((27:ℝ)/100))]
    linarith only [hsum24,h25]
  have h26 : (∫ z in ((27:ℝ)/100)..((7:ℝ)/25),(curvaturePoly j z)^2)≤(26244:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤324 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox27 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum26 : (∫ z in (0:ℝ)..((7:ℝ)/25),(curvaturePoly j z)^2)≤(1509183:ℝ)/50 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((27:ℝ)/100)) (hi ((27:ℝ)/100) ((7:ℝ)/25))]
    linarith only [hsum25,h26]
  have h27 : (∫ z in ((7:ℝ)/25)..((29:ℝ)/100),(curvaturePoly j z)^2)≤(83521:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤289 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox28 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum27 : (∫ z in (0:ℝ)..((29:ℝ)/100),(curvaturePoly j z)^2)≤(3101887:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((7:ℝ)/25)) (hi ((7:ℝ)/25) ((29:ℝ)/100))]
    linarith only [hsum26,h27]
  have h28 : (∫ z in ((29:ℝ)/100)..((3:ℝ)/10),(curvaturePoly j z)^2)≤(16129:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤254 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox29 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum28 : (∫ z in (0:ℝ)..((3:ℝ)/10),(curvaturePoly j z)^2)≤(3166403:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((29:ℝ)/100)) (hi ((29:ℝ)/100) ((3:ℝ)/10))]
    linarith only [hsum27,h28]
  have h29 : (∫ z in ((3:ℝ)/10)..((31:ℝ)/100),(curvaturePoly j z)^2)≤(484:ℝ)/1 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤220 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox30 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum29 : (∫ z in (0:ℝ)..((31:ℝ)/100),(curvaturePoly j z)^2)≤(3214803:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((3:ℝ)/10)) (hi ((3:ℝ)/10) ((31:ℝ)/100))]
    linarith only [hsum28,h29]
  have h30 : (∫ z in ((31:ℝ)/100)..((8:ℝ)/25),(curvaturePoly j z)^2)≤(34969:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤187 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox31 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum30 : (∫ z in (0:ℝ)..((8:ℝ)/25),(curvaturePoly j z)^2)≤(812443:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((31:ℝ)/100)) (hi ((31:ℝ)/100) ((8:ℝ)/25))]
    linarith only [hsum29,h30]
  have h31 : (∫ z in ((8:ℝ)/25)..((33:ℝ)/100),(curvaturePoly j z)^2)≤(6084:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤156 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox32 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum31 : (∫ z in (0:ℝ)..((33:ℝ)/100),(curvaturePoly j z)^2)≤(818527:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((8:ℝ)/25)) (hi ((8:ℝ)/25) ((33:ℝ)/100))]
    linarith only [hsum30,h31]
  have h32 : (∫ z in ((33:ℝ)/100)..((17:ℝ)/50),(curvaturePoly j z)^2)≤(16129:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤127 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox33 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum32 : (∫ z in (0:ℝ)..((17:ℝ)/50),(curvaturePoly j z)^2)≤(3290237:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((33:ℝ)/100)) (hi ((33:ℝ)/100) ((17:ℝ)/50))]
    linarith only [hsum31,h32]
  have h33 : (∫ z in ((17:ℝ)/50)..((7:ℝ)/20),(curvaturePoly j z)^2)≤(441:ℝ)/4 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤105 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox34 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum33 : (∫ z in (0:ℝ)..((7:ℝ)/20),(curvaturePoly j z)^2)≤(1650631:ℝ)/50 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((17:ℝ)/50)) (hi ((17:ℝ)/50) ((7:ℝ)/20))]
    linarith only [hsum32,h33]
  have h34 : (∫ z in ((7:ℝ)/20)..((9:ℝ)/25),(curvaturePoly j z)^2)≤(7569:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤87 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox35 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum34 : (∫ z in (0:ℝ)..((9:ℝ)/25),(curvaturePoly j z)^2)≤(3308831:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((7:ℝ)/20)) (hi ((7:ℝ)/20) ((9:ℝ)/25))]
    linarith only [hsum33,h34]
  have h35 : (∫ z in ((9:ℝ)/25)..((37:ℝ)/100),(curvaturePoly j z)^2)≤(1764:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤84 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox36 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum35 : (∫ z in (0:ℝ)..((37:ℝ)/100),(curvaturePoly j z)^2)≤(3315887:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((9:ℝ)/25)) (hi ((9:ℝ)/25) ((37:ℝ)/100))]
    linarith only [hsum34,h35]
  have h36 : (∫ z in ((37:ℝ)/100)..((19:ℝ)/50),(curvaturePoly j z)^2)≤(9801:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤99 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox37 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum36 : (∫ z in (0:ℝ)..((19:ℝ)/50),(curvaturePoly j z)^2)≤(831422:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((37:ℝ)/100)) (hi ((37:ℝ)/100) ((19:ℝ)/50))]
    linarith only [hsum35,h36]
  have h37 : (∫ z in ((19:ℝ)/50)..((39:ℝ)/100),(curvaturePoly j z)^2)≤(3136:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤112 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox38 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum37 : (∫ z in (0:ℝ)..((39:ℝ)/100),(curvaturePoly j z)^2)≤(834558:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((19:ℝ)/50)) (hi ((19:ℝ)/50) ((39:ℝ)/100))]
    linarith only [hsum36,h37]
  have h38 : (∫ z in ((39:ℝ)/100)..((2:ℝ)/5),(curvaturePoly j z)^2)≤(3844:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤124 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox39 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum38 : (∫ z in (0:ℝ)..((2:ℝ)/5),(curvaturePoly j z)^2)≤(838402:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((39:ℝ)/100)) (hi ((39:ℝ)/100) ((2:ℝ)/5))]
    linarith only [hsum37,h38]
  have h39 : (∫ z in ((2:ℝ)/5)..((41:ℝ)/100),(curvaturePoly j z)^2)≤(4489:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤134 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox40 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum39 : (∫ z in (0:ℝ)..((41:ℝ)/100),(curvaturePoly j z)^2)≤(842891:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((2:ℝ)/5)) (hi ((2:ℝ)/5) ((41:ℝ)/100))]
    linarith only [hsum38,h39]
  have h40 : (∫ z in ((41:ℝ)/100)..((21:ℝ)/50),(curvaturePoly j z)^2)≤(5041:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤142 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox41 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum40 : (∫ z in (0:ℝ)..((21:ℝ)/50),(curvaturePoly j z)^2)≤(847932:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((41:ℝ)/100)) (hi ((41:ℝ)/100) ((21:ℝ)/50))]
    linarith only [hsum39,h40]
  have h41 : (∫ z in ((21:ℝ)/50)..((43:ℝ)/100),(curvaturePoly j z)^2)≤(225:ℝ)/1 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤150 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox42 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum41 : (∫ z in (0:ℝ)..((43:ℝ)/100),(curvaturePoly j z)^2)≤(853557:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((21:ℝ)/50)) (hi ((21:ℝ)/50) ((43:ℝ)/100))]
    linarith only [hsum40,h41]
  have h42 : (∫ z in ((43:ℝ)/100)..((11:ℝ)/25),(curvaturePoly j z)^2)≤(6084:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤156 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox43 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum42 : (∫ z in (0:ℝ)..((11:ℝ)/25),(curvaturePoly j z)^2)≤(859641:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((43:ℝ)/100)) (hi ((43:ℝ)/100) ((11:ℝ)/25))]
    linarith only [hsum41,h42]
  have h43 : (∫ z in ((11:ℝ)/25)..((9:ℝ)/20),(curvaturePoly j z)^2)≤(25921:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤161 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox44 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum43 : (∫ z in (0:ℝ)..((9:ℝ)/20),(curvaturePoly j z)^2)≤(692897:ℝ)/20 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((11:ℝ)/25)) (hi ((11:ℝ)/25) ((9:ℝ)/20))]
    linarith only [hsum42,h43]
  have h44 : (∫ z in ((9:ℝ)/20)..((23:ℝ)/50),(curvaturePoly j z)^2)≤(6889:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤166 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox45 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum44 : (∫ z in (0:ℝ)..((23:ℝ)/50),(curvaturePoly j z)^2)≤(3492041:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((9:ℝ)/20)) (hi ((9:ℝ)/20) ((23:ℝ)/50))]
    linarith only [hsum43,h44]
  have h45 : (∫ z in ((23:ℝ)/50)..((47:ℝ)/100),(curvaturePoly j z)^2)≤(289:ℝ)/1 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤170 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox46 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum45 : (∫ z in (0:ℝ)..((47:ℝ)/100),(curvaturePoly j z)^2)≤(3520941:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((23:ℝ)/50)) (hi ((23:ℝ)/50) ((47:ℝ)/100))]
    linarith only [hsum44,h45]
  have h46 : (∫ z in ((47:ℝ)/100)..((12:ℝ)/25),(curvaturePoly j z)^2)≤(29929:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤173 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox47 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum46 : (∫ z in (0:ℝ)..((12:ℝ)/25),(curvaturePoly j z)^2)≤(355087:ℝ)/10 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((47:ℝ)/100)) (hi ((47:ℝ)/100) ((12:ℝ)/25))]
    linarith only [hsum45,h46]
  have h47 : (∫ z in ((12:ℝ)/25)..((49:ℝ)/100),(curvaturePoly j z)^2)≤(7744:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤176 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox48 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum47 : (∫ z in (0:ℝ)..((49:ℝ)/100),(curvaturePoly j z)^2)≤(1790923:ℝ)/50 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((12:ℝ)/25)) (hi ((12:ℝ)/25) ((49:ℝ)/100))]
    linarith only [hsum46,h47]
  have h48 : (∫ z in ((49:ℝ)/100)..((1:ℝ)/2),(curvaturePoly j z)^2)≤(32041:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤179 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (energyBox49 z (by linarith only [hz.1]) (by linarith only [hz.2]) j hj).1
  have hsum48 : (∫ z in (0:ℝ)..((1:ℝ)/2),(curvaturePoly j z)^2)≤(3613887:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((49:ℝ)/100)) (hi ((49:ℝ)/100) ((1:ℝ)/2))]
    linarith only [hsum47,h48]
  have h49 : (∫ z in ((1:ℝ)/2)..((51:ℝ)/100),(curvaturePoly j z)^2)≤(8281:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤182 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox49 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum49 : (∫ z in (0:ℝ)..((51:ℝ)/100),(curvaturePoly j z)^2)≤(3647011:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1:ℝ)/2)) (hi ((1:ℝ)/2) ((51:ℝ)/100))]
    linarith only [hsum48,h49]
  have h50 : (∫ z in ((51:ℝ)/100)..((13:ℝ)/25),(curvaturePoly j z)^2)≤(1369:ℝ)/4 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤185 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox48 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum50 : (∫ z in (0:ℝ)..((13:ℝ)/25),(curvaturePoly j z)^2)≤(920309:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((51:ℝ)/100)) (hi ((51:ℝ)/100) ((13:ℝ)/25))]
    linarith only [hsum49,h50]
  have h51 : (∫ z in ((13:ℝ)/25)..((53:ℝ)/100),(curvaturePoly j z)^2)≤(35721:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤189 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox47 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum51 : (∫ z in (0:ℝ)..((53:ℝ)/100),(curvaturePoly j z)^2)≤(3716957:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((13:ℝ)/25)) (hi ((13:ℝ)/25) ((53:ℝ)/100))]
    linarith only [hsum50,h51]
  have h52 : (∫ z in ((53:ℝ)/100)..((27:ℝ)/50),(curvaturePoly j z)^2)≤(9216:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤192 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox46 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum52 : (∫ z in (0:ℝ)..((27:ℝ)/50),(curvaturePoly j z)^2)≤(3753821:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((53:ℝ)/100)) (hi ((53:ℝ)/100) ((27:ℝ)/50))]
    linarith only [hsum51,h52]
  have h53 : (∫ z in ((27:ℝ)/50)..((11:ℝ)/20),(curvaturePoly j z)^2)≤(1521:ℝ)/4 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤195 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox45 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum53 : (∫ z in (0:ℝ)..((11:ℝ)/20),(curvaturePoly j z)^2)≤(1895923:ℝ)/50 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((27:ℝ)/50)) (hi ((27:ℝ)/50) ((11:ℝ)/20))]
    linarith only [hsum52,h53]
  have h54 : (∫ z in ((11:ℝ)/20)..((14:ℝ)/25),(curvaturePoly j z)^2)≤(39601:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤199 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox44 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum54 : (∫ z in (0:ℝ)..((14:ℝ)/25),(curvaturePoly j z)^2)≤(3831447:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((11:ℝ)/20)) (hi ((11:ℝ)/20) ((14:ℝ)/25))]
    linarith only [hsum53,h54]
  have h55 : (∫ z in ((14:ℝ)/25)..((57:ℝ)/100),(curvaturePoly j z)^2)≤(41209:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤203 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox43 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum55 : (∫ z in (0:ℝ)..((57:ℝ)/100),(curvaturePoly j z)^2)≤(968164:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((14:ℝ)/25)) (hi ((14:ℝ)/25) ((57:ℝ)/100))]
    linarith only [hsum54,h55]
  have h56 : (∫ z in ((57:ℝ)/100)..((29:ℝ)/50),(curvaturePoly j z)^2)≤(10816:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤208 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox42 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum56 : (∫ z in (0:ℝ)..((29:ℝ)/50),(curvaturePoly j z)^2)≤(195796:ℝ)/5 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((57:ℝ)/100)) (hi ((57:ℝ)/100) ((29:ℝ)/50))]
    linarith only [hsum55,h56]
  have h57 : (∫ z in ((29:ℝ)/50)..((59:ℝ)/100),(curvaturePoly j z)^2)≤(45369:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤213 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox41 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum57 : (∫ z in (0:ℝ)..((59:ℝ)/100),(curvaturePoly j z)^2)≤(3961289:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((29:ℝ)/50)) (hi ((29:ℝ)/50) ((59:ℝ)/100))]
    linarith only [hsum56,h57]
  have h58 : (∫ z in ((59:ℝ)/100)..((3:ℝ)/5),(curvaturePoly j z)^2)≤(11881:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤218 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox40 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum58 : (∫ z in (0:ℝ)..((3:ℝ)/5),(curvaturePoly j z)^2)≤(4008813:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((59:ℝ)/100)) (hi ((59:ℝ)/100) ((3:ℝ)/5))]
    linarith only [hsum57,h58]
  have h59 : (∫ z in ((3:ℝ)/5)..((61:ℝ)/100),(curvaturePoly j z)^2)≤(12544:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤224 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox39 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum59 : (∫ z in (0:ℝ)..((61:ℝ)/100),(curvaturePoly j z)^2)≤(4058989:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((3:ℝ)/5)) (hi ((3:ℝ)/5) ((61:ℝ)/100))]
    linarith only [hsum58,h59]
  have h60 : (∫ z in ((61:ℝ)/100)..((31:ℝ)/50),(curvaturePoly j z)^2)≤(53361:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤231 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox38 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum60 : (∫ z in (0:ℝ)..((31:ℝ)/50),(curvaturePoly j z)^2)≤(82247:ℝ)/2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((61:ℝ)/100)) (hi ((61:ℝ)/100) ((31:ℝ)/50))]
    linarith only [hsum59,h60]
  have h61 : (∫ z in ((31:ℝ)/50)..((63:ℝ)/100),(curvaturePoly j z)^2)≤(56169:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤237 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox37 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum61 : (∫ z in (0:ℝ)..((63:ℝ)/100),(curvaturePoly j z)^2)≤(4168519:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((31:ℝ)/50)) (hi ((31:ℝ)/50) ((63:ℝ)/100))]
    linarith only [hsum60,h61]
  have h62 : (∫ z in ((63:ℝ)/100)..((16:ℝ)/25),(curvaturePoly j z)^2)≤(2401:ℝ)/4 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤245 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox36 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum62 : (∫ z in (0:ℝ)..((16:ℝ)/25),(curvaturePoly j z)^2)≤(1057136:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((63:ℝ)/100)) (hi ((63:ℝ)/100) ((16:ℝ)/25))]
    linarith only [hsum61,h62]
  have h63 : (∫ z in ((16:ℝ)/25)..((13:ℝ)/20),(curvaturePoly j z)^2)≤(64009:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤253 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox35 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum63 : (∫ z in (0:ℝ)..((13:ℝ)/20),(curvaturePoly j z)^2)≤(4292553:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((16:ℝ)/25)) (hi ((16:ℝ)/25) ((13:ℝ)/20))]
    linarith only [hsum62,h63]
  have h64 : (∫ z in ((13:ℝ)/20)..((33:ℝ)/50),(curvaturePoly j z)^2)≤(68121:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤261 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox34 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum64 : (∫ z in (0:ℝ)..((33:ℝ)/50),(curvaturePoly j z)^2)≤(2180337:ℝ)/50 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((13:ℝ)/20)) (hi ((13:ℝ)/20) ((33:ℝ)/50))]
    linarith only [hsum63,h64]
  have h65 : (∫ z in ((33:ℝ)/50)..((67:ℝ)/100),(curvaturePoly j z)^2)≤(72361:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤269 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox33 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum65 : (∫ z in (0:ℝ)..((67:ℝ)/100),(curvaturePoly j z)^2)≤(886607:ℝ)/20 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((33:ℝ)/50)) (hi ((33:ℝ)/50) ((67:ℝ)/100))]
    linarith only [hsum64,h65]
  have h66 : (∫ z in ((67:ℝ)/100)..((17:ℝ)/25),(curvaturePoly j z)^2)≤(76729:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤277 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox32 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum66 : (∫ z in (0:ℝ)..((17:ℝ)/25),(curvaturePoly j z)^2)≤(1127441:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((67:ℝ)/100)) (hi ((67:ℝ)/100) ((17:ℝ)/25))]
    linarith only [hsum65,h66]
  have h67 : (∫ z in ((17:ℝ)/25)..((69:ℝ)/100),(curvaturePoly j z)^2)≤(20449:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤286 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox31 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum67 : (∫ z in (0:ℝ)..((69:ℝ)/100),(curvaturePoly j z)^2)≤(229578:ℝ)/5 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((17:ℝ)/25)) (hi ((17:ℝ)/25) ((69:ℝ)/100))]
    linarith only [hsum66,h67]
  have h68 : (∫ z in ((69:ℝ)/100)..((7:ℝ)/10),(curvaturePoly j z)^2)≤(21609:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤294 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox30 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum68 : (∫ z in (0:ℝ)..((7:ℝ)/10),(curvaturePoly j z)^2)≤(1169499:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((69:ℝ)/100)) (hi ((69:ℝ)/100) ((7:ℝ)/10))]
    linarith only [hsum67,h68]
  have h69 : (∫ z in ((7:ℝ)/10)..((71:ℝ)/100),(curvaturePoly j z)^2)≤(90601:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤301 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox29 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum69 : (∫ z in (0:ℝ)..((71:ℝ)/100),(curvaturePoly j z)^2)≤(4768597:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((7:ℝ)/10)) (hi ((7:ℝ)/10) ((71:ℝ)/100))]
    linarith only [hsum68,h69]
  have h70 : (∫ z in ((71:ℝ)/100)..((18:ℝ)/25),(curvaturePoly j z)^2)≤(23716:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤308 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox28 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum70 : (∫ z in (0:ℝ)..((18:ℝ)/25),(curvaturePoly j z)^2)≤(4863461:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((71:ℝ)/100)) (hi ((71:ℝ)/100) ((18:ℝ)/25))]
    linarith only [hsum69,h70]
  have h71 : (∫ z in ((18:ℝ)/25)..((73:ℝ)/100),(curvaturePoly j z)^2)≤(97969:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤313 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox27 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum71 : (∫ z in (0:ℝ)..((73:ℝ)/100),(curvaturePoly j z)^2)≤(496143:ℝ)/10 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((18:ℝ)/25)) (hi ((18:ℝ)/25) ((73:ℝ)/100))]
    linarith only [hsum70,h71]
  have h72 : (∫ z in ((73:ℝ)/100)..((37:ℝ)/50),(curvaturePoly j z)^2)≤(100489:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤317 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox26 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum72 : (∫ z in (0:ℝ)..((37:ℝ)/50),(curvaturePoly j z)^2)≤(5061919:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((73:ℝ)/100)) (hi ((73:ℝ)/100) ((37:ℝ)/50))]
    linarith only [hsum71,h72]
  have h73 : (∫ z in ((37:ℝ)/50)..((3:ℝ)/4),(curvaturePoly j z)^2)≤(1024:ℝ)/1 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤320 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox25 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum73 : (∫ z in (0:ℝ)..((3:ℝ)/4),(curvaturePoly j z)^2)≤(5164319:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((37:ℝ)/50)) (hi ((37:ℝ)/50) ((3:ℝ)/4))]
    linarith only [hsum72,h73]
  have h74 : (∫ z in ((3:ℝ)/4)..((19:ℝ)/25),(curvaturePoly j z)^2)≤(1024:ℝ)/1 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤320 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox24 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum74 : (∫ z in (0:ℝ)..((19:ℝ)/25),(curvaturePoly j z)^2)≤(5266719:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((3:ℝ)/4)) (hi ((3:ℝ)/4) ((19:ℝ)/25))]
    linarith only [hsum73,h74]
  have h75 : (∫ z in ((19:ℝ)/25)..((77:ℝ)/100),(curvaturePoly j z)^2)≤(25281:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤318 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox23 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum75 : (∫ z in (0:ℝ)..((77:ℝ)/100),(curvaturePoly j z)^2)≤(5367843:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((19:ℝ)/25)) (hi ((19:ℝ)/25) ((77:ℝ)/100))]
    linarith only [hsum74,h75]
  have h76 : (∫ z in ((77:ℝ)/100)..((39:ℝ)/50),(curvaturePoly j z)^2)≤(24336:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤312 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox22 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum76 : (∫ z in (0:ℝ)..((39:ℝ)/50),(curvaturePoly j z)^2)≤(5465187:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((77:ℝ)/100)) (hi ((77:ℝ)/100) ((39:ℝ)/50))]
    linarith only [hsum75,h76]
  have h77 : (∫ z in ((39:ℝ)/50)..((79:ℝ)/100),(curvaturePoly j z)^2)≤(23104:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤304 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox21 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum77 : (∫ z in (0:ℝ)..((79:ℝ)/100),(curvaturePoly j z)^2)≤(5557603:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((39:ℝ)/50)) (hi ((39:ℝ)/50) ((79:ℝ)/100))]
    linarith only [hsum76,h77]
  have h78 : (∫ z in ((79:ℝ)/100)..((4:ℝ)/5),(curvaturePoly j z)^2)≤(21316:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤292 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox20 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum78 : (∫ z in (0:ℝ)..((4:ℝ)/5),(curvaturePoly j z)^2)≤(5642867:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((79:ℝ)/100)) (hi ((79:ℝ)/100) ((4:ℝ)/5))]
    linarith only [hsum77,h78]
  have h79 : (∫ z in ((4:ℝ)/5)..((81:ℝ)/100),(curvaturePoly j z)^2)≤(76729:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤277 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox19 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum79 : (∫ z in (0:ℝ)..((81:ℝ)/100),(curvaturePoly j z)^2)≤(1429899:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((4:ℝ)/5)) (hi ((4:ℝ)/5) ((81:ℝ)/100))]
    linarith only [hsum78,h79]
  have h80 : (∫ z in ((81:ℝ)/100)..((41:ℝ)/50),(curvaturePoly j z)^2)≤(16641:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤258 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox18 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum80 : (∫ z in (0:ℝ)..((41:ℝ)/50),(curvaturePoly j z)^2)≤(289308:ℝ)/5 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((81:ℝ)/100)) (hi ((81:ℝ)/100) ((41:ℝ)/50))]
    linarith only [hsum79,h80]
  have h81 : (∫ z in ((41:ℝ)/50)..((83:ℝ)/100),(curvaturePoly j z)^2)≤(13924:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤236 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox17 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum81 : (∫ z in (0:ℝ)..((83:ℝ)/100),(curvaturePoly j z)^2)≤(1460464:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((41:ℝ)/50)) (hi ((41:ℝ)/50) ((83:ℝ)/100))]
    linarith only [hsum80,h81]
  have h82 : (∫ z in ((83:ℝ)/100)..((21:ℝ)/25),(curvaturePoly j z)^2)≤(441:ℝ)/1 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤210 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox16 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum82 : (∫ z in (0:ℝ)..((21:ℝ)/25),(curvaturePoly j z)^2)≤(1471489:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((83:ℝ)/100)) (hi ((83:ℝ)/100) ((21:ℝ)/25))]
    linarith only [hsum81,h82]
  have h83 : (∫ z in ((21:ℝ)/25)..((17:ℝ)/20),(curvaturePoly j z)^2)≤(8281:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤182 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox15 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum83 : (∫ z in (0:ℝ)..((17:ℝ)/20),(curvaturePoly j z)^2)≤(295954:ℝ)/5 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((21:ℝ)/25)) (hi ((21:ℝ)/25) ((17:ℝ)/20))]
    linarith only [hsum82,h83]
  have h84 : (∫ z in ((17:ℝ)/20)..((43:ℝ)/50),(curvaturePoly j z)^2)≤(23409:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤153 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox14 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum84 : (∫ z in (0:ℝ)..((43:ℝ)/50),(curvaturePoly j z)^2)≤(5942489:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((17:ℝ)/20)) (hi ((17:ℝ)/20) ((43:ℝ)/50))]
    linarith only [hsum83,h84]
  have h85 : (∫ z in ((43:ℝ)/50)..((87:ℝ)/100),(curvaturePoly j z)^2)≤(625:ℝ)/4 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤125 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox13 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum85 : (∫ z in (0:ℝ)..((87:ℝ)/100),(curvaturePoly j z)^2)≤(2979057:ℝ)/50 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((43:ℝ)/50)) (hi ((43:ℝ)/50) ((87:ℝ)/100))]
    linarith only [hsum84,h85]
  have h86 : (∫ z in ((87:ℝ)/100)..((22:ℝ)/25),(curvaturePoly j z)^2)≤(2304:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤96 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox12 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum86 : (∫ z in (0:ℝ)..((22:ℝ)/25),(curvaturePoly j z)^2)≤(596733:ℝ)/10 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((87:ℝ)/100)) (hi ((87:ℝ)/100) ((22:ℝ)/25))]
    linarith only [hsum85,h86]
  have h87 : (∫ z in ((22:ℝ)/25)..((89:ℝ)/100),(curvaturePoly j z)^2)≤(4761:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤69 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox11 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum87 : (∫ z in (0:ℝ)..((89:ℝ)/100),(curvaturePoly j z)^2)≤(5972091:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((22:ℝ)/25)) (hi ((22:ℝ)/25) ((89:ℝ)/100))]
    linarith only [hsum86,h87]
  have h88 : (∫ z in ((89:ℝ)/100)..((9:ℝ)/10),(curvaturePoly j z)^2)≤(81:ℝ)/4 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤45 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox10 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum88 : (∫ z in (0:ℝ)..((9:ℝ)/10),(curvaturePoly j z)^2)≤(1493529:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((89:ℝ)/100)) (hi ((89:ℝ)/100) ((9:ℝ)/10))]
    linarith only [hsum87,h88]
  have h89 : (∫ z in ((9:ℝ)/10)..((91:ℝ)/100),(curvaturePoly j z)^2)≤(144:ℝ)/25 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤24 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox9 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum89 : (∫ z in (0:ℝ)..((91:ℝ)/100),(curvaturePoly j z)^2)≤(1493673:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((9:ℝ)/10)) (hi ((9:ℝ)/10) ((91:ℝ)/100))]
    linarith only [hsum88,h89]
  have h90 : (∫ z in ((91:ℝ)/100)..((23:ℝ)/25),(curvaturePoly j z)^2)≤(529:ℝ)/100 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤23 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox8 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum90 : (∫ z in (0:ℝ)..((23:ℝ)/25),(curvaturePoly j z)^2)≤(5975221:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((91:ℝ)/100)) (hi ((91:ℝ)/100) ((23:ℝ)/25))]
    linarith only [hsum89,h90]
  have h91 : (∫ z in ((23:ℝ)/25)..((93:ℝ)/100),(curvaturePoly j z)^2)≤(25:ℝ)/4 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤25 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox7 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum91 : (∫ z in (0:ℝ)..((93:ℝ)/100),(curvaturePoly j z)^2)≤(2987923:ℝ)/50 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((23:ℝ)/25)) (hi ((23:ℝ)/25) ((93:ℝ)/100))]
    linarith only [hsum90,h91]
  have h92 : (∫ z in ((93:ℝ)/100)..((47:ℝ)/50),(curvaturePoly j z)^2)≤(25:ℝ)/4 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤25 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox6 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum92 : (∫ z in (0:ℝ)..((47:ℝ)/50),(curvaturePoly j z)^2)≤(5976471:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((93:ℝ)/100)) (hi ((93:ℝ)/100) ((47:ℝ)/50))]
    linarith only [hsum91,h92]
  have h93 : (∫ z in ((47:ℝ)/50)..((19:ℝ)/20),(curvaturePoly j z)^2)≤(25:ℝ)/4 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤25 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox5 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum93 : (∫ z in (0:ℝ)..((19:ℝ)/20),(curvaturePoly j z)^2)≤(1494274:ℝ)/25 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((47:ℝ)/50)) (hi ((47:ℝ)/50) ((19:ℝ)/20))]
    linarith only [hsum92,h93]
  have h94 : (∫ z in ((19:ℝ)/20)..((24:ℝ)/25),(curvaturePoly j z)^2)≤(25:ℝ)/4 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤25 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox4 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum94 : (∫ z in (0:ℝ)..((24:ℝ)/25),(curvaturePoly j z)^2)≤(5977721:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((19:ℝ)/20)) (hi ((19:ℝ)/20) ((24:ℝ)/25))]
    linarith only [hsum93,h94]
  have h95 : (∫ z in ((24:ℝ)/25)..((97:ℝ)/100),(curvaturePoly j z)^2)≤(25:ℝ)/4 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤25 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox3 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum95 : (∫ z in (0:ℝ)..((97:ℝ)/100),(curvaturePoly j z)^2)≤(2989173:ℝ)/50 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((24:ℝ)/25)) (hi ((24:ℝ)/25) ((97:ℝ)/100))]
    linarith only [hsum94,h95]
  have h96 : (∫ z in ((97:ℝ)/100)..((49:ℝ)/50),(curvaturePoly j z)^2)≤(25:ℝ)/4 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤25 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBox2 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum96 : (∫ z in (0:ℝ)..((49:ℝ)/50),(curvaturePoly j z)^2)≤(5978971:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((97:ℝ)/100)) (hi ((97:ℝ)/100) ((49:ℝ)/50))]
    linarith only [hsum95,h96]
  have h97 : (∫ z in ((49:ℝ)/50)..((1:ℝ)/1),(curvaturePoly j z)^2)≤(25:ℝ)/2 := by
    refine (segment_energy j (by norm_num) (show (0:ℝ)≤25 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (energyBoxTail (1-z) (by linarith only [hz.2]) (by linarith only [hz.1]) j hj).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum97 : (∫ z in (0:ℝ)..((1:ℝ)/1),(curvaturePoly j z)^2)≤(5980221:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((49:ℝ)/50)) (hi ((49:ℝ)/50) ((1:ℝ)/1))]
    linarith only [hsum96,h97]
  simpa using hsum97

#print axioms full_curve_energy
end EHReflect.Resolution.ABudget
