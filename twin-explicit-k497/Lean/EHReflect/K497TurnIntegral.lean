import EHReflect.K497TurnBoxes0
import EHReflect.K497TurnBoxes1
import EHReflect.K497TurnBoxes2
import EHReflect.K497TurnBoxes3
import EHReflect.K497TurnBoxes4
import EHReflect.K497TurnBoxes5
import EHReflect.K497TurnBoxes6
import EHReflect.K497BoundaryNorm599
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 4096
theorem turnPoly_cont : Continuous turnPoly := by
  rw [show turnPoly = (fun x => deriv (deriv Four.turn) (x+1/2)) from funext turnPoly_eq]
  have h := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp Four.turn_smooth).2).2.continuous
  exact h.comp (continuous_id.add continuous_const)
theorem turn_segment {l u C : ℝ} (hlu : l≤u) (_hC : 0≤C)
    (h : ∀ z∈Icc l u, |turnPoly z|≤C) :
    (∫ z in l..u,(turnPoly z)^2)≤(u-l)*C^2 := by
  have hcont := turnPoly_cont.pow 2
  have hi := intervalIntegral.integral_mono_on hlu (hcont.intervalIntegrable (μ:=volume) l u) (continuous_const.intervalIntegrable (μ:=volume) l u)
      (fun x hx=>by rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2)
  simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hi

theorem turn_energy_full : (∫ z in (0:ℝ)..1,(turnPoly z)^2)≤622747/10000 := by
  have hi (a b : ℝ) := (turnPoly_cont.pow 2).intervalIntegrable (μ:=volume) a b
  have h0 : (∫ z in ((0:ℝ)/1)..((1:ℝ)/50),(turnPoly z)^2)≤(1:ℝ)/5000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(1:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBoxTail z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum0 : (∫ z in (0:ℝ)..((1:ℝ)/50),(turnPoly z)^2)≤(1:ℝ)/5000 := by simpa using h0
  have h1 : (∫ z in ((1:ℝ)/50)..((3:ℝ)/100),(turnPoly z)^2)≤(1:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(1:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox2 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum1 : (∫ z in (0:ℝ)..((3:ℝ)/100),(turnPoly z)^2)≤(3:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1:ℝ)/50)) (hi ((1:ℝ)/50) ((3:ℝ)/100))]
    linarith only [hsum0,h1]
  have h2 : (∫ z in ((3:ℝ)/100)..((1:ℝ)/25),(turnPoly z)^2)≤(1:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(1:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox3 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum2 : (∫ z in (0:ℝ)..((1:ℝ)/25),(turnPoly z)^2)≤(1:ℝ)/2500 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((3:ℝ)/100)) (hi ((3:ℝ)/100) ((1:ℝ)/25))]
    linarith only [hsum1,h2]
  have h3 : (∫ z in ((1:ℝ)/25)..((1:ℝ)/20),(turnPoly z)^2)≤(1:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(1:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox4 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum3 : (∫ z in (0:ℝ)..((1:ℝ)/20),(turnPoly z)^2)≤(1:ℝ)/2000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1:ℝ)/25)) (hi ((1:ℝ)/25) ((1:ℝ)/20))]
    linarith only [hsum2,h3]
  have h4 : (∫ z in ((1:ℝ)/20)..((3:ℝ)/50),(turnPoly z)^2)≤(1:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(1:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox5 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum4 : (∫ z in (0:ℝ)..((3:ℝ)/50),(turnPoly z)^2)≤(3:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1:ℝ)/20)) (hi ((1:ℝ)/20) ((3:ℝ)/50))]
    linarith only [hsum3,h4]
  have h5 : (∫ z in ((3:ℝ)/50)..((7:ℝ)/100),(turnPoly z)^2)≤(1:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(1:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox6 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum5 : (∫ z in (0:ℝ)..((7:ℝ)/100),(turnPoly z)^2)≤(7:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((3:ℝ)/50)) (hi ((3:ℝ)/50) ((7:ℝ)/100))]
    linarith only [hsum4,h5]
  have h6 : (∫ z in ((7:ℝ)/100)..((2:ℝ)/25),(turnPoly z)^2)≤(9:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(3:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox7 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum6 : (∫ z in (0:ℝ)..((2:ℝ)/25),(turnPoly z)^2)≤(1:ℝ)/625 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((7:ℝ)/100)) (hi ((7:ℝ)/100) ((2:ℝ)/25))]
    linarith only [hsum5,h6]
  have h7 : (∫ z in ((2:ℝ)/25)..((9:ℝ)/100),(turnPoly z)^2)≤(9:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(3:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox8 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum7 : (∫ z in (0:ℝ)..((9:ℝ)/100),(turnPoly z)^2)≤(13:ℝ)/2500 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((2:ℝ)/25)) (hi ((2:ℝ)/25) ((9:ℝ)/100))]
    linarith only [hsum6,h7]
  have h8 : (∫ z in ((9:ℝ)/100)..((1:ℝ)/10),(turnPoly z)^2)≤(121:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(11:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox9 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum8 : (∫ z in (0:ℝ)..((1:ℝ)/10),(turnPoly z)^2)≤(173:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((9:ℝ)/100)) (hi ((9:ℝ)/100) ((1:ℝ)/10))]
    linarith only [hsum7,h8]
  have h9 : (∫ z in ((1:ℝ)/10)..((11:ℝ)/100),(turnPoly z)^2)≤(361:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(19:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox10 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum9 : (∫ z in (0:ℝ)..((11:ℝ)/100),(turnPoly z)^2)≤(267:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1:ℝ)/10)) (hi ((1:ℝ)/10) ((11:ℝ)/100))]
    linarith only [hsum8,h9]
  have h10 : (∫ z in ((11:ℝ)/100)..((3:ℝ)/25),(turnPoly z)^2)≤(729:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(27:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox11 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum10 : (∫ z in (0:ℝ)..((3:ℝ)/25),(turnPoly z)^2)≤(1263:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((11:ℝ)/100)) (hi ((11:ℝ)/100) ((3:ℝ)/25))]
    linarith only [hsum9,h10]
  have h11 : (∫ z in ((3:ℝ)/25)..((13:ℝ)/100),(turnPoly z)^2)≤(1369:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(37:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox12 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum11 : (∫ z in (0:ℝ)..((13:ℝ)/100),(turnPoly z)^2)≤(329:ℝ)/1250 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((3:ℝ)/25)) (hi ((3:ℝ)/25) ((13:ℝ)/100))]
    linarith only [hsum10,h11]
  have h12 : (∫ z in ((13:ℝ)/100)..((7:ℝ)/50),(turnPoly z)^2)≤(144:ℝ)/625 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(24:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox13 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum12 : (∫ z in (0:ℝ)..((7:ℝ)/50),(turnPoly z)^2)≤(617:ℝ)/1250 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((13:ℝ)/100)) (hi ((13:ℝ)/100) ((7:ℝ)/50))]
    linarith only [hsum11,h12]
  have h13 : (∫ z in ((7:ℝ)/50)..((3:ℝ)/20),(turnPoly z)^2)≤(3481:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(59:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox14 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum13 : (∫ z in (0:ℝ)..((3:ℝ)/20),(turnPoly z)^2)≤(8417:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((7:ℝ)/50)) (hi ((7:ℝ)/50) ((3:ℝ)/20))]
    linarith only [hsum12,h13]
  have h14 : (∫ z in ((3:ℝ)/20)..((4:ℝ)/25),(turnPoly z)^2)≤(4761:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(69:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox15 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum14 : (∫ z in (0:ℝ)..((4:ℝ)/25),(turnPoly z)^2)≤(6589:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((3:ℝ)/20)) (hi ((3:ℝ)/20) ((4:ℝ)/25))]
    linarith only [hsum13,h14]
  have h15 : (∫ z in ((4:ℝ)/25)..((17:ℝ)/100),(turnPoly z)^2)≤(1521:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(39:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox16 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum15 : (∫ z in (0:ℝ)..((17:ℝ)/100),(turnPoly z)^2)≤(9631:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((4:ℝ)/25)) (hi ((4:ℝ)/25) ((17:ℝ)/100))]
    linarith only [hsum14,h15]
  have h16 : (∫ z in ((17:ℝ)/100)..((9:ℝ)/50),(turnPoly z)^2)≤(7569:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(87:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox17 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum16 : (∫ z in (0:ℝ)..((9:ℝ)/50),(turnPoly z)^2)≤(26831:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((17:ℝ)/100)) (hi ((17:ℝ)/100) ((9:ℝ)/50))]
    linarith only [hsum15,h16]
  have h17 : (∫ z in ((9:ℝ)/50)..((19:ℝ)/100),(turnPoly z)^2)≤(2209:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(47:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox18 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum17 : (∫ z in (0:ℝ)..((19:ℝ)/100),(turnPoly z)^2)≤(35667:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((9:ℝ)/50)) (hi ((9:ℝ)/50) ((19:ℝ)/100))]
    linarith only [hsum16,h17]
  have h18 : (∫ z in ((19:ℝ)/100)..((1:ℝ)/5),(turnPoly z)^2)≤(10201:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(101:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox19 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum18 : (∫ z in (0:ℝ)..((1:ℝ)/5),(turnPoly z)^2)≤(11467:ℝ)/2500 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((19:ℝ)/100)) (hi ((19:ℝ)/100) ((1:ℝ)/5))]
    linarith only [hsum17,h18]
  have h19 : (∫ z in ((1:ℝ)/5)..((21:ℝ)/100),(turnPoly z)^2)≤(2809:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(53:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox20 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum19 : (∫ z in (0:ℝ)..((21:ℝ)/100),(turnPoly z)^2)≤(3569:ℝ)/625 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1:ℝ)/5)) (hi ((1:ℝ)/5) ((21:ℝ)/100))]
    linarith only [hsum18,h19]
  have h20 : (∫ z in ((21:ℝ)/100)..((11:ℝ)/50),(turnPoly z)^2)≤(11881:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(109:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox21 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum20 : (∫ z in (0:ℝ)..((11:ℝ)/50),(turnPoly z)^2)≤(13797:ℝ)/2000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((21:ℝ)/100)) (hi ((21:ℝ)/100) ((11:ℝ)/50))]
    linarith only [hsum19,h20]
  have h21 : (∫ z in ((11:ℝ)/50)..((23:ℝ)/100),(turnPoly z)^2)≤(784:ℝ)/625 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(56:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox22 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum21 : (∫ z in (0:ℝ)..((23:ℝ)/100),(turnPoly z)^2)≤(81529:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((11:ℝ)/50)) (hi ((11:ℝ)/50) ((23:ℝ)/100))]
    linarith only [hsum20,h21]
  have h22 : (∫ z in ((23:ℝ)/100)..((6:ℝ)/25),(turnPoly z)^2)≤(12769:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(113:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox23 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum22 : (∫ z in (0:ℝ)..((6:ℝ)/25),(turnPoly z)^2)≤(47149:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((23:ℝ)/100)) (hi ((23:ℝ)/100) ((6:ℝ)/25))]
    linarith only [hsum21,h22]
  have h23 : (∫ z in ((6:ℝ)/25)..((1:ℝ)/4),(turnPoly z)^2)≤(3249:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(57:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox24 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum23 : (∫ z in (0:ℝ)..((1:ℝ)/4),(turnPoly z)^2)≤(53647:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((6:ℝ)/25)) (hi ((6:ℝ)/25) ((1:ℝ)/4))]
    linarith only [hsum22,h23]
  have h24 : (∫ z in ((1:ℝ)/4)..((13:ℝ)/50),(turnPoly z)^2)≤(3249:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(57:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox25 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum24 : (∫ z in (0:ℝ)..((13:ℝ)/50),(turnPoly z)^2)≤(12029:ℝ)/1000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1:ℝ)/4)) (hi ((1:ℝ)/4) ((13:ℝ)/50))]
    linarith only [hsum23,h24]
  have h25 : (∫ z in ((13:ℝ)/50)..((27:ℝ)/100),(turnPoly z)^2)≤(784:ℝ)/625 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(56:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox26 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum25 : (∫ z in (0:ℝ)..((27:ℝ)/100),(turnPoly z)^2)≤(66417:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((13:ℝ)/50)) (hi ((13:ℝ)/50) ((27:ℝ)/100))]
    linarith only [hsum24,h25]
  have h26 : (∫ z in ((27:ℝ)/100)..((7:ℝ)/25),(turnPoly z)^2)≤(12321:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(111:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox27 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum26 : (∫ z in (0:ℝ)..((7:ℝ)/25),(turnPoly z)^2)≤(29031:ℝ)/2000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((27:ℝ)/100)) (hi ((27:ℝ)/100) ((7:ℝ)/25))]
    linarith only [hsum25,h26]
  have h27 : (∫ z in ((7:ℝ)/25)..((29:ℝ)/100),(turnPoly z)^2)≤(729:ℝ)/625 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(54:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox28 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum27 : (∫ z in (0:ℝ)..((29:ℝ)/100),(turnPoly z)^2)≤(156819:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((7:ℝ)/25)) (hi ((7:ℝ)/25) ((29:ℝ)/100))]
    linarith only [hsum26,h27]
  have h28 : (∫ z in ((29:ℝ)/100)..((3:ℝ)/10),(turnPoly z)^2)≤(2809:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(53:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox29 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum28 : (∫ z in (0:ℝ)..((3:ℝ)/10),(turnPoly z)^2)≤(33611:ℝ)/2000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((29:ℝ)/100)) (hi ((29:ℝ)/100) ((3:ℝ)/10))]
    linarith only [hsum27,h28]
  have h29 : (∫ z in ((3:ℝ)/10)..((31:ℝ)/100),(turnPoly z)^2)≤(10609:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(103:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox30 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum29 : (∫ z in (0:ℝ)..((31:ℝ)/100),(turnPoly z)^2)≤(22333:ℝ)/1250 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((3:ℝ)/10)) (hi ((3:ℝ)/10) ((31:ℝ)/100))]
    linarith only [hsum28,h29]
  have h30 : (∫ z in ((31:ℝ)/100)..((8:ℝ)/25),(turnPoly z)^2)≤(1:ℝ)/1 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(10:ℝ)/1 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox31 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum30 : (∫ z in (0:ℝ)..((8:ℝ)/25),(turnPoly z)^2)≤(23583:ℝ)/1250 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((31:ℝ)/100)) (hi ((31:ℝ)/100) ((8:ℝ)/25))]
    linarith only [hsum29,h30]
  have h31 : (∫ z in ((8:ℝ)/25)..((33:ℝ)/100),(turnPoly z)^2)≤(576:ℝ)/625 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(48:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox32 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum31 : (∫ z in (0:ℝ)..((33:ℝ)/100),(turnPoly z)^2)≤(4947:ℝ)/250 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((8:ℝ)/25)) (hi ((8:ℝ)/25) ((33:ℝ)/100))]
    linarith only [hsum30,h31]
  have h32 : (∫ z in ((33:ℝ)/100)..((17:ℝ)/50),(turnPoly z)^2)≤(8649:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(93:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox33 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum32 : (∫ z in (0:ℝ)..((17:ℝ)/50),(turnPoly z)^2)≤(206529:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((33:ℝ)/100)) (hi ((33:ℝ)/100) ((17:ℝ)/50))]
    linarith only [hsum31,h32]
  have h33 : (∫ z in ((17:ℝ)/50)..((7:ℝ)/20),(turnPoly z)^2)≤(81:ℝ)/100 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(9:ℝ)/1 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox34 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum33 : (∫ z in (0:ℝ)..((7:ℝ)/20),(turnPoly z)^2)≤(214629:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((17:ℝ)/50)) (hi ((17:ℝ)/50) ((7:ℝ)/20))]
    linarith only [hsum32,h33]
  have h34 : (∫ z in ((7:ℝ)/20)..((9:ℝ)/25),(turnPoly z)^2)≤(1849:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(43:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox35 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum34 : (∫ z in (0:ℝ)..((9:ℝ)/25),(turnPoly z)^2)≤(8881:ℝ)/400 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((7:ℝ)/20)) (hi ((7:ℝ)/20) ((9:ℝ)/25))]
    linarith only [hsum33,h34]
  have h35 : (∫ z in ((9:ℝ)/25)..((37:ℝ)/100),(turnPoly z)^2)≤(6889:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(83:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox36 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum35 : (∫ z in (0:ℝ)..((37:ℝ)/100),(turnPoly z)^2)≤(114457:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((9:ℝ)/25)) (hi ((9:ℝ)/25) ((37:ℝ)/100))]
    linarith only [hsum34,h35]
  have h36 : (∫ z in ((37:ℝ)/100)..((19:ℝ)/50),(turnPoly z)^2)≤(16:ℝ)/25 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(8:ℝ)/1 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox37 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum36 : (∫ z in (0:ℝ)..((19:ℝ)/50),(turnPoly z)^2)≤(117657:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((37:ℝ)/100)) (hi ((37:ℝ)/100) ((19:ℝ)/50))]
    linarith only [hsum35,h36]
  have h37 : (∫ z in ((19:ℝ)/50)..((39:ℝ)/100),(turnPoly z)^2)≤(5929:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(77:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox38 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum37 : (∫ z in (0:ℝ)..((39:ℝ)/100),(turnPoly z)^2)≤(241243:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((19:ℝ)/50)) (hi ((19:ℝ)/50) ((39:ℝ)/100))]
    linarith only [hsum36,h37]
  have h38 : (∫ z in ((39:ℝ)/100)..((2:ℝ)/5),(turnPoly z)^2)≤(1369:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(37:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox39 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum38 : (∫ z in (0:ℝ)..((2:ℝ)/5),(turnPoly z)^2)≤(246719:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((39:ℝ)/100)) (hi ((39:ℝ)/100) ((2:ℝ)/5))]
    linarith only [hsum37,h38]
  have h39 : (∫ z in ((2:ℝ)/5)..((41:ℝ)/100),(turnPoly z)^2)≤(324:ℝ)/625 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(36:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox40 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum39 : (∫ z in (0:ℝ)..((41:ℝ)/100),(turnPoly z)^2)≤(251903:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((2:ℝ)/5)) (hi ((2:ℝ)/5) ((41:ℝ)/100))]
    linarith only [hsum38,h39]
  have h40 : (∫ z in ((41:ℝ)/100)..((21:ℝ)/50),(turnPoly z)^2)≤(4761:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(69:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox41 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum40 : (∫ z in (0:ℝ)..((21:ℝ)/50),(turnPoly z)^2)≤(32083:ℝ)/1250 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((41:ℝ)/100)) (hi ((41:ℝ)/100) ((21:ℝ)/50))]
    linarith only [hsum39,h40]
  have h41 : (∫ z in ((21:ℝ)/50)..((43:ℝ)/100),(turnPoly z)^2)≤(4489:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(67:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox42 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum41 : (∫ z in (0:ℝ)..((43:ℝ)/100),(turnPoly z)^2)≤(261153:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((21:ℝ)/50)) (hi ((21:ℝ)/50) ((43:ℝ)/100))]
    linarith only [hsum40,h41]
  have h42 : (∫ z in ((43:ℝ)/100)..((11:ℝ)/25),(turnPoly z)^2)≤(169:ℝ)/400 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(13:ℝ)/2 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox43 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum42 : (∫ z in (0:ℝ)..((11:ℝ)/25),(turnPoly z)^2)≤(132689:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((43:ℝ)/100)) (hi ((43:ℝ)/100) ((11:ℝ)/25))]
    linarith only [hsum41,h42]
  have h43 : (∫ z in ((11:ℝ)/25)..((9:ℝ)/20),(turnPoly z)^2)≤(3969:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(63:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox44 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum43 : (∫ z in (0:ℝ)..((9:ℝ)/20),(turnPoly z)^2)≤(269347:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((11:ℝ)/25)) (hi ((11:ℝ)/25) ((9:ℝ)/20))]
    linarith only [hsum42,h43]
  have h44 : (∫ z in ((9:ℝ)/20)..((23:ℝ)/50),(turnPoly z)^2)≤(3721:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(61:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox45 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum44 : (∫ z in (0:ℝ)..((23:ℝ)/50),(turnPoly z)^2)≤(68267:ℝ)/2500 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((9:ℝ)/20)) (hi ((9:ℝ)/20) ((23:ℝ)/50))]
    linarith only [hsum43,h44]
  have h45 : (∫ z in ((23:ℝ)/50)..((47:ℝ)/100),(turnPoly z)^2)≤(9:ℝ)/25 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(6:ℝ)/1 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox46 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum45 : (∫ z in (0:ℝ)..((47:ℝ)/100),(turnPoly z)^2)≤(69167:ℝ)/2500 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((23:ℝ)/50)) (hi ((23:ℝ)/50) ((47:ℝ)/100))]
    linarith only [hsum44,h45]
  have h46 : (∫ z in ((47:ℝ)/100)..((12:ℝ)/25),(turnPoly z)^2)≤(841:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(29:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox47 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum46 : (∫ z in (0:ℝ)..((12:ℝ)/25),(turnPoly z)^2)≤(17502:ℝ)/625 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((47:ℝ)/100)) (hi ((47:ℝ)/100) ((12:ℝ)/25))]
    linarith only [hsum45,h46]
  have h47 : (∫ z in ((12:ℝ)/25)..((49:ℝ)/100),(turnPoly z)^2)≤(196:ℝ)/625 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(28:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox48 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum47 : (∫ z in (0:ℝ)..((49:ℝ)/100),(turnPoly z)^2)≤(17698:ℝ)/625 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((12:ℝ)/25)) (hi ((12:ℝ)/25) ((49:ℝ)/100))]
    linarith only [hsum46,h47]
  have h48 : (∫ z in ((49:ℝ)/100)..((1:ℝ)/2),(turnPoly z)^2)≤(729:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(27:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    exact (turnBox49 z (by linarith only [hz.1]) (by linarith only [hz.2])).1
  have hsum48 : (∫ z in (0:ℝ)..((1:ℝ)/2),(turnPoly z)^2)≤(71521:ℝ)/2500 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((49:ℝ)/100)) (hi ((49:ℝ)/100) ((1:ℝ)/2))]
    linarith only [hsum47,h48]
  have h49 : (∫ z in ((1:ℝ)/2)..((51:ℝ)/100),(turnPoly z)^2)≤(2809:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(53:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox49 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum49 : (∫ z in (0:ℝ)..((51:ℝ)/100),(turnPoly z)^2)≤(288893:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1:ℝ)/2)) (hi ((1:ℝ)/2) ((51:ℝ)/100))]
    linarith only [hsum48,h49]
  have h50 : (∫ z in ((51:ℝ)/100)..((13:ℝ)/25),(turnPoly z)^2)≤(2601:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(51:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox48 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum50 : (∫ z in (0:ℝ)..((13:ℝ)/25),(turnPoly z)^2)≤(145747:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((51:ℝ)/100)) (hi ((51:ℝ)/100) ((13:ℝ)/25))]
    linarith only [hsum49,h50]
  have h51 : (∫ z in ((13:ℝ)/25)..((53:ℝ)/100),(turnPoly z)^2)≤(1:ℝ)/4 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(5:ℝ)/1 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox47 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum51 : (∫ z in (0:ℝ)..((53:ℝ)/100),(turnPoly z)^2)≤(146997:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((13:ℝ)/25)) (hi ((13:ℝ)/25) ((53:ℝ)/100))]
    linarith only [hsum50,h51]
  have h52 : (∫ z in ((53:ℝ)/100)..((27:ℝ)/50),(turnPoly z)^2)≤(144:ℝ)/625 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(24:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox46 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum52 : (∫ z in (0:ℝ)..((27:ℝ)/50),(turnPoly z)^2)≤(148149:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((53:ℝ)/100)) (hi ((53:ℝ)/100) ((27:ℝ)/50))]
    linarith only [hsum51,h52]
  have h53 : (∫ z in ((27:ℝ)/50)..((11:ℝ)/20),(turnPoly z)^2)≤(529:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(23:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox45 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum53 : (∫ z in (0:ℝ)..((11:ℝ)/20),(turnPoly z)^2)≤(149207:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((27:ℝ)/50)) (hi ((27:ℝ)/50) ((11:ℝ)/20))]
    linarith only [hsum52,h53]
  have h54 : (∫ z in ((11:ℝ)/20)..((14:ℝ)/25),(turnPoly z)^2)≤(121:ℝ)/625 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(22:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox44 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum54 : (∫ z in (0:ℝ)..((14:ℝ)/25),(turnPoly z)^2)≤(6007:ℝ)/200 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((11:ℝ)/20)) (hi ((11:ℝ)/20) ((14:ℝ)/25))]
    linarith only [hsum53,h54]
  have h55 : (∫ z in ((14:ℝ)/25)..((57:ℝ)/100),(turnPoly z)^2)≤(441:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(21:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox43 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum55 : (∫ z in (0:ℝ)..((57:ℝ)/100),(turnPoly z)^2)≤(151057:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((14:ℝ)/25)) (hi ((14:ℝ)/25) ((57:ℝ)/100))]
    linarith only [hsum54,h55]
  have h56 : (∫ z in ((57:ℝ)/100)..((29:ℝ)/50),(turnPoly z)^2)≤(4:ℝ)/25 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(4:ℝ)/1 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox42 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum56 : (∫ z in (0:ℝ)..((29:ℝ)/50),(turnPoly z)^2)≤(151857:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((57:ℝ)/100)) (hi ((57:ℝ)/100) ((29:ℝ)/50))]
    linarith only [hsum55,h56]
  have h57 : (∫ z in ((29:ℝ)/50)..((59:ℝ)/100),(turnPoly z)^2)≤(1369:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(37:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox41 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum57 : (∫ z in (0:ℝ)..((59:ℝ)/100),(turnPoly z)^2)≤(305083:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((29:ℝ)/50)) (hi ((29:ℝ)/50) ((59:ℝ)/100))]
    linarith only [hsum56,h57]
  have h58 : (∫ z in ((59:ℝ)/100)..((3:ℝ)/5),(turnPoly z)^2)≤(289:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(17:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox40 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum58 : (∫ z in (0:ℝ)..((3:ℝ)/5),(turnPoly z)^2)≤(306239:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((59:ℝ)/100)) (hi ((59:ℝ)/100) ((3:ℝ)/5))]
    linarith only [hsum57,h58]
  have h59 : (∫ z in ((3:ℝ)/5)..((61:ℝ)/100),(turnPoly z)^2)≤(9:ℝ)/100 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(3:ℝ)/1 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox39 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum59 : (∫ z in (0:ℝ)..((61:ℝ)/100),(turnPoly z)^2)≤(307139:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((3:ℝ)/5)) (hi ((3:ℝ)/5) ((61:ℝ)/100))]
    linarith only [hsum58,h59]
  have h60 : (∫ z in ((61:ℝ)/100)..((31:ℝ)/50),(turnPoly z)^2)≤(169:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(13:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox38 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum60 : (∫ z in (0:ℝ)..((31:ℝ)/50),(turnPoly z)^2)≤(61563:ℝ)/2000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((61:ℝ)/100)) (hi ((61:ℝ)/100) ((31:ℝ)/50))]
    linarith only [hsum59,h60]
  have h61 : (∫ z in ((31:ℝ)/50)..((63:ℝ)/100),(turnPoly z)^2)≤(121:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(11:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox37 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum61 : (∫ z in (0:ℝ)..((63:ℝ)/100),(turnPoly z)^2)≤(308299:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((31:ℝ)/50)) (hi ((31:ℝ)/50) ((63:ℝ)/100))]
    linarith only [hsum60,h61]
  have h62 : (∫ z in ((63:ℝ)/100)..((16:ℝ)/25),(turnPoly z)^2)≤(36:ℝ)/625 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(12:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox36 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum62 : (∫ z in (0:ℝ)..((16:ℝ)/25),(turnPoly z)^2)≤(2471:ℝ)/80 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((63:ℝ)/100)) (hi ((63:ℝ)/100) ((16:ℝ)/25))]
    linarith only [hsum61,h62]
  have h63 : (∫ z in ((16:ℝ)/25)..((13:ℝ)/20),(turnPoly z)^2)≤(961:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(31:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox35 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum63 : (∫ z in (0:ℝ)..((13:ℝ)/20),(turnPoly z)^2)≤(77459:ℝ)/2500 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((16:ℝ)/25)) (hi ((16:ℝ)/25) ((13:ℝ)/20))]
    linarith only [hsum62,h63]
  have h64 : (∫ z in ((13:ℝ)/20)..((33:ℝ)/50),(turnPoly z)^2)≤(361:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(19:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox34 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum64 : (∫ z in (0:ℝ)..((33:ℝ)/50),(turnPoly z)^2)≤(3891:ℝ)/125 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((13:ℝ)/20)) (hi ((13:ℝ)/20) ((33:ℝ)/50))]
    linarith only [hsum63,h64]
  have h65 : (∫ z in ((33:ℝ)/50)..((67:ℝ)/100),(turnPoly z)^2)≤(2209:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(47:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox33 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum65 : (∫ z in (0:ℝ)..((67:ℝ)/100),(turnPoly z)^2)≤(313489:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((33:ℝ)/50)) (hi ((33:ℝ)/50) ((67:ℝ)/100))]
    linarith only [hsum64,h65]
  have h66 : (∫ z in ((67:ℝ)/100)..((17:ℝ)/25),(turnPoly z)^2)≤(196:ℝ)/625 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(28:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox32 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum66 : (∫ z in (0:ℝ)..((17:ℝ)/25),(turnPoly z)^2)≤(2533:ℝ)/80 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((67:ℝ)/100)) (hi ((67:ℝ)/100) ((17:ℝ)/25))]
    linarith only [hsum65,h66]
  have h67 : (∫ z in ((17:ℝ)/25)..((69:ℝ)/100),(turnPoly z)^2)≤(169:ℝ)/400 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(13:ℝ)/2 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox31 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum67 : (∫ z in (0:ℝ)..((69:ℝ)/100),(turnPoly z)^2)≤(6417:ℝ)/200 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((17:ℝ)/25)) (hi ((17:ℝ)/25) ((69:ℝ)/100))]
    linarith only [hsum66,h67]
  have h68 : (∫ z in ((69:ℝ)/100)..((7:ℝ)/10),(turnPoly z)^2)≤(9:ℝ)/16 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(15:ℝ)/2 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox30 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum68 : (∫ z in (0:ℝ)..((7:ℝ)/10),(turnPoly z)^2)≤(13059:ℝ)/400 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((69:ℝ)/100)) (hi ((69:ℝ)/100) ((7:ℝ)/10))]
    linarith only [hsum67,h68]
  have h69 : (∫ z in ((7:ℝ)/10)..((71:ℝ)/100),(turnPoly z)^2)≤(289:ℝ)/400 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(17:ℝ)/2 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox29 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum69 : (∫ z in (0:ℝ)..((71:ℝ)/100),(turnPoly z)^2)≤(3337:ℝ)/100 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((7:ℝ)/10)) (hi ((7:ℝ)/10) ((71:ℝ)/100))]
    linarith only [hsum68,h69]
  have h70 : (∫ z in ((71:ℝ)/100)..((18:ℝ)/25),(turnPoly z)^2)≤(361:ℝ)/400 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(19:ℝ)/2 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox28 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum70 : (∫ z in (0:ℝ)..((18:ℝ)/25),(turnPoly z)^2)≤(13709:ℝ)/400 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((71:ℝ)/100)) (hi ((71:ℝ)/100) ((18:ℝ)/25))]
    linarith only [hsum69,h70]
  have h71 : (∫ z in ((18:ℝ)/25)..((73:ℝ)/100),(turnPoly z)^2)≤(441:ℝ)/400 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(21:ℝ)/2 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox27 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum71 : (∫ z in (0:ℝ)..((73:ℝ)/100),(turnPoly z)^2)≤(283:ℝ)/8 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((18:ℝ)/25)) (hi ((18:ℝ)/25) ((73:ℝ)/100))]
    linarith only [hsum70,h71]
  have h72 : (∫ z in ((73:ℝ)/100)..((37:ℝ)/50),(turnPoly z)^2)≤(529:ℝ)/400 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(23:ℝ)/2 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox26 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum72 : (∫ z in (0:ℝ)..((37:ℝ)/50),(turnPoly z)^2)≤(14679:ℝ)/400 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((73:ℝ)/100)) (hi ((73:ℝ)/100) ((37:ℝ)/50))]
    linarith only [hsum71,h72]
  have h73 : (∫ z in ((37:ℝ)/50)..((3:ℝ)/4),(turnPoly z)^2)≤(961:ℝ)/625 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(62:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox25 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum73 : (∫ z in (0:ℝ)..((3:ℝ)/4),(turnPoly z)^2)≤(382351:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((37:ℝ)/50)) (hi ((37:ℝ)/50) ((3:ℝ)/4))]
    linarith only [hsum72,h73]
  have h74 : (∫ z in ((3:ℝ)/4)..((19:ℝ)/25),(turnPoly z)^2)≤(17689:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(133:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox24 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum74 : (∫ z in (0:ℝ)..((19:ℝ)/25),(turnPoly z)^2)≤(10001:ℝ)/250 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((3:ℝ)/4)) (hi ((3:ℝ)/4) ((19:ℝ)/25))]
    linarith only [hsum73,h74]
  have h75 : (∫ z in ((19:ℝ)/25)..((77:ℝ)/100),(turnPoly z)^2)≤(19881:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(141:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox23 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum75 : (∫ z in (0:ℝ)..((77:ℝ)/100),(turnPoly z)^2)≤(419921:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((19:ℝ)/25)) (hi ((19:ℝ)/25) ((77:ℝ)/100))]
    linarith only [hsum74,h75]
  have h76 : (∫ z in ((77:ℝ)/100)..((39:ℝ)/50),(turnPoly z)^2)≤(21609:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(147:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox22 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum76 : (∫ z in (0:ℝ)..((39:ℝ)/50),(turnPoly z)^2)≤(44153:ℝ)/1000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((77:ℝ)/100)) (hi ((77:ℝ)/100) ((39:ℝ)/50))]
    linarith only [hsum75,h76]
  have h77 : (∫ z in ((39:ℝ)/50)..((79:ℝ)/100),(turnPoly z)^2)≤(22801:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(151:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox21 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum77 : (∫ z in (0:ℝ)..((79:ℝ)/100),(turnPoly z)^2)≤(464331:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((39:ℝ)/50)) (hi ((39:ℝ)/50) ((79:ℝ)/100))]
    linarith only [hsum76,h77]
  have h78 : (∫ z in ((79:ℝ)/100)..((4:ℝ)/5),(turnPoly z)^2)≤(5929:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(77:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox20 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum78 : (∫ z in (0:ℝ)..((4:ℝ)/5),(turnPoly z)^2)≤(488047:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((79:ℝ)/100)) (hi ((79:ℝ)/100) ((4:ℝ)/5))]
    linarith only [hsum77,h78]
  have h79 : (∫ z in ((4:ℝ)/5)..((81:ℝ)/100),(turnPoly z)^2)≤(5929:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(77:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox19 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum79 : (∫ z in (0:ℝ)..((81:ℝ)/100),(turnPoly z)^2)≤(511763:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((4:ℝ)/5)) (hi ((4:ℝ)/5) ((81:ℝ)/100))]
    linarith only [hsum78,h79]
  have h80 : (∫ z in ((81:ℝ)/100)..((41:ℝ)/50),(turnPoly z)^2)≤(22801:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(151:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox18 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum80 : (∫ z in (0:ℝ)..((41:ℝ)/50),(turnPoly z)^2)≤(133641:ℝ)/2500 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((81:ℝ)/100)) (hi ((81:ℝ)/100) ((41:ℝ)/50))]
    linarith only [hsum79,h80]
  have h81 : (∫ z in ((41:ℝ)/50)..((83:ℝ)/100),(turnPoly z)^2)≤(841:ℝ)/400 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(29:ℝ)/2 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox17 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum81 : (∫ z in (0:ℝ)..((83:ℝ)/100),(turnPoly z)^2)≤(555589:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((41:ℝ)/50)) (hi ((41:ℝ)/50) ((83:ℝ)/100))]
    linarith only [hsum80,h81]
  have h82 : (∫ z in ((83:ℝ)/100)..((21:ℝ)/25),(turnPoly z)^2)≤(18769:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(137:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox16 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum82 : (∫ z in (0:ℝ)..((21:ℝ)/25),(turnPoly z)^2)≤(287179:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((83:ℝ)/100)) (hi ((83:ℝ)/100) ((21:ℝ)/25))]
    linarith only [hsum81,h82]
  have h83 : (∫ z in ((21:ℝ)/25)..((17:ℝ)/20),(turnPoly z)^2)≤(25:ℝ)/16 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(25:ℝ)/2 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox15 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum83 : (∫ z in (0:ℝ)..((17:ℝ)/20),(turnPoly z)^2)≤(589983:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((21:ℝ)/25)) (hi ((21:ℝ)/25) ((17:ℝ)/20))]
    linarith only [hsum82,h83]
  have h84 : (∫ z in ((17:ℝ)/20)..((43:ℝ)/50),(turnPoly z)^2)≤(12321:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(111:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox14 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum84 : (∫ z in (0:ℝ)..((43:ℝ)/50),(turnPoly z)^2)≤(37644:ℝ)/625 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((17:ℝ)/20)) (hi ((17:ℝ)/20) ((43:ℝ)/50))]
    linarith only [hsum83,h84]
  have h85 : (∫ z in ((43:ℝ)/50)..((87:ℝ)/100),(turnPoly z)^2)≤(2209:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(47:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox13 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum85 : (∫ z in (0:ℝ)..((87:ℝ)/100),(turnPoly z)^2)≤(30557:ℝ)/500 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((43:ℝ)/50)) (hi ((43:ℝ)/50) ((87:ℝ)/100))]
    linarith only [hsum84,h85]
  have h86 : (∫ z in ((87:ℝ)/100)..((22:ℝ)/25),(turnPoly z)^2)≤(361:ℝ)/625 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(38:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox12 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum86 : (∫ z in (0:ℝ)..((22:ℝ)/25),(turnPoly z)^2)≤(154229:ℝ)/2500 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((87:ℝ)/100)) (hi ((87:ℝ)/100) ((22:ℝ)/25))]
    linarith only [hsum85,h86]
  have h87 : (∫ z in ((22:ℝ)/25)..((89:ℝ)/100),(turnPoly z)^2)≤(841:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(29:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox11 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum87 : (∫ z in (0:ℝ)..((89:ℝ)/100),(turnPoly z)^2)≤(15507:ℝ)/250 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((22:ℝ)/25)) (hi ((22:ℝ)/25) ((89:ℝ)/100))]
    linarith only [hsum86,h87]
  have h88 : (∫ z in ((89:ℝ)/100)..((9:ℝ)/10),(turnPoly z)^2)≤(4:ℝ)/25 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(4:ℝ)/1 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox10 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum88 : (∫ z in (0:ℝ)..((9:ℝ)/10),(turnPoly z)^2)≤(15547:ℝ)/250 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((89:ℝ)/100)) (hi ((89:ℝ)/100) ((9:ℝ)/10))]
    linarith only [hsum87,h88]
  have h89 : (∫ z in ((9:ℝ)/10)..((91:ℝ)/100),(turnPoly z)^2)≤(1:ℝ)/16 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(5:ℝ)/2 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox9 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum89 : (∫ z in (0:ℝ)..((91:ℝ)/100),(turnPoly z)^2)≤(124501:ℝ)/2000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((9:ℝ)/10)) (hi ((9:ℝ)/10) ((91:ℝ)/100))]
    linarith only [hsum88,h89]
  have h90 : (∫ z in ((91:ℝ)/100)..((23:ℝ)/25),(turnPoly z)^2)≤(49:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(7:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox8 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum90 : (∫ z in (0:ℝ)..((23:ℝ)/25),(turnPoly z)^2)≤(622701:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((91:ℝ)/100)) (hi ((91:ℝ)/100) ((23:ℝ)/25))]
    linarith only [hsum89,h90]
  have h91 : (∫ z in ((23:ℝ)/25)..((93:ℝ)/100),(turnPoly z)^2)≤(9:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(3:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox7 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum91 : (∫ z in (0:ℝ)..((93:ℝ)/100),(turnPoly z)^2)≤(622737:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((23:ℝ)/25)) (hi ((23:ℝ)/25) ((93:ℝ)/100))]
    linarith only [hsum90,h91]
  have h92 : (∫ z in ((93:ℝ)/100)..((47:ℝ)/50),(turnPoly z)^2)≤(1:ℝ)/2500 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(1:ℝ)/5 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox6 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum92 : (∫ z in (0:ℝ)..((47:ℝ)/50),(turnPoly z)^2)≤(622741:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((93:ℝ)/100)) (hi ((93:ℝ)/100) ((47:ℝ)/50))]
    linarith only [hsum91,h92]
  have h93 : (∫ z in ((47:ℝ)/50)..((19:ℝ)/20),(turnPoly z)^2)≤(1:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(1:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox5 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum93 : (∫ z in (0:ℝ)..((19:ℝ)/20),(turnPoly z)^2)≤(311371:ℝ)/5000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((47:ℝ)/50)) (hi ((47:ℝ)/50) ((19:ℝ)/20))]
    linarith only [hsum92,h93]
  have h94 : (∫ z in ((19:ℝ)/20)..((24:ℝ)/25),(turnPoly z)^2)≤(1:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(1:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox4 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum94 : (∫ z in (0:ℝ)..((24:ℝ)/25),(turnPoly z)^2)≤(622743:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((19:ℝ)/20)) (hi ((19:ℝ)/20) ((24:ℝ)/25))]
    linarith only [hsum93,h94]
  have h95 : (∫ z in ((24:ℝ)/25)..((97:ℝ)/100),(turnPoly z)^2)≤(1:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(1:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox3 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum95 : (∫ z in (0:ℝ)..((97:ℝ)/100),(turnPoly z)^2)≤(77843:ℝ)/1250 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((24:ℝ)/25)) (hi ((24:ℝ)/25) ((97:ℝ)/100))]
    linarith only [hsum94,h95]
  have h96 : (∫ z in ((97:ℝ)/100)..((49:ℝ)/50),(turnPoly z)^2)≤(1:ℝ)/10000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(1:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBox2 (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum96 : (∫ z in (0:ℝ)..((49:ℝ)/50),(turnPoly z)^2)≤(124549:ℝ)/2000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((97:ℝ)/100)) (hi ((97:ℝ)/100) ((49:ℝ)/50))]
    linarith only [hsum95,h96]
  have h97 : (∫ z in ((49:ℝ)/50)..((1:ℝ)/1),(turnPoly z)^2)≤(1:ℝ)/5000 := by
    refine (turn_segment (by norm_num) (show (0:ℝ)≤(1:ℝ)/10 by norm_num) ?_).trans (by norm_num)
    intro z hz
    have h := (turnBoxTail (1-z) (by linarith only [hz.2]) (by linarith only [hz.1])).2
    simpa only [show 1-(1-z)=z by ring] using h
  have hsum97 : (∫ z in (0:ℝ)..((1:ℝ)/1),(turnPoly z)^2)≤(622747:ℝ)/10000 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((49:ℝ)/50)) (hi ((49:ℝ)/50) ((1:ℝ)/1))]
    linarith only [hsum96,h97]
  simpa using hsum97
#print axioms turn_energy_full
end EHReflect.Resolution.ABudget
