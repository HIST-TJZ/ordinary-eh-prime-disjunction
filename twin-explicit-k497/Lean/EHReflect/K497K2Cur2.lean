import EHReflect.K497TurnBoxes0
import EHReflect.K497TurnBoxes1
import EHReflect.K497TurnBoxes2
import EHReflect.K497TurnBoxes3
import EHReflect.K497TurnBoxes4
import EHReflect.K497TurnBoxes5
import EHReflect.K497TurnBoxes6
noncomputable section
namespace EHReflect.Resolution.K497
open ABudget Interval
set_option maxHeartbeats 1000000
theorem cur_40 (x : ℝ) (hl : (40:ℝ)/200≤x) (hu : x≤(41:ℝ)/200) :
    |turnPoly x|≤(106:ℝ)/10 := by
  have h := (turnBox20 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_41 (x : ℝ) (hl : (41:ℝ)/200≤x) (hu : x≤(42:ℝ)/200) :
    |turnPoly x|≤(106:ℝ)/10 := by
  have h := (turnBox20 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_42 (x : ℝ) (hl : (42:ℝ)/200≤x) (hu : x≤(43:ℝ)/200) :
    |turnPoly x|≤(109:ℝ)/10 := by
  have h := (turnBox21 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_43 (x : ℝ) (hl : (43:ℝ)/200≤x) (hu : x≤(44:ℝ)/200) :
    |turnPoly x|≤(109:ℝ)/10 := by
  have h := (turnBox21 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_44 (x : ℝ) (hl : (44:ℝ)/200≤x) (hu : x≤(45:ℝ)/200) :
    |turnPoly x|≤(112:ℝ)/10 := by
  have h := (turnBox22 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_45 (x : ℝ) (hl : (45:ℝ)/200≤x) (hu : x≤(46:ℝ)/200) :
    |turnPoly x|≤(112:ℝ)/10 := by
  have h := (turnBox22 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_46 (x : ℝ) (hl : (46:ℝ)/200≤x) (hu : x≤(47:ℝ)/200) :
    |turnPoly x|≤(113:ℝ)/10 := by
  have h := (turnBox23 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_47 (x : ℝ) (hl : (47:ℝ)/200≤x) (hu : x≤(48:ℝ)/200) :
    |turnPoly x|≤(113:ℝ)/10 := by
  have h := (turnBox23 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_48 (x : ℝ) (hl : (48:ℝ)/200≤x) (hu : x≤(49:ℝ)/200) :
    |turnPoly x|≤(114:ℝ)/10 := by
  have h := (turnBox24 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_49 (x : ℝ) (hl : (49:ℝ)/200≤x) (hu : x≤(50:ℝ)/200) :
    |turnPoly x|≤(114:ℝ)/10 := by
  have h := (turnBox24 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_50 (x : ℝ) (hl : (50:ℝ)/200≤x) (hu : x≤(51:ℝ)/200) :
    |turnPoly x|≤(114:ℝ)/10 := by
  have h := (turnBox25 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_51 (x : ℝ) (hl : (51:ℝ)/200≤x) (hu : x≤(52:ℝ)/200) :
    |turnPoly x|≤(114:ℝ)/10 := by
  have h := (turnBox25 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_52 (x : ℝ) (hl : (52:ℝ)/200≤x) (hu : x≤(53:ℝ)/200) :
    |turnPoly x|≤(112:ℝ)/10 := by
  have h := (turnBox26 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_53 (x : ℝ) (hl : (53:ℝ)/200≤x) (hu : x≤(54:ℝ)/200) :
    |turnPoly x|≤(112:ℝ)/10 := by
  have h := (turnBox26 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_54 (x : ℝ) (hl : (54:ℝ)/200≤x) (hu : x≤(55:ℝ)/200) :
    |turnPoly x|≤(111:ℝ)/10 := by
  have h := (turnBox27 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_55 (x : ℝ) (hl : (55:ℝ)/200≤x) (hu : x≤(56:ℝ)/200) :
    |turnPoly x|≤(111:ℝ)/10 := by
  have h := (turnBox27 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_56 (x : ℝ) (hl : (56:ℝ)/200≤x) (hu : x≤(57:ℝ)/200) :
    |turnPoly x|≤(108:ℝ)/10 := by
  have h := (turnBox28 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_57 (x : ℝ) (hl : (57:ℝ)/200≤x) (hu : x≤(58:ℝ)/200) :
    |turnPoly x|≤(108:ℝ)/10 := by
  have h := (turnBox28 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_58 (x : ℝ) (hl : (58:ℝ)/200≤x) (hu : x≤(59:ℝ)/200) :
    |turnPoly x|≤(106:ℝ)/10 := by
  have h := (turnBox29 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_59 (x : ℝ) (hl : (59:ℝ)/200≤x) (hu : x≤(60:ℝ)/200) :
    |turnPoly x|≤(106:ℝ)/10 := by
  have h := (turnBox29 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
end EHReflect.Resolution.K497