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
theorem cur_80 (x : ℝ) (hl : (80:ℝ)/200≤x) (hu : x≤(81:ℝ)/200) :
    |turnPoly x|≤(72:ℝ)/10 := by
  have h := (turnBox40 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_81 (x : ℝ) (hl : (81:ℝ)/200≤x) (hu : x≤(82:ℝ)/200) :
    |turnPoly x|≤(72:ℝ)/10 := by
  have h := (turnBox40 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_82 (x : ℝ) (hl : (82:ℝ)/200≤x) (hu : x≤(83:ℝ)/200) :
    |turnPoly x|≤(69:ℝ)/10 := by
  have h := (turnBox41 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_83 (x : ℝ) (hl : (83:ℝ)/200≤x) (hu : x≤(84:ℝ)/200) :
    |turnPoly x|≤(69:ℝ)/10 := by
  have h := (turnBox41 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_84 (x : ℝ) (hl : (84:ℝ)/200≤x) (hu : x≤(85:ℝ)/200) :
    |turnPoly x|≤(67:ℝ)/10 := by
  have h := (turnBox42 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_85 (x : ℝ) (hl : (85:ℝ)/200≤x) (hu : x≤(86:ℝ)/200) :
    |turnPoly x|≤(67:ℝ)/10 := by
  have h := (turnBox42 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_86 (x : ℝ) (hl : (86:ℝ)/200≤x) (hu : x≤(87:ℝ)/200) :
    |turnPoly x|≤(65:ℝ)/10 := by
  have h := (turnBox43 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_87 (x : ℝ) (hl : (87:ℝ)/200≤x) (hu : x≤(88:ℝ)/200) :
    |turnPoly x|≤(65:ℝ)/10 := by
  have h := (turnBox43 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_88 (x : ℝ) (hl : (88:ℝ)/200≤x) (hu : x≤(89:ℝ)/200) :
    |turnPoly x|≤(63:ℝ)/10 := by
  have h := (turnBox44 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_89 (x : ℝ) (hl : (89:ℝ)/200≤x) (hu : x≤(90:ℝ)/200) :
    |turnPoly x|≤(63:ℝ)/10 := by
  have h := (turnBox44 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_90 (x : ℝ) (hl : (90:ℝ)/200≤x) (hu : x≤(91:ℝ)/200) :
    |turnPoly x|≤(61:ℝ)/10 := by
  have h := (turnBox45 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_91 (x : ℝ) (hl : (91:ℝ)/200≤x) (hu : x≤(92:ℝ)/200) :
    |turnPoly x|≤(61:ℝ)/10 := by
  have h := (turnBox45 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_92 (x : ℝ) (hl : (92:ℝ)/200≤x) (hu : x≤(93:ℝ)/200) :
    |turnPoly x|≤(60:ℝ)/10 := by
  have h := (turnBox46 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_93 (x : ℝ) (hl : (93:ℝ)/200≤x) (hu : x≤(94:ℝ)/200) :
    |turnPoly x|≤(60:ℝ)/10 := by
  have h := (turnBox46 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_94 (x : ℝ) (hl : (94:ℝ)/200≤x) (hu : x≤(95:ℝ)/200) :
    |turnPoly x|≤(58:ℝ)/10 := by
  have h := (turnBox47 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_95 (x : ℝ) (hl : (95:ℝ)/200≤x) (hu : x≤(96:ℝ)/200) :
    |turnPoly x|≤(58:ℝ)/10 := by
  have h := (turnBox47 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_96 (x : ℝ) (hl : (96:ℝ)/200≤x) (hu : x≤(97:ℝ)/200) :
    |turnPoly x|≤(56:ℝ)/10 := by
  have h := (turnBox48 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_97 (x : ℝ) (hl : (97:ℝ)/200≤x) (hu : x≤(98:ℝ)/200) :
    |turnPoly x|≤(56:ℝ)/10 := by
  have h := (turnBox48 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_98 (x : ℝ) (hl : (98:ℝ)/200≤x) (hu : x≤(99:ℝ)/200) :
    |turnPoly x|≤(54:ℝ)/10 := by
  have h := (turnBox49 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_99 (x : ℝ) (hl : (99:ℝ)/200≤x) (hu : x≤(100:ℝ)/200) :
    |turnPoly x|≤(54:ℝ)/10 := by
  have h := (turnBox49 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
end EHReflect.Resolution.K497