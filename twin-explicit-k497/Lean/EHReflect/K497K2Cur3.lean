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
theorem cur_60 (x : ℝ) (hl : (60:ℝ)/200≤x) (hu : x≤(61:ℝ)/200) :
    |turnPoly x|≤(103:ℝ)/10 := by
  have h := (turnBox30 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_61 (x : ℝ) (hl : (61:ℝ)/200≤x) (hu : x≤(62:ℝ)/200) :
    |turnPoly x|≤(103:ℝ)/10 := by
  have h := (turnBox30 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_62 (x : ℝ) (hl : (62:ℝ)/200≤x) (hu : x≤(63:ℝ)/200) :
    |turnPoly x|≤(100:ℝ)/10 := by
  have h := (turnBox31 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_63 (x : ℝ) (hl : (63:ℝ)/200≤x) (hu : x≤(64:ℝ)/200) :
    |turnPoly x|≤(100:ℝ)/10 := by
  have h := (turnBox31 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_64 (x : ℝ) (hl : (64:ℝ)/200≤x) (hu : x≤(65:ℝ)/200) :
    |turnPoly x|≤(96:ℝ)/10 := by
  have h := (turnBox32 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_65 (x : ℝ) (hl : (65:ℝ)/200≤x) (hu : x≤(66:ℝ)/200) :
    |turnPoly x|≤(96:ℝ)/10 := by
  have h := (turnBox32 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_66 (x : ℝ) (hl : (66:ℝ)/200≤x) (hu : x≤(67:ℝ)/200) :
    |turnPoly x|≤(93:ℝ)/10 := by
  have h := (turnBox33 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_67 (x : ℝ) (hl : (67:ℝ)/200≤x) (hu : x≤(68:ℝ)/200) :
    |turnPoly x|≤(93:ℝ)/10 := by
  have h := (turnBox33 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_68 (x : ℝ) (hl : (68:ℝ)/200≤x) (hu : x≤(69:ℝ)/200) :
    |turnPoly x|≤(90:ℝ)/10 := by
  have h := (turnBox34 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_69 (x : ℝ) (hl : (69:ℝ)/200≤x) (hu : x≤(70:ℝ)/200) :
    |turnPoly x|≤(90:ℝ)/10 := by
  have h := (turnBox34 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_70 (x : ℝ) (hl : (70:ℝ)/200≤x) (hu : x≤(71:ℝ)/200) :
    |turnPoly x|≤(86:ℝ)/10 := by
  have h := (turnBox35 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_71 (x : ℝ) (hl : (71:ℝ)/200≤x) (hu : x≤(72:ℝ)/200) :
    |turnPoly x|≤(86:ℝ)/10 := by
  have h := (turnBox35 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_72 (x : ℝ) (hl : (72:ℝ)/200≤x) (hu : x≤(73:ℝ)/200) :
    |turnPoly x|≤(83:ℝ)/10 := by
  have h := (turnBox36 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_73 (x : ℝ) (hl : (73:ℝ)/200≤x) (hu : x≤(74:ℝ)/200) :
    |turnPoly x|≤(83:ℝ)/10 := by
  have h := (turnBox36 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_74 (x : ℝ) (hl : (74:ℝ)/200≤x) (hu : x≤(75:ℝ)/200) :
    |turnPoly x|≤(80:ℝ)/10 := by
  have h := (turnBox37 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_75 (x : ℝ) (hl : (75:ℝ)/200≤x) (hu : x≤(76:ℝ)/200) :
    |turnPoly x|≤(80:ℝ)/10 := by
  have h := (turnBox37 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_76 (x : ℝ) (hl : (76:ℝ)/200≤x) (hu : x≤(77:ℝ)/200) :
    |turnPoly x|≤(77:ℝ)/10 := by
  have h := (turnBox38 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_77 (x : ℝ) (hl : (77:ℝ)/200≤x) (hu : x≤(78:ℝ)/200) :
    |turnPoly x|≤(77:ℝ)/10 := by
  have h := (turnBox38 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_78 (x : ℝ) (hl : (78:ℝ)/200≤x) (hu : x≤(79:ℝ)/200) :
    |turnPoly x|≤(74:ℝ)/10 := by
  have h := (turnBox39 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_79 (x : ℝ) (hl : (79:ℝ)/200≤x) (hu : x≤(80:ℝ)/200) :
    |turnPoly x|≤(74:ℝ)/10 := by
  have h := (turnBox39 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
end EHReflect.Resolution.K497