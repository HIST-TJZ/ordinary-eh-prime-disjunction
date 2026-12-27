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
theorem cur_20 (x : ℝ) (hl : (20:ℝ)/200≤x) (hu : x≤(21:ℝ)/200) :
    |turnPoly x|≤(19:ℝ)/10 := by
  have h := (turnBox10 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_21 (x : ℝ) (hl : (21:ℝ)/200≤x) (hu : x≤(22:ℝ)/200) :
    |turnPoly x|≤(19:ℝ)/10 := by
  have h := (turnBox10 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_22 (x : ℝ) (hl : (22:ℝ)/200≤x) (hu : x≤(23:ℝ)/200) :
    |turnPoly x|≤(27:ℝ)/10 := by
  have h := (turnBox11 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_23 (x : ℝ) (hl : (23:ℝ)/200≤x) (hu : x≤(24:ℝ)/200) :
    |turnPoly x|≤(27:ℝ)/10 := by
  have h := (turnBox11 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_24 (x : ℝ) (hl : (24:ℝ)/200≤x) (hu : x≤(25:ℝ)/200) :
    |turnPoly x|≤(37:ℝ)/10 := by
  have h := (turnBox12 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_25 (x : ℝ) (hl : (25:ℝ)/200≤x) (hu : x≤(26:ℝ)/200) :
    |turnPoly x|≤(37:ℝ)/10 := by
  have h := (turnBox12 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_26 (x : ℝ) (hl : (26:ℝ)/200≤x) (hu : x≤(27:ℝ)/200) :
    |turnPoly x|≤(48:ℝ)/10 := by
  have h := (turnBox13 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_27 (x : ℝ) (hl : (27:ℝ)/200≤x) (hu : x≤(28:ℝ)/200) :
    |turnPoly x|≤(48:ℝ)/10 := by
  have h := (turnBox13 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_28 (x : ℝ) (hl : (28:ℝ)/200≤x) (hu : x≤(29:ℝ)/200) :
    |turnPoly x|≤(59:ℝ)/10 := by
  have h := (turnBox14 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_29 (x : ℝ) (hl : (29:ℝ)/200≤x) (hu : x≤(30:ℝ)/200) :
    |turnPoly x|≤(59:ℝ)/10 := by
  have h := (turnBox14 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_30 (x : ℝ) (hl : (30:ℝ)/200≤x) (hu : x≤(31:ℝ)/200) :
    |turnPoly x|≤(69:ℝ)/10 := by
  have h := (turnBox15 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_31 (x : ℝ) (hl : (31:ℝ)/200≤x) (hu : x≤(32:ℝ)/200) :
    |turnPoly x|≤(69:ℝ)/10 := by
  have h := (turnBox15 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_32 (x : ℝ) (hl : (32:ℝ)/200≤x) (hu : x≤(33:ℝ)/200) :
    |turnPoly x|≤(78:ℝ)/10 := by
  have h := (turnBox16 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_33 (x : ℝ) (hl : (33:ℝ)/200≤x) (hu : x≤(34:ℝ)/200) :
    |turnPoly x|≤(78:ℝ)/10 := by
  have h := (turnBox16 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_34 (x : ℝ) (hl : (34:ℝ)/200≤x) (hu : x≤(35:ℝ)/200) :
    |turnPoly x|≤(87:ℝ)/10 := by
  have h := (turnBox17 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_35 (x : ℝ) (hl : (35:ℝ)/200≤x) (hu : x≤(36:ℝ)/200) :
    |turnPoly x|≤(87:ℝ)/10 := by
  have h := (turnBox17 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_36 (x : ℝ) (hl : (36:ℝ)/200≤x) (hu : x≤(37:ℝ)/200) :
    |turnPoly x|≤(94:ℝ)/10 := by
  have h := (turnBox18 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_37 (x : ℝ) (hl : (37:ℝ)/200≤x) (hu : x≤(38:ℝ)/200) :
    |turnPoly x|≤(94:ℝ)/10 := by
  have h := (turnBox18 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_38 (x : ℝ) (hl : (38:ℝ)/200≤x) (hu : x≤(39:ℝ)/200) :
    |turnPoly x|≤(101:ℝ)/10 := by
  have h := (turnBox19 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_39 (x : ℝ) (hl : (39:ℝ)/200≤x) (hu : x≤(40:ℝ)/200) :
    |turnPoly x|≤(101:ℝ)/10 := by
  have h := (turnBox19 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
end EHReflect.Resolution.K497