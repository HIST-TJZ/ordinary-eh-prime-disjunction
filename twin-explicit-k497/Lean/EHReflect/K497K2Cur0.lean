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
theorem cur_0 (x : ℝ) (hl : (0:ℝ)/200≤x) (hu : x≤(1:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBoxTail x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_1 (x : ℝ) (hl : (1:ℝ)/200≤x) (hu : x≤(2:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBoxTail x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_2 (x : ℝ) (hl : (2:ℝ)/200≤x) (hu : x≤(3:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBoxTail x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_3 (x : ℝ) (hl : (3:ℝ)/200≤x) (hu : x≤(4:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBoxTail x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_4 (x : ℝ) (hl : (4:ℝ)/200≤x) (hu : x≤(5:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox2 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_5 (x : ℝ) (hl : (5:ℝ)/200≤x) (hu : x≤(6:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox2 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_6 (x : ℝ) (hl : (6:ℝ)/200≤x) (hu : x≤(7:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox3 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_7 (x : ℝ) (hl : (7:ℝ)/200≤x) (hu : x≤(8:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox3 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_8 (x : ℝ) (hl : (8:ℝ)/200≤x) (hu : x≤(9:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox4 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_9 (x : ℝ) (hl : (9:ℝ)/200≤x) (hu : x≤(10:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox4 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_10 (x : ℝ) (hl : (10:ℝ)/200≤x) (hu : x≤(11:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox5 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_11 (x : ℝ) (hl : (11:ℝ)/200≤x) (hu : x≤(12:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox5 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_12 (x : ℝ) (hl : (12:ℝ)/200≤x) (hu : x≤(13:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox6 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_13 (x : ℝ) (hl : (13:ℝ)/200≤x) (hu : x≤(14:ℝ)/200) :
    |turnPoly x|≤(1:ℝ)/10 := by
  have h := (turnBox6 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_14 (x : ℝ) (hl : (14:ℝ)/200≤x) (hu : x≤(15:ℝ)/200) :
    |turnPoly x|≤(3:ℝ)/10 := by
  have h := (turnBox7 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_15 (x : ℝ) (hl : (15:ℝ)/200≤x) (hu : x≤(16:ℝ)/200) :
    |turnPoly x|≤(3:ℝ)/10 := by
  have h := (turnBox7 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_16 (x : ℝ) (hl : (16:ℝ)/200≤x) (hu : x≤(17:ℝ)/200) :
    |turnPoly x|≤(6:ℝ)/10 := by
  have h := (turnBox8 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_17 (x : ℝ) (hl : (17:ℝ)/200≤x) (hu : x≤(18:ℝ)/200) :
    |turnPoly x|≤(6:ℝ)/10 := by
  have h := (turnBox8 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_18 (x : ℝ) (hl : (18:ℝ)/200≤x) (hu : x≤(19:ℝ)/200) :
    |turnPoly x|≤(11:ℝ)/10 := by
  have h := (turnBox9 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
theorem cur_19 (x : ℝ) (hl : (19:ℝ)/200≤x) (hu : x≤(20:ℝ)/200) :
    |turnPoly x|≤(11:ℝ)/10 := by
  have h := (turnBox9 x (by linarith only [hl]) (by linarith only [hu])).1
  linarith only [h]
end EHReflect.Resolution.K497