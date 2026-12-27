import EHReflect.K497K1TreeBF
import EHReflect.K497K1TreeHF
import EHReflect.K497K1Profile
import EHReflect.K497SlopeBoxes0
import EHReflect.K497SlopeBoxes1
import EHReflect.K497SlopeBoxes2
import EHReflect.K497SlopeBoxes3
import EHReflect.K497SlopeBoxes4
import EHReflect.K497SlopeBoxes5
import EHReflect.K497SlopeBoxes6
noncomputable section
namespace EHReflect.Resolution.K497
open Set Finset Filter Topology MeasureTheory Arithmetic Four Radius ABudget Interval
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem broad_const_table : ∀ i : Fin 200, 50 ≤ i.val→lowBF i=0 ∧ highBF i=0 := by decide +kernel

theorem broad_box (i : ℕ) (hi : i < 200) (x : ℝ) (hx : x∈Icc (cell 200 i) (cell 200 (i+1))) :
    (lowBF i:ℝ)/Hscale≤deriv broad x ∧ deriv broad x≤(highBF i:ℝ)/Hscale := by
  by_cases hI : i < 50
  · interval_cases i
    · rw [show lowBF 0=(-178157:ℤ) by rfl,show highBF 0=(-147773:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox49 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 1=(-175215:ℤ) by rfl,show highBF 1=(-145256:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox48 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 2=(-172176:ℤ) by rfl,show highBF 2=(-142637:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox47 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 3=(-169039:ℤ) by rfl,show highBF 3=(-139916:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox46 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 4=(-165802:ℤ) by rfl,show highBF 4=(-137092:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox45 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 5=(-162460:ℤ) by rfl,show highBF 5=(-134164:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox44 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 6=(-159009:ℤ) by rfl,show highBF 6=(-131128:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox43 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 7=(-155439:ℤ) by rfl,show highBF 7=(-127979:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox42 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 8=(-151744:ℤ) by rfl,show highBF 8=(-124711:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox41 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 9=(-147913:ℤ) by rfl,show highBF 9=(-121318:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox40 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 10=(-143937:ℤ) by rfl,show highBF 10=(-117792:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox39 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 11=(-139804:ℤ) by rfl,show highBF 11=(-114125:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox38 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 12=(-135504:ℤ) by rfl,show highBF 12=(-110311:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox37 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 13=(-131028:ℤ) by rfl,show highBF 13=(-106342:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox36 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 14=(-126366:ℤ) by rfl,show highBF 14=(-102213:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox35 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 15=(-121510:ℤ) by rfl,show highBF 15=(-97918:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox34 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 16=(-116455:ℤ) by rfl,show highBF 16=(-93433:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox33 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 17=(-111198:ℤ) by rfl,show highBF 17=(-88762:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox32 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 18=(-105739:ℤ) by rfl,show highBF 18=(-83927:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox31 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 19=(-100083:ℤ) by rfl,show highBF 19=(-78935:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox30 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 20=(-94239:ℤ) by rfl,show highBF 20=(-73800:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox29 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 21=(-88222:ℤ) by rfl,show highBF 21=(-68538:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox28 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 22=(-82053:ℤ) by rfl,show highBF 22=(-63173:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox27 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 23=(-75759:ℤ) by rfl,show highBF 23=(-57734:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox26 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 24=(-69376:ℤ) by rfl,show highBF 24=(-52259:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox25 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 25=(-62945:ℤ) by rfl,show highBF 25=(-46791:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox24 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 26=(-56517:ℤ) by rfl,show highBF 26=(-41378:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox23 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 27=(-50148:ℤ) by rfl,show highBF 27=(-36077:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox22 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 28=(-43901:ℤ) by rfl,show highBF 28=(-30949:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox21 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 29=(-37845:ℤ) by rfl,show highBF 29=(-26057:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox20 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 30=(-32051:ℤ) by rfl,show highBF 30=(-21467:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox19 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 31=(-26593:ℤ) by rfl,show highBF 31=(-17241:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox18 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 32=(-21541:ℤ) by rfl,show highBF 32=(-13439:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox17 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 33=(-16963:ℤ) by rfl,show highBF 33=(-10107:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox16 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 34=(-12915:ℤ) by rfl,show highBF 34=(-7282:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox15 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 35=(-9443:ℤ) by rfl,show highBF 35=(-4978:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox14 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 36=(-6570:ℤ) by rfl,show highBF 36=(-3189:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox13 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 37=(-4298:ℤ) by rfl,show highBF 37=(-1882:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox12 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 38=(-2602:ℤ) by rfl,show highBF 38=(-1000:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox11 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 39=(-1426:ℤ) by rfl,show highBF 39=(-463:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox10 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 40=(-686:ℤ) by rfl,show highBF 40=(-178:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox9 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 41=(-277:ℤ) by rfl,show highBF 41=(-53:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox8 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 42=(-88:ℤ) by rfl,show highBF 42=(-10:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox7 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 43=(-20:ℤ) by rfl,show highBF 43=(-1:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox6 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 44=(-3:ℤ) by rfl,show highBF 44=(0:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox5 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 45=(-1:ℤ) by rfl,show highBF 45=(0:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox4 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 46=(-1:ℤ) by rfl,show highBF 46=(0:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox3 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 47=(-1:ℤ) by rfl,show highBF 47=(0:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBox2 (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 48=(-1:ℤ) by rfl,show highBF 48=(1:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBoxTail (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
    · rw [show lowBF 49=(-1:ℤ) by rfl,show highBF 49=(1:ℤ) by rfl]
      norm_num [cell] at hx
      rw [broadD_formula]
      have hs := (slopeBoxTail (1/2-2*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      exact hs
  · have hc := broad_const_table ⟨i,hi⟩ (show 50 ≤ i from by omega)
    have hh : (50:ℝ) ≤ (i:ℝ) := by exact_mod_cast (show 50 ≤ i by omega)
    have h := hx.1
    unfold cell at h
    norm_num at h
    have hx25 : 1/4 ≤ x := by linarith
    rw [hc.1,hc.2,show deriv broad x=0 from profileDZero (by norm_num : (0:ℝ)<1/2) (by linarith only [hx25])]
    simp

theorem reflect_const_left : ∀ i : Fin 800, i.val < 250→lowHF i= -65536 ∧ highHF i= -65536 := by decide +kernel
theorem reflect_const_middle : ∀ i : Fin 800, 350 ≤ i.val→i.val < 400→lowHF i= -32768 ∧ highHF i= -32768 := by decide +kernel

theorem reflect_box_left (i : ℕ) (hi : i < 400) (x : ℝ) (hx : x∈Icc (cell 800 i) (cell 800 (i+1))) :
    (lowHF i:ℝ)/Hscale≤deriv reflect x ∧ deriv reflect x≤(highHF i:ℝ)/Hscale := by
  have hx50 : x≤1/2 := by
    have h := hx.2
    unfold cell at h
    norm_num at h
    have hh : (i+1:ℝ) ≤ 400 := by exact_mod_cast (show i+1 ≤ 400 by omega)
    linarith
  rw [reflectD_left x hx50]
  by_cases h0 : i < 250
  · have hz := reflect_const_left ⟨i,by omega⟩ h0
    have h := hx.2
    unfold cell at h
    norm_num at h
    have hh : (i+1:ℝ) ≤ 250 := by exact_mod_cast (show i+1 ≤ 250 by omega)
    have hx31 : x ≤ 5/16 := by linarith
    rw [hz.1,hz.2,narrowD_left x hx31]
    norm_num [Hscale]
  by_cases h1 : i < 350
  · have h2 : 250 ≤ i := by omega
    interval_cases i
    · rw [show lowHF 250=(-65537:ℤ) by rfl,show highHF 250=(-65535:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBoxTail (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 251=(-65537:ℤ) by rfl,show highHF 251=(-65535:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBoxTail (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 252=(-65537:ℤ) by rfl,show highHF 252=(-65535:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox2 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 253=(-65537:ℤ) by rfl,show highHF 253=(-65535:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox3 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 254=(-65537:ℤ) by rfl,show highHF 254=(-65535:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox4 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 255=(-65540:ℤ) by rfl,show highHF 255=(-65536:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox5 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 256=(-65561:ℤ) by rfl,show highHF 256=(-65537:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox6 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 257=(-65643:ℤ) by rfl,show highHF 257=(-65549:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox7 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 258=(-65865:ℤ) by rfl,show highHF 258=(-65598:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox8 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 259=(-66330:ℤ) by rfl,show highHF 259=(-65739:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox9 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 260=(-67142:ℤ) by rfl,show highHF 260=(-66051:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox10 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 261=(-68387:ℤ) by rfl,show highHF 261=(-66617:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox11 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 262=(-70116:ℤ) by rfl,show highHF 262=(-67514:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox12 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 263=(-72343:ℤ) by rfl,show highHF 263=(-68793:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox13 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 264=(-75050:ℤ) by rfl,show highHF 264=(-70477:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox14 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 265=(-78187:ℤ) by rfl,show highHF 265=(-72557:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox15 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 266=(-81687:ℤ) by rfl,show highHF 266=(-75002:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox16 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 267=(-85470:ℤ) by rfl,show highHF 267=(-77756:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox17 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 268=(-89450:ℤ) by rfl,show highHF 268=(-80756:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox18 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 269=(-93540:ℤ) by rfl,show highHF 269=(-83928:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox19 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 270=(-97658:ℤ) by rfl,show highHF 270=(-87197:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox20 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 271=(-101728:ℤ) by rfl,show highHF 271=(-90492:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox21 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 272=(-105682:ℤ) by rfl,show highHF 272=(-93746:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox22 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 273=(-109463:ℤ) by rfl,show highHF 273=(-96902:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox23 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 274=(-113024:ℤ) by rfl,show highHF 274=(-99910:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox24 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 275=(-116329:ℤ) by rfl,show highHF 275=(-102730:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox25 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 276=(-119350:ℤ) by rfl,show highHF 276=(-105330:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox26 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 277=(-122069:ℤ) by rfl,show highHF 277=(-107688:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox27 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 278=(-124478:ℤ) by rfl,show highHF 278=(-109791:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox28 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 279=(-126572:ℤ) by rfl,show highHF 279=(-111631:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox29 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 280=(-128356:ℤ) by rfl,show highHF 280=(-113206:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox30 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 281=(-129838:ℤ) by rfl,show highHF 281=(-114521:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox31 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 282=(-131030:ℤ) by rfl,show highHF 282=(-115584:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox32 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 283=(-131947:ℤ) by rfl,show highHF 283=(-116404:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox33 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 284=(-132606:ℤ) by rfl,show highHF 284=(-116983:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox34 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 285=(-133026:ℤ) by rfl,show highHF 285=(-117333:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox35 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 286=(-133225:ℤ) by rfl,show highHF 286=(-117487:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox36 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 287=(-133222:ℤ) by rfl,show highHF 287=(-117459:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox37 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 288=(-133036:ℤ) by rfl,show highHF 288=(-117266:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox38 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 289=(-132685:ℤ) by rfl,show highHF 289=(-116922:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox39 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 290=(-132187:ℤ) by rfl,show highHF 290=(-116443:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox40 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 291=(-131556:ℤ) by rfl,show highHF 291=(-115842:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox41 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 292=(-130808:ℤ) by rfl,show highHF 292=(-115131:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox42 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 293=(-129955:ℤ) by rfl,show highHF 293=(-114322:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox43 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 294=(-129010:ℤ) by rfl,show highHF 294=(-113424:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox44 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 295=(-127982:ℤ) by rfl,show highHF 295=(-112447:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox45 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 296=(-126880:ℤ) by rfl,show highHF 296=(-111398:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox46 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 297=(-125712:ℤ) by rfl,show highHF 297=(-110282:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox47 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 298=(-124484:ℤ) by rfl,show highHF 298=(-109107:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox48 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 299=(-123200:ℤ) by rfl,show highHF 299=(-107874:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox49 (1-(7/2-8*x)) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).2
      rw [show 1-(1-(7/2-8*x))=(7/2-8*x) by ring] at hs
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 300=(-121847:ℤ) by rfl,show highHF 300=(-106654:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox49 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 301=(-120376:ℤ) by rfl,show highHF 301=(-105396:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox48 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 302=(-118856:ℤ) by rfl,show highHF 302=(-104086:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox47 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 303=(-117288:ℤ) by rfl,show highHF 303=(-102726:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox46 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 304=(-115669:ℤ) by rfl,show highHF 304=(-101314:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox45 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 305=(-113998:ℤ) by rfl,show highHF 305=(-99850:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox44 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 306=(-112273:ℤ) by rfl,show highHF 306=(-98332:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox43 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 307=(-110488:ℤ) by rfl,show highHF 307=(-96757:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox42 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 308=(-108640:ℤ) by rfl,show highHF 308=(-95123:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox41 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 309=(-106725:ℤ) by rfl,show highHF 309=(-93427:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox40 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 310=(-104737:ℤ) by rfl,show highHF 310=(-91664:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox39 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 311=(-102670:ℤ) by rfl,show highHF 311=(-89830:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox38 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 312=(-100520:ℤ) by rfl,show highHF 312=(-87923:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox37 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 313=(-98282:ℤ) by rfl,show highHF 313=(-85939:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox36 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 314=(-95951:ℤ) by rfl,show highHF 314=(-83874:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox35 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 315=(-93523:ℤ) by rfl,show highHF 315=(-81727:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox34 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 316=(-90996:ℤ) by rfl,show highHF 316=(-79484:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox33 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 317=(-88367:ℤ) by rfl,show highHF 317=(-77149:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox32 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 318=(-85638:ℤ) by rfl,show highHF 318=(-74731:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox31 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 319=(-82810:ℤ) by rfl,show highHF 319=(-72235:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox30 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 320=(-79888:ℤ) by rfl,show highHF 320=(-69668:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox29 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 321=(-76879:ℤ) by rfl,show highHF 321=(-67037:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox28 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 322=(-73795:ℤ) by rfl,show highHF 322=(-64354:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox27 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 323=(-70648:ℤ) by rfl,show highHF 323=(-61635:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox26 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 324=(-67456:ℤ) by rfl,show highHF 324=(-58897:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox25 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 325=(-64241:ℤ) by rfl,show highHF 325=(-56163:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox24 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 326=(-61027:ℤ) by rfl,show highHF 326=(-53457:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox23 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 327=(-57842:ℤ) by rfl,show highHF 327=(-50806:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox22 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 328=(-54719:ℤ) by rfl,show highHF 328=(-48242:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox21 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 329=(-51691:ℤ) by rfl,show highHF 329=(-45796:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox20 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 330=(-48794:ℤ) by rfl,show highHF 330=(-43501:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox19 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 331=(-46065:ℤ) by rfl,show highHF 331=(-41388:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox18 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 332=(-43539:ℤ) by rfl,show highHF 332=(-39487:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox17 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 333=(-41250:ℤ) by rfl,show highHF 333=(-37821:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox16 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 334=(-39226:ℤ) by rfl,show highHF 334=(-36409:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox15 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 335=(-37490:ℤ) by rfl,show highHF 335=(-35257:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox14 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 336=(-36053:ℤ) by rfl,show highHF 336=(-34362:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox13 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 337=(-34917:ℤ) by rfl,show highHF 337=(-33709:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox12 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 338=(-34069:ℤ) by rfl,show highHF 338=(-33268:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox11 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 339=(-33481:ℤ) by rfl,show highHF 339=(-32999:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox10 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 340=(-33111:ℤ) by rfl,show highHF 340=(-32857:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox9 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 341=(-32907:ℤ) by rfl,show highHF 341=(-32794:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox8 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 342=(-32812:ℤ) by rfl,show highHF 342=(-32773:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox7 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 343=(-32778:ℤ) by rfl,show highHF 343=(-32768:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox6 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 344=(-32770:ℤ) by rfl,show highHF 344=(-32768:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox5 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 345=(-32769:ℤ) by rfl,show highHF 345=(-32768:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox4 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 346=(-32769:ℤ) by rfl,show highHF 346=(-32768:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox3 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 347=(-32769:ℤ) by rfl,show highHF 347=(-32768:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBox2 (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 348=(-32769:ℤ) by rfl,show highHF 348=(-32767:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBoxTail (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
    · rw [show lowHF 349=(-32769:ℤ) by rfl,show highHF 349=(-32767:ℤ) by rfl]
      norm_num [cell] at hx
      rw [narrowD_formula]
      have hs := (slopeBoxTail (7/2-8*x) (by linarith only [hx.1,hx.2]) (by linarith only [hx.1,hx.2])).1
      norm_num [Hscale,Holds] at hs ⊢
      constructor <;> linarith only [hs.1,hs.2]
  · have hz := reflect_const_middle ⟨i,by omega⟩ (show 350 ≤ i from by omega) hi
    have h := hx.1
    unfold cell at h
    norm_num at h
    have hh : (350:ℝ) ≤ (i:ℝ) := by exact_mod_cast (show 350 ≤ i by omega)
    have hx43 : 7/16 ≤ x := by linarith
    rw [hz.1,hz.2,show deriv narrow x=0 from profileDZero (by norm_num : (0:ℝ)<1/8) (by linarith only [hx43])]
    norm_num [Hscale]

theorem reflect_table_mirror : ∀ i : Fin 800, lowHF i= -65536-highHF (799-i.val) ∧ highHF i= -65536-lowHF (799-i.val) := by decide +kernel

theorem reflect_box (i : ℕ) (hi : i < 800) (x : ℝ) (hx : x∈Icc (cell 800 i) (cell 800 (i+1))) :
    (lowHF i:ℝ)/Hscale≤deriv reflect x ∧ deriv reflect x≤(highHF i:ℝ)/Hscale := by
  by_cases h : i < 400
  · exact reflect_box_left i h x hx
  have hj : 799-i < 400 := by omega
  have hcoord : 1-x∈Icc (cell 800 (799-i)) (cell 800 (799-i+1)) := by
    unfold cell at hx ⊢
    push_cast [Nat.cast_sub (show i≤799 by omega)] at *
    constructor <;> linarith only [hx.1,hx.2]
  have hl := reflect_box_left (799-i) hj (1-x) hcoord
  have ht := reflect_table_mirror ⟨i,hi⟩
  rw [ht.1,ht.2,reflectD_relation]
  push_cast
  norm_num [Hscale] at hl ⊢
  constructor <;> linarith only [hl.1,hl.2]

#print axioms broad_box
#print axioms reflect_box
end EHReflect.Resolution.K497
