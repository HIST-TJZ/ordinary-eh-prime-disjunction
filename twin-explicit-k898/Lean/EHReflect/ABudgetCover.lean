import EHReflect.ABudgetModBox2
import EHReflect.ABudgetModBox3
import EHReflect.ABudgetModBox4
import EHReflect.ABudgetModBox5
import EHReflect.ABudgetModBox6
import EHReflect.ABudgetModBox7
import EHReflect.ABudgetModBox8
import EHReflect.ABudgetModBox9
import EHReflect.ABudgetModBox10
import EHReflect.ABudgetModBox11
import EHReflect.ABudgetModBox12
import EHReflect.ABudgetModBox13
import EHReflect.ABudgetModBox14
import EHReflect.ABudgetModBox15
import EHReflect.ABudgetModBox16
import EHReflect.ABudgetModBox17
import EHReflect.ABudgetModBox18
import EHReflect.ABudgetModBox19
import EHReflect.ABudgetModBox20
import EHReflect.ABudgetModBox21
import EHReflect.ABudgetModBox22
import EHReflect.ABudgetModBox23
import EHReflect.ABudgetModBox24
import EHReflect.ABudgetModBox25
import EHReflect.ABudgetModBox26
import EHReflect.ABudgetModBox27
import EHReflect.ABudgetModBox28
import EHReflect.ABudgetModBox29
import EHReflect.ABudgetModBox30
import EHReflect.ABudgetModBox31
import EHReflect.ABudgetModBox32
import EHReflect.ABudgetModBox33
import EHReflect.ABudgetModBox34
import EHReflect.ABudgetModBox35
import EHReflect.ABudgetModBox36
import EHReflect.ABudgetModBox37
import EHReflect.ABudgetModBox38
import EHReflect.ABudgetModBox39
import EHReflect.ABudgetModBox40
import EHReflect.ABudgetModBox41
import EHReflect.ABudgetModBox42
import EHReflect.ABudgetModBox43
import EHReflect.ABudgetModBox44
import EHReflect.ABudgetModBox45
import EHReflect.ABudgetModBox46
import EHReflect.ABudgetModBox47
import EHReflect.ABudgetModBox48
import EHReflect.ABudgetModBox49
import EHReflect.ABudgetModTail

namespace EHReflect.Resolution.ABudget.Interval

theorem regularCover (x : ℝ) (hl : 1/50 ≤ x) (hu : x ≤ 1/2)
    (k : ℕ) (hk : k ≤ 5) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ 2^20 := by
  by_cases hx : x = 1/2
  · subst x
    exact bounded49 _ (by norm_num) (by norm_num) k hk
  have hlt : x < 1/2 := lt_of_le_of_ne hu hx
  have hex : ∃ i : ℕ, 2 ≤ i ∧ i ≤ 49 ∧ (i:ℝ)/100 ≤ x ∧ x ≤ ((i:ℝ)+1)/100 := by
    let i := ⌊100*x⌋₊
    have hp : 0 ≤ 100*x := by linarith
    have hlo := Nat.floor_le hp
    have hhi := Nat.lt_floor_add_one (100*x)
    have hi2 : 2 ≤ i := by
      exact Nat.le_floor (by linarith only [hl] : (2:ℝ) ≤ 100*x)
    have hil : (i:ℝ) < 50 := by dsimp [i]; linarith only [hlo,hlt]
    have hin : i < 50 := by exact_mod_cast hil
    exact ⟨i,hi2,by omega,by dsimp [i]; linarith,by dsimp [i]; linarith⟩
  obtain ⟨i,hi2,hi49,hlo,hhi⟩ := hex
  interval_cases i
  · exact bounded2 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded3 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded4 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded5 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded6 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded7 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded8 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded9 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded10 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded11 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded12 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded13 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded14 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded15 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded16 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded17 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded18 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded19 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded20 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded21 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded22 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded23 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded24 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded25 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded26 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded27 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded28 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded29 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded30 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded31 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded32 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded33 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded34 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded35 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded36 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded37 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded38 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded39 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded40 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded41 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded42 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded43 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded44 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded45 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded46 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded47 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded48 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact bounded49 x (by simpa using hlo) (by linarith only [hhi]) k hk

theorem leftCover (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) (k : ℕ) (hk : k ≤ 5) :
    |qForm k (fun j => leftAtom j x) (fun j => atomForm j (1-x)⁻¹)| ≤ 2^20 := by
  by_cases h : x ≤ 1/50
  · exact boundedTail x hx0 h k hk
  · have hz : x ≠ 0 := by linarith
    simpa only [leftAtom,if_neg hz] using regularCover x (le_of_not_ge h) hx1 k hk

#print axioms regularCover
#print axioms leftCover
end EHReflect.Resolution.ABudget.Interval
