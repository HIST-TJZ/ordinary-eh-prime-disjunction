import EHReflect.ABudgetCover
noncomputable section
namespace EHReflect.Resolution.ABudget.Interval
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def lowCap (k : ℕ) : ℚ := if k=0 then 1 else if k=1 then 3 else 13
theorem quotBoundsCap {ab bb : List Box} {a b : ℕ → ℝ}
    (ha : List.Forall₂ Box.ok ab (six a))
    (hb : List.Forall₂ Box.ok bb (six b))
    (prog : List Line) (hc : checks (ab++bb) prog [] = true)
    (hop : prog.map Line.op = quotProg.map Line.op)
    (k : ℕ) (hk : k ≤ 5)
    (C : ℚ)
    (hlo : -C ≤ ((results prog []).getD (qidx k) zeroBox).lo)
    (hhi : ((results prog []).getD (qidx k) zeroBox).hi ≤ C) :
    |qForm k a b| ≤ (C:ℝ) := by
  have hin : List.Forall₂ Box.ok (ab++bb) (atomInputs a b) := by
    exact List.rel_append ha hb
  have hs := sound hin prog List.Forall₂.nil hc
  rw [same_ops hop (atomInputs a b) []] at hs
  have hh := getD_ok hs (qidx k)
  have hsem : (execute (atomInputs a b) quotProg []).getD (qidx k) 0 = qForm k a b := by
    interval_cases k
    · exact quotSem0 a b
    · exact quotSem1 a b
    · exact quotSem2 a b
    · exact quotSem3 a b
    · exact quotSem4 a b
    · exact quotSem5 a b
  rw [hsem] at hh
  exact abs_le.mpr ⟨(by exact_mod_cast hlo :
    -(C:ℝ) ≤ (((results prog []).getD (qidx k) zeroBox).lo:ℝ)).trans hh.1,
    hh.2.trans (by exact_mod_cast hhi)⟩

theorem boundedLow2 (x : ℝ) (hl : (2:ℝ)/100 ≤ x) (hu : x ≤ (3:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((23058430092136939:ℚ)/1152921504606846976) ((34587645138205410:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((1118333859468641566:ℚ)/1152921504606846976) ((1129863074514710037:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox2.ok x⁻¹ := by
    unfold tBox2 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox2.ok (1-x)⁻¹ := by
    unfold uBox2 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa2 checkA2 sameA2
  have hb := atomBounds hU pb2 checkB2 sameB2
  refine quotBoundsCap ha hb pq2 checkQ2 sameQ2 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow3 (x : ℝ) (hl : (3:ℝ)/100 ≤ x) (hu : x ≤ (4:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((34587645138205409:ℚ)/1152921504606846976) ((46116860184273880:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((1106804644422573096:ℚ)/1152921504606846976) ((1118333859468641567:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox3.ok x⁻¹ := by
    unfold tBox3 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox3.ok (1-x)⁻¹ := by
    unfold uBox3 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa3 checkA3 sameA3
  have hb := atomBounds hU pb3 checkB3 sameB3
  refine quotBoundsCap ha hb pq3 checkQ3 sameQ3 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow4 (x : ℝ) (hl : (4:ℝ)/100 ≤ x) (hu : x ≤ (5:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((46116860184273879:ℚ)/1152921504606846976) ((57646075230342349:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((1095275429376504627:ℚ)/1152921504606846976) ((1106804644422573097:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox4.ok x⁻¹ := by
    unfold tBox4 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox4.ok (1-x)⁻¹ := by
    unfold uBox4 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa4 checkA4 sameA4
  have hb := atomBounds hU pb4 checkB4 sameB4
  refine quotBoundsCap ha hb pq4 checkQ4 sameQ4 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow5 (x : ℝ) (hl : (5:ℝ)/100 ≤ x) (hu : x ≤ (6:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((57646075230342348:ℚ)/1152921504606846976) ((69175290276410819:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((1083746214330436157:ℚ)/1152921504606846976) ((1095275429376504628:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox5.ok x⁻¹ := by
    unfold tBox5 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox5.ok (1-x)⁻¹ := by
    unfold uBox5 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa5 checkA5 sameA5
  have hb := atomBounds hU pb5 checkB5 sameB5
  refine quotBoundsCap ha hb pq5 checkQ5 sameQ5 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow6 (x : ℝ) (hl : (6:ℝ)/100 ≤ x) (hu : x ≤ (7:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((69175290276410818:ℚ)/1152921504606846976) ((80704505322479289:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((1072216999284367687:ℚ)/1152921504606846976) ((1083746214330436158:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox6.ok x⁻¹ := by
    unfold tBox6 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox6.ok (1-x)⁻¹ := by
    unfold uBox6 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa6 checkA6 sameA6
  have hb := atomBounds hU pb6 checkB6 sameB6
  refine quotBoundsCap ha hb pq6 checkQ6 sameQ6 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow7 (x : ℝ) (hl : (7:ℝ)/100 ≤ x) (hu : x ≤ (8:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((80704505322479288:ℚ)/1152921504606846976) ((92233720368547759:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((1060687784238299217:ℚ)/1152921504606846976) ((1072216999284367688:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox7.ok x⁻¹ := by
    unfold tBox7 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox7.ok (1-x)⁻¹ := by
    unfold uBox7 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa7 checkA7 sameA7
  have hb := atomBounds hU pb7 checkB7 sameB7
  refine quotBoundsCap ha hb pq7 checkQ7 sameQ7 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow8 (x : ℝ) (hl : (8:ℝ)/100 ≤ x) (hu : x ≤ (9:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((92233720368547758:ℚ)/1152921504606846976) ((103762935414616228:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((1049158569192230748:ℚ)/1152921504606846976) ((1060687784238299218:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox8.ok x⁻¹ := by
    unfold tBox8 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox8.ok (1-x)⁻¹ := by
    unfold uBox8 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa8 checkA8 sameA8
  have hb := atomBounds hU pb8 checkB8 sameB8
  refine quotBoundsCap ha hb pq8 checkQ8 sameQ8 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow9 (x : ℝ) (hl : (9:ℝ)/100 ≤ x) (hu : x ≤ (10:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((103762935414616227:ℚ)/1152921504606846976) ((115292150460684698:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((1037629354146162278:ℚ)/1152921504606846976) ((1049158569192230749:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox9.ok x⁻¹ := by
    unfold tBox9 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox9.ok (1-x)⁻¹ := by
    unfold uBox9 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa9 checkA9 sameA9
  have hb := atomBounds hU pb9 checkB9 sameB9
  refine quotBoundsCap ha hb pq9 checkQ9 sameQ9 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow10 (x : ℝ) (hl : (10:ℝ)/100 ≤ x) (hu : x ≤ (11:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((115292150460684697:ℚ)/1152921504606846976) ((126821365506753168:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((1026100139100093808:ℚ)/1152921504606846976) ((1037629354146162279:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox10.ok x⁻¹ := by
    unfold tBox10 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox10.ok (1-x)⁻¹ := by
    unfold uBox10 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa10 checkA10 sameA10
  have hb := atomBounds hU pb10 checkB10 sameB10
  refine quotBoundsCap ha hb pq10 checkQ10 sameQ10 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow11 (x : ℝ) (hl : (11:ℝ)/100 ≤ x) (hu : x ≤ (12:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((126821365506753167:ℚ)/1152921504606846976) ((138350580552821638:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((1014570924054025338:ℚ)/1152921504606846976) ((1026100139100093809:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox11.ok x⁻¹ := by
    unfold tBox11 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox11.ok (1-x)⁻¹ := by
    unfold uBox11 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa11 checkA11 sameA11
  have hb := atomBounds hU pb11 checkB11 sameB11
  refine quotBoundsCap ha hb pq11 checkQ11 sameQ11 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow12 (x : ℝ) (hl : (12:ℝ)/100 ≤ x) (hu : x ≤ (13:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((138350580552821637:ℚ)/1152921504606846976) ((149879795598890107:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((1003041709007956869:ℚ)/1152921504606846976) ((1014570924054025339:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox12.ok x⁻¹ := by
    unfold tBox12 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox12.ok (1-x)⁻¹ := by
    unfold uBox12 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa12 checkA12 sameA12
  have hb := atomBounds hU pb12 checkB12 sameB12
  refine quotBoundsCap ha hb pq12 checkQ12 sameQ12 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow13 (x : ℝ) (hl : (13:ℝ)/100 ≤ x) (hu : x ≤ (14:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((149879795598890106:ℚ)/1152921504606846976) ((161409010644958577:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((991512493961888399:ℚ)/1152921504606846976) ((1003041709007956870:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox13.ok x⁻¹ := by
    unfold tBox13 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox13.ok (1-x)⁻¹ := by
    unfold uBox13 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa13 checkA13 sameA13
  have hb := atomBounds hU pb13 checkB13 sameB13
  refine quotBoundsCap ha hb pq13 checkQ13 sameQ13 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow14 (x : ℝ) (hl : (14:ℝ)/100 ≤ x) (hu : x ≤ (15:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((161409010644958576:ℚ)/1152921504606846976) ((172938225691027047:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((979983278915819929:ℚ)/1152921504606846976) ((991512493961888400:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox14.ok x⁻¹ := by
    unfold tBox14 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox14.ok (1-x)⁻¹ := by
    unfold uBox14 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa14 checkA14 sameA14
  have hb := atomBounds hU pb14 checkB14 sameB14
  refine quotBoundsCap ha hb pq14 checkQ14 sameQ14 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow15 (x : ℝ) (hl : (15:ℝ)/100 ≤ x) (hu : x ≤ (16:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((172938225691027046:ℚ)/1152921504606846976) ((184467440737095517:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((968454063869751459:ℚ)/1152921504606846976) ((979983278915819930:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox15.ok x⁻¹ := by
    unfold tBox15 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox15.ok (1-x)⁻¹ := by
    unfold uBox15 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa15 checkA15 sameA15
  have hb := atomBounds hU pb15 checkB15 sameB15
  refine quotBoundsCap ha hb pq15 checkQ15 sameQ15 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow16 (x : ℝ) (hl : (16:ℝ)/100 ≤ x) (hu : x ≤ (17:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((184467440737095516:ℚ)/1152921504606846976) ((195996655783163986:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((956924848823682990:ℚ)/1152921504606846976) ((968454063869751460:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox16.ok x⁻¹ := by
    unfold tBox16 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox16.ok (1-x)⁻¹ := by
    unfold uBox16 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa16 checkA16 sameA16
  have hb := atomBounds hU pb16 checkB16 sameB16
  refine quotBoundsCap ha hb pq16 checkQ16 sameQ16 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow17 (x : ℝ) (hl : (17:ℝ)/100 ≤ x) (hu : x ≤ (18:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((195996655783163985:ℚ)/1152921504606846976) ((207525870829232456:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((945395633777614520:ℚ)/1152921504606846976) ((956924848823682991:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox17.ok x⁻¹ := by
    unfold tBox17 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox17.ok (1-x)⁻¹ := by
    unfold uBox17 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa17 checkA17 sameA17
  have hb := atomBounds hU pb17 checkB17 sameB17
  refine quotBoundsCap ha hb pq17 checkQ17 sameQ17 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow18 (x : ℝ) (hl : (18:ℝ)/100 ≤ x) (hu : x ≤ (19:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((207525870829232455:ℚ)/1152921504606846976) ((219055085875300926:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((933866418731546050:ℚ)/1152921504606846976) ((945395633777614521:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox18.ok x⁻¹ := by
    unfold tBox18 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox18.ok (1-x)⁻¹ := by
    unfold uBox18 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa18 checkA18 sameA18
  have hb := atomBounds hU pb18 checkB18 sameB18
  refine quotBoundsCap ha hb pq18 checkQ18 sameQ18 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow19 (x : ℝ) (hl : (19:ℝ)/100 ≤ x) (hu : x ≤ (20:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((219055085875300925:ℚ)/1152921504606846976) ((230584300921369396:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((922337203685477580:ℚ)/1152921504606846976) ((933866418731546051:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox19.ok x⁻¹ := by
    unfold tBox19 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox19.ok (1-x)⁻¹ := by
    unfold uBox19 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa19 checkA19 sameA19
  have hb := atomBounds hU pb19 checkB19 sameB19
  refine quotBoundsCap ha hb pq19 checkQ19 sameQ19 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow20 (x : ℝ) (hl : (20:ℝ)/100 ≤ x) (hu : x ≤ (21:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((230584300921369395:ℚ)/1152921504606846976) ((242113515967437865:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((910807988639409111:ℚ)/1152921504606846976) ((922337203685477581:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox20.ok x⁻¹ := by
    unfold tBox20 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox20.ok (1-x)⁻¹ := by
    unfold uBox20 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa20 checkA20 sameA20
  have hb := atomBounds hU pb20 checkB20 sameB20
  refine quotBoundsCap ha hb pq20 checkQ20 sameQ20 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow21 (x : ℝ) (hl : (21:ℝ)/100 ≤ x) (hu : x ≤ (22:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((242113515967437864:ℚ)/1152921504606846976) ((253642731013506335:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((899278773593340641:ℚ)/1152921504606846976) ((910807988639409112:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox21.ok x⁻¹ := by
    unfold tBox21 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox21.ok (1-x)⁻¹ := by
    unfold uBox21 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa21 checkA21 sameA21
  have hb := atomBounds hU pb21 checkB21 sameB21
  refine quotBoundsCap ha hb pq21 checkQ21 sameQ21 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow22 (x : ℝ) (hl : (22:ℝ)/100 ≤ x) (hu : x ≤ (23:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((253642731013506334:ℚ)/1152921504606846976) ((265171946059574805:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((887749558547272171:ℚ)/1152921504606846976) ((899278773593340642:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox22.ok x⁻¹ := by
    unfold tBox22 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox22.ok (1-x)⁻¹ := by
    unfold uBox22 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa22 checkA22 sameA22
  have hb := atomBounds hU pb22 checkB22 sameB22
  refine quotBoundsCap ha hb pq22 checkQ22 sameQ22 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow23 (x : ℝ) (hl : (23:ℝ)/100 ≤ x) (hu : x ≤ (24:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((265171946059574804:ℚ)/1152921504606846976) ((276701161105643275:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((876220343501203701:ℚ)/1152921504606846976) ((887749558547272172:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox23.ok x⁻¹ := by
    unfold tBox23 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox23.ok (1-x)⁻¹ := by
    unfold uBox23 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa23 checkA23 sameA23
  have hb := atomBounds hU pb23 checkB23 sameB23
  refine quotBoundsCap ha hb pq23 checkQ23 sameQ23 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow24 (x : ℝ) (hl : (24:ℝ)/100 ≤ x) (hu : x ≤ (25:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((276701161105643274:ℚ)/1152921504606846976) ((288230376151711744:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((864691128455135232:ℚ)/1152921504606846976) ((876220343501203702:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox24.ok x⁻¹ := by
    unfold tBox24 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox24.ok (1-x)⁻¹ := by
    unfold uBox24 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa24 checkA24 sameA24
  have hb := atomBounds hU pb24 checkB24 sameB24
  refine quotBoundsCap ha hb pq24 checkQ24 sameQ24 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow25 (x : ℝ) (hl : (25:ℝ)/100 ≤ x) (hu : x ≤ (26:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((288230376151711744:ℚ)/1152921504606846976) ((299759591197780214:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((853161913409066762:ℚ)/1152921504606846976) ((864691128455135232:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox25.ok x⁻¹ := by
    unfold tBox25 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox25.ok (1-x)⁻¹ := by
    unfold uBox25 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa25 checkA25 sameA25
  have hb := atomBounds hU pb25 checkB25 sameB25
  refine quotBoundsCap ha hb pq25 checkQ25 sameQ25 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow26 (x : ℝ) (hl : (26:ℝ)/100 ≤ x) (hu : x ≤ (27:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((299759591197780213:ℚ)/1152921504606846976) ((311288806243848684:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((841632698362998292:ℚ)/1152921504606846976) ((853161913409066763:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox26.ok x⁻¹ := by
    unfold tBox26 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox26.ok (1-x)⁻¹ := by
    unfold uBox26 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa26 checkA26 sameA26
  have hb := atomBounds hU pb26 checkB26 sameB26
  refine quotBoundsCap ha hb pq26 checkQ26 sameQ26 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow27 (x : ℝ) (hl : (27:ℝ)/100 ≤ x) (hu : x ≤ (28:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((311288806243848683:ℚ)/1152921504606846976) ((322818021289917154:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((830103483316929822:ℚ)/1152921504606846976) ((841632698362998293:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox27.ok x⁻¹ := by
    unfold tBox27 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox27.ok (1-x)⁻¹ := by
    unfold uBox27 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa27 checkA27 sameA27
  have hb := atomBounds hU pb27 checkB27 sameB27
  refine quotBoundsCap ha hb pq27 checkQ27 sameQ27 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow28 (x : ℝ) (hl : (28:ℝ)/100 ≤ x) (hu : x ≤ (29:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((322818021289917153:ℚ)/1152921504606846976) ((334347236335985624:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((818574268270861352:ℚ)/1152921504606846976) ((830103483316929823:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox28.ok x⁻¹ := by
    unfold tBox28 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox28.ok (1-x)⁻¹ := by
    unfold uBox28 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa28 checkA28 sameA28
  have hb := atomBounds hU pb28 checkB28 sameB28
  refine quotBoundsCap ha hb pq28 checkQ28 sameQ28 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow29 (x : ℝ) (hl : (29:ℝ)/100 ≤ x) (hu : x ≤ (30:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((334347236335985623:ℚ)/1152921504606846976) ((345876451382054093:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((807045053224792883:ℚ)/1152921504606846976) ((818574268270861353:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox29.ok x⁻¹ := by
    unfold tBox29 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox29.ok (1-x)⁻¹ := by
    unfold uBox29 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa29 checkA29 sameA29
  have hb := atomBounds hU pb29 checkB29 sameB29
  refine quotBoundsCap ha hb pq29 checkQ29 sameQ29 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow30 (x : ℝ) (hl : (30:ℝ)/100 ≤ x) (hu : x ≤ (31:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((345876451382054092:ℚ)/1152921504606846976) ((357405666428122563:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((795515838178724413:ℚ)/1152921504606846976) ((807045053224792884:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox30.ok x⁻¹ := by
    unfold tBox30 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox30.ok (1-x)⁻¹ := by
    unfold uBox30 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa30 checkA30 sameA30
  have hb := atomBounds hU pb30 checkB30 sameB30
  refine quotBoundsCap ha hb pq30 checkQ30 sameQ30 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow31 (x : ℝ) (hl : (31:ℝ)/100 ≤ x) (hu : x ≤ (32:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((357405666428122562:ℚ)/1152921504606846976) ((368934881474191033:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((783986623132655943:ℚ)/1152921504606846976) ((795515838178724414:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox31.ok x⁻¹ := by
    unfold tBox31 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox31.ok (1-x)⁻¹ := by
    unfold uBox31 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa31 checkA31 sameA31
  have hb := atomBounds hU pb31 checkB31 sameB31
  refine quotBoundsCap ha hb pq31 checkQ31 sameQ31 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow32 (x : ℝ) (hl : (32:ℝ)/100 ≤ x) (hu : x ≤ (33:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((368934881474191032:ℚ)/1152921504606846976) ((380464096520259503:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((772457408086587473:ℚ)/1152921504606846976) ((783986623132655944:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox32.ok x⁻¹ := by
    unfold tBox32 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox32.ok (1-x)⁻¹ := by
    unfold uBox32 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa32 checkA32 sameA32
  have hb := atomBounds hU pb32 checkB32 sameB32
  refine quotBoundsCap ha hb pq32 checkQ32 sameQ32 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow33 (x : ℝ) (hl : (33:ℝ)/100 ≤ x) (hu : x ≤ (34:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((380464096520259502:ℚ)/1152921504606846976) ((391993311566327972:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((760928193040519004:ℚ)/1152921504606846976) ((772457408086587474:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox33.ok x⁻¹ := by
    unfold tBox33 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox33.ok (1-x)⁻¹ := by
    unfold uBox33 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa33 checkA33 sameA33
  have hb := atomBounds hU pb33 checkB33 sameB33
  refine quotBoundsCap ha hb pq33 checkQ33 sameQ33 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow34 (x : ℝ) (hl : (34:ℝ)/100 ≤ x) (hu : x ≤ (35:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((391993311566327971:ℚ)/1152921504606846976) ((403522526612396442:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((749398977994450534:ℚ)/1152921504606846976) ((760928193040519005:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox34.ok x⁻¹ := by
    unfold tBox34 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox34.ok (1-x)⁻¹ := by
    unfold uBox34 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa34 checkA34 sameA34
  have hb := atomBounds hU pb34 checkB34 sameB34
  refine quotBoundsCap ha hb pq34 checkQ34 sameQ34 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow35 (x : ℝ) (hl : (35:ℝ)/100 ≤ x) (hu : x ≤ (36:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((403522526612396441:ℚ)/1152921504606846976) ((415051741658464912:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((737869762948382064:ℚ)/1152921504606846976) ((749398977994450535:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox35.ok x⁻¹ := by
    unfold tBox35 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox35.ok (1-x)⁻¹ := by
    unfold uBox35 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa35 checkA35 sameA35
  have hb := atomBounds hU pb35 checkB35 sameB35
  refine quotBoundsCap ha hb pq35 checkQ35 sameQ35 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow36 (x : ℝ) (hl : (36:ℝ)/100 ≤ x) (hu : x ≤ (37:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((415051741658464911:ℚ)/1152921504606846976) ((426580956704533382:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((726340547902313594:ℚ)/1152921504606846976) ((737869762948382065:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox36.ok x⁻¹ := by
    unfold tBox36 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox36.ok (1-x)⁻¹ := by
    unfold uBox36 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa36 checkA36 sameA36
  have hb := atomBounds hU pb36 checkB36 sameB36
  refine quotBoundsCap ha hb pq36 checkQ36 sameQ36 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow37 (x : ℝ) (hl : (37:ℝ)/100 ≤ x) (hu : x ≤ (38:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((426580956704533381:ℚ)/1152921504606846976) ((438110171750601851:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((714811332856245125:ℚ)/1152921504606846976) ((726340547902313595:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox37.ok x⁻¹ := by
    unfold tBox37 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox37.ok (1-x)⁻¹ := by
    unfold uBox37 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa37 checkA37 sameA37
  have hb := atomBounds hU pb37 checkB37 sameB37
  refine quotBoundsCap ha hb pq37 checkQ37 sameQ37 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow38 (x : ℝ) (hl : (38:ℝ)/100 ≤ x) (hu : x ≤ (39:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((438110171750601850:ℚ)/1152921504606846976) ((449639386796670321:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((703282117810176655:ℚ)/1152921504606846976) ((714811332856245126:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox38.ok x⁻¹ := by
    unfold tBox38 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox38.ok (1-x)⁻¹ := by
    unfold uBox38 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa38 checkA38 sameA38
  have hb := atomBounds hU pb38 checkB38 sameB38
  refine quotBoundsCap ha hb pq38 checkQ38 sameQ38 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow39 (x : ℝ) (hl : (39:ℝ)/100 ≤ x) (hu : x ≤ (40:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((449639386796670320:ℚ)/1152921504606846976) ((461168601842738791:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((691752902764108185:ℚ)/1152921504606846976) ((703282117810176656:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox39.ok x⁻¹ := by
    unfold tBox39 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox39.ok (1-x)⁻¹ := by
    unfold uBox39 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa39 checkA39 sameA39
  have hb := atomBounds hU pb39 checkB39 sameB39
  refine quotBoundsCap ha hb pq39 checkQ39 sameQ39 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow40 (x : ℝ) (hl : (40:ℝ)/100 ≤ x) (hu : x ≤ (41:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((461168601842738790:ℚ)/1152921504606846976) ((472697816888807261:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((680223687718039715:ℚ)/1152921504606846976) ((691752902764108186:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox40.ok x⁻¹ := by
    unfold tBox40 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox40.ok (1-x)⁻¹ := by
    unfold uBox40 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa40 checkA40 sameA40
  have hb := atomBounds hU pb40 checkB40 sameB40
  refine quotBoundsCap ha hb pq40 checkQ40 sameQ40 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow41 (x : ℝ) (hl : (41:ℝ)/100 ≤ x) (hu : x ≤ (42:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((472697816888807260:ℚ)/1152921504606846976) ((484227031934875730:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((668694472671971246:ℚ)/1152921504606846976) ((680223687718039716:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox41.ok x⁻¹ := by
    unfold tBox41 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox41.ok (1-x)⁻¹ := by
    unfold uBox41 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa41 checkA41 sameA41
  have hb := atomBounds hU pb41 checkB41 sameB41
  refine quotBoundsCap ha hb pq41 checkQ41 sameQ41 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow42 (x : ℝ) (hl : (42:ℝ)/100 ≤ x) (hu : x ≤ (43:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((484227031934875729:ℚ)/1152921504606846976) ((495756246980944200:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((657165257625902776:ℚ)/1152921504606846976) ((668694472671971247:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox42.ok x⁻¹ := by
    unfold tBox42 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox42.ok (1-x)⁻¹ := by
    unfold uBox42 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa42 checkA42 sameA42
  have hb := atomBounds hU pb42 checkB42 sameB42
  refine quotBoundsCap ha hb pq42 checkQ42 sameQ42 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow43 (x : ℝ) (hl : (43:ℝ)/100 ≤ x) (hu : x ≤ (44:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((495756246980944199:ℚ)/1152921504606846976) ((507285462027012670:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((645636042579834306:ℚ)/1152921504606846976) ((657165257625902777:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox43.ok x⁻¹ := by
    unfold tBox43 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox43.ok (1-x)⁻¹ := by
    unfold uBox43 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa43 checkA43 sameA43
  have hb := atomBounds hU pb43 checkB43 sameB43
  refine quotBoundsCap ha hb pq43 checkQ43 sameQ43 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow44 (x : ℝ) (hl : (44:ℝ)/100 ≤ x) (hu : x ≤ (45:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((507285462027012669:ℚ)/1152921504606846976) ((518814677073081140:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((634106827533765836:ℚ)/1152921504606846976) ((645636042579834307:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox44.ok x⁻¹ := by
    unfold tBox44 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox44.ok (1-x)⁻¹ := by
    unfold uBox44 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa44 checkA44 sameA44
  have hb := atomBounds hU pb44 checkB44 sameB44
  refine quotBoundsCap ha hb pq44 checkQ44 sameQ44 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow45 (x : ℝ) (hl : (45:ℝ)/100 ≤ x) (hu : x ≤ (46:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((518814677073081139:ℚ)/1152921504606846976) ((530343892119149609:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((622577612487697367:ℚ)/1152921504606846976) ((634106827533765837:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox45.ok x⁻¹ := by
    unfold tBox45 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox45.ok (1-x)⁻¹ := by
    unfold uBox45 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa45 checkA45 sameA45
  have hb := atomBounds hU pb45 checkB45 sameB45
  refine quotBoundsCap ha hb pq45 checkQ45 sameQ45 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow46 (x : ℝ) (hl : (46:ℝ)/100 ≤ x) (hu : x ≤ (47:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((530343892119149608:ℚ)/1152921504606846976) ((541873107165218079:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((611048397441628897:ℚ)/1152921504606846976) ((622577612487697368:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox46.ok x⁻¹ := by
    unfold tBox46 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox46.ok (1-x)⁻¹ := by
    unfold uBox46 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa46 checkA46 sameA46
  have hb := atomBounds hU pb46 checkB46 sameB46
  refine quotBoundsCap ha hb pq46 checkQ46 sameQ46 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow47 (x : ℝ) (hl : (47:ℝ)/100 ≤ x) (hu : x ≤ (48:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((541873107165218078:ℚ)/1152921504606846976) ((553402322211286549:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((599519182395560427:ℚ)/1152921504606846976) ((611048397441628898:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox47.ok x⁻¹ := by
    unfold tBox47 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox47.ok (1-x)⁻¹ := by
    unfold uBox47 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa47 checkA47 sameA47
  have hb := atomBounds hU pb47 checkB47 sameB47
  refine quotBoundsCap ha hb pq47 checkQ47 sameQ47 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow48 (x : ℝ) (hl : (48:ℝ)/100 ≤ x) (hu : x ≤ (49:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((553402322211286548:ℚ)/1152921504606846976) ((564931537257355019:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((587989967349491957:ℚ)/1152921504606846976) ((599519182395560428:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox48.ok x⁻¹ := by
    unfold tBox48 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox48.ok (1-x)⁻¹ := by
    unfold uBox48 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa48 checkA48 sameA48
  have hb := atomBounds hU pb48 checkB48 sameB48
  refine quotBoundsCap ha hb pq48 checkQ48 sameQ48 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLow49 (x : ℝ) (hl : (49:ℝ)/100 ≤ x) (hu : x ≤ (50:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((564931537257355018:ℚ)/1152921504606846976) ((576460752303423488:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hl,hu]
  have hy : Holds ((576460752303423488:ℚ)/1152921504606846976) ((587989967349491958:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have ht : tBox49.ok x⁻¹ := by
    unfold tBox49 Box.ok
    push_cast
    exact inv hx (by norm_num) (by norm_num) (by norm_num)
  have hU : uBox49.ok (1-x)⁻¹ := by
    unfold uBox49 Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := atomBounds ht pa49 checkA49 sameA49
  have hb := atomBounds hU pb49 checkB49 sameB49
  refine quotBoundsCap ha hb pq49 checkQ49 sameQ49 k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel


theorem boundedLowTail (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1/50) (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => leftAtom j x) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  have hx : Holds ((0:ℚ)/1152921504606846976) ((23058430092136940:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hx0,hx1]
  have hy : Holds ((1129863074514710036:ℚ)/1152921504606846976) ((1152921504606846976:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have hU : tailUBox.ok (1-x)⁻¹ := by
    unfold tailUBox Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := tailInputs x hx0 hx1
  have hb := atomBounds hU tailPB checkTailB sameTailB
  refine quotBoundsCap ha hb tailPQ checkTailQ sameTailQ k (by omega) (lowCap k) ?_ ?_
  · interval_cases k <;> decide +kernel
  · interval_cases k <;> decide +kernel

theorem regularLowCover (x : ℝ) (hl : 1/50 ≤ x) (hu : x ≤ 1/2)
    (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  by_cases hx : x = 1/2
  · subst x
    exact boundedLow49 _ (by norm_num) (by norm_num) k hk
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
  · exact boundedLow2 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow3 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow4 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow5 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow6 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow7 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow8 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow9 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow10 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow11 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow12 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow13 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow14 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow15 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow16 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow17 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow18 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow19 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow20 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow21 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow22 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow23 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow24 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow25 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow26 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow27 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow28 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow29 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow30 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow31 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow32 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow33 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow34 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow35 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow36 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow37 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow38 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow39 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow40 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow41 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow42 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow43 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow44 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow45 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow46 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow47 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow48 x (by simpa using hlo) (by linarith only [hhi]) k hk
  · exact boundedLow49 x (by simpa using hlo) (by linarith only [hhi]) k hk

theorem leftLowCover (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) (k : ℕ) (hk : k ≤ 2) :
    |qForm k (fun j => leftAtom j x) (fun j => atomForm j (1-x)⁻¹)| ≤ (lowCap k:ℝ) := by
  by_cases h : x ≤ 1/50
  · exact boundedLowTail x hx0 h k hk
  · have hz : x ≠ 0 := by linarith
    simpa only [leftAtom,if_neg hz] using regularLowCover x (le_of_not_ge h) hx1 k hk


#print axioms leftLowCover
end EHReflect.Resolution.ABudget.Interval
