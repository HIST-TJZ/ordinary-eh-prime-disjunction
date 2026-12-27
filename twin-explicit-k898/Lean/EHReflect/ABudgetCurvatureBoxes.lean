import EHReflect.ABudgetRateJet
noncomputable section
namespace EHReflect.Resolution.ABudget.Interval
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem quotBoundsI {ab bb : List Box} {a b : ℕ → ℝ}
    (ha : List.Forall₂ Box.ok ab (six a))
    (hb : List.Forall₂ Box.ok bb (six b))
    (prog : List Line) (hc : checks (ab++bb) prog [] = true)
    (hop : prog.map Line.op = quotProg.map Line.op)
    (k : ℕ) (hk : k ≤ 5)
    : ((results prog []).getD (qidx k) zeroBox).ok (qForm k a b) := by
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
  exact hh

theorem rawBoxTail (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1/50) (k : ℕ) (hk : k ≤ 2) :
    ((results tailPQ []).getD (qidx k) zeroBox).ok (qForm k (fun j => leftAtom j x) (fun j => atomForm j (1-x)⁻¹)) := by
  have hx : Holds ((0:ℚ)/1152921504606846976) ((23058430092136940:ℚ)/1152921504606846976) x := by constructor <;> linarith only [hx0,hx1]
  have hy : Holds ((1129863074514710036:ℚ)/1152921504606846976) ((1152921504606846976:ℚ)/1152921504606846976) (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  have hU : tailUBox.ok (1-x)⁻¹ := by
    unfold tailUBox Box.ok
    push_cast
    exact inv hy (by norm_num) (by norm_num) (by norm_num)
  have ha := tailInputs x hx0 hx1
  have hb := atomBounds hU tailPB checkTailB sameTailB
  exact quotBoundsI ha hb tailPQ checkTailQ sameTailQ k (by omega)

theorem rawBox2 (x : ℝ) (hl : (2:ℝ)/100 ≤ x) (hu : x ≤ (3:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq2 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq2 checkQ2 sameQ2 k (by omega)

theorem rawBox3 (x : ℝ) (hl : (3:ℝ)/100 ≤ x) (hu : x ≤ (4:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq3 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq3 checkQ3 sameQ3 k (by omega)

theorem rawBox4 (x : ℝ) (hl : (4:ℝ)/100 ≤ x) (hu : x ≤ (5:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq4 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq4 checkQ4 sameQ4 k (by omega)

theorem rawBox5 (x : ℝ) (hl : (5:ℝ)/100 ≤ x) (hu : x ≤ (6:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq5 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq5 checkQ5 sameQ5 k (by omega)

theorem rawBox6 (x : ℝ) (hl : (6:ℝ)/100 ≤ x) (hu : x ≤ (7:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq6 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq6 checkQ6 sameQ6 k (by omega)

theorem rawBox7 (x : ℝ) (hl : (7:ℝ)/100 ≤ x) (hu : x ≤ (8:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq7 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq7 checkQ7 sameQ7 k (by omega)

theorem rawBox8 (x : ℝ) (hl : (8:ℝ)/100 ≤ x) (hu : x ≤ (9:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq8 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq8 checkQ8 sameQ8 k (by omega)

theorem rawBox9 (x : ℝ) (hl : (9:ℝ)/100 ≤ x) (hu : x ≤ (10:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq9 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq9 checkQ9 sameQ9 k (by omega)

theorem rawBox10 (x : ℝ) (hl : (10:ℝ)/100 ≤ x) (hu : x ≤ (11:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq10 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq10 checkQ10 sameQ10 k (by omega)

theorem rawBox11 (x : ℝ) (hl : (11:ℝ)/100 ≤ x) (hu : x ≤ (12:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq11 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq11 checkQ11 sameQ11 k (by omega)

theorem rawBox12 (x : ℝ) (hl : (12:ℝ)/100 ≤ x) (hu : x ≤ (13:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq12 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq12 checkQ12 sameQ12 k (by omega)

theorem rawBox13 (x : ℝ) (hl : (13:ℝ)/100 ≤ x) (hu : x ≤ (14:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq13 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq13 checkQ13 sameQ13 k (by omega)

theorem rawBox14 (x : ℝ) (hl : (14:ℝ)/100 ≤ x) (hu : x ≤ (15:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq14 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq14 checkQ14 sameQ14 k (by omega)

theorem rawBox15 (x : ℝ) (hl : (15:ℝ)/100 ≤ x) (hu : x ≤ (16:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq15 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq15 checkQ15 sameQ15 k (by omega)

theorem rawBox16 (x : ℝ) (hl : (16:ℝ)/100 ≤ x) (hu : x ≤ (17:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq16 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq16 checkQ16 sameQ16 k (by omega)

theorem rawBox17 (x : ℝ) (hl : (17:ℝ)/100 ≤ x) (hu : x ≤ (18:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq17 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq17 checkQ17 sameQ17 k (by omega)

theorem rawBox18 (x : ℝ) (hl : (18:ℝ)/100 ≤ x) (hu : x ≤ (19:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq18 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq18 checkQ18 sameQ18 k (by omega)

theorem rawBox19 (x : ℝ) (hl : (19:ℝ)/100 ≤ x) (hu : x ≤ (20:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq19 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq19 checkQ19 sameQ19 k (by omega)

theorem rawBox20 (x : ℝ) (hl : (20:ℝ)/100 ≤ x) (hu : x ≤ (21:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq20 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq20 checkQ20 sameQ20 k (by omega)

theorem rawBox21 (x : ℝ) (hl : (21:ℝ)/100 ≤ x) (hu : x ≤ (22:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq21 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq21 checkQ21 sameQ21 k (by omega)

theorem rawBox22 (x : ℝ) (hl : (22:ℝ)/100 ≤ x) (hu : x ≤ (23:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq22 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq22 checkQ22 sameQ22 k (by omega)

theorem rawBox23 (x : ℝ) (hl : (23:ℝ)/100 ≤ x) (hu : x ≤ (24:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq23 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq23 checkQ23 sameQ23 k (by omega)

theorem rawBox24 (x : ℝ) (hl : (24:ℝ)/100 ≤ x) (hu : x ≤ (25:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq24 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq24 checkQ24 sameQ24 k (by omega)

theorem rawBox25 (x : ℝ) (hl : (25:ℝ)/100 ≤ x) (hu : x ≤ (26:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq25 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq25 checkQ25 sameQ25 k (by omega)

theorem rawBox26 (x : ℝ) (hl : (26:ℝ)/100 ≤ x) (hu : x ≤ (27:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq26 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq26 checkQ26 sameQ26 k (by omega)

theorem rawBox27 (x : ℝ) (hl : (27:ℝ)/100 ≤ x) (hu : x ≤ (28:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq27 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq27 checkQ27 sameQ27 k (by omega)

theorem rawBox28 (x : ℝ) (hl : (28:ℝ)/100 ≤ x) (hu : x ≤ (29:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq28 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq28 checkQ28 sameQ28 k (by omega)

theorem rawBox29 (x : ℝ) (hl : (29:ℝ)/100 ≤ x) (hu : x ≤ (30:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq29 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq29 checkQ29 sameQ29 k (by omega)

theorem rawBox30 (x : ℝ) (hl : (30:ℝ)/100 ≤ x) (hu : x ≤ (31:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq30 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq30 checkQ30 sameQ30 k (by omega)

theorem rawBox31 (x : ℝ) (hl : (31:ℝ)/100 ≤ x) (hu : x ≤ (32:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq31 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq31 checkQ31 sameQ31 k (by omega)

theorem rawBox32 (x : ℝ) (hl : (32:ℝ)/100 ≤ x) (hu : x ≤ (33:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq32 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq32 checkQ32 sameQ32 k (by omega)

theorem rawBox33 (x : ℝ) (hl : (33:ℝ)/100 ≤ x) (hu : x ≤ (34:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq33 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq33 checkQ33 sameQ33 k (by omega)

theorem rawBox34 (x : ℝ) (hl : (34:ℝ)/100 ≤ x) (hu : x ≤ (35:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq34 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq34 checkQ34 sameQ34 k (by omega)

theorem rawBox35 (x : ℝ) (hl : (35:ℝ)/100 ≤ x) (hu : x ≤ (36:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq35 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq35 checkQ35 sameQ35 k (by omega)

theorem rawBox36 (x : ℝ) (hl : (36:ℝ)/100 ≤ x) (hu : x ≤ (37:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq36 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq36 checkQ36 sameQ36 k (by omega)

theorem rawBox37 (x : ℝ) (hl : (37:ℝ)/100 ≤ x) (hu : x ≤ (38:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq37 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq37 checkQ37 sameQ37 k (by omega)

theorem rawBox38 (x : ℝ) (hl : (38:ℝ)/100 ≤ x) (hu : x ≤ (39:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq38 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq38 checkQ38 sameQ38 k (by omega)

theorem rawBox39 (x : ℝ) (hl : (39:ℝ)/100 ≤ x) (hu : x ≤ (40:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq39 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq39 checkQ39 sameQ39 k (by omega)

theorem rawBox40 (x : ℝ) (hl : (40:ℝ)/100 ≤ x) (hu : x ≤ (41:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq40 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq40 checkQ40 sameQ40 k (by omega)

theorem rawBox41 (x : ℝ) (hl : (41:ℝ)/100 ≤ x) (hu : x ≤ (42:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq41 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq41 checkQ41 sameQ41 k (by omega)

theorem rawBox42 (x : ℝ) (hl : (42:ℝ)/100 ≤ x) (hu : x ≤ (43:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq42 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq42 checkQ42 sameQ42 k (by omega)

theorem rawBox43 (x : ℝ) (hl : (43:ℝ)/100 ≤ x) (hu : x ≤ (44:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq43 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq43 checkQ43 sameQ43 k (by omega)

theorem rawBox44 (x : ℝ) (hl : (44:ℝ)/100 ≤ x) (hu : x ≤ (45:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq44 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq44 checkQ44 sameQ44 k (by omega)

theorem rawBox45 (x : ℝ) (hl : (45:ℝ)/100 ≤ x) (hu : x ≤ (46:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq45 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq45 checkQ45 sameQ45 k (by omega)

theorem rawBox46 (x : ℝ) (hl : (46:ℝ)/100 ≤ x) (hu : x ≤ (47:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq46 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq46 checkQ46 sameQ46 k (by omega)

theorem rawBox47 (x : ℝ) (hl : (47:ℝ)/100 ≤ x) (hu : x ≤ (48:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq47 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq47 checkQ47 sameQ47 k (by omega)

theorem rawBox48 (x : ℝ) (hl : (48:ℝ)/100 ≤ x) (hu : x ≤ (49:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq48 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq48 checkQ48 sameQ48 k (by omega)

theorem rawBox49 (x : ℝ) (hl : (49:ℝ)/100 ≤ x) (hu : x ≤ (50:ℝ)/100)
    (k : ℕ) (hk : k ≤ 2) :
    ((results pq49 []).getD (qidx k) zeroBox).ok (qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹)) := by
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
  exact quotBoundsI ha hb pq49 checkQ49 sameQ49 k (by omega)

end EHReflect.Resolution.ABudget.Interval
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def curvaturePoly (j : ℕ) (z : ℝ) :=
  4*j*(j-1)*((3-z)/2)^(j-2)*Real.smoothTransition z -
    16*j*((3-z)/2)^(j-1)*D 1 Real.smoothTransition z +
    16*((3-z)/2)^j*D 2 Real.smoothTransition z

theorem left_qForm_eq (k : ℕ) (hk : k ≤ 2) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1/2) :
    D k Real.smoothTransition x = qForm k (fun j => atomForm j x⁻¹) (fun j => atomForm j (1-x)⁻¹) := by
  rw [transition_qForm k (by omega) x]
  have hl (j : ℕ) (hj : j ≤ 5) : atomPoly j x = atomForm j x⁻¹ := atomPoly_form j hj x hx0
  have hr (j : ℕ) (hj : j ≤ 5) : atomPoly j (1-x) = atomForm j (1-x)⁻¹ := atomPoly_form j hj _ (by linarith)
  interval_cases k <;> simp only [qForm,q0,q1,q2,q3,q4,q5,qNext,Interval.den,
    hl 0 (by decide),hl 1 (by decide),hl 2 (by decide),hl 3 (by decide),hl 4 (by decide),hl 5 (by decide),
    hr 0 (by decide),hr 1 (by decide),hr 2 (by decide),hr 3 (by decide),hr 4 (by decide),hr 5 (by decide)]

theorem left_qForm_tail (k : ℕ) (hk : k ≤ 2) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) :
    D k Real.smoothTransition x = qForm k (fun j => leftAtom j x) (fun j => atomForm j (1-x)⁻¹) := by
  rw [transition_qForm k (by omega) x]
  have hl (j : ℕ) (hj : j ≤ 5) : atomPoly j x = leftAtom j x := by
    by_cases hz : x = 0
    · rw [leftAtom,if_pos hz]
      exact atomPoly_nonpos j hj x (by linarith)
    · rw [leftAtom,if_neg hz]
      exact atomPoly_form j hj x (lt_of_le_of_ne hx0 (Ne.symm hz))
  have hr (j : ℕ) (hj : j ≤ 5) : atomPoly j (1-x) = atomForm j (1-x)⁻¹ := atomPoly_form j hj _ (by linarith)
  interval_cases k <;> simp only [qForm,q0,q1,q2,q3,q4,q5,qNext,Interval.den,
    hl 0 (by decide),hl 1 (by decide),hl 2 (by decide),hl 3 (by decide),hl 4 (by decide),hl 5 (by decide),
    hr 0 (by decide),hr 1 (by decide),hr 2 (by decide),hr 3 (by decide),hr 4 (by decide),hr 5 (by decide)]

theorem curveBoxTail (x : ℝ) (hl : (0:ℝ)/1 ≤ x) (hu : x ≤ (1:ℝ)/50) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBoxTail x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (-1:ℚ)/1000000 ≤ ((results tailPQ []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results tailPQ []).getD (qidx 0) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((-1:ℝ)/1000000) ((1:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_tail 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (-1:ℝ)/1000000 ≤ (((results tailPQ []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBoxTail x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (-1:ℚ)/1000000 ≤ ((results tailPQ []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results tailPQ []).getD (qidx 1) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((-1:ℝ)/1000000) ((1:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_tail 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (-1:ℝ)/1000000 ≤ (((results tailPQ []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBoxTail x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-1:ℚ)/1000000 ≤ ((results tailPQ []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results tailPQ []).getD (qidx 2) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((-1:ℝ)/1000000) ((1:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_tail 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-1:ℝ)/1000000 ≤ (((results tailPQ []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((149:ℝ)/100) ((3:ℝ)/2) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((149:ℝ)/100) ((3:ℝ)/2) (t^1) := by simpa using ht
      have ht2 : Holds ((22201:ℝ)/10000) ((9:ℝ)/4) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((3307949:ℝ)/1000000) ((27:ℝ)/8) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((-1:ℝ)/1000000) ((1:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((-3:ℝ)/2000000) ((3:ℝ)/2000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-9:ℝ)/4000000) ((9:ℝ)/4000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((1:ℝ)/1) ((101:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999999:ℝ)/1000000) ((1000001:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((-1:ℝ)/1000000) ((1:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1:ℝ)/1000000) ((1:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((1:ℝ)/1) ((101:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((1:ℝ)/1) ((10201:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1:ℝ)/1) ((1030301:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((999999:ℝ)/1000000) ((1000001:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((-101:ℝ)/100000000) ((101:ℝ)/100000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-10201:ℝ)/10000000000) ((10201:ℝ)/10000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((149:ℝ)/100) ((3:ℝ)/2) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((149:ℝ)/100) ((3:ℝ)/2) (t^1) := by simpa using ht
      have ht2 : Holds ((22201:ℝ)/10000) ((9:ℝ)/4) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((3307949:ℝ)/1000000) ((27:ℝ)/8) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((-3:ℝ)/2000000) ((3:ℝ)/2000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((-9:ℝ)/4000000) ((9:ℝ)/4000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-27:ℝ)/8000000) ((27:ℝ)/8000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((1:ℝ)/1) ((101:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999999:ℝ)/1000000) ((1000001:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((-1:ℝ)/1000000) ((1:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1:ℝ)/1000000) ((1:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((1:ℝ)/1) ((101:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((1:ℝ)/1) ((10201:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1:ℝ)/1) ((1030301:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((999999:ℝ)/1000000) ((101000101:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((-10201:ℝ)/10000000000) ((10201:ℝ)/10000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-1030301:ℝ)/1000000000000) ((1030301:ℝ)/1000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox2 (x : ℝ) (hl : (1:ℝ)/50 ≤ x) (hu : x ≤ (3:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox2 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (0:ℚ)/1 ≤ ((results pq2 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq2 []).getD (qidx 0) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq2 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox2 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (0:ℚ)/1 ≤ ((results pq2 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq2 []).getD (qidx 1) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq2 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox2 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (0:ℚ)/1 ≤ ((results pq2 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq2 []).getD (qidx 2) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq2 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((297:ℝ)/200) ((149:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((297:ℝ)/200) ((149:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((88209:ℝ)/40000) ((22201:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((26198073:ℝ)/8000000) ((3307949:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((0:ℝ)/1) ((149:ℝ)/100000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((0:ℝ)/1) ((22201:ℝ)/10000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((101:ℝ)/100) ((203:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999999:ℝ)/1000000) ((1:ℝ)/1) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1:ℝ)/1000000) ((0:ℝ)/1) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((101:ℝ)/100) ((203:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((10201:ℝ)/10000) ((41209:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1030301:ℝ)/1000000) ((8365427:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((999999:ℝ)/1000000) ((1:ℝ)/1) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((0:ℝ)/1) ((203:ℝ)/200000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-41209:ℝ)/40000000000) ((0:ℝ)/1) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((297:ℝ)/200) ((149:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((297:ℝ)/200) ((149:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((88209:ℝ)/40000) ((22201:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((26198073:ℝ)/8000000) ((3307949:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((0:ℝ)/1) ((149:ℝ)/100000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((0:ℝ)/1) ((22201:ℝ)/10000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((0:ℝ)/1) ((3307949:ℝ)/1000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((101:ℝ)/100) ((203:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999999:ℝ)/1000000) ((1:ℝ)/1) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1:ℝ)/1000000) ((0:ℝ)/1) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((101:ℝ)/100) ((203:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((10201:ℝ)/10000) ((41209:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1030301:ℝ)/1000000) ((8365427:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((100999899:ℝ)/100000000) ((203:ℝ)/200) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((0:ℝ)/1) ((41209:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-8365427:ℝ)/8000000000000) ((0:ℝ)/1) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox3 (x : ℝ) (hl : (3:ℝ)/100 ≤ x) (hu : x ≤ (1:ℝ)/25) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox3 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (0:ℚ)/1 ≤ ((results pq3 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq3 []).getD (qidx 0) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq3 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox3 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (0:ℚ)/1 ≤ ((results pq3 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq3 []).getD (qidx 1) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq3 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox3 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (0:ℚ)/1 ≤ ((results pq3 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq3 []).getD (qidx 2) zeroBox).hi ≤ (23:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((0:ℝ)/1) ((23:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq3 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((37:ℝ)/25) ((297:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((37:ℝ)/25) ((297:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((1369:ℝ)/625) ((88209:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((50653:ℝ)/15625) ((26198073:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((0:ℝ)/1) ((297:ℝ)/200000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((0:ℝ)/1) ((2028807:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((203:ℝ)/200) ((51:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999999:ℝ)/1000000) ((1:ℝ)/1) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-23:ℝ)/500000) ((0:ℝ)/1) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((203:ℝ)/200) ((51:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((41209:ℝ)/40000) ((2601:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((8365427:ℝ)/8000000) ((132651:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((999999:ℝ)/1000000) ((1:ℝ)/1) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((0:ℝ)/1) ((51:ℝ)/50000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-59823:ℝ)/1250000000) ((0:ℝ)/1) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((37:ℝ)/25) ((297:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((37:ℝ)/25) ((297:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((1369:ℝ)/625) ((88209:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((50653:ℝ)/15625) ((26198073:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((0:ℝ)/1) ((297:ℝ)/200000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((0:ℝ)/1) ((88209:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((0:ℝ)/1) ((602555679:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((203:ℝ)/200) ((51:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999999:ℝ)/1000000) ((1:ℝ)/1) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-23:ℝ)/500000) ((0:ℝ)/1) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((203:ℝ)/200) ((51:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((41209:ℝ)/40000) ((2601:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((8365427:ℝ)/8000000) ((132651:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((202999797:ℝ)/200000000) ((51:ℝ)/50) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((0:ℝ)/1) ((2601:ℝ)/2500000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-3050973:ℝ)/62500000000) ((0:ℝ)/1) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox4 (x : ℝ) (hl : (1:ℝ)/25 ≤ x) (hu : x ≤ (1:ℝ)/20) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox4 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (0:ℚ)/1 ≤ ((results pq4 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq4 []).getD (qidx 0) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq4 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox4 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (0:ℚ)/1 ≤ ((results pq4 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq4 []).getD (qidx 1) zeroBox).hi ≤ (1:ℚ)/250000 := by decide +kernel
  have hg1 : Holds ((0:ℝ)/1) ((1:ℝ)/250000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq4 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox4 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (1:ℚ)/200000 ≤ ((results pq4 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq4 []).getD (qidx 2) zeroBox).hi ≤ (2131:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((1:ℝ)/200000) ((2131:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (1:ℝ)/200000 ≤ (((results pq4 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((59:ℝ)/40) ((37:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((59:ℝ)/40) ((37:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((3481:ℝ)/1600) ((1369:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((205379:ℝ)/64000) ((50653:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((0:ℝ)/1) ((37:ℝ)/6250000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((3481:ℝ)/320000000) ((2917339:ℝ)/625000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((51:ℝ)/50) ((41:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999999:ℝ)/1000000) ((1:ℝ)/1) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((0:ℝ)/1) ((1:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2131:ℝ)/1000000) ((-1:ℝ)/200000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((51:ℝ)/50) ((41:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((2601:ℝ)/2500) ((1681:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((132651:ℝ)/125000) ((68921:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((999999:ℝ)/1000000) ((1:ℝ)/1) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((0:ℝ)/1) ((41:ℝ)/10000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-3582211:ℝ)/1600000000) ((-2601:ℝ)/500000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((59:ℝ)/40) ((37:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((59:ℝ)/40) ((37:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((3481:ℝ)/1600) ((1369:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((205379:ℝ)/64000) ((50653:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((0:ℝ)/1) ((37:ℝ)/25000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((0:ℝ)/1) ((1369:ℝ)/156250000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((205379:ℝ)/12800000000) ((107941543:ℝ)/15625000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((51:ℝ)/50) ((41:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999999:ℝ)/1000000) ((1:ℝ)/1) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((0:ℝ)/1) ((1:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2131:ℝ)/1000000) ((-1:ℝ)/200000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((51:ℝ)/50) ((41:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((2601:ℝ)/2500) ((1681:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((132651:ℝ)/125000) ((68921:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((50999949:ℝ)/50000000) ((41:ℝ)/40) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((0:ℝ)/1) ((1681:ℝ)/400000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-146870651:ℝ)/64000000000) ((-132651:ℝ)/25000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox5 (x : ℝ) (hl : (1:ℝ)/20 ≤ x) (hu : x ≤ (3:ℝ)/50) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox5 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (0:ℚ)/1 ≤ ((results pq5 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq5 []).getD (qidx 0) zeroBox).hi ≤ (1:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq5 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox5 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1:ℚ)/1000000 ≤ ((results pq5 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq5 []).getD (qidx 1) zeroBox).hi ≤ (17:ℚ)/250000 := by decide +kernel
  have hg1 : Holds ((1:ℝ)/1000000) ((17:ℝ)/250000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1:ℝ)/1000000 ≤ (((results pq5 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox5 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (101:ℚ)/250000 ≤ ((results pq5 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq5 []).getD (qidx 2) zeroBox).hi ≤ (24261:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((101:ℝ)/250000) ((24261:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (101:ℝ)/250000 ≤ (((results pq5 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((147:ℝ)/100) ((59:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((147:ℝ)/100) ((59:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((21609:ℝ)/10000) ((3481:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((3176523:ℝ)/1000000) ((205379:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((0:ℝ)/1) ((1:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((147:ℝ)/100000000) ((1003:ℝ)/10000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((2182509:ℝ)/2500000000) ((84452541:ℝ)/1600000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((41:ℝ)/40) ((103:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999999:ℝ)/1000000) ((1:ℝ)/1) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1:ℝ)/1000000) ((17:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-24261:ℝ)/1000000) ((-101:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((41:ℝ)/40) ((103:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((1681:ℝ)/1600) ((10609:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((68921:ℝ)/64000) ((1092727:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((999999:ℝ)/1000000) ((1:ℝ)/1) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((41:ℝ)/40000000) ((1751:ℝ)/25000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-257384949:ℝ)/10000000000) ((-169781:ℝ)/400000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((147:ℝ)/100) ((59:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((147:ℝ)/100) ((59:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((21609:ℝ)/10000) ((3481:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((3176523:ℝ)/1000000) ((205379:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((0:ℝ)/1) ((59:ℝ)/40000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((21609:ℝ)/10000000000) ((59177:ℝ)/400000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((320828823:ℝ)/250000000000) ((4982699919:ℝ)/64000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((41:ℝ)/40) ((103:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999999:ℝ)/1000000) ((1:ℝ)/1) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1:ℝ)/1000000) ((17:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-24261:ℝ)/1000000) ((-101:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((41:ℝ)/40) ((103:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((1681:ℝ)/1600) ((10609:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((68921:ℝ)/64000) ((1092727:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((40999959:ℝ)/40000000) ((103:ℝ)/100) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1681:ℝ)/1600000000) ((180353:ℝ)/2500000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-26510649747:ℝ)/1000000000000) ((-6961021:ℝ)/16000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox6 (x : ℝ) (hl : (3:ℝ)/50 ≤ x) (hu : x ≤ (7:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox6 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (0:ℚ)/1 ≤ ((results pq6 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq6 []).getD (qidx 0) zeroBox).hi ≤ (1:ℚ)/500000 := by decide +kernel
  have hg0 : Holds ((0:ℝ)/1) ((1:ℝ)/500000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (0:ℝ)/1 ≤ (((results pq6 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox6 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (17:ℚ)/500000 ≤ ((results pq6 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq6 []).getD (qidx 1) zeroBox).hi ≤ (511:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((17:ℝ)/500000) ((511:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (17:ℝ)/500000 ≤ (((results pq6 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox6 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (6073:ℚ)/1000000 ≤ ((results pq6 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq6 []).getD (qidx 2) zeroBox).hi ≤ (2511:ℚ)/20000 := by decide +kernel
  have hg2 : Holds ((6073:ℝ)/1000000) ((2511:ℝ)/20000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (6073:ℝ)/1000000 ≤ (((results pq6 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((293:ℝ)/200) ((147:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((293:ℝ)/200) ((147:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((85849:ℝ)/40000) ((21609:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((25153757:ℝ)/8000000) ((3176523:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((0:ℝ)/1) ((1:ℝ)/500000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((4981:ℝ)/100000000) ((75117:ℝ)/100000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((521360977:ℝ)/40000000000) ((54260199:ℝ)/200000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((103:ℝ)/100) ((207:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((499999:ℝ)/500000) ((1:ℝ)/1) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((17:ℝ)/500000) ((511:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2511:ℝ)/20000) ((-6073:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((103:ℝ)/100) ((207:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((10609:ℝ)/10000) ((42849:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1092727:ℝ)/1000000) ((8869743:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((499999:ℝ)/500000) ((1:ℝ)/1) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1751:ℝ)/50000000) ((105777:ℝ)/200000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-107593839:ℝ)/800000000) ((-64428457:ℝ)/10000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((293:ℝ)/200) ((147:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((293:ℝ)/200) ((147:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((85849:ℝ)/40000) ((21609:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((25153757:ℝ)/8000000) ((3176523:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((0:ℝ)/1) ((147:ℝ)/50000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1459433:ℝ)/20000000000) ((11042199:ℝ)/10000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((152758766261:ℝ)/8000000000000) ((7976249253:ℝ)/20000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((103:ℝ)/100) ((207:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((499999:ℝ)/500000) ((1:ℝ)/1) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((17:ℝ)/500000) ((511:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2511:ℝ)/20000) ((-6073:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((103:ℝ)/100) ((207:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((10609:ℝ)/10000) ((42849:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1092727:ℝ)/1000000) ((8869743:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((51499897:ℝ)/50000000) ((207:ℝ)/200) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((180353:ℝ)/5000000000) ((21895839:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-22271924673:ℝ)/160000000000) ((-6636131071:ℝ)/1000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox7 (x : ℝ) (hl : (7:ℝ)/100 ≤ x) (hu : x ≤ (2:ℝ)/25) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox7 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (1:ℚ)/1000000 ≤ ((results pq7 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq7 []).getD (qidx 0) zeroBox).hi ≤ (3:ℚ)/250000 := by decide +kernel
  have hg0 : Holds ((1:ℝ)/1000000) ((3:ℝ)/250000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (1:ℝ)/1000000 ≤ (((results pq7 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox7 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (9:ℚ)/31250 ≤ ((results pq7 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq7 []).getD (qidx 1) zeroBox).hi ≤ (2269:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((9:ℝ)/31250) ((2269:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (9:ℝ)/31250 ≤ (((results pq7 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox7 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (7643:ℚ)/200000 ≤ ((results pq7 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq7 []).getD (qidx 2) zeroBox).hi ≤ (200621:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((7643:ℝ)/200000) ((200621:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (7643:ℝ)/200000 ≤ (((results pq7 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((73:ℝ)/50) ((293:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((73:ℝ)/50) ((293:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((5329:ℝ)/2500) ((85849:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((389017:ℝ)/125000) ((25153757:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((1:ℝ)/1000000) ((3:ℝ)/250000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((657:ℝ)/1562500) ((664817:ℝ)/200000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((40729547:ℝ)/500000000) ((17223112229:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((207:ℝ)/200) ((26:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((249997:ℝ)/250000) ((999999:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((9:ℝ)/31250) ((2269:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-200621:ℝ)/500000) ((-7643:ℝ)/200000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((207:ℝ)/200) ((26:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((42849:ℝ)/40000) ((676:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((8869743:ℝ)/8000000) ((17576:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((249997:ℝ)/250000) ((999999:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1863:ℝ)/6250000) ((29497:ℝ)/12500000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-33904949:ℝ)/78125000) ((-327494907:ℝ)/8000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((73:ℝ)/50) ((293:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((73:ℝ)/50) ((293:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((5329:ℝ)/2500) ((85849:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((389017:ℝ)/125000) ((25153757:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((73:ℝ)/50000000) ((879:ℝ)/50000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((47961:ℝ)/78125000) ((194791381:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((2973256931:ℝ)/25000000000) ((5046371883097:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((207:ℝ)/200) ((26:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((249997:ℝ)/250000) ((999999:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((9:ℝ)/31250) ((2269:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-200621:ℝ)/500000) ((-7643:ℝ)/200000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((207:ℝ)/200) ((26:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((42849:ℝ)/40000) ((676:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((8869743:ℝ)/8000000) ((17576:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((51749379:ℝ)/50000000) ((12999987:ℝ)/12500000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((385641:ℝ)/1250000000) ((383461:ℝ)/156250000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-440764337:ℝ)/976562500) ((-67791445749:ℝ)/1600000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox8 (x : ℝ) (hl : (2:ℝ)/25 ≤ x) (hu : x ≤ (9:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox8 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (11:ℚ)/1000000 ≤ ((results pq8 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq8 []).getD (qidx 0) zeroBox).hi ≤ (9:ℚ)/200000 := by decide +kernel
  have hg0 : Holds ((11:ℝ)/1000000) ((9:ℝ)/200000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (11:ℝ)/1000000 ≤ (((results pq8 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox8 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1377:ℚ)/1000000 ≤ ((results pq8 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq8 []).getD (qidx 1) zeroBox).hi ≤ (7063:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((1377:ℝ)/1000000) ((7063:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1377:ℝ)/1000000 ≤ (((results pq8 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox8 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (141301:ℚ)/1000000 ≤ ((results pq8 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq8 []).getD (qidx 2) zeroBox).hi ≤ (187407:ℚ)/200000 := by decide +kernel
  have hg2 : Holds ((141301:ℝ)/1000000) ((187407:ℝ)/200000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (141301:ℝ)/1000000 ≤ (((results pq8 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((291:ℝ)/200) ((73:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((291:ℝ)/200) ((73:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((84681:ℝ)/40000) ((5329:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((24642171:ℝ)/8000000) ((389017:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((11:ℝ)/1000000) ((9:ℝ)/200000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((400707:ℝ)/200000000) ((515599:ℝ)/50000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((11965509981:ℝ)/40000000000) ((998691903:ℝ)/500000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((26:ℝ)/25) ((209:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((199991:ℝ)/200000) ((999989:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1377:ℝ)/1000000) ((7063:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-187407:ℝ)/200000) ((-141301:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((26:ℝ)/25) ((209:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((676:ℝ)/625) ((43681:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((17576:ℝ)/15625) ((9129329:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((199991:ℝ)/200000) ((999989:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((17901:ℝ)/12500000) ((1476167:ℝ)/200000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-8186125167:ℝ)/8000000000) ((-23879869:ℝ)/156250000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((291:ℝ)/200) ((73:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((291:ℝ)/200) ((73:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((84681:ℝ)/40000) ((5329:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((24642171:ℝ)/8000000) ((389017:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((3201:ℝ)/200000000) ((657:ℝ)/10000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((116605737:ℝ)/40000000000) ((37638727:ℝ)/2500000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((3481963404471:ℝ)/8000000000000) ((72904508919:ℝ)/25000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((26:ℝ)/25) ((209:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((199991:ℝ)/200000) ((999989:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1377:ℝ)/1000000) ((7063:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-187407:ℝ)/200000) ((-141301:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((26:ℝ)/25) ((209:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((676:ℝ)/625) ((43681:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((17576:ℝ)/15625) ((9129329:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((2599883:ℝ)/2500000) ((208997701:ℝ)/200000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((232713:ℝ)/156250000) ((308518903:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-1710900159903:ℝ)/1600000000000) ((-310438297:ℝ)/1953125000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox9 (x : ℝ) (hl : (9:ℝ)/100 ≤ x) (hu : x ≤ (1:ℝ)/10) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox9 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (11:ℚ)/250000 ≤ ((results pq9 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq9 []).getD (qidx 0) zeroBox).hi ≤ (69:ℚ)/500000 := by decide +kernel
  have hg0 : Holds ((11:ℝ)/250000) ((69:ℝ)/500000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (11:ℝ)/250000 ≤ (((results pq9 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox9 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (4537:ℚ)/1000000 ≤ ((results pq9 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq9 []).getD (qidx 1) zeroBox).hi ≤ (8599:ℚ)/500000 := by decide +kernel
  have hg1 : Holds ((4537:ℝ)/1000000) ((8599:ℝ)/500000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (4537:ℝ)/1000000 ≤ (((results pq9 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox9 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (369339:ℚ)/1000000 ≤ ((results pq9 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq9 []).getD (qidx 2) zeroBox).hi ≤ (883259:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((369339:ℝ)/1000000) ((883259:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (369339:ℝ)/1000000 ≤ (((results pq9 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((29:ℝ)/20) ((291:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((29:ℝ)/20) ((291:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((841:ℝ)/400) ((84681:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((24389:ℝ)/8000) ((24642171:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((11:ℝ)/250000) ((69:ℝ)/500000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((131573:ℝ)/20000000) ((2502309:ℝ)/100000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((310614099:ℝ)/400000000) ((74795255379:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((209:ℝ)/200) ((21:ℝ)/20) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((499931:ℝ)/500000) ((249989:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((4537:ℝ)/1000000) ((8599:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-883259:ℝ)/500000) ((-369339:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((209:ℝ)/200) ((21:ℝ)/20) (t^1) := by simpa using ht
      have ht2 : Holds ((43681:ℝ)/40000) ((441:ℝ)/400) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((9129329:ℝ)/8000000) ((9261:ℝ)/8000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((499931:ℝ)/500000) ((249989:ℝ)/250000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((948233:ℝ)/200000000) ((180579:ℝ)/10000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-389517219:ℝ)/200000000) ((-16133096859:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((29:ℝ)/20) ((291:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((29:ℝ)/20) ((291:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((841:ℝ)/400) ((84681:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((24389:ℝ)/8000) ((24642171:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((319:ℝ)/5000000) ((20079:ℝ)/100000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3815617:ℝ)/400000000) ((728171919:ℝ)/20000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((9007808871:ℝ)/8000000000) ((21765419315289:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((209:ℝ)/200) ((21:ℝ)/20) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((499931:ℝ)/500000) ((249989:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((4537:ℝ)/1000000) ((8599:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-883259:ℝ)/500000) ((-369339:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((209:ℝ)/200) ((21:ℝ)/20) (t^1) := by simpa using ht
      have ht2 : Holds ((43681:ℝ)/40000) ((441:ℝ)/400) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((9129329:ℝ)/8000000) ((9261:ℝ)/8000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((104485579:ℝ)/100000000) ((5249769:ℝ)/5000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((198180697:ℝ)/40000000000) ((3792159:ℝ)/200000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-8179861599:ℝ)/4000000000) ((-3371817243531:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox10 (x : ℝ) (hl : (1:ℝ)/10 ≤ x) (hu : x ≤ (11:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox10 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (137:ℚ)/1000000 ≤ ((results pq10 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq10 []).getD (qidx 0) zeroBox).hi ≤ (347:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((137:ℝ)/1000000) ((347:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (137:ℝ)/1000000 ≤ (((results pq10 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox10 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (11557:ℚ)/1000000 ≤ ((results pq10 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq10 []).getD (qidx 1) zeroBox).hi ≤ (4387:ℚ)/125000 := by decide +kernel
  have hg1 : Holds ((11557:ℝ)/1000000) ((4387:ℝ)/125000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (11557:ℝ)/1000000 ≤ (((results pq10 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox10 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (761323:ℚ)/1000000 ≤ ((results pq10 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq10 []).getD (qidx 2) zeroBox).hi ≤ (715393:ℚ)/250000 := by decide +kernel
  have hg2 : Holds ((761323:ℝ)/1000000) ((715393:ℝ)/250000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (761323:ℝ)/1000000 ≤ (((results pq10 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((289:ℝ)/200) ((29:ℝ)/20) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((289:ℝ)/200) ((29:ℝ)/20) (t^1) := by simpa using ht
      have ht2 : Holds ((83521:ℝ)/40000) ((841:ℝ)/400) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((24137569:ℝ)/8000000) ((24389:ℝ)/8000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((137:ℝ)/1000000) ((347:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3339973:ℝ)/200000000) ((127223:ℝ)/2500000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((63586458283:ℝ)/40000000000) ((601645513:ℝ)/100000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((21:ℝ)/20) ((211:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999653:ℝ)/1000000) ((999863:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((11557:ℝ)/1000000) ((4387:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-715393:ℝ)/250000) ((-761323:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((21:ℝ)/20) ((211:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((441:ℝ)/400) ((44521:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((9261:ℝ)/8000) ((9393931:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((999653:ℝ)/1000000) ((999863:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((242697:ℝ)/20000000) ((925657:ℝ)/25000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-31850011753:ℝ)/10000000000) ((-335743443:ℝ)/400000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((289:ℝ)/200) ((29:ℝ)/20) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((289:ℝ)/200) ((29:ℝ)/20) (t^1) := by simpa using ht
      have ht2 : Holds ((83521:ℝ)/40000) ((841:ℝ)/400) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((24137569:ℝ)/8000000) ((24389:ℝ)/8000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((39593:ℝ)/200000000) ((10063:ℝ)/20000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((965252197:ℝ)/40000000000) ((3689467:ℝ)/50000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((18376486443787:ℝ)/8000000000000) ((17447719877:ℝ)/2000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((21:ℝ)/20) ((211:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999653:ℝ)/1000000) ((999863:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((11557:ℝ)/1000000) ((4387:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-715393:ℝ)/250000) ((-761323:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((21:ℝ)/20) ((211:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((441:ℝ)/400) ((44521:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((9261:ℝ)/8000) ((9393931:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((20992713:ℝ)/20000000) ((210971093:ℝ)/200000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((5096637:ℝ)/400000000) ((195313627:ℝ)/5000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-6720352479883:ℝ)/2000000000000) ((-7050612303:ℝ)/8000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox11 (x : ℝ) (hl : (11:ℝ)/100 ≤ x) (hu : x ≤ (3:ℝ)/25) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox11 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (173:ℚ)/500000 ≤ ((results pq11 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq11 []).getD (qidx 0) zeroBox).hi ≤ (749:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((173:ℝ)/500000) ((749:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (173:ℝ)/500000 ≤ (((results pq11 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox11 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (12231:ℚ)/500000 ≤ ((results pq11 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq11 []).getD (qidx 1) zeroBox).hi ≤ (15707:ℚ)/250000 := by decide +kernel
  have hg1 : Holds ((12231:ℝ)/500000) ((15707:ℝ)/250000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (12231:ℝ)/500000 ≤ (((results pq11 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox11 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (662667:ℚ)/500000 ≤ ((results pq11 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq11 []).getD (qidx 2) zeroBox).hi ≤ (4149349:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((662667:ℝ)/500000) ((4149349:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (662667:ℝ)/500000 ≤ (((results pq11 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((36:ℝ)/25) ((289:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((36:ℝ)/25) ((289:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((1296:ℝ)/625) ((83521:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((46656:ℝ)/15625) ((24137569:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((173:ℝ)/500000) ((749:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((110079:ℝ)/3125000) ((4539323:ℝ)/50000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((53676027:ℝ)/19531250) ((346557777829:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((211:ℝ)/200) ((53:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999251:ℝ)/1000000) ((499827:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((12231:ℝ)/500000) ((15707:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-4149349:ℝ)/1000000) ((-662667:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((211:ℝ)/200) ((53:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((44521:ℝ)/40000) ((2809:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((9393931:ℝ)/8000000) ((148877:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((999251:ℝ)/1000000) ((499827:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((2580741:ℝ)/100000000) ((832471:ℝ)/12500000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-11655521341:ℝ)/2500000000) ((-29502597507:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((36:ℝ)/25) ((289:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((36:ℝ)/25) ((289:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((1296:ℝ)/625) ((83521:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((46656:ℝ)/15625) ((24137569:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((1557:ℝ)/3125000) ((216461:ℝ)/200000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((990711:ℝ)/19531250) ((1311864347:ℝ)/10000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((966168486:ℝ)/244140625) ((100155197792581:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((211:ℝ)/200) ((53:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((999251:ℝ)/1000000) ((499827:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((12231:ℝ)/500000) ((15707:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-4149349:ℝ)/1000000) ((-662667:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((211:ℝ)/200) ((53:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((44521:ℝ)/40000) ((2809:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((9393931:ℝ)/8000000) ((148877:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((210841961:ℝ)/200000000) ((26490831:ℝ)/25000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((544536351:ℝ)/20000000000) ((44120963:ℝ)/625000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-617742631073:ℝ)/125000000000) ((-6225048073977:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox12 (x : ℝ) (hl : (3:ℝ)/25 ≤ x) (hu : x ≤ (13:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox12 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (747:ℚ)/1000000 ≤ ((results pq12 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq12 []).getD (qidx 0) zeroBox).hi ≤ (9:ℚ)/6250 := by decide +kernel
  have hg0 : Holds ((747:ℝ)/1000000) ((9:ℝ)/6250) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (747:ℝ)/1000000 ≤ (((results pq12 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox12 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (361:ℚ)/8000 ≤ ((results pq12 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq12 []).getD (qidx 1) zeroBox).hi ≤ (6363:ℚ)/62500 := by decide +kernel
  have hg1 : Holds ((361:ℝ)/8000) ((6363:ℝ)/62500) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (361:ℝ)/8000 ≤ (((results pq12 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox12 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (509433:ℚ)/250000 ≤ ((results pq12 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq12 []).getD (qidx 2) zeroBox).hi ≤ (5537721:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((509433:ℝ)/250000) ((5537721:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (509433:ℝ)/250000 ≤ (((results pq12 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((287:ℝ)/200) ((36:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((287:ℝ)/200) ((36:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((82369:ℝ)/40000) ((1296:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((23639903:ℝ)/8000000) ((46656:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((747:ℝ)/1000000) ((9:ℝ)/6250) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((103607:ℝ)/1600000) ((57267:ℝ)/390625) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((41961486777:ℝ)/10000000000) ((448555401:ℝ)/39062500) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((53:ℝ)/50) ((213:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((6241:ℝ)/6250) ((999253:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((361:ℝ)/8000) ((6363:ℝ)/62500) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-5537721:ℝ)/1000000) ((-509433:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((53:ℝ)/50) ((213:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((2809:ℝ)/2500) ((45369:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((148877:ℝ)/125000) ((9663597:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((6241:ℝ)/6250) ((999253:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((19133:ℝ)/400000) ((1355319:ℝ)/12500000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-251240864049:ℝ)/40000000000) ((-1430997297:ℝ)/625000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((287:ℝ)/200) ((36:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((287:ℝ)/200) ((36:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((82369:ℝ)/40000) ((1296:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((23639903:ℝ)/8000000) ((46656:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((214389:ℝ)/200000000) ((162:ℝ)/78125) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((29735209:ℝ)/320000000) ((2061612:ℝ)/9765625) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((12042946704999:ℝ)/2000000000000) ((4036998609:ℝ)/244140625) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((53:ℝ)/50) ((213:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((6241:ℝ)/6250) ((999253:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((361:ℝ)/8000) ((6363:ℝ)/62500) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-5537721:ℝ)/1000000) ((-509433:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((53:ℝ)/50) ((213:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((2809:ℝ)/2500) ((45369:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((148877:ℝ)/125000) ((9663597:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((330773:ℝ)/312500) ((212840889:ℝ)/200000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1014049:ℝ)/20000000) ((288682947:ℝ)/2500000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-53514304042437:ℝ)/8000000000000) ((-75842856741:ℝ)/31250000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox13 (x : ℝ) (hl : (13:ℝ)/100 ≤ x) (hu : x ≤ (7:ℝ)/50) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox13 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (359:ℚ)/250000 ≤ ((results pq13 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq13 []).getD (qidx 0) zeroBox).hi ≤ (101:ℚ)/40000 := by decide +kernel
  have hg0 : Holds ((359:ℝ)/250000) ((101:ℝ)/40000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (359:ℝ)/250000 ≤ (((results pq13 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox13 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (937:ℚ)/12500 ≤ ((results pq13 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq13 []).getD (qidx 1) zeroBox).hi ≤ (76337:ℚ)/500000 := by decide +kernel
  have hg1 : Holds ((937:ℝ)/12500) ((76337:ℝ)/500000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (937:ℝ)/12500 ≤ (((results pq13 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox13 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (285253:ℚ)/100000 ≤ ((results pq13 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq13 []).getD (qidx 2) zeroBox).hi ≤ (6935179:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((285253:ℝ)/100000) ((6935179:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (285253:ℝ)/100000 ≤ (((results pq13 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((143:ℝ)/100) ((287:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((143:ℝ)/100) ((287:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((20449:ℝ)/10000) ((82369:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2924207:ℝ)/1000000) ((23639903:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((359:ℝ)/250000) ((101:ℝ)/40000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((133991:ℝ)/1250000) ((21908719:ℝ)/100000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((5833138597:ℝ)/1000000000) ((571243759051:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((213:ℝ)/200) ((107:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((39899:ℝ)/40000) ((249641:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((937:ℝ)/12500) ((76337:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-6935179:ℝ)/1000000) ((-285253:ℝ)/100000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((213:ℝ)/200) ((107:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((45369:ℝ)/40000) ((11449:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((9663597:ℝ)/8000000) ((1225043:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((39899:ℝ)/40000) ((249641:ℝ)/250000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((199581:ℝ)/2500000) ((8168059:ℝ)/50000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-79400864371:ℝ)/10000000000) ((-12941643357:ℝ)/4000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((143:ℝ)/100) ((287:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((143:ℝ)/100) ((287:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((20449:ℝ)/10000) ((82369:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2924207:ℝ)/1000000) ((23639903:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((51337:ℝ)/25000000) ((28987:ℝ)/8000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((19160713:ℝ)/125000000) ((6287802353:ℝ)/20000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((834138819371:ℝ)/100000000000) ((163946958847637:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((213:ℝ)/200) ((107:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((39899:ℝ)/40000) ((249641:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((937:ℝ)/12500) ((76337:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-6935179:ℝ)/1000000) ((-285253:ℝ)/100000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((213:ℝ)/200) ((107:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((45369:ℝ)/40000) ((11449:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((9663597:ℝ)/8000000) ((1225043:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((8498487:ℝ)/8000000) ((26711587:ℝ)/25000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((42510753:ℝ)/500000000) ((873982313:ℝ)/5000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-8495892487697:ℝ)/1000000000000) ((-2756570035041:ℝ)/800000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox14 (x : ℝ) (hl : (7:ℝ)/50 ≤ x) (hu : x ≤ (3:ℝ)/20) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox14 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (1259:ℚ)/500000 ≤ ((results pq14 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq14 []).getD (qidx 0) zeroBox).hi ≤ (4117:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((1259:ℝ)/500000) ((4117:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (1259:ℝ)/500000 ≤ (((results pq14 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox14 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (114753:ℚ)/1000000 ≤ ((results pq14 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq14 []).getD (qidx 1) zeroBox).hi ≤ (215319:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((114753:ℝ)/1000000) ((215319:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (114753:ℝ)/1000000 ≤ (((results pq14 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox14 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (1856787:ℚ)/500000 ≤ ((results pq14 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq14 []).getD (qidx 2) zeroBox).hi ≤ (8263521:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((1856787:ℝ)/500000) ((8263521:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (1856787:ℝ)/500000 ≤ (((results pq14 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((57:ℝ)/40) ((143:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((57:ℝ)/40) ((143:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((3249:ℝ)/1600) ((20449:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((185193:ℝ)/64000) ((2924207:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((1259:ℝ)/500000) ((4117:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((6540921:ℝ)/40000000) ((30790617:ℝ)/100000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((6032700963:ℝ)/800000000) ((168980740929:ℝ)/10000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((107:ℝ)/100) ((43:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((995883:ℝ)/1000000) ((498741:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((114753:ℝ)/1000000) ((215319:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-8263521:ℝ)/1000000) ((-1856787:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((107:ℝ)/100) ((43:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((11449:ℝ)/10000) ((1849:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1225043:ℝ)/1000000) ((79507:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((995883:ℝ)/1000000) ((498741:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((12278571:ℝ)/100000000) ((9258717:ℝ)/40000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-15279250329:ℝ)/1600000000) ((-21258354363:ℝ)/5000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((57:ℝ)/40) ((143:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((57:ℝ)/40) ((143:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((3249:ℝ)/1600) ((20449:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((185193:ℝ)/64000) ((2924207:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((71763:ℝ)/20000000) ((588731:ℝ)/100000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((372832497:ℝ)/1600000000) ((4403058231:ℝ)/10000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((343863954891:ℝ)/32000000000) ((24164245952847:ℝ)/1000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((107:ℝ)/100) ((43:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((995883:ℝ)/1000000) ((498741:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((114753:ℝ)/1000000) ((215319:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-8263521:ℝ)/1000000) ((-1856787:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((107:ℝ)/100) ((43:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((11449:ℝ)/10000) ((1849:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1225043:ℝ)/1000000) ((79507:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((106559481:ℝ)/100000000) ((21445863:ℝ)/20000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1313807097:ℝ)/10000000000) ((398124831:ℝ)/1600000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-657007764147:ℝ)/64000000000) ((-2274643916841:ℝ)/500000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox15 (x : ℝ) (hl : (3:ℝ)/20 ≤ x) (hu : x ≤ (4:ℝ)/25) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox15 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (4101:ℚ)/1000000 ≤ ((results pq15 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq15 []).getD (qidx 0) zeroBox).hi ≤ (6323:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((4101:ℝ)/1000000) ((6323:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (4101:ℝ)/1000000 ≤ (((results pq15 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox15 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (82319:ℚ)/500000 ≤ ((results pq15 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq15 []).getD (qidx 1) zeroBox).hi ≤ (289003:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((82319:ℝ)/500000) ((289003:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (82319:ℝ)/500000 ≤ (((results pq15 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox15 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (4564907:ℚ)/1000000 ≤ ((results pq15 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq15 []).getD (qidx 2) zeroBox).hi ≤ (2365719:ℚ)/250000 := by decide +kernel
  have hg2 : Holds ((4564907:ℝ)/1000000) ((2365719:ℝ)/250000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (4564907:ℝ)/1000000 ≤ (((results pq15 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((71:ℝ)/50) ((57:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((71:ℝ)/50) ((57:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((5041:ℝ)/2500) ((3249:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((357911:ℝ)/125000) ((185193:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((4101:ℝ)/1000000) ((6323:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((5844649:ℝ)/25000000) ((16473171:ℝ)/40000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((23011696187:ℝ)/2500000000) ((7686221031:ℝ)/400000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((43:ℝ)/40) ((27:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((993677:ℝ)/1000000) ((995899:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((82319:ℝ)/500000) ((289003:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2365719:ℝ)/250000) ((-4564907:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((43:ℝ)/40) ((27:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((1849:ℝ)/1600) ((729:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((79507:ℝ)/64000) ((19683:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((993677:ℝ)/1000000) ((995899:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3539717:ℝ)/20000000) ((7803081:ℝ)/25000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-1724609151:ℝ)/156250000) ((-8440513043:ℝ)/1600000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((71:ℝ)/50) ((57:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((71:ℝ)/50) ((57:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((5041:ℝ)/2500) ((3249:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((357911:ℝ)/125000) ((185193:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((291171:ℝ)/50000000) ((360411:ℝ)/40000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((414970079:ℝ)/1250000000) ((938970747:ℝ)/1600000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((1633830429277:ℝ)/125000000000) ((438114598767:ℝ)/16000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((43:ℝ)/40) ((27:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((993677:ℝ)/1000000) ((995899:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((82319:ℝ)/500000) ((289003:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2365719:ℝ)/250000) ((-4564907:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((43:ℝ)/40) ((27:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((1849:ℝ)/1600) ((729:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((79507:ℝ)/64000) ((19683:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((42728111:ℝ)/40000000) ((26889273:ℝ)/25000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((152207831:ℝ)/800000000) ((210683187:ℝ)/625000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-46564447077:ℝ)/3906250000) ((-362942060849:ℝ)/64000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox16 (x : ℝ) (hl : (4:ℝ)/25 ≤ x) (hu : x ≤ (17:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox16 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (629:ℚ)/100000 ≤ ((results pq16 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq16 []).getD (qidx 0) zeroBox).hi ≤ (9243:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((629:ℝ)/100000) ((9243:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (629:ℝ)/100000 ≤ (((results pq16 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox16 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (112077:ℚ)/500000 ≤ ((results pq16 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq16 []).getD (qidx 1) zeroBox).hi ≤ (93127:ℚ)/250000 := by decide +kernel
  have hg1 : Holds ((112077:ℝ)/500000) ((93127:ℝ)/250000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (112077:ℝ)/500000 ≤ (((results pq16 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox16 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (2678837:ℚ)/500000 ≤ ((results pq16 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq16 []).getD (qidx 2) zeroBox).hi ≤ (32788:ℚ)/3125 := by decide +kernel
  have hg2 : Holds ((2678837:ℝ)/500000) ((32788:ℝ)/3125) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (2678837:ℝ)/500000 ≤ (((results pq16 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((283:ℝ)/200) ((71:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((283:ℝ)/200) ((71:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((80089:ℝ)/40000) ((5041:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((22665187:ℝ)/8000000) ((357911:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((629:ℝ)/100000) ((9243:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((31717791:ℝ)/100000000) ((6612017:ℝ)/12500000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((214545376493:ℝ)/20000000000) ((41321077:ℝ)/1953125) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((27:ℝ)/25) ((217:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((990757:ℝ)/1000000) ((99371:ℝ)/100000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((112077:ℝ)/500000) ((93127:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-32788:ℝ)/3125) ((-2678837:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((27:ℝ)/25) ((217:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((729:ℝ)/625) ((47089:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((19683:ℝ)/15625) ((10218313:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((990757:ℝ)/1000000) ((99371:ℝ)/100000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3026079:ℝ)/12500000) ((20208559:ℝ)/50000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-385988533:ℝ)/31250000) ((-1952872173:ℝ)/312500000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((283:ℝ)/200) ((71:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((283:ℝ)/200) ((71:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((80089:ℝ)/40000) ((5041:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((22665187:ℝ)/8000000) ((357911:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((178007:ℝ)/20000000) ((656253:ℝ)/50000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((8976134853:ℝ)/20000000000) ((469453207:ℝ)/625000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((60716341547519:ℝ)/4000000000000) ((2933796467:ℝ)/97656250) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((27:ℝ)/25) ((217:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((990757:ℝ)/1000000) ((99371:ℝ)/100000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((112077:ℝ)/500000) ((93127:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-32788:ℝ)/3125) ((-2678837:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((27:ℝ)/25) ((217:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((729:ℝ)/625) ((47089:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((19683:ℝ)/15625) ((10218313:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((26750439:ℝ)/25000000) ((21563507:ℝ)/20000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((81704133:ℝ)/312500000) ((4385257303:ℝ)/10000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-83759511661:ℝ)/6250000000) ((-52727548671:ℝ)/7812500000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox17 (x : ℝ) (hl : (17:ℝ)/100 ≤ x) (hu : x ≤ (9:ℝ)/50) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox17 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (9183:ℚ)/1000000 ≤ ((results pq17 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq17 []).getD (qidx 0) zeroBox).hi ≤ (6483:ℚ)/500000 := by decide +kernel
  have hg0 : Holds ((9183:ℝ)/1000000) ((6483:ℝ)/500000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (9183:ℝ)/1000000 ≤ (((results pq17 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox17 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (292363:ℚ)/1000000 ≤ ((results pq17 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq17 []).getD (qidx 1) zeroBox).hi ≤ (14509:ℚ)/31250 := by decide +kernel
  have hg1 : Holds ((292363:ℝ)/1000000) ((14509:ℝ)/31250) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (292363:ℝ)/1000000 ≤ (((results pq17 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox17 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (6053717:ℚ)/1000000 ≤ ((results pq17 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq17 []).getD (qidx 2) zeroBox).hi ≤ (1415891:ℚ)/125000 := by decide +kernel
  have hg2 : Holds ((6053717:ℝ)/1000000) ((1415891:ℝ)/125000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (6053717:ℝ)/1000000 ≤ (((results pq17 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((141:ℝ)/100) ((283:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((141:ℝ)/100) ((283:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((19881:ℝ)/10000) ((80089:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2803221:ℝ)/1000000) ((22665187:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((9183:ℝ)/1000000) ((6483:ℝ)/500000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((41223183:ℝ)/100000000) ((4106047:ℝ)/6250000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((120353947677:ℝ)/10000000000) ((113397294299:ℝ)/5000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((217:ℝ)/200) ((109:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((493517:ℝ)/500000) ((990817:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((292363:ℝ)/1000000) ((14509:ℝ)/31250) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1415891:ℝ)/125000) ((-6053717:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((217:ℝ)/200) ((109:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((47089:ℝ)/40000) ((11881:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((10218313:ℝ)/8000000) ((1295029:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((493517:ℝ)/500000) ((990817:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((63442771:ℝ)/200000000) ((1581481:ℝ)/3125000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-16822200971:ℝ)/1250000000) ((-285063479813:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((141:ℝ)/100) ((283:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((141:ℝ)/100) ((283:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((19881:ℝ)/10000) ((80089:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2803221:ℝ)/1000000) ((22665187:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((1294803:ℝ)/100000000) ((1834689:ℝ)/100000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((5812468803:ℝ)/10000000000) ((1162011301:ℝ)/1250000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((16969906622457:ℝ)/1000000000000) ((32091434286617:ℝ)/1000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((217:ℝ)/200) ((109:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((493517:ℝ)/500000) ((990817:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((292363:ℝ)/1000000) ((14509:ℝ)/31250) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1415891:ℝ)/125000) ((-6053717:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((217:ℝ)/200) ((109:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((47089:ℝ)/40000) ((11881:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((10218313:ℝ)/8000000) ((1295029:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((107093189:ℝ)/100000000) ((107999053:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((13767081307:ℝ)/40000000000) ((172381429:ℝ)/312500000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-1833619905839:ℝ)/125000000000) ((-61858775119421:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox18 (x : ℝ) (hl : (9:ℝ)/50 ≤ x) (hu : x ≤ (19:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox18 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (6431:ℚ)/500000 ≤ ((results pq18 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq18 []).getD (qidx 0) zeroBox).hi ≤ (17567:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((6431:ℝ)/500000) ((17567:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (6431:ℝ)/500000 ≤ (((results pq18 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox18 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (73597:ℚ)/200000 ≤ ((results pq18 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq18 []).getD (qidx 1) zeroBox).hi ≤ (140651:ℚ)/250000 := by decide +kernel
  have hg1 : Holds ((73597:ℝ)/200000) ((140651:ℝ)/250000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (73597:ℝ)/200000 ≤ (((results pq18 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox18 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (1656667:ℚ)/250000 ≤ ((results pq18 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq18 []).getD (qidx 2) zeroBox).hi ≤ (1195751:ℚ)/100000 := by decide +kernel
  have hg2 : Holds ((1656667:ℝ)/250000) ((1195751:ℝ)/100000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (1656667:ℝ)/250000 ≤ (((results pq18 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((281:ℝ)/200) ((141:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((281:ℝ)/200) ((141:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((78961:ℝ)/40000) ((19881:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((22188041:ℝ)/8000000) ((2803221:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((6431:ℝ)/500000) ((17567:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((20680757:ℝ)/40000000) ((19831791:ℝ)/25000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((130812082987:ℝ)/10000000000) ((23772725631:ℝ)/1000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((109:ℝ)/100) ((219:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((982433:ℝ)/1000000) ((493569:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((73597:ℝ)/200000) ((140651:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1195751:ℝ)/100000) ((-1656667:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((109:ℝ)/100) ((219:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((11881:ℝ)/10000) ((47961:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1295029:ℝ)/1000000) ((10503459:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((982433:ℝ)/1000000) ((493569:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((8022073:ℝ)/20000000) ((30802569:ℝ)/50000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-57349413711:ℝ)/4000000000) ((-19682860627:ℝ)/2500000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((281:ℝ)/200) ((141:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((281:ℝ)/200) ((141:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((78961:ℝ)/40000) ((19881:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((22188041:ℝ)/8000000) ((2803221:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((1807111:ℝ)/100000000) ((2476947:ℝ)/100000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((5811292717:ℝ)/8000000000) ((2796282531:ℝ)/2500000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((36758195319347:ℝ)/2000000000000) ((3351954313971:ℝ)/100000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((109:ℝ)/100) ((219:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((982433:ℝ)/1000000) ((493569:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((73597:ℝ)/200000) ((140651:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1195751:ℝ)/100000) ((-1656667:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((109:ℝ)/100) ((219:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((11881:ℝ)/10000) ((47961:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1295029:ℝ)/1000000) ((10503459:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((107085197:ℝ)/100000000) ((108091611:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((874405957:ℝ)/2000000000) ((6745762611:ℝ)/10000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-12559521602709:ℝ)/800000000000) ((-2145431808343:ℝ)/250000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox19 (x : ℝ) (hl : (19:ℝ)/100 ≤ x) (hu : x ≤ (1:ℝ)/5) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox19 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (4349:ℚ)/250000 ≤ ((results pq19 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq19 []).getD (qidx 0) zeroBox).hi ≤ (23101:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((4349:ℝ)/250000) ((23101:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (4349:ℝ)/250000 ≤ (((results pq19 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox19 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (112381:ℚ)/250000 ≤ ((results pq19 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq19 []).getD (qidx 1) zeroBox).hi ≤ (332823:ℚ)/500000 := by decide +kernel
  have hg1 : Holds ((112381:ℝ)/250000) ((332823:ℝ)/500000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (112381:ℝ)/250000 ≤ (((results pq19 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox19 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (7061437:ℚ)/1000000 ≤ ((results pq19 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq19 []).getD (qidx 2) zeroBox).hi ≤ (6192017:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((7061437:ℝ)/1000000) ((6192017:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (7061437:ℝ)/1000000 ≤ (((results pq19 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((7:ℝ)/5) ((281:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((7:ℝ)/5) ((281:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((49:ℝ)/25) ((78961:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((343:ℝ)/125) ((22188041:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((4349:ℝ)/250000) ((23101:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((786667:ℝ)/1250000) ((93523263:ℝ)/100000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((346010413:ℝ)/25000000) ((488927854337:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((219:ℝ)/200) ((11:ℝ)/10) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((976899:ℝ)/1000000) ((245651:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((112381:ℝ)/250000) ((332823:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-6192017:ℝ)/500000) ((-7061437:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((219:ℝ)/200) ((11:ℝ)/10) (t^1) := by simpa using ht
      have ht2 : Holds ((47961:ℝ)/40000) ((121:ℝ)/100) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((10503459:ℝ)/8000000) ((1331:ℝ)/1000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((976899:ℝ)/1000000) ((245651:ℝ)/250000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((24611439:ℝ)/50000000) ((3661053:ℝ)/5000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-749234057:ℝ)/50000000) ((-338673579957:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((7:ℝ)/5) ((281:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((7:ℝ)/5) ((281:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((49:ℝ)/25) ((78961:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((343:ℝ)/125) ((22188041:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((30443:ℝ)/1250000) ((6491381:ℝ)/200000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((5506669:ℝ)/6250000) ((26280036903:ℝ)/20000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((2422072891:ℝ)/125000000) ((137388727068697:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((219:ℝ)/200) ((11:ℝ)/10) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((976899:ℝ)/1000000) ((245651:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((112381:ℝ)/250000) ((332823:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-6192017:ℝ)/500000) ((-7061437:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((219:ℝ)/200) ((11:ℝ)/10) (t^1) := by simpa using ht
      have ht2 : Holds ((47961:ℝ)/40000) ((121:ℝ)/100) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((10503459:ℝ)/8000000) ((1331:ℝ)/1000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((213940881:ℝ)/200000000) ((2702161:ℝ)/2500000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((5389905141:ℝ)/10000000000) ((40271583:ℝ)/50000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-8241574627:ℝ)/500000000) ((-74169514010583:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox20 (x : ℝ) (hl : (1:ℝ)/5 ≤ x) (hu : x ≤ (21:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox20 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (5709:ℚ)/250000 ≤ ((results pq20 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq20 []).getD (qidx 0) zeroBox).hi ≤ (29609:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((5709:ℝ)/250000) ((29609:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (5709:ℝ)/250000 ≤ (((results pq20 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox20 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (535391:ℚ)/1000000 ≤ ((results pq20 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq20 []).getD (qidx 1) zeroBox).hi ≤ (38581:ℚ)/50000 := by decide +kernel
  have hg1 : Holds ((535391:ℝ)/1000000) ((38581:ℝ)/50000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (535391:ℝ)/1000000 ≤ (((results pq20 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox20 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (3676391:ℚ)/500000 ≤ ((results pq20 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq20 []).getD (qidx 2) zeroBox).hi ≤ (3153923:ℚ)/250000 := by decide +kernel
  have hg2 : Holds ((3676391:ℝ)/500000) ((3153923:ℝ)/250000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (3676391:ℝ)/500000 ≤ (((results pq20 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((279:ℝ)/200) ((7:ℝ)/5) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((279:ℝ)/200) ((7:ℝ)/5) (t^1) := by simpa using ht
      have ht2 : Holds ((77841:ℝ)/40000) ((49:ℝ)/25) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((21717639:ℝ)/8000000) ((343:ℝ)/125) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((5709:ℝ)/250000) ((29609:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((149374089:ℝ)/200000000) ((270067:ℝ)/250000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((286173951831:ℝ)/20000000000) ((154542227:ℝ)/6250000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((11:ℝ)/10) ((221:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((970391:ℝ)/1000000) ((244291:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((535391:ℝ)/1000000) ((38581:ℝ)/50000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-3153923:ℝ)/250000) ((-3676391:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((11:ℝ)/10) ((221:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((121:ℝ)/100) ((48841:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1331:ℝ)/1000) ((10793861:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((970391:ℝ)/1000000) ((244291:ℝ)/250000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((5889301:ℝ)/10000000) ((8526401:ℝ)/10000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-154040753243:ℝ)/10000000000) ((-444843311:ℝ)/50000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((279:ℝ)/200) ((7:ℝ)/5) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((279:ℝ)/200) ((7:ℝ)/5) (t^1) := by simpa using ht
      have ht2 : Holds ((77841:ℝ)/40000) ((49:ℝ)/25) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((21717639:ℝ)/8000000) ((343:ℝ)/125) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((1592811:ℝ)/50000000) ((207263:ℝ)/5000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((41675370831:ℝ)/40000000000) ((1890469:ℝ)/1250000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((79842532560849:ℝ)/4000000000000) ((1081795589:ℝ)/31250000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((11:ℝ)/10) ((221:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((970391:ℝ)/1000000) ((244291:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((535391:ℝ)/1000000) ((38581:ℝ)/50000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-3153923:ℝ)/250000) ((-3676391:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((11:ℝ)/10) ((221:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((121:ℝ)/100) ((48841:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1331:ℝ)/1000) ((10793861:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((10674301:ℝ)/10000000) ((53988311:ℝ)/50000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((64782311:ℝ)/100000000) ((1884334621:ℝ)/2000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-34043006466703:ℝ)/2000000000000) ((-4893276421:ℝ)/500000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox21 (x : ℝ) (hl : (21:ℝ)/100 ≤ x) (hu : x ≤ (11:ℝ)/50) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox21 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (913:ℚ)/31250 ≤ ((results pq21 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq21 []).getD (qidx 0) zeroBox).hi ≤ (7423:ℚ)/200000 := by decide +kernel
  have hg0 : Holds ((913:ℝ)/31250) ((7423:ℝ)/200000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (913:ℝ)/31250 ≤ (((results pq21 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox21 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (124799:ℚ)/200000 ≤ ((results pq21 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq21 []).getD (qidx 1) zeroBox).hi ≤ (109853:ℚ)/125000 := by decide +kernel
  have hg1 : Holds ((124799:ℝ)/200000) ((109853:ℝ)/125000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (124799:ℝ)/200000 ≤ (((results pq21 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox21 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (1875871:ℚ)/250000 ≤ ((results pq21 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq21 []).getD (qidx 2) zeroBox).hi ≤ (12667393:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((1875871:ℝ)/250000) ((12667393:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (1875871:ℝ)/250000 ≤ (((results pq21 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((139:ℝ)/100) ((279:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((139:ℝ)/100) ((279:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((19321:ℝ)/10000) ((77841:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2685619:ℝ)/1000000) ((21717639:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((913:ℝ)/31250) ((7423:ℝ)/200000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((17347061:ℝ)/20000000) ((30648987:ℝ)/25000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((36243703591:ℝ)/2500000000) ((986042538513:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((221:ℝ)/200) ((111:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((192577:ℝ)/200000) ((30337:ℝ)/31250) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((124799:ℝ)/200000) ((109853:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-12667393:ℝ)/1000000) ((-1875871:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((221:ℝ)/200) ((111:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((48841:ℝ)/40000) ((12321:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((10793861:ℝ)/8000000) ((1367631:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((192577:ℝ)/200000) ((30337:ℝ)/31250) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((27580579:ℝ)/40000000) ((12193683:ℝ)/12500000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-156074949153:ℝ)/10000000000) ((-91619415511:ℝ)/10000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((139:ℝ)/100) ((279:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((139:ℝ)/100) ((279:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((19321:ℝ)/10000) ((77841:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2685619:ℝ)/1000000) ((21717639:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((126907:ℝ)/3125000) ((2071017:ℝ)/40000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((2411241479:ℝ)/2000000000) ((8551067373:ℝ)/5000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((5037874799149:ℝ)/250000000000) ((275105868245127:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((221:ℝ)/200) ((111:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((192577:ℝ)/200000) ((30337:ℝ)/31250) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((124799:ℝ)/200000) ((109853:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-12667393:ℝ)/1000000) ((-1875871:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((221:ℝ)/200) ((111:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((48841:ℝ)/40000) ((12321:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((10793861:ℝ)/8000000) ((1367631:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((42559517:ℝ)/40000000) ((3367407:ℝ)/3125000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((6095307959:ℝ)/8000000000) ((1353498813:ℝ)/1250000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-17324319355983:ℝ)/1000000000000) ((-20247890827931:ℝ)/2000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox22 (x : ℝ) (hl : (11:ℝ)/50 ≤ x) (hu : x ≤ (23:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox22 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (36553:ℚ)/1000000 ≤ ((results pq22 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq22 []).getD (qidx 0) zeroBox).hi ≤ (22813:ℚ)/500000 := by decide +kernel
  have hg0 : Holds ((36553:ℝ)/1000000) ((22813:ℝ)/500000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (36553:ℝ)/1000000 ≤ (((results pq22 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox22 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (356909:ℚ)/500000 ≤ ((results pq22 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq22 []).getD (qidx 1) zeroBox).hi ≤ (492849:ℚ)/500000 := by decide +kernel
  have hg1 : Holds ((356909:ℝ)/500000) ((492849:ℝ)/500000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (356909:ℝ)/500000 ≤ (((results pq22 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox22 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (3761211:ℚ)/500000 ≤ ((results pq22 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq22 []).getD (qidx 2) zeroBox).hi ≤ (1255799:ℚ)/100000 := by decide +kernel
  have hg2 : Holds ((3761211:ℝ)/500000) ((1255799:ℝ)/100000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (3761211:ℝ)/500000 ≤ (((results pq22 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((277:ℝ)/200) ((139:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((277:ℝ)/200) ((139:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((76729:ℝ)/40000) ((19321:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((21253933:ℝ)/8000000) ((2685619:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((36553:ℝ)/1000000) ((22813:ℝ)/500000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((98863793:ℝ)/100000000) ((68506011:ℝ)/50000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((288593958819:ℝ)/20000000000) ((24263292479:ℝ)/1000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((111:ℝ)/100) ((223:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((477187:ℝ)/500000) ((963447:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((356909:ℝ)/500000) ((492849:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1255799:ℝ)/100000) ((-3761211:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((111:ℝ)/100) ((223:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((12321:ℝ)/10000) ((49729:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1367631:ℝ)/1000000) ((11089567:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((477187:ℝ)/500000) ((963447:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((39616899:ℝ)/50000000) ((109905327:ℝ)/100000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-62449628471:ℝ)/4000000000) ((-46341880731:ℝ)/5000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((277:ℝ)/200) ((139:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((277:ℝ)/200) ((139:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((76729:ℝ)/40000) ((19321:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((21253933:ℝ)/8000000) ((2685619:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((10125181:ℝ)/200000000) ((3171007:ℝ)/50000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((27385270661:ℝ)/20000000000) ((9522335529:ℝ)/5000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((79940526592863:ℝ)/4000000000000) ((3372597654581:ℝ)/100000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((111:ℝ)/100) ((223:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((477187:ℝ)/500000) ((963447:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((356909:ℝ)/500000) ((492849:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1255799:ℝ)/100000) ((-3761211:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((111:ℝ)/100) ((223:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((12321:ℝ)/10000) ((49729:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1367631:ℝ)/1000000) ((11089567:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((52967757:ℝ)/50000000) ((214848681:ℝ)/200000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((4397475789:ℝ)/5000000000) ((24508887921:ℝ)/20000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-13926267149033:ℝ)/800000000000) ((-5143948761141:ℝ)/500000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox23 (x : ℝ) (hl : (23:ℝ)/100 ≤ x) (hu : x ≤ (6:ℝ)/25) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox23 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (11213:ℚ)/250000 ≤ ((results pq23 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq23 []).getD (qidx 0) zeroBox).hi ≤ (1723:ℚ)/31250 := by decide +kernel
  have hg0 : Holds ((11213:ℝ)/250000) ((1723:ℝ)/31250) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (11213:ℝ)/250000 ≤ (((results pq23 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox23 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (80347:ℚ)/100000 ≤ ((results pq23 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq23 []).getD (qidx 1) zeroBox).hi ≤ (136357:ℚ)/125000 := by decide +kernel
  have hg1 : Holds ((80347:ℝ)/100000) ((136357:ℝ)/125000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (80347:ℝ)/100000 ≤ (((results pq23 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox23 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (7422757:ℚ)/1000000 ≤ ((results pq23 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq23 []).getD (qidx 2) zeroBox).hi ≤ (615433:ℚ)/50000 := by decide +kernel
  have hg2 : Holds ((7422757:ℝ)/1000000) ((615433:ℝ)/50000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (7422757:ℝ)/1000000 ≤ (((results pq23 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((69:ℝ)/50) ((277:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((69:ℝ)/50) ((277:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((4761:ℝ)/2500) ((76729:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((328509:ℝ)/125000) ((21253933:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((11213:ℝ)/250000) ((1723:ℝ)/31250) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((5543943:ℝ)/5000000) ((37770889:ℝ)/25000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((35339746077:ℝ)/2500000000) ((47221558657:ℝ)/2000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((223:ℝ)/200) ((28:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((29527:ℝ)/31250) ((238787:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((80347:ℝ)/100000) ((136357:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-615433:ℝ)/50000) ((-7422757:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((223:ℝ)/200) ((28:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((49729:ℝ)/40000) ((784:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((11089567:ℝ)/8000000) ((21952:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((29527:ℝ)/31250) ((238787:ℝ)/250000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((17917381:ℝ)/20000000) ((954499:ℝ)/781250) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-30156217:ℝ)/1953125) ((-369126282853:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((69:ℝ)/50) ((277:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((69:ℝ)/50) ((277:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((4761:ℝ)/2500) ((76729:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((328509:ℝ)/125000) ((21253933:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((773697:ℝ)/12500000) ((477271:ℝ)/6250000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((382532067:ℝ)/250000000) ((10462536253:ℝ)/5000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((2438442479313:ℝ)/125000000000) ((13080371747989:ℝ)/400000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((223:ℝ)/200) ((28:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((29527:ℝ)/31250) ((238787:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((80347:ℝ)/100000) ((136357:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-615433:ℝ)/50000) ((-7422757:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((223:ℝ)/200) ((28:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((49729:ℝ)/40000) ((784:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((11089567:ℝ)/8000000) ((21952:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((6584521:ℝ)/6250000) ((1671509:ℝ)/1562500) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3995575963:ℝ)/4000000000) ((13362986:ℝ)/9765625) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-844374076:ℝ)/48828125) ((-82315161076219:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox24 (x : ℝ) (hl : (6:ℝ)/25 ≤ x) (hu : x ≤ (1:ℝ)/4) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox24 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (54099:ℚ)/1000000 ≤ ((results pq24 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq24 []).getD (qidx 0) zeroBox).hi ≤ (8203:ℚ)/125000 := by decide +kernel
  have hg0 : Holds ((54099:ℝ)/1000000) ((8203:ℝ)/125000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (54099:ℝ)/1000000 ≤ (((results pq24 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox24 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (891723:ℚ)/1000000 ≤ ((results pq24 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq24 []).getD (qidx 1) zeroBox).hi ≤ (1193109:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((891723:ℝ)/1000000) ((1193109:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (891723:ℝ)/1000000 ≤ (((results pq24 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox24 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (45127:ℚ)/6250 ≤ ((results pq24 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq24 []).getD (qidx 2) zeroBox).hi ≤ (14927:ℚ)/1250 := by decide +kernel
  have hg2 : Holds ((45127:ℝ)/6250) ((14927:ℝ)/1250) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (45127:ℝ)/6250 ≤ (((results pq24 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((11:ℝ)/8) ((69:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((11:ℝ)/8) ((69:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((121:ℝ)/64) ((4761:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1331:ℝ)/512) ((328509:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((54099:ℝ)/1000000) ((8203:ℝ)/125000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((9808953:ℝ)/8000000) ((82324521:ℝ)/50000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((5460367:ℝ)/400000) ((71067447:ℝ)/3125000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((28:ℝ)/25) ((9:ℝ)/8) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((116797:ℝ)/125000) ((945901:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((891723:ℝ)/1000000) ((1193109:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-14927:ℝ)/1250) ((-45127:ℝ)/6250) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((28:ℝ)/25) ((9:ℝ)/8) (t^1) := by simpa using ht
      have ht2 : Holds ((784:ℝ)/625) ((81:ℝ)/64) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((21952:ℝ)/15625) ((729:ℝ)/512) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((116797:ℝ)/125000) ((945901:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((6242061:ℝ)/6250000) ((10737981:ℝ)/8000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-1209087:ℝ)/80000) ((-17689784:ℝ)/1953125) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((11:ℝ)/8) ((69:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((11:ℝ)/8) ((69:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((121:ℝ)/64) ((4761:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1331:ℝ)/512) ((328509:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((595089:ℝ)/8000000) ((566007:ℝ)/6250000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((107898483:ℝ)/64000000) ((5680391949:ℝ)/2500000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((60064037:ℝ)/3200000) ((4903653843:ℝ)/156250000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((28:ℝ)/25) ((9:ℝ)/8) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((116797:ℝ)/125000) ((945901:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((891723:ℝ)/1000000) ((1193109:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-14927:ℝ)/1250) ((-45127:ℝ)/6250) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((28:ℝ)/25) ((9:ℝ)/8) (t^1) := by simpa using ht
      have ht2 : Holds ((784:ℝ)/625) ((81:ℝ)/64) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((21952:ℝ)/15625) ((729:ℝ)/512) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((817579:ℝ)/781250) ((8513109:ℝ)/8000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((43694427:ℝ)/39062500) ((96641829:ℝ)/64000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-10881783:ℝ)/640000) ((-495313952:ℝ)/48828125) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox25 (x : ℝ) (hl : (1:ℝ)/4 ≤ x) (hu : x ≤ (13:ℝ)/50) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox25 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (32137:ℚ)/500000 ≤ ((results pq25 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq25 []).getD (qidx 0) zeroBox).hi ≤ (77061:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((32137:ℝ)/500000) ((77061:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (32137:ℝ)/500000 ≤ (((results pq25 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox25 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (122191:ℚ)/125000 ≤ ((results pq25 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq25 []).getD (qidx 1) zeroBox).hi ≤ (80717:ℚ)/62500 := by decide +kernel
  have hg1 : Holds ((122191:ℝ)/125000) ((80717:ℝ)/62500) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (122191:ℝ)/125000 ≤ (((results pq25 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox25 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (6932261:ℚ)/1000000 ≤ ((results pq25 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq25 []).getD (qidx 2) zeroBox).hi ≤ (2869747:ℚ)/250000 := by decide +kernel
  have hg2 : Holds ((6932261:ℝ)/1000000) ((2869747:ℝ)/250000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (6932261:ℝ)/1000000 ≤ (((results pq25 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((137:ℝ)/100) ((11:ℝ)/8) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((137:ℝ)/100) ((11:ℝ)/8) (t^1) := by simpa using ht
      have ht2 : Holds ((18769:ℝ)/10000) ((121:ℝ)/64) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2571353:ℝ)/1000000) ((1331:ℝ)/512) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((32137:ℝ)/500000) ((77061:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((16740167:ℝ)/12500000) ((887887:ℝ)/500000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((130111606709:ℝ)/10000000000) ((347239387:ℝ)/16000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((9:ℝ)/8) ((113:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((922939:ℝ)/1000000) ((467863:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((122191:ℝ)/125000) ((80717:ℝ)/62500) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2869747:ℝ)/250000) ((-6932261:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((9:ℝ)/8) ((113:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((81:ℝ)/64) ((12769:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((729:ℝ)/512) ((1442897:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((922939:ℝ)/1000000) ((467863:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1099719:ℝ)/1000000) ((9121021:ℝ)/6250000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-36643799443:ℝ)/2500000000) ((-561513141:ℝ)/64000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((137:ℝ)/100) ((11:ℝ)/8) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((137:ℝ)/100) ((11:ℝ)/8) (t^1) := by simpa using ht
      have ht2 : Holds ((18769:ℝ)/10000) ((121:ℝ)/64) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2571353:ℝ)/1000000) ((1331:ℝ)/512) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((4402769:ℝ)/50000000) ((847671:ℝ)/8000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((2293402879:ℝ)/1250000000) ((9766757:ℝ)/4000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((17825290119133:ℝ)/1000000000000) ((3819633257:ℝ)/128000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((9:ℝ)/8) ((113:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((922939:ℝ)/1000000) ((467863:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((122191:ℝ)/125000) ((80717:ℝ)/62500) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2869747:ℝ)/250000) ((-6932261:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((9:ℝ)/8) ((113:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((81:ℝ)/64) ((12769:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((729:ℝ)/512) ((1442897:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((8306451:ℝ)/8000000) ((52868519:ℝ)/50000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((9897471:ℝ)/8000000) ((1030675373:ℝ)/625000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-4140749337059:ℝ)/250000000000) ((-5053618269:ℝ)/512000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox26 (x : ℝ) (hl : (13:ℝ)/50 ≤ x) (hu : x ≤ (27:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox26 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (4709:ℚ)/62500 ≤ ((results pq26 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq26 []).getD (qidx 0) zeroBox).hi ≤ (1397:ℚ)/15625 := by decide +kernel
  have hg0 : Holds ((4709:ℝ)/62500) ((1397:ℝ)/15625) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (4709:ℝ)/62500 ≤ (((results pq26 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox26 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1060027:ℚ)/1000000 ≤ ((results pq26 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq26 []).getD (qidx 1) zeroBox).hi ≤ (1385163:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((1060027:ℝ)/1000000) ((1385163:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1060027:ℝ)/1000000 ≤ (((results pq26 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox26 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (6575959:ℚ)/1000000 ≤ ((results pq26 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq26 []).getD (qidx 2) zeroBox).hi ≤ (10942181:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((6575959:ℝ)/1000000) ((10942181:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (6575959:ℝ)/1000000 ≤ (((results pq26 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((273:ℝ)/200) ((137:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((273:ℝ)/200) ((137:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((74529:ℝ)/40000) ((18769:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((20346417:ℝ)/8000000) ((2571353:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((4709:ℝ)/62500) ((1397:ℝ)/15625) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((289387371:ℝ)/200000000) ((189767331:ℝ)/100000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((490099648311:ℝ)/40000000000) ((205373795189:ℝ)/10000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((113:ℝ)/100) ((227:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((14228:ℝ)/15625) ((57791:ℝ)/62500) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1060027:ℝ)/1000000) ((1385163:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-10942181:ℝ)/1000000) ((-6575959:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((113:ℝ)/100) ((227:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((12769:ℝ)/10000) ((51529:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1442897:ℝ)/1000000) ((11697083:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((14228:ℝ)/15625) ((57791:ℝ)/62500) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((119783051:ℝ)/100000000) ((314432001:ℝ)/200000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-563839644749:ℝ)/40000000000) ((-83968420471:ℝ)/10000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((273:ℝ)/200) ((137:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((273:ℝ)/200) ((137:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((74529:ℝ)/40000) ((18769:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((20346417:ℝ)/8000000) ((2571353:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((1285557:ℝ)/12500000) ((191389:ℝ)/1562500) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((79002752283:ℝ)/40000000000) ((25998124347:ℝ)/10000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((133797203988903:ℝ)/8000000000000) ((28136209940893:ℝ)/1000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((113:ℝ)/100) ((227:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((14228:ℝ)/15625) ((57791:ℝ)/62500) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1060027:ℝ)/1000000) ((1385163:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-10942181:ℝ)/1000000) ((-6575959:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((113:ℝ)/100) ((227:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((12769:ℝ)/10000) ((51529:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1442897:ℝ)/1000000) ((11697083:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((401941:ℝ)/390625) ((13118557:ℝ)/12500000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((13535484763:ℝ)/10000000000) ((71376064227:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-127991599358023:ℝ)/8000000000000) ((-9488431513223:ℝ)/1000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox27 (x : ℝ) (hl : (27:ℝ)/100 ≤ x) (hu : x ≤ (7:ℝ)/25) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox27 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (21817:ℚ)/250000 ≤ ((results pq27 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq27 []).getD (qidx 0) zeroBox).hi ≤ (51309:ℚ)/500000 := by decide +kernel
  have hg0 : Holds ((21817:ℝ)/250000) ((51309:ℝ)/500000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (21817:ℝ)/250000 ≤ (((results pq27 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox27 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1138543:ℚ)/1000000 ≤ ((results pq27 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq27 []).getD (qidx 1) zeroBox).hi ≤ (184199:ℚ)/125000 := by decide +kernel
  have hg1 : Holds ((1138543:ℝ)/1000000) ((184199:ℝ)/125000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1138543:ℝ)/1000000 ≤ (((results pq27 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox27 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (6168199:ℚ)/1000000 ≤ ((results pq27 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq27 []).getD (qidx 2) zeroBox).hi ≤ (10351131:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((6168199:ℝ)/1000000) ((10351131:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (6168199:ℝ)/1000000 ≤ (((results pq27 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((34:ℝ)/25) ((273:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((34:ℝ)/25) ((273:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((1156:ℝ)/625) ((74529:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((39304:ℝ)/15625) ((20346417:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((21817:ℝ)/250000) ((51309:ℝ)/500000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((19355231:ℝ)/12500000) ((50286327:ℝ)/25000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((1782609511:ℝ)/156250000) ((771459442299:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((227:ℝ)/200) ((57:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((448691:ℝ)/500000) ((228183:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1138543:ℝ)/1000000) ((184199:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-10351131:ℝ)/1000000) ((-6168199:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((227:ℝ)/200) ((57:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((51529:ℝ)/40000) ((3249:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((11697083:ℝ)/8000000) ((185193:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((448691:ℝ)/500000) ((228183:ℝ)/250000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((258449261:ℝ)/200000000) ((10499343:ℝ)/6250000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-33630824619:ℝ)/2500000000) ((-317841126271:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((34:ℝ)/25) ((273:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((34:ℝ)/25) ((273:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((1156:ℝ)/625) ((74529:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((39304:ℝ)/15625) ((20346417:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((370889:ℝ)/3125000) ((14007357:ℝ)/100000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((329038927:ℝ)/156250000) ((13728167271:ℝ)/5000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((30304361687:ℝ)/1953125000) ((210608427747627:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((227:ℝ)/200) ((57:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((448691:ℝ)/500000) ((228183:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1138543:ℝ)/1000000) ((184199:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-10351131:ℝ)/1000000) ((-6168199:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((227:ℝ)/200) ((57:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((51529:ℝ)/40000) ((3249:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((11697083:ℝ)/8000000) ((185193:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((101852857:ℝ)/100000000) ((13006431:ℝ)/12500000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((58667982247:ℝ)/40000000000) ((598462551:ℝ)/312500000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-1916957003283:ℝ)/125000000000) ((-72149935663517:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox28 (x : ℝ) (hl : (7:ℝ)/25 ≤ x) (hu : x ≤ (29:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox28 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (100001:ℚ)/1000000 ≤ ((results pq28 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq28 []).getD (qidx 0) zeroBox).hi ≤ (729:ℚ)/6250 := by decide +kernel
  have hg0 : Holds ((100001:ℝ)/1000000) ((729:ℝ)/6250) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (100001:ℝ)/1000000 ≤ (((results pq28 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox28 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (37893:ℚ)/31250 ≤ ((results pq28 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq28 []).getD (qidx 1) zeroBox).hi ≤ (31127:ℚ)/20000 := by decide +kernel
  have hg1 : Holds ((37893:ℝ)/31250) ((31127:ℝ)/20000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (37893:ℝ)/31250 ≤ (((results pq28 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox28 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (5724573:ℚ)/1000000 ≤ ((results pq28 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq28 []).getD (qidx 2) zeroBox).hi ≤ (2430993:ℚ)/250000 := by decide +kernel
  have hg2 : Holds ((5724573:ℝ)/1000000) ((2430993:ℝ)/250000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (5724573:ℝ)/1000000 ≤ (((results pq28 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((271:ℝ)/200) ((34:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((271:ℝ)/200) ((34:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((73441:ℝ)/40000) ((1156:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((19902511:ℝ)/8000000) ((39304:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((100001:ℝ)/1000000) ((729:ℝ)/6250) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((10269003:ℝ)/6250000) ((529159:ℝ)/250000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((420418365693:ℝ)/40000000000) ((702556977:ℝ)/39062500) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((57:ℝ)/50) ((229:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((5521:ℝ)/6250) ((899999:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((37893:ℝ)/31250) ((31127:ℝ)/20000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2430993:ℝ)/250000) ((-5724573:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((57:ℝ)/50) ((229:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((3249:ℝ)/2500) ((52441:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((185193:ℝ)/125000) ((12008989:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((5521:ℝ)/6250) ((899999:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((2159901:ℝ)/1562500) ((7128083:ℝ)/4000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-127483703913:ℝ)/10000000000) ((-18599137677:ℝ)/2500000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((271:ℝ)/200) ((34:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((271:ℝ)/200) ((34:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((73441:ℝ)/40000) ((1156:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((19902511:ℝ)/8000000) ((39304:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((27100271:ℝ)/200000000) ((12393:ℝ)/78125) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((2782899813:ℝ)/1250000000) ((8995703:ℝ)/3125000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((113933377102803:ℝ)/8000000000000) ((11943468609:ℝ)/488281250) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((57:ℝ)/50) ((229:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((5521:ℝ)/6250) ((899999:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((37893:ℝ)/31250) ((31127:ℝ)/20000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2430993:ℝ)/250000) ((-5724573:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((57:ℝ)/50) ((229:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((3249:ℝ)/2500) ((52441:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((185193:ℝ)/125000) ((12008989:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((314697:ℝ)/312500) ((206099771:ℝ)/200000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((123114357:ℝ)/78125000) ((1632331007:ℝ)/800000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-29193768196077:ℝ)/2000000000000) ((-1060150847589:ℝ)/125000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox29 (x : ℝ) (hl : (29:ℝ)/100 ≤ x) (hu : x ≤ (3:ℝ)/10) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox29 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (113493:ℚ)/1000000 ≤ ((results pq29 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq29 []).getD (qidx 0) zeroBox).hi ≤ (6571:ℚ)/50000 := by decide +kernel
  have hg0 : Holds ((113493:ℝ)/1000000) ((6571:ℝ)/50000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (113493:ℝ)/1000000 ≤ (((results pq29 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox29 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (256357:ℚ)/200000 ≤ ((results pq29 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq29 []).getD (qidx 1) zeroBox).hi ≤ (1633189:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((256357:ℝ)/200000) ((1633189:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (256357:ℝ)/200000 ≤ (((results pq29 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox29 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (657387:ℚ)/125000 ≤ ((results pq29 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq29 []).getD (qidx 2) zeroBox).hi ≤ (4538387:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((657387:ℝ)/125000) ((4538387:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (657387:ℝ)/125000 ≤ (((results pq29 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((27:ℝ)/20) ((271:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((27:ℝ)/20) ((271:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((729:ℝ)/400) ((73441:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((19683:ℝ)/8000) ((19902511:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((113493:ℝ)/1000000) ((6571:ℝ)/50000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((6921639:ℝ)/4000000) ((442594219:ℝ)/200000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((479235123:ℝ)/50000000) ((333303679667:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((229:ℝ)/200) ((23:ℝ)/20) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((43429:ℝ)/50000) ((886507:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((256357:ℝ)/200000) ((1633189:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-4538387:ℝ)/500000) ((-657387:ℝ)/125000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((229:ℝ)/200) ((23:ℝ)/20) (t^1) := by simpa using ht
      have ht2 : Holds ((52441:ℝ)/40000) ((529:ℝ)/400) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((12008989:ℝ)/8000000) ((12167:ℝ)/8000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((43429:ℝ)/50000) ((886507:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((58705753:ℝ)/40000000) ((37563347:ℝ)/20000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-2400806723:ℝ)/200000000) ((-34474031667:ℝ)/5000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((27:ℝ)/20) ((271:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((27:ℝ)/20) ((271:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((729:ℝ)/400) ((73441:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((19683:ℝ)/8000) ((19902511:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((3064311:ℝ)/20000000) ((1780741:ℝ)/10000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((186884253:ℝ)/80000000) ((119943033349:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((12939348321:ℝ)/1000000000) ((90325297189757:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((229:ℝ)/200) ((23:ℝ)/20) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((43429:ℝ)/50000) ((886507:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((256357:ℝ)/200000) ((1633189:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-4538387:ℝ)/500000) ((-657387:ℝ)/125000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((229:ℝ)/200) ((23:ℝ)/20) (t^1) := by simpa using ht
      have ht2 : Holds ((52441:ℝ)/40000) ((529:ℝ)/400) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((12008989:ℝ)/8000000) ((12167:ℝ)/8000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((9945241:ℝ)/10000000) ((20389661:ℝ)/20000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((13443617437:ℝ)/8000000000) ((863956981:ℝ)/400000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-55218554629:ℝ)/4000000000) ((-7894553251743:ℝ)/1000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox30 (x : ℝ) (hl : (3:ℝ)/10 ≤ x) (hu : x ≤ (31:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox30 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (31923:ℚ)/250000 ≤ ((results pq30 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq30 []).getD (qidx 0) zeroBox).hi ≤ (1469:ℚ)/10000 := by decide +kernel
  have hg0 : Holds ((31923:ℝ)/250000) ((1469:ℝ)/10000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (31923:ℝ)/250000 ≤ (((results pq30 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox30 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (84123:ℚ)/62500 ≤ ((results pq30 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq30 []).getD (qidx 1) zeroBox).hi ≤ (426001:ℚ)/250000 := by decide +kernel
  have hg1 : Holds ((84123:ℝ)/62500) ((426001:ℝ)/250000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (84123:ℝ)/62500 ≤ (((results pq30 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox30 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (239199:ℚ)/50000 ≤ ((results pq30 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq30 []).getD (qidx 2) zeroBox).hi ≤ (8423417:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((239199:ℝ)/50000) ((8423417:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (239199:ℝ)/50000 ≤ (((results pq30 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((269:ℝ)/200) ((27:ℝ)/20) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((269:ℝ)/200) ((27:ℝ)/20) (t^1) := by simpa using ht
      have ht2 : Holds ((72361:ℝ)/40000) ((729:ℝ)/400) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((19465109:ℝ)/8000000) ((19683:ℝ)/8000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((31923:ℝ)/250000) ((1469:ℝ)/10000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((22629087:ℝ)/12500000) ((11502027:ℝ)/5000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((17308678839:ℝ)/2000000000) ((6140670993:ℝ)/400000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((23:ℝ)/20) ((231:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((8531:ℝ)/10000) ((218077:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((84123:ℝ)/62500) ((426001:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-8423417:ℝ)/1000000) ((-239199:ℝ)/50000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((23:ℝ)/20) ((231:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((529:ℝ)/400) ((53361:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((12167:ℝ)/8000) ((12326391:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((8531:ℝ)/10000) ((218077:ℝ)/250000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1934829:ℝ)/1250000) ((98406231:ℝ)/50000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-449481954537:ℝ)/40000000000) ((-126536271:ℝ)/20000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((269:ℝ)/200) ((27:ℝ)/20) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((269:ℝ)/200) ((27:ℝ)/20) (t^1) := by simpa using ht
      have ht2 : Holds ((72361:ℝ)/40000) ((729:ℝ)/400) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((19465109:ℝ)/8000000) ((19683:ℝ)/8000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((8587287:ℝ)/50000000) ((39663:ℝ)/200000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((6087224403:ℝ)/2500000000) ((310554729:ℝ)/100000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((4656034607691:ℝ)/400000000000) ((165798116811:ℝ)/8000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((23:ℝ)/20) ((231:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((8531:ℝ)/10000) ((218077:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((84123:ℝ)/62500) ((426001:ℝ)/250000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-8423417:ℝ)/1000000) ((-239199:ℝ)/50000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((23:ℝ)/20) ((231:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((529:ℝ)/400) ((53361:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((12167:ℝ)/8000) ((12326391:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((196213:ℝ)/200000) ((50375787:ℝ)/50000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((44501067:ℝ)/25000000) ((22731839361:ℝ)/10000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-103830331498047:ℝ)/8000000000000) ((-2910334233:ℝ)/400000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox31 (x : ℝ) (hl : (31:ℝ)/100 ≤ x) (hu : x ≤ (8:ℝ)/25) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox31 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (142543:ℚ)/1000000 ≤ ((results pq31 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq31 []).getD (qidx 0) zeroBox).hi ≤ (163023:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((142543:ℝ)/1000000) ((163023:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (142543:ℝ)/1000000 ≤ (((results pq31 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox31 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (175631:ℚ)/125000 ≤ ((results pq31 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq31 []).getD (qidx 1) zeroBox).hi ≤ (1768809:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((175631:ℝ)/125000) ((1768809:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (175631:ℝ)/125000 ≤ (((results pq31 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox31 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (4309549:ℚ)/1000000 ≤ ((results pq31 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq31 []).getD (qidx 2) zeroBox).hi ≤ (3887791:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((4309549:ℝ)/1000000) ((3887791:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (4309549:ℝ)/1000000 ≤ (((results pq31 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((67:ℝ)/50) ((269:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((67:ℝ)/50) ((269:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((4489:ℝ)/2500) ((72361:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((300763:ℝ)/125000) ((19465109:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((142543:ℝ)/1000000) ((163023:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((11767277:ℝ)/6250000) ((475809621:ℝ)/200000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((19345565461:ℝ)/2500000000) ((281324444551:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((231:ℝ)/200) ((29:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((836977:ℝ)/1000000) ((857457:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((175631:ℝ)/125000) ((1768809:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-3887791:ℝ)/500000) ((-4309549:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((231:ℝ)/200) ((29:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((53361:ℝ)/40000) ((841:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((12326391:ℝ)/8000000) ((24389:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((836977:ℝ)/1000000) ((857457:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((40570761:ℝ)/25000000) ((51295461:ℝ)/25000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-3269632231:ℝ)/312500000) ((-229961844189:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((67:ℝ)/50) ((269:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((67:ℝ)/50) ((269:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((4489:ℝ)/2500) ((72361:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((300763:ℝ)/125000) ((19465109:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((9550381:ℝ)/50000000) ((43853187:ℝ)/200000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((788407559:ℝ)/312500000) ((127992788049:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((1296152885887:ℝ)/125000000000) ((75676275584219:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((231:ℝ)/200) ((29:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((836977:ℝ)/1000000) ((857457:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((175631:ℝ)/125000) ((1768809:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-3887791:ℝ)/500000) ((-4309549:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((231:ℝ)/200) ((29:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((53361:ℝ)/40000) ((841:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((12326391:ℝ)/8000000) ((24389:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((193341687:ℝ)/200000000) ((24866253:ℝ)/25000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((9371845791:ℝ)/5000000000) ((1487568369:ℝ)/625000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-94819334699:ℝ)/7812500000) ((-53121186007659:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox32 (x : ℝ) (hl : (8:ℝ)/25 ≤ x) (hu : x ≤ (33:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox32 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (78997:ℚ)/500000 ≤ ((results pq32 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq32 []).getD (qidx 0) zeroBox).hi ≤ (179733:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((78997:ℝ)/500000) ((179733:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (78997:ℝ)/500000 ≤ (((results pq32 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox32 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (291809:ℚ)/200000 ≤ ((results pq32 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq32 []).getD (qidx 1) zeroBox).hi ≤ (1827721:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((291809:ℝ)/200000) ((1827721:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (291809:ℝ)/200000 ≤ (((results pq32 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox32 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (1922127:ℚ)/500000 ≤ ((results pq32 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq32 []).getD (qidx 2) zeroBox).hi ≤ (7142811:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((1922127:ℝ)/500000) ((7142811:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (1922127:ℝ)/500000 ≤ (((results pq32 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((267:ℝ)/200) ((67:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((267:ℝ)/200) ((67:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((71289:ℝ)/40000) ((4489:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((19034163:ℝ)/8000000) ((300763:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((78997:ℝ)/500000) ((179733:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((77913003:ℝ)/40000000) ((122457307:ℝ)/50000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((137026511703:ℝ)/20000000000) ((32064078579:ℝ)/2500000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((29:ℝ)/25) ((233:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((820267:ℝ)/1000000) ((421003:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((291809:ℝ)/200000) ((1827721:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-7142811:ℝ)/1000000) ((-1922127:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((29:ℝ)/25) ((233:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((841:ℝ)/625) ((54289:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((24389:ℝ)/15625) ((12649337:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((820267:ℝ)/1000000) ((421003:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((8462461:ℝ)/5000000) ((425858993:ℝ)/200000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-387776066379:ℝ)/40000000000) ((-1616508807:ℝ)/312500000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((267:ℝ)/200) ((67:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((267:ℝ)/200) ((67:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((71289:ℝ)/40000) ((4489:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((19034163:ℝ)/8000000) ((300763:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((21092199:ℝ)/100000000) ((12042111:ℝ)/50000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((20802771801:ℝ)/8000000000) ((8204639569:ℝ)/2500000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((36586078624701:ℝ)/4000000000000) ((2148293264793:ℝ)/125000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((29:ℝ)/25) ((233:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((820267:ℝ)/1000000) ((421003:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((291809:ℝ)/200000) ((1827721:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-7142811:ℝ)/1000000) ((-1922127:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((29:ℝ)/25) ((233:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((841:ℝ)/625) ((54289:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((24389:ℝ)/15625) ((12649337:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((23787743:ℝ)/25000000) ((98093699:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((245411369:ℝ)/125000000) ((99225145369:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-90351823466307:ℝ)/8000000000000) ((-46878755403:ℝ)/7812500000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox33 (x : ℝ) (hl : (33:ℝ)/100 ≤ x) (hu : x ≤ (17:ℝ)/50) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox33 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (173991:ℚ)/1000000 ≤ ((results pq33 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq33 []).getD (qidx 0) zeroBox).hi ≤ (196973:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((173991:ℝ)/1000000) ((196973:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (173991:ℝ)/1000000 ≤ (((results pq33 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox33 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1508067:ℚ)/1000000 ≤ ((results pq33 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq33 []).getD (qidx 1) zeroBox).hi ≤ (1880933:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((1508067:ℝ)/1000000) ((1880933:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1508067:ℝ)/1000000 ≤ (((results pq33 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox33 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (3394763:ℚ)/1000000 ≤ ((results pq33 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq33 []).getD (qidx 2) zeroBox).hi ≤ (6532641:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((3394763:ℝ)/1000000) ((6532641:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (3394763:ℝ)/1000000 ≤ (((results pq33 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((133:ℝ)/100) ((267:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((133:ℝ)/100) ((267:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((17689:ℝ)/10000) ((71289:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2352637:ℝ)/1000000) ((19034163:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((173991:ℝ)/1000000) ((196973:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((200572911:ℝ)/100000000) ((502209111:ℝ)/200000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((60049962707:ℝ)/10000000000) ((465705444249:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((233:ℝ)/200) ((117:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((803027:ℝ)/1000000) ((826009:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1508067:ℝ)/1000000) ((1880933:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-6532641:ℝ)/1000000) ((-3394763:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((233:ℝ)/200) ((117:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((54289:ℝ)/40000) ((13689:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((12649337:ℝ)/8000000) ((1601613:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((803027:ℝ)/1000000) ((826009:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((351379611:ℝ)/200000000) ((220069161:ℝ)/100000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-89425322649:ℝ)/10000000000) ((-184298288507:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((133:ℝ)/100) ((267:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((133:ℝ)/100) ((267:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((17689:ℝ)/10000) ((71289:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2352637:ℝ)/1000000) ((19034163:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((23140803:ℝ)/100000000) ((52591791:ℝ)/200000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((26676197163:ℝ)/10000000000) ((134089832637:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((7986645040031:ℝ)/1000000000000) ((124343353614483:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((233:ℝ)/200) ((117:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((803027:ℝ)/1000000) ((826009:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1508067:ℝ)/1000000) ((1880933:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-6532641:ℝ)/1000000) ((-3394763:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((233:ℝ)/200) ((117:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((54289:ℝ)/40000) ((13689:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((12649337:ℝ)/8000000) ((1601613:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((187105291:ℝ)/200000000) ((96643053:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((81871449363:ℝ)/40000000000) ((25748091837:ℝ)/10000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-10462762749933:ℝ)/1000000000000) ((-42941501222131:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox34 (x : ℝ) (hl : (17:ℝ)/50 ≤ x) (hu : x ≤ (7:ℝ)/20) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox34 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (190483:ℚ)/1000000 ≤ ((results pq34 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq34 []).getD (qidx 0) zeroBox).hi ≤ (21469:ℚ)/100000 := by decide +kernel
  have hg0 : Holds ((190483:ℝ)/1000000) ((21469:ℝ)/100000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (190483:ℝ)/1000000 ≤ (((results pq34 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox34 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (77597:ℚ)/50000 ≤ ((results pq34 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq34 []).getD (qidx 1) zeroBox).hi ≤ (30136:ℚ)/15625 := by decide +kernel
  have hg1 : Holds ((77597:ℝ)/50000) ((30136:ℝ)/15625) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (77597:ℝ)/50000 ≤ (((results pq34 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox34 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (118219:ℚ)/40000 ≤ ((results pq34 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq34 []).getD (qidx 2) zeroBox).hi ≤ (5950763:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((118219:ℝ)/40000) ((5950763:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (118219:ℝ)/40000 ≤ (((results pq34 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((53:ℝ)/40) ((133:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((53:ℝ)/40) ((133:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((2809:ℝ)/1600) ((17689:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((148877:ℝ)/64000) ((2352637:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((190483:ℝ)/1000000) ((21469:ℝ)/100000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((4112641:ℝ)/2000000) ((1002022:ℝ)/390625) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((332077171:ℝ)/64000000) ((105263046707:ℝ)/10000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((117:ℝ)/100) ((47:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((78531:ℝ)/100000) ((809517:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((77597:ℝ)/50000) ((30136:ℝ)/15625) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-5950763:ℝ)/1000000) ((-118219:ℝ)/40000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((117:ℝ)/100) ((47:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((13689:ℝ)/10000) ((2209:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1601613:ℝ)/1000000) ((103823:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((78531:ℝ)/100000) ((809517:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((9078849:ℝ)/5000000) ((177049:ℝ)/78125) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-13145235467:ℝ)/1600000000) ((-1618299891:ℝ)/400000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((53:ℝ)/40) ((133:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((53:ℝ)/40) ((133:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((2809:ℝ)/1600) ((17689:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((148877:ℝ)/64000) ((2352637:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((10095599:ℝ)/40000000) ((2855377:ℝ)/10000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((217969973:ℝ)/80000000) ((66634463:ℝ)/19531250) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((17600090063:ℝ)/2560000000) ((13999985212031:ℝ)/1000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((117:ℝ)/100) ((47:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((78531:ℝ)/100000) ((809517:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((77597:ℝ)/50000) ((30136:ℝ)/15625) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-5950763:ℝ)/1000000) ((-118219:ℝ)/40000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((117:ℝ)/100) ((47:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((13689:ℝ)/10000) ((2209:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1601613:ℝ)/1000000) ((103823:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((9188127:ℝ)/10000000) ((38047299:ℝ)/40000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1062225333:ℝ)/500000000) ((8321303:ℝ)/3125000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-617826066949:ℝ)/64000000000) ((-189341087247:ℝ)/40000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox35 (x : ℝ) (hl : (7:ℝ)/20 ≤ x) (hu : x ≤ (9:ℝ)/25) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox35 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (103711:ℚ)/500000 ≤ ((results pq35 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq35 []).getD (qidx 0) zeroBox).hi ≤ (232833:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((103711:ℝ)/500000) ((232833:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (103711:ℝ)/500000 ≤ (((results pq35 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox35 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1590857:ℚ)/1000000 ≤ ((results pq35 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq35 []).getD (qidx 1) zeroBox).hi ≤ (246417:ℚ)/125000 := by decide +kernel
  have hg1 : Holds ((1590857:ℝ)/1000000) ((246417:ℝ)/125000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1590857:ℝ)/1000000 ≤ (((results pq35 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox35 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (126523:ℚ)/50000 ≤ ((results pq35 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq35 []).getD (qidx 2) zeroBox).hi ≤ (5401217:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((126523:ℝ)/50000) ((5401217:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (126523:ℝ)/50000 ≤ (((results pq35 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((33:ℝ)/25) ((53:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((33:ℝ)/25) ((53:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((1089:ℝ)/625) ((2809:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((35937:ℝ)/15625) ((148877:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((103711:ℝ)/500000) ((232833:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((52498281:ℝ)/25000000) ((13060101:ℝ)/5000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((137783547:ℝ)/31250000) ((15172018553:ℝ)/1600000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((47:ℝ)/40) ((59:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((767167:ℝ)/1000000) ((396289:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1590857:ℝ)/1000000) ((246417:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-5401217:ℝ)/1000000) ((-126523:ℝ)/50000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((47:ℝ)/40) ((59:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((2209:ℝ)/1600) ((3481:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((103823:ℝ)/64000) ((205379:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((767167:ℝ)/1000000) ((396289:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((74770279:ℝ)/40000000) ((14538603:ℝ)/6250000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-18801636377:ℝ)/2500000000) ((-279489307:ℝ)/80000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((33:ℝ)/25) ((53:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((33:ℝ)/25) ((53:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((1089:ℝ)/625) ((2809:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((35937:ℝ)/15625) ((148877:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((3422463:ℝ)/12500000) ((12340149:ℝ)/40000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1732443273:ℝ)/625000000) ((692185353:ℝ)/200000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((4546857051:ℝ)/781250000) ((804116983309:ℝ)/64000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((47:ℝ)/40) ((59:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((767167:ℝ)/1000000) ((396289:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1590857:ℝ)/1000000) ((246417:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-5401217:ℝ)/1000000) ((-126523:ℝ)/50000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((47:ℝ)/40) ((59:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((2209:ℝ)/1600) ((3481:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((103823:ℝ)/64000) ((205379:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((36056849:ℝ)/40000000) ((23381051:ℝ)/25000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3514203113:ℝ)/1600000000) ((857777577:ℝ)/312500000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-1109296546243:ℝ)/125000000000) ((-13135997429:ℝ)/3200000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox36 (x : ℝ) (hl : (9:ℝ)/25 ≤ x) (hu : x ≤ (37:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox36 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (224759:ℚ)/1000000 ≤ ((results pq36 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq36 []).getD (qidx 0) zeroBox).hi ≤ (125677:ℚ)/500000 := by decide +kernel
  have hg0 : Holds ((224759:ℝ)/1000000) ((125677:ℝ)/500000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (224759:ℝ)/1000000 ≤ (((results pq36 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox36 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (162547:ℚ)/100000 ≤ ((results pq36 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq36 []).getD (qidx 1) zeroBox).hi ≤ (1004579:ℚ)/500000 := by decide +kernel
  have hg1 : Holds ((162547:ℝ)/100000) ((1004579:ℝ)/500000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (162547:ℝ)/100000 ≤ (((results pq36 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox36 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (533649:ℚ)/250000 ≤ ((results pq36 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq36 []).getD (qidx 2) zeroBox).hi ≤ (2443297:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((533649:ℝ)/250000) ((2443297:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (533649:ℝ)/250000 ≤ (((results pq36 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((263:ℝ)/200) ((33:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((263:ℝ)/200) ((33:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((69169:ℝ)/40000) ((1089:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((18191447:ℝ)/8000000) ((35937:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((224759:ℝ)/1000000) ((125677:ℝ)/500000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((42749861:ℝ)/20000000) ((33151107:ℝ)/12500000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((36911967681:ℝ)/10000000000) ((2660750433:ℝ)/312500000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((59:ℝ)/50) ((237:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((374323:ℝ)/500000) ((775241:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((162547:ℝ)/100000) ((1004579:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2443297:ℝ)/500000) ((-533649:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((59:ℝ)/50) ((237:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((3481:ℝ)/2500) ((56169:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((205379:ℝ)/125000) ((13312053:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((374323:ℝ)/500000) ((775241:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((9590273:ℝ)/5000000) ((238085223:ℝ)/100000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-137237549193:ℝ)/20000000000) ((-1857632169:ℝ)/625000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((263:ℝ)/200) ((33:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((263:ℝ)/200) ((33:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((69169:ℝ)/40000) ((1089:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((18191447:ℝ)/8000000) ((35937:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((59111617:ℝ)/200000000) ((4147341:ℝ)/12500000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((11243213443:ℝ)/4000000000) ((1093986531:ℝ)/312500000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((9707847500103:ℝ)/2000000000000) ((87804764289:ℝ)/7812500000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((59:ℝ)/50) ((237:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((374323:ℝ)/500000) ((775241:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((162547:ℝ)/100000) ((1004579:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2443297:ℝ)/500000) ((-533649:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((59:ℝ)/50) ((237:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((3481:ℝ)/2500) ((56169:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((205379:ℝ)/125000) ((13312053:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((22085057:ℝ)/25000000) ((183732117:ℝ)/200000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((565826107:ℝ)/250000000) ((56426197851:ℝ)/20000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-32525299158741:ℝ)/4000000000000) ((-109600297971:ℝ)/31250000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox37 (x : ℝ) (hl : (37:ℝ)/100 ≤ x) (hu : x ≤ (19:ℝ)/50) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox37 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (242453:ℚ)/1000000 ≤ ((results pq37 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq37 []).getD (qidx 0) zeroBox).hi ≤ (270207:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((242453:ℝ)/1000000) ((270207:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (242453:ℝ)/1000000 ≤ (((results pq37 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox37 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1656057:ℚ)/1000000 ≤ ((results pq37 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq37 []).getD (qidx 1) zeroBox).hi ≤ (51063:ℚ)/25000 := by decide +kernel
  have hg1 : Holds ((1656057:ℝ)/1000000) ((51063:ℝ)/25000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1656057:ℝ)/1000000 ≤ (((results pq37 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox37 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (1768957:ℚ)/1000000 ≤ ((results pq37 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq37 []).getD (qidx 2) zeroBox).hi ≤ (440823:ℚ)/100000 := by decide +kernel
  have hg2 : Holds ((1768957:ℝ)/1000000) ((440823:ℝ)/100000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (1768957:ℝ)/1000000 ≤ (((results pq37 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((131:ℝ)/100) ((263:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((131:ℝ)/100) ((263:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((17161:ℝ)/10000) ((69169:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2248091:ℝ)/1000000) ((18191447:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((242453:ℝ)/1000000) ((270207:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((216943467:ℝ)/100000000) ((13429569:ℝ)/5000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((30357071077:ℝ)/10000000000) ((30491286087:ℝ)/4000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((237:ℝ)/200) ((119:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((729793:ℝ)/1000000) ((757547:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1656057:ℝ)/1000000) ((51063:ℝ)/25000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-440823:ℝ)/100000) ((-1768957:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((237:ℝ)/200) ((119:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((56169:ℝ)/40000) ((14161:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((13312053:ℝ)/8000000) ((1685159:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((729793:ℝ)/1000000) ((757547:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((392485509:ℝ)/200000000) ((6076497:ℝ)/2500000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-6242494503:ℝ)/1000000000) ((-99360545733:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((131:ℝ)/100) ((263:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((131:ℝ)/100) ((263:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((17161:ℝ)/10000) ((69169:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2248091:ℝ)/1000000) ((18191447:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((31761343:ℝ)/100000000) ((71064441:ℝ)/200000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((28419594177:ℝ)/10000000000) ((3531976647:ℝ)/1000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((3976776311087:ℝ)/1000000000000) ((8019208240881:ℝ)/800000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((237:ℝ)/200) ((119:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((729793:ℝ)/1000000) ((757547:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1656057:ℝ)/1000000) ((51063:ℝ)/25000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-440823:ℝ)/100000) ((-1768957:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((237:ℝ)/200) ((119:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((56169:ℝ)/40000) ((14161:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((13312053:ℝ)/8000000) ((1685159:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((172960941:ℝ)/200000000) ((90148093:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((93019065633:ℝ)/40000000000) ((723103143:ℝ)/250000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-742856845857:ℝ)/100000000000) ((-23548449338721:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox38 (x : ℝ) (hl : (19:ℝ)/50 ≤ x) (hu : x ≤ (39:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox38 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (130231:ℚ)/500000 ≤ ((results pq38 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq38 []).getD (qidx 0) zeroBox).hi ≤ (36169:ℚ)/125000 := by decide +kernel
  have hg0 : Holds ((130231:ℝ)/500000) ((36169:ℝ)/125000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (130231:ℝ)/500000 ≤ (((results pq38 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox38 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1682909:ℚ)/1000000 ≤ ((results pq38 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq38 []).getD (qidx 1) zeroBox).hi ≤ (1035887:ℚ)/500000 := by decide +kernel
  have hg1 : Holds ((1682909:ℝ)/1000000) ((1035887:ℝ)/500000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1682909:ℝ)/1000000 ≤ (((results pq38 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox38 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (286727:ℚ)/200000 ≤ ((results pq38 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq38 []).getD (qidx 2) zeroBox).hi ≤ (1983201:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((286727:ℝ)/200000) ((1983201:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (286727:ℝ)/200000 ≤ (((results pq38 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((261:ℝ)/200) ((131:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((261:ℝ)/200) ((131:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((68121:ℝ)/40000) ((17161:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((17779581:ℝ)/8000000) ((2248091:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((130231:ℝ)/500000) ((36169:ℝ)/125000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((439239249:ℝ)/200000000) ((135701197:ℝ)/50000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((19532129967:ℝ)/8000000000) ((34033712361:ℝ)/5000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((119:ℝ)/100) ((239:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((88831:ℝ)/125000) ((369769:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1682909:ℝ)/1000000) ((1035887:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1983201:ℝ)/500000) ((-286727:ℝ)/200000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((119:ℝ)/100) ((239:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((14161:ℝ)/10000) ((57121:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1685159:ℝ)/1000000) ((13651919:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((88831:ℝ)/125000) ((369769:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((200266171:ℝ)/100000000) ((247576993:ℝ)/100000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-113282424321:ℝ)/20000000000) ((-4060341047:ℝ)/2000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((261:ℝ)/200) ((131:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((261:ℝ)/200) ((131:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((68121:ℝ)/40000) ((17161:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((17779581:ℝ)/8000000) ((2248091:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((33990291:ℝ)/100000000) ((4738139:ℝ)/12500000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((114641443989:ℝ)/40000000000) ((17776856807:ℝ)/5000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((5097885921387:ℝ)/1600000000000) ((4458416319291:ℝ)/500000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((119:ℝ)/100) ((239:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((88831:ℝ)/125000) ((369769:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1682909:ℝ)/1000000) ((1035887:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1983201:ℝ)/500000) ((-286727:ℝ)/200000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((119:ℝ)/100) ((239:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((14161:ℝ)/10000) ((57121:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1685159:ℝ)/1000000) ((13651919:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((10570889:ℝ)/12500000) ((88374791:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((23831674349:ℝ)/10000000000) ((59170901327:ℝ)/20000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-27074499412719:ℝ)/4000000000000) ((-483180584593:ℝ)/200000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox39 (x : ℝ) (hl : (39:ℝ)/100 ≤ x) (hu : x ≤ (2:ℝ)/5) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox39 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (69687:ℚ)/250000 ≤ ((results pq39 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq39 []).getD (qidx 0) zeroBox).hi ≤ (308749:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((69687:ℝ)/250000) ((308749:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (69687:ℝ)/250000 ≤ (((results pq39 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox39 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1706313:ℚ)/1000000 ≤ ((results pq39 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq39 []).getD (qidx 1) zeroBox).hi ≤ (2097271:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((1706313:ℝ)/1000000) ((2097271:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1706313:ℝ)/1000000 ≤ (((results pq39 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox39 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (563959:ℚ)/500000 ≤ ((results pq39 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq39 []).getD (qidx 2) zeroBox).hi ≤ (1780253:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((563959:ℝ)/500000) ((1780253:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (563959:ℝ)/500000 ≤ (((results pq39 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((13:ℝ)/10) ((261:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((13:ℝ)/10) ((261:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((169:ℝ)/100) ((68121:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2197:ℝ)/1000) ((17779581:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((69687:ℝ)/250000) ((308749:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((22182069:ℝ)/10000000) ((547387731:ℝ)/200000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((95309071:ℝ)/50000000) ((121272614613:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((239:ℝ)/200) ((6:ℝ)/5) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((691251:ℝ)/1000000) ((180313:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1706313:ℝ)/1000000) ((2097271:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1780253:ℝ)/500000) ((-563959:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((239:ℝ)/200) ((6:ℝ)/5) (t^1) := by simpa using ht
      have ht2 : Holds ((57121:ℝ)/40000) ((36:ℝ)/25) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((13651919:ℝ)/8000000) ((216:ℝ)/125) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((691251:ℝ)/1000000) ((180313:ℝ)/250000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((407808807:ℝ)/200000000) ((6291813:ℝ)/2500000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-16022277:ℝ)/3125000) ((-32213902039:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((13:ℝ)/10) ((261:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((13:ℝ)/10) ((261:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((169:ℝ)/100) ((68121:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2197:ℝ)/1000) ((17779581:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((905931:ℝ)/2500000) ((80583489:ℝ)/200000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((288366897:ℝ)/100000000) ((142868197791:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((1239017923:ℝ)/500000000) ((31652152413993:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((239:ℝ)/200) ((6:ℝ)/5) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((691251:ℝ)/1000000) ((180313:ℝ)/250000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1706313:ℝ)/1000000) ((2097271:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1780253:ℝ)/500000) ((-563959:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((239:ℝ)/200) ((6:ℝ)/5) (t^1) := by simpa using ht
      have ht2 : Holds ((57121:ℝ)/40000) ((36:ℝ)/25) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((13651919:ℝ)/8000000) ((216:ℝ)/125) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((165208989:ℝ)/200000000) ((540939:ℝ)/625000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((97466304873:ℝ)/40000000000) ((18875439:ℝ)/6250000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-48066831:ℝ)/7812500) ((-7699122587321:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox40 (x : ℝ) (hl : (2:ℝ)/5 ≤ x) (hu : x ≤ (41:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox40 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (148639:ℚ)/500000 ≤ ((results pq40 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq40 []).getD (qidx 0) zeroBox).hi ≤ (328363:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((148639:ℝ)/500000) ((328363:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (148639:ℝ)/500000 ≤ (((results pq40 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox40 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1726547:ℚ)/1000000 ≤ ((results pq40 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq40 []).getD (qidx 1) zeroBox).hi ≤ (2119349:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((1726547:ℝ)/1000000) ((2119349:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1726547:ℝ)/1000000 ≤ (((results pq40 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox40 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (850441:ℚ)/1000000 ≤ ((results pq40 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq40 []).getD (qidx 2) zeroBox).hi ≤ (797303:ℚ)/250000 := by decide +kernel
  have hg2 : Holds ((850441:ℝ)/1000000) ((797303:ℝ)/250000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (850441:ℝ)/1000000 ≤ (((results pq40 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((259:ℝ)/200) ((13:ℝ)/10) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((259:ℝ)/200) ((13:ℝ)/10) (t^1) := by simpa using ht
      have ht2 : Holds ((67081:ℝ)/40000) ((169:ℝ)/100) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((17373979:ℝ)/8000000) ((2197:ℝ)/1000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((148639:ℝ)/500000) ((328363:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((447175673:ℝ)/200000000) ((27551537:ℝ)/10000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((57048432721:ℝ)/40000000000) ((134744207:ℝ)/25000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((6:ℝ)/5) ((241:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((671637:ℝ)/1000000) ((351361:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1726547:ℝ)/1000000) ((2119349:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-797303:ℝ)/250000) ((-850441:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((6:ℝ)/5) ((241:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((36:ℝ)/25) ((58081:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((216:ℝ)/125) ((13997521:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((671637:ℝ)/1000000) ((351361:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((5179641:ℝ)/2500000) ((510763109:ℝ)/200000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-46308155543:ℝ)/10000000000) ((-7653969:ℝ)/6250000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((259:ℝ)/200) ((13:ℝ)/10) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((259:ℝ)/200) ((13:ℝ)/10) (t^1) := by simpa using ht
      have ht2 : Holds ((67081:ℝ)/40000) ((169:ℝ)/100) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((17373979:ℝ)/8000000) ((2197:ℝ)/1000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((38497501:ℝ)/100000000) ((4268719:ℝ)/10000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((115818499307:ℝ)/40000000000) ((358169981:ℝ)/100000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((14775544074739:ℝ)/8000000000000) ((1751674691:ℝ)/250000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((6:ℝ)/5) ((241:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((671637:ℝ)/1000000) ((351361:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1726547:ℝ)/1000000) ((2119349:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-797303:ℝ)/250000) ((-850441:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((6:ℝ)/5) ((241:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((36:ℝ)/25) ((58081:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((216:ℝ)/125) ((13997521:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((2014911:ℝ)/2500000) ((84678001:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((15538923:ℝ)/6250000) ((123093909269:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-11160265485863:ℝ)/2000000000000) ((-22961907:ℝ)/15625000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox41 (x : ℝ) (hl : (41:ℝ)/100 ≤ x) (hu : x ≤ (21:ℝ)/50) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox41 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (316019:ℚ)/1000000 ≤ ((results pq41 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq41 []).getD (qidx 0) zeroBox).hi ≤ (348163:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((316019:ℝ)/1000000) ((348163:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (316019:ℝ)/1000000 ≤ (((results pq41 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox41 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (871939:ℚ)/500000 ≤ ((results pq41 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq41 []).getD (qidx 1) zeroBox).hi ≤ (267291:ℚ)/125000 := by decide +kernel
  have hg1 : Holds ((871939:ℝ)/500000) ((267291:ℝ)/125000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (871939:ℝ)/500000 ≤ (((results pq41 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox41 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (599327:ℚ)/1000000 ≤ ((results pq41 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq41 []).getD (qidx 2) zeroBox).hi ≤ (285061:ℚ)/100000 := by decide +kernel
  have hg2 : Holds ((599327:ℝ)/1000000) ((285061:ℝ)/100000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (599327:ℝ)/1000000 ≤ (((results pq41 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((129:ℝ)/100) ((259:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((129:ℝ)/100) ((259:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((16641:ℝ)/10000) ((67081:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2146689:ℝ)/1000000) ((17373979:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((316019:ℝ)/1000000) ((348163:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((112480131:ℝ)/50000000) ((69228369:ℝ)/25000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((9973400607:ℝ)/10000000000) ((19122176941:ℝ)/4000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((241:ℝ)/200) ((121:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((651837:ℝ)/1000000) ((683981:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((871939:ℝ)/500000) ((267291:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-285061:ℝ)/100000) ((-599327:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((241:ℝ)/200) ((121:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((58081:ℝ)/40000) ((14641:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((13997521:ℝ)/8000000) ((1771561:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((651837:ℝ)/1000000) ((683981:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((210137299:ℝ)/100000000) ((32342211:ℝ)/12500000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-4173578101:ℝ)/1000000000) ((-34809511487:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((129:ℝ)/100) ((259:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((129:ℝ)/100) ((259:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((16641:ℝ)/10000) ((67081:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2146689:ℝ)/1000000) ((17373979:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((40766451:ℝ)/100000000) ((90174217:ℝ)/200000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((14509936899:ℝ)/5000000000) ((17930147571:ℝ)/5000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((1286568678303:ℝ)/1000000000000) ((4952643827719:ℝ)/800000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((241:ℝ)/200) ((121:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((651837:ℝ)/1000000) ((683981:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((871939:ℝ)/500000) ((267291:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-285061:ℝ)/100000) ((-599327:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((241:ℝ)/200) ((121:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((58081:ℝ)/40000) ((14641:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((13997521:ℝ)/8000000) ((1771561:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((157092717:ℝ)/200000000) ((82761701:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((50643089059:ℝ)/20000000000) ((3913407531:ℝ)/1250000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-505002950221:ℝ)/100000000000) ((-8389092268367:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox42 (x : ℝ) (hl : (21:ℝ)/50 ≤ x) (hu : x ≤ (43:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox42 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (10467:ℚ)/31250 ≤ ((results pq42 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq42 []).getD (qidx 0) zeroBox).hi ≤ (368119:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((10467:ℝ)/31250) ((368119:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (10467:ℝ)/31250 ≤ (((results pq42 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox42 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (219819:ℚ)/125000 ≤ ((results pq42 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq42 []).getD (qidx 1) zeroBox).hi ≤ (2154507:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((219819:ℝ)/125000) ((2154507:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (219819:ℝ)/125000 ≤ (((results pq42 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox42 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (186149:ℚ)/500000 ≤ ((results pq42 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq42 []).getD (qidx 2) zeroBox).hi ≤ (1271163:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((186149:ℝ)/500000) ((1271163:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (186149:ℝ)/500000 ≤ (((results pq42 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((257:ℝ)/200) ((129:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((257:ℝ)/200) ((129:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((66049:ℝ)/40000) ((16641:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((16974593:ℝ)/8000000) ((2146689:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((10467:ℝ)/31250) ((368119:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((56493483:ℝ)/25000000) ((277931403:ℝ)/100000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((12294955301:ℝ)/20000000000) ((21153423483:ℝ)/5000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((121:ℝ)/100) ((243:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((631881:ℝ)/1000000) ((20783:ℝ)/31250) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((219819:ℝ)/125000) ((2154507:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1271163:ℝ)/500000) ((-186149:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((121:ℝ)/100) ((243:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((14641:ℝ)/10000) ((59049:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1771561:ℝ)/1000000) ((14348907:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((631881:ℝ)/1000000) ((20783:ℝ)/31250) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((26598099:ℝ)/12500000) ((523545201:ℝ)/200000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-75060903987:ℝ)/20000000000) ((-2725407509:ℝ)/5000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((257:ℝ)/200) ((129:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((257:ℝ)/200) ((129:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((66049:ℝ)/40000) ((16641:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((16974593:ℝ)/8000000) ((2146689:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((2690019:ℝ)/6250000) ((47487351:ℝ)/100000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((14518825131:ℝ)/5000000000) ((35853150987:ℝ)/10000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((3159803512357:ℝ)/4000000000000) ((2728791629307:ℝ)/500000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((121:ℝ)/100) ((243:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((631881:ℝ)/1000000) ((20783:ℝ)/31250) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((219819:ℝ)/125000) ((2154507:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-1271163:ℝ)/500000) ((-186149:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((121:ℝ)/100) ((243:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((14641:ℝ)/10000) ((59049:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1771561:ℝ)/1000000) ((14348907:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((76457601:ℝ)/100000000) ((5050269:ℝ)/6250000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3218369979:ℝ)/1250000000) ((127221483843:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-18239799668841:ℝ)/4000000000000) ((-329774308589:ℝ)/500000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox43 (x : ℝ) (hl : (43:ℝ)/100 ≤ x) (hu : x ≤ (11:ℝ)/25) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox43 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (14161:ℚ)/40000 ≤ ((results pq43 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq43 []).getD (qidx 0) zeroBox).hi ≤ (97051:ℚ)/250000 := by decide +kernel
  have hg0 : Holds ((14161:ℝ)/40000) ((97051:ℝ)/250000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (14161:ℝ)/40000 ≤ (((results pq43 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox43 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (221349:ℚ)/125000 ≤ ((results pq43 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq43 []).getD (qidx 1) zeroBox).hi ≤ (2168157:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((221349:ℝ)/125000) ((2168157:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (221349:ℝ)/125000 ≤ (((results pq43 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox43 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (166777:ℚ)/1000000 ≤ ((results pq43 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq43 []).getD (qidx 2) zeroBox).hi ≤ (2261629:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((166777:ℝ)/1000000) ((2261629:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (166777:ℝ)/1000000 ≤ (((results pq43 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((32:ℝ)/25) ((257:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((32:ℝ)/25) ((257:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((1024:ℝ)/625) ((66049:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((32768:ℝ)/15625) ((16974593:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((14161:ℝ)/40000) ((97051:ℝ)/250000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((885396:ℝ)/390625) ((557216349:ℝ)/200000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((2668432:ℝ)/9765625) ((149378333821:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((243:ℝ)/200) ((61:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((152949:ℝ)/250000) ((25839:ℝ)/40000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((221349:ℝ)/125000) ((2168157:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2261629:ℝ)/1000000) ((-166777:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((243:ℝ)/200) ((61:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((59049:ℝ)/40000) ((3721:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((14348907:ℝ)/8000000) ((226981:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((152949:ℝ)/250000) ((25839:ℝ)/40000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((53787807:ℝ)/25000000) ((132257577:ℝ)/50000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-8415521509:ℝ)/2500000000) ((-9848015073:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((32:ℝ)/25) ((257:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((32:ℝ)/25) ((257:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((1024:ℝ)/625) ((66049:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((32768:ℝ)/15625) ((16974593:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((14161:ℝ)/31250) ((24942107:ℝ)/50000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((28332672:ℝ)/9765625) ((143204601693:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((85389824:ℝ)/244140625) ((38390231791997:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((243:ℝ)/200) ((61:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((152949:ℝ)/250000) ((25839:ℝ)/40000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((221349:ℝ)/125000) ((2168157:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2261629:ℝ)/1000000) ((-166777:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((243:ℝ)/200) ((61:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((59049:ℝ)/40000) ((3721:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((14348907:ℝ)/8000000) ((226981:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((37166607:ℝ)/50000000) ((1576179:ℝ)/2000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((13070437101:ℝ)/5000000000) ((8067712197:ℝ)/2500000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-513346812049:ℝ)/125000000000) ((-2393067662739:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox44 (x : ℝ) (hl : (11:ℝ)/25 ≤ x) (hu : x ≤ (9:ℝ)/20) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox44 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (186619:ℚ)/500000 ≤ ((results pq44 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq44 []).getD (qidx 0) zeroBox).hi ≤ (81679:ℚ)/200000 := by decide +kernel
  have hg0 : Holds ((186619:ℝ)/500000) ((81679:ℝ)/200000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (186619:ℝ)/500000 ≤ (((results pq44 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox44 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (890399:ℚ)/500000 ≤ ((results pq44 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq44 []).getD (qidx 1) zeroBox).hi ≤ (6811:ℚ)/3125 := by decide +kernel
  have hg1 : Holds ((890399:ℝ)/500000) ((6811:ℝ)/3125) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (890399:ℝ)/500000 ≤ (((results pq44 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox44 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-10423:ℚ)/500000 ≤ ((results pq44 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq44 []).getD (qidx 2) zeroBox).hi ≤ (2005509:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((-10423:ℝ)/500000) ((2005509:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-10423:ℝ)/500000 ≤ (((results pq44 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((51:ℝ)/40) ((32:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((51:ℝ)/40) ((32:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((2601:ℝ)/1600) ((1024:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((132651:ℝ)/64000) ((32768:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((186619:ℝ)/500000) ((81679:ℝ)/200000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((45410349:ℝ)/20000000) ((217952:ℝ)/78125) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-333536:ℝ)/9765625) ((32088144:ℝ)/9765625) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((61:ℝ)/50) ((49:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((118321:ℝ)/200000) ((313381:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((890399:ℝ)/500000) ((6811:ℝ)/3125) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2005509:ℝ)/1000000) ((10423:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((61:ℝ)/50) ((49:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((3721:ℝ)/2500) ((2401:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((226981:ℝ)/125000) ((117649:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((118321:ℝ)/200000) ((313381:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((54314339:ℝ)/25000000) ((333739:ℝ)/125000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-4815227109:ℝ)/1600000000) ((25025623:ℝ)/800000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((51:ℝ)/40) ((32:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((51:ℝ)/40) ((32:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((2601:ℝ)/1600) ((1024:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((132651:ℝ)/64000) ((32768:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((9517569:ℝ)/20000000) ((81679:ℝ)/156250) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((2315927799:ℝ)/800000000) ((6974464:ℝ)/1953125) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-10673152:ℝ)/244140625) ((1026820608:ℝ)/244140625) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((61:ℝ)/50) ((49:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((118321:ℝ)/200000) ((313381:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((890399:ℝ)/500000) ((6811:ℝ)/3125) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-2005509:ℝ)/1000000) ((10423:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((61:ℝ)/50) ((49:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((3721:ℝ)/2500) ((2401:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((226981:ℝ)/125000) ((117649:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((7217581:ℝ)/10000000) ((15355669:ℝ)/20000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3313174679:ℝ)/1250000000) ((16353211:ℝ)/5000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-235946128341:ℝ)/64000000000) ((1226255527:ℝ)/32000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox45 (x : ℝ) (hl : (9:ℝ)/20 ≤ x) (hu : x ≤ (23:ℝ)/50) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox45 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (392563:ℚ)/1000000 ≤ ((results pq45 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq45 []).getD (qidx 0) zeroBox).hi ≤ (107167:ℚ)/250000 := by decide +kernel
  have hg0 : Holds ((392563:ℝ)/1000000) ((107167:ℝ)/250000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (392563:ℝ)/1000000 ≤ (((results pq45 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox45 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (89437:ℚ)/50000 ≤ ((results pq45 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq45 []).getD (qidx 1) zeroBox).hi ≤ (273601:ℚ)/125000 := by decide +kernel
  have hg1 : Holds ((89437:ℝ)/50000) ((273601:ℝ)/125000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (89437:ℝ)/50000 ≤ (((results pq45 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox45 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-4971:ℚ)/25000 ≤ ((results pq45 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq45 []).getD (qidx 2) zeroBox).hi ≤ (7083:ℚ)/4000 := by decide +kernel
  have hg2 : Holds ((-4971:ℝ)/25000) ((7083:ℝ)/4000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-4971:ℝ)/25000 ≤ (((results pq45 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((127:ℝ)/100) ((51:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((127:ℝ)/100) ((51:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((16129:ℝ)/10000) ((2601:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2048383:ℝ)/1000000) ((132651:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((392563:ℝ)/1000000) ((107167:ℝ)/250000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((11358499:ℝ)/5000000) ((13953651:ℝ)/5000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-12929571:ℝ)/40000000) ((18422883:ℝ)/6400000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((49:ℝ)/40) ((123:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((142833:ℝ)/250000) ((607437:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((89437:ℝ)/50000) ((273601:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-7083:ℝ)/4000) ((4971:ℝ)/25000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((49:ℝ)/40) ((123:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((2401:ℝ)/1600) ((15129:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((117649:ℝ)/64000) ((1860867:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((142833:ℝ)/250000) ((607437:ℝ)/1000000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((4382413:ℝ)/2000000) ((33652923:ℝ)/12500000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-107158707:ℝ)/40000000) ((75206259:ℝ)/250000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((127:ℝ)/100) ((51:ℝ)/40) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((127:ℝ)/100) ((51:ℝ)/40) (t^1) := by simpa using ht
      have ht2 : Holds ((16129:ℝ)/10000) ((2601:ℝ)/1600) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((2048383:ℝ)/1000000) ((132651:ℝ)/64000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((49855501:ℝ)/100000000) ((5465517:ℝ)/10000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1442529373:ℝ)/500000000) ((711636201:ℝ)/200000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-659408121:ℝ)/1600000000) ((939567033:ℝ)/256000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((49:ℝ)/40) ((123:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((142833:ℝ)/250000) ((607437:ℝ)/1000000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((89437:ℝ)/50000) ((273601:ℝ)/125000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-7083:ℝ)/4000) ((4971:ℝ)/25000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((49:ℝ)/40) ((123:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((2401:ℝ)/1600) ((15129:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((117649:ℝ)/64000) ((1860867:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((6998817:ℝ)/10000000) ((74714751:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((214738237:ℝ)/80000000) ((4139309529:ℝ)/1250000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-13180520961:ℝ)/4000000000) ((9250369857:ℝ)/25000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox46 (x : ℝ) (hl : (23:ℝ)/50 ≤ x) (hu : x ≤ (47:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox46 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (205989:ℚ)/500000 ≤ ((results pq46 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq46 []).getD (qidx 0) zeroBox).hi ≤ (112251:ℚ)/250000 := by decide +kernel
  have hg0 : Holds ((205989:ℝ)/500000) ((112251:ℝ)/250000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (205989:ℝ)/500000 ≤ (((results pq46 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox46 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (897381:ℚ)/500000 ≤ ((results pq46 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq46 []).getD (qidx 1) zeroBox).hi ≤ (1098099:ℚ)/500000 := by decide +kernel
  have hg1 : Holds ((897381:ℝ)/500000) ((1098099:ℝ)/500000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (897381:ℝ)/500000 ≤ (((results pq46 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox46 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-90921:ℚ)/250000 ≤ ((results pq46 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq46 []).getD (qidx 2) zeroBox).hi ≤ (778129:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((-90921:ℝ)/250000) ((778129:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-90921:ℝ)/250000 ≤ (((results pq46 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((253:ℝ)/200) ((127:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((253:ℝ)/200) ((127:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((64009:ℝ)/40000) ((16129:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((16194277:ℝ)/8000000) ((2048383:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((205989:ℝ)/500000) ((112251:ℝ)/250000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((227037393:ℝ)/100000000) ((139458573:ℝ)/50000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-1466464809:ℝ)/2500000000) ((12550442641:ℝ)/5000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((123:ℝ)/100) ((247:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((137749:ℝ)/250000) ((294011:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((897381:ℝ)/500000) ((1098099:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-778129:ℝ)/500000) ((90921:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((123:ℝ)/100) ((247:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((15129:ℝ)/10000) ((61009:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1860867:ℝ)/1000000) ((15069223:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((137749:ℝ)/250000) ((294011:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((110377863:ℝ)/50000000) ((271230453:ℝ)/100000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-47472872161:ℝ)/20000000000) ((5546999289:ℝ)/10000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((253:ℝ)/200) ((127:ℝ)/100) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((253:ℝ)/200) ((127:ℝ)/100) (t^1) := by simpa using ht
      have ht2 : Holds ((64009:ℝ)/40000) ((16129:ℝ)/10000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((16194277:ℝ)/8000000) ((2048383:ℝ)/1000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((52115217:ℝ)/100000000) ((14255877:ℝ)/25000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((57440460429:ℝ)/20000000000) ((17711238771:ℝ)/5000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-186241030743:ℝ)/250000000000) ((1593906215407:ℝ)/500000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((123:ℝ)/100) ((247:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((137749:ℝ)/250000) ((294011:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((897381:ℝ)/500000) ((1098099:ℝ)/500000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-778129:ℝ)/500000) ((90921:ℝ)/250000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((123:ℝ)/100) ((247:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((15129:ℝ)/10000) ((61009:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((1860867:ℝ)/1000000) ((15069223:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((16943127:ℝ)/25000000) ((72620717:ℝ)/100000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((13576477149:ℝ)/5000000000) ((66993921891:ℝ)/20000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-11725799423767:ℝ)/4000000000000) ((1370108824383:ℝ)/2000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox47 (x : ℝ) (hl : (47:ℝ)/100 ≤ x) (hu : x ≤ (12:ℝ)/25) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox47 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (215733:ℚ)/500000 ≤ ((results pq47 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq47 []).getD (qidx 0) zeroBox).hi ≤ (58673:ℚ)/125000 := by decide +kernel
  have hg0 : Holds ((215733:ℝ)/500000) ((58673:ℝ)/125000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (215733:ℝ)/500000 ≤ (((results pq47 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox47 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (899487:ℚ)/500000 ≤ ((results pq47 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq47 []).getD (qidx 1) zeroBox).hi ≤ (440367:ℚ)/200000 := by decide +kernel
  have hg1 : Holds ((899487:ℝ)/500000) ((440367:ℝ)/200000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (899487:ℝ)/500000 ≤ (((results pq47 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox47 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-259311:ℚ)/500000 ≤ ((results pq47 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq47 []).getD (qidx 2) zeroBox).hi ≤ (678159:ℚ)/500000 := by decide +kernel
  have hg2 : Holds ((-259311:ℝ)/500000) ((678159:ℝ)/500000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-259311:ℝ)/500000 ≤ (((results pq47 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((63:ℝ)/50) ((253:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((63:ℝ)/50) ((253:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((3969:ℝ)/2500) ((64009:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((250047:ℝ)/125000) ((16194277:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((215733:ℝ)/500000) ((58673:ℝ)/125000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((56667681:ℝ)/25000000) ((111412851:ℝ)/40000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-16598237799:ℝ)/20000000000) ((43408279431:ℝ)/20000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((247:ℝ)/200) ((31:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((66327:ℝ)/125000) ((284267:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((899487:ℝ)/500000) ((440367:ℝ)/200000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-678159:ℝ)/500000) ((259311:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((247:ℝ)/200) ((31:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((61009:ℝ)/40000) ((961:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((15069223:ℝ)/8000000) ((29791:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((66327:ℝ)/125000) ((284267:ℝ)/500000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((222173289:ℝ)/100000000) ((13651377:ℝ)/5000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-651710799:ℝ)/312500000) ((249197871:ℝ)/312500000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((63:ℝ)/50) ((253:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((63:ℝ)/50) ((253:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((3969:ℝ)/2500) ((64009:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((250047:ℝ)/125000) ((16194277:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((13591179:ℝ)/25000000) ((14844269:ℝ)/25000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3570063903:ℝ)/1250000000) ((28187451303:ℝ)/8000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-4199354163147:ℝ)/4000000000000) ((10982294696043:ℝ)/4000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((247:ℝ)/200) ((31:ℝ)/25) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((66327:ℝ)/125000) ((284267:ℝ)/500000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((899487:ℝ)/500000) ((440367:ℝ)/200000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-678159:ℝ)/500000) ((259311:ℝ)/500000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((247:ℝ)/200) ((31:ℝ)/25) (t^1) := by simpa using ht
      have ht2 : Holds ((61009:ℝ)/40000) ((961:ℝ)/625) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((15069223:ℝ)/8000000) ((29791:ℝ)/15625) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((16382769:ℝ)/25000000) ((8812277:ℝ)/12500000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((54876802383:ℝ)/20000000000) ((423192687:ℝ)/125000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-20203034769:ℝ)/7812500000) ((7725134001:ℝ)/7812500000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox48 (x : ℝ) (hl : (12:ℝ)/25 ≤ x) (hu : x ≤ (49:ℝ)/100) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox48 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (45101:ℚ)/100000 ≤ ((results pq48 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq48 []).getD (qidx 0) zeroBox).hi ≤ (489789:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((45101:ℝ)/100000) ((489789:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (45101:ℝ)/100000 ≤ (((results pq48 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox48 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (1801461:ℚ)/1000000 ≤ ((results pq48 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq48 []).getD (qidx 1) zeroBox).hi ≤ (2205827:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((1801461:ℝ)/1000000) ((2205827:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (1801461:ℝ)/1000000 ≤ (((results pq48 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox48 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-666939:ℚ)/1000000 ≤ ((results pq48 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq48 []).getD (qidx 2) zeroBox).hi ≤ (233287:ℚ)/200000 := by decide +kernel
  have hg2 : Holds ((-666939:ℝ)/1000000) ((233287:ℝ)/200000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-666939:ℝ)/1000000 ≤ (((results pq48 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((251:ℝ)/200) ((63:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((251:ℝ)/200) ((63:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((63001:ℝ)/40000) ((3969:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((15813251:ℝ)/8000000) ((250047:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((45101:ℝ)/100000) ((489789:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((452166711:ℝ)/200000000) ((138967101:ℝ)/50000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-2647080891:ℝ)/2500000000) ((925916103:ℝ)/500000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((31:ℝ)/25) ((249:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((510211:ℝ)/1000000) ((54899:ℝ)/100000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1801461:ℝ)/1000000) ((2205827:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-233287:ℝ)/200000) ((666939:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((31:ℝ)/25) ((249:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((961:ℝ)/625) ((62001:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((29791:ℝ)/15625) ((15438249:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((510211:ℝ)/1000000) ((54899:ℝ)/100000) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((55845291:ℝ)/25000000) ((549250923:ℝ)/200000000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-14464027287:ℝ)/8000000000) ((41350884939:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((251:ℝ)/200) ((63:ℝ)/50) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((251:ℝ)/200) ((63:ℝ)/50) (t^1) := by simpa using ht
      have ht2 : Holds ((63001:ℝ)/40000) ((3969:ℝ)/2500) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((15813251:ℝ)/8000000) ((250047:ℝ)/125000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((11320351:ℝ)/20000000) ((30856707:ℝ)/50000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((113493844461:ℝ)/40000000000) ((8754927363:ℝ)/2500000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-166766096133:ℝ)/125000000000) ((58332714489:ℝ)/25000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((31:ℝ)/25) ((249:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((510211:ℝ)/1000000) ((54899:ℝ)/100000) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((1801461:ℝ)/1000000) ((2205827:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-233287:ℝ)/200000) ((666939:ℝ)/1000000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((31:ℝ)/25) ((249:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((961:ℝ)/625) ((62001:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((29791:ℝ)/15625) ((15438249:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((15816541:ℝ)/25000000) ((13669851:ℝ)/20000000) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((1731204021:ℝ)/625000000) ((136763479827:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-3601542794463:ℝ)/1600000000000) ((10296370349811:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
theorem curveBox49 (x : ℝ) (hl : (49:ℝ)/100 ≤ x) (hu : x ≤ (1:ℝ)/2) (j : ℕ) (hj : j=2 ∨ j=3) :
    |curvaturePoly j x|≤520 ∧ |curvaturePoly j (1-x)|≤520 := by
  have hq0 := rawBox49 x (by linarith only [hl]) (by linarith only [hu]) 0 (by decide)
  have hlo0 : (7353:ℚ)/15625 ≤ ((results pq49 []).getD (qidx 0) zeroBox).lo := by decide +kernel
  have hhi0 : ((results pq49 []).getD (qidx 0) zeroBox).hi ≤ (510203:ℚ)/1000000 := by decide +kernel
  have hg0 : Holds ((7353:ℝ)/15625) ((510203:ℝ)/1000000) (D 0 Real.smoothTransition x) := by
    rw [left_qForm_eq 0 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo0; push_cast at h; exact h : (7353:ℝ)/15625 ≤ (((results pq49 []).getD (qidx 0) zeroBox).lo:ℝ)).trans hq0.1, hq0.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi0; push_cast at h; exact h)⟩
  have hq1 := rawBox49 x (by linarith only [hl]) (by linarith only [hu]) 1 (by decide)
  have hlo1 : (56321:ℚ)/31250 ≤ ((results pq49 []).getD (qidx 1) zeroBox).lo := by decide +kernel
  have hhi1 : ((results pq49 []).getD (qidx 1) zeroBox).hi ≤ (2208247:ℚ)/1000000 := by decide +kernel
  have hg1 : Holds ((56321:ℝ)/31250) ((2208247:ℝ)/1000000) (D 1 Real.smoothTransition x) := by
    rw [left_qForm_eq 1 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo1; push_cast at h; exact h : (56321:ℝ)/31250 ≤ (((results pq49 []).getD (qidx 1) zeroBox).lo:ℝ)).trans hq1.1, hq1.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi1; push_cast at h; exact h)⟩
  have hq2 := rawBox49 x (by linarith only [hl]) (by linarith only [hu]) 2 (by decide)
  have hlo2 : (-162389:ℚ)/200000 ≤ ((results pq49 []).getD (qidx 2) zeroBox).lo := by decide +kernel
  have hhi2 : ((results pq49 []).getD (qidx 2) zeroBox).hi ≤ (982899:ℚ)/1000000 := by decide +kernel
  have hg2 : Holds ((-162389:ℝ)/200000) ((982899:ℝ)/1000000) (D 2 Real.smoothTransition x) := by
    rw [left_qForm_eq 2 (by decide) x (by linarith only [hl]) (by linarith only [hu])]
    exact ⟨(by have h := (Rat.cast_le (K:=ℝ)).mpr hlo2; push_cast at h; exact h : (-162389:ℝ)/200000 ≤ (((results pq49 []).getD (qidx 2) zeroBox).lo:ℝ)).trans hq2.1, hq2.2.trans (by have h := (Rat.cast_le (K:=ℝ)).mpr hhi2; push_cast at h; exact h)⟩
  rcases hj with rfl|rfl
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((5:ℝ)/4) ((251:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((5:ℝ)/4) ((251:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((25:ℝ)/16) ((63001:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((125:ℝ)/64) ((15813251:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((7353:ℝ)/15625) ((510203:ℝ)/1000000) (t^0*D 0 Real.smoothTransition x) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((56321:ℝ)/25000) ((554269997:ℝ)/200000000) (t^1*D 1 Real.smoothTransition x) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-10230669389:ℝ)/8000000000) ((61923619899:ℝ)/40000000000) (t^2*D 2 Real.smoothTransition x) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition x - 32*t^1*D 1 Real.smoothTransition x+16*t^2*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((249:ℝ)/200) ((5:ℝ)/4) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((489797:ℝ)/1000000) ((8272:ℝ)/15625) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((56321:ℝ)/31250) ((2208247:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-982899:ℝ)/1000000) ((162389:ℝ)/200000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((249:ℝ)/200) ((5:ℝ)/4) (t^1) := by simpa using ht
      have ht2 : Holds ((62001:ℝ)/40000) ((25:ℝ)/16) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((15438249:ℝ)/8000000) ((125:ℝ)/64) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((489797:ℝ)/1000000) ((8272:ℝ)/15625) (t^0*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((14023929:ℝ)/6250000) ((2208247:ℝ)/800000) (t^1*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-982899:ℝ)/640000) ((162389:ℝ)/128000) (t^2*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |8*t^0*D 0 Real.smoothTransition (1-x) - 32*t^1*D 1 Real.smoothTransition (1-x)+16*t^2*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
  · constructor
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-x)/2
      have ht : Holds ((5:ℝ)/4) ((251:ℝ)/200) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 := hg0
      have h1 := hg1
      have h2 := hg2
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((5:ℝ)/4) ((251:ℝ)/200) (t^1) := by simpa using ht
      have ht2 : Holds ((25:ℝ)/16) ((63001:ℝ)/40000) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((125:ℝ)/64) ((15813251:ℝ)/8000000) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((7353:ℝ)/12500) ((128060953:ℝ)/200000000) (t^1*D 0 Real.smoothTransition x) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((56321:ℝ)/20000) ((139121769247:ℝ)/40000000000) (t^2*D 1 Real.smoothTransition x) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-2567898016639:ℝ)/1600000000000) ((15542828594649:ℝ)/8000000000000) (t^3*D 2 Real.smoothTransition x) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition x - 48*t^2*D 1 Real.smoothTransition x+16*t^3*D 2 Real.smoothTransition x|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]
    · unfold curvaturePoly
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_sub, Nat.reduceAdd]
      let t : ℝ := (3-(1-x))/2
      have ht : Holds ((249:ℝ)/200) ((5:ℝ)/4) t := by constructor <;> dsimp [t] <;> linarith only [hl,hu]
      have h0 : Holds ((489797:ℝ)/1000000) ((8272:ℝ)/15625) (D 0 Real.smoothTransition (1-x)) := by
        change Holds _ _ (Real.smoothTransition (1-x))
        have hs := transition_sym x
        change Holds _ _ (Real.smoothTransition x) at hg0
        exact ⟨by linarith only [hs,hg0.2],by linarith only [hs,hg0.1]⟩
      have h1 : Holds ((56321:ℝ)/31250) ((2208247:ℝ)/1000000) (D 1 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 0 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact (by norm_num at hg1 ⊢; exact hg1)
      have h2 : Holds ((-982899:ℝ)/1000000) ((162389:ℝ)/200000) (D 2 Real.smoothTransition (1-x)) := by
        rw [transition_reflected 1 (1-x),show 1-(1-x)=x by ring]
        norm_num
        exact ⟨by linarith only [hg2.2],by linarith only [hg2.1]⟩
      have ht0 : Holds 1 1 (t^0) := by simp [Holds]
      have ht1 : Holds ((249:ℝ)/200) ((5:ℝ)/4) (t^1) := by simpa using ht
      have ht2 : Holds ((62001:ℝ)/40000) ((25:ℝ)/16) (t^2) := by
        rw [show t^2=t^1*t by ring]
        exact Interval.mul ht1 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Holds ((15438249:ℝ)/8000000) ((125:ℝ)/64) (t^3) := by
        rw [show t^3=t^2*t by ring]
        exact Interval.mul ht2 ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp0 : Holds ((121959453:ℝ)/200000000) ((2068:ℝ)/3125) (t^1*D 0 Real.smoothTransition (1-x)) :=
        Interval.mul ht1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp1 : Holds ((3491958321:ℝ)/1250000000) ((2208247:ℝ)/640000) (t^2*D 1 Real.smoothTransition (1-x)) :=
        Interval.mul ht2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp2 : Holds ((-982899:ℝ)/512000) ((162389:ℝ)/102400) (t^3*D 2 Real.smoothTransition (1-x)) :=
        Interval.mul ht3 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      change |24*t^1*D 0 Real.smoothTransition (1-x) - 48*t^2*D 1 Real.smoothTransition (1-x)+16*t^3*D 2 Real.smoothTransition (1-x)|≤520
      apply abs_le.mpr
      constructor <;> nlinarith only [hp0.1,hp0.2,hp1.1,hp1.2,hp2.1,hp2.2]

end EHReflect.Resolution.ABudget
