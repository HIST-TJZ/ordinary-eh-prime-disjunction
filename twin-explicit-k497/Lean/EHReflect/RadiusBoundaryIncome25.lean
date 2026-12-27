import EHReflect.RadiusBoundaryNorm25
noncomputable section
namespace EHReflect.Resolution.Localize
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Short SizedLimit

variable {X n p : ℕ} {a r : ℝ}
theorem estimate_compact25 (hw : Window X (pre X)) (hz : Sized X 1)
    (ha' : a ≤ r) (hr : 0 < r) (hr' : 5*r ≤ Four.width n)
    (hb : Bills X r n)
    (hl : 2 ≤ Four.width n*Real.log X) (hp : p ∈ points X a) :
    Test.norm X ((boost X a 1 (approximant n)).slot p) ≤ 800/r := by
  simp only [boost,tilted]
  rcases mem_insert.mp hp with rfl|ht
  · rw [if_pos rfl]
    apply (plain_norm_compact25 hw hz hb.smooth hb.limit).trans
    rw [le_div_iff₀ hr]
    linarith only [hr',Four.width_le n]
  obtain ⟨h₀,h₁⟩ := upto_mem.mp ht
  rw [if_neg (prime_large _ _ _ h₀).ne_one,div_one]
  exact shifted_compact25 hw hz (coord_range hw.log_pos h₀).1 (h₁.trans ha') hr hr'
    hb.smooth hb.limit hl

theorem ready_compact25 (hw : Window X (pre X)) (hz : Sized X 1)
    (ha : 0 < a) (ha' : a ≤ r) (hr : 0 < r) (hr' : 5*r ≤ Four.width n)
    (hb : Bills X r n) (hl : 2 ≤ Four.width n*Real.log X) :
    (boost X a 1 (approximant n)).Ready X ((approxPrice n)^2)
      (a+2*(1/2-Four.width n/2)) (3*(800/r)) := by
  have hu := boost_ready (approx_explicit n) hw hz ha
  refine ⟨hu.pts,hu.nn,hu.local_ctrl,hu.lower,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (point_mass hw.log_pos ha)
    (by positivity : 0 ≤ (800:ℝ)/r))
  rw [sum_mul]
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (estimate_compact25 hw hz ha' hr hr' hb hl hp) (mul_nonneg (by positivity) (pulse_nn _ _ _))

theorem markedEstimate_compact25 (hb : BandRoom X r) (hs : Sized X 1)
    (ha : 0<a) (har : a≤r) (hr : 5*r≤Four.width n) (hc : Bills X r n) (hl : 2≤Four.width n*Real.log X)
    (hp : p∈points X a) :
    Marked.factorAt r p * Test.norm X ((boost X a 1 (approximant n)).slot p) ≤ 432 := by
  by_cases he : p=1
  · subst p
    simp only [Marked.factorAt,boost,tilted,if_true,one_mul]
    exact (plain_norm_compact25 hb.window hs hc.smooth hc.limit).trans (by norm_num)
  rw [Marked.factorAt,if_neg he]
  have ht := estimate_compact25 hb.window hs har
    hb.pos hr hc hl hp
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg r)).trans ?_
  have hR : r≤1/80 := by linarith only [hr,Four.width_le n]
  rw [show r^2*(800/r)=800*r by field_simp [hb.pos.ne'];ring]
  linarith only [hR]
theorem markedReady_compact25 (hb : BandRoom X r) (hs : Sized X 1)
    (ha : 0<a) (har : a≤r) (hr : 5*r≤Four.width n) (hc : Bills X r n) (hl : 2≤Four.width n*Real.log X) :
    (Marked.batch X a r (approximant n)).Ready X ((approxPrice n)^2) (a+2*(1/2-Four.width n/2)) (3*432) := by
  let h := approx_explicit n
  have hw := hb.window
  refine ⟨points_subset X a,sq_nonneg _,?_,?_,?_⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := pulse_coords hw.log_pos ha (show p ∈ points X a from hp)
    refine ⟨(approxPrice n)^2,2*(1/2-Four.width n/2),(tilt_info h hw hs hp).1,?_,add_le_add_right h₂ _⟩
    change |Marked.factorAt r p * pulse X a p| * _ ≤ _
    rw [abs_of_nonneg (mul_nonneg (Marked.factor_nn _ _) (pulse_nn _ _ _))]
    apply mul_le_of_le_one_left (sq_nonneg _)
    have hf : Marked.factorAt r p ≤ 1 := by
      unfold Marked.factorAt
      split
      · exact le_rfl
      · exact pow_le_one₀ hb.pos.le hb.small.le
    exact (mul_le_of_le_one_left (pulse_nn _ _ _) hf).trans h₁
  · exact sum_nonneg fun p hp => mul_nonneg
      (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg p))
        (mul_nonneg (Marked.factor_nn _ _) (pulse_nn _ _ _))) (tilt_info h hw hs hp).2.1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (point_mass hw.log_pos ha)
      (by norm_num : (0:ℝ) ≤ 432))
    rw [sum_mul]
    refine sum_le_sum (s:=points X a) ?_
    intro p hp
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (markedEstimate_compact25 hb hs ha har hr hc hl hp)
      (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg p)) (pulse_nn X a p)))
    simp only [Marked.batch]
    ring


variable {o : Mode}
theorem income_compact25 (h : PairRoom o X r) (hC : Guard X (101/50))
    (hr : 5*r ≤ Four.width n) (hb : Bills X r n) (hl : 2 ≤ Four.width n*Real.log X)
    (hp : 2*(1/2-Four.width n/2)+3*r ≤ 1-o.loss-r)
    (i j : ℕ) (s : Bool) :
    r^2*((dy j)^2 * o.count (board X) (pairHalf X r (approximant n) i j s)) ≤ 38800 := by
  let F := approximant n
  let w := 1/2-Four.width n/2
  let J := boost X (bandTop r i) 1 F
  let b := bandFloor X r j
  have h₀ := h.bands.pos
  have h₁ := h.bands.window
  have hz : Sized X 1 := (floor_size h₁).up (floor_size h₁).le le_rfl
  have hf' : PrefixBound (fun _ => 1) 0 1 :=
    ⟨fun _ => zero_le_one,zero_le_one,fun _ _ _ => (abs_one.le)⟩
  have hh := ready_compact25 h₁ hz (bandTop_pos h₀ i) (bandTop_le h₀ i) h₀ hr hb hl
  have hw : ∀ x : Parts, x.length = 0 → inBox x → (1:ℝ) ≠ 0 →
      x.sum+(bandTop r i+2*w)+2*b ≤ 1-o.loss-r := by
    intro x hx _ _
    rw [List.length_eq_zero_iff.mp hx,List.sum_nil]
    unfold b w
    linarith only [hp,bandTop_le h₀ i,h.bands.le j]
  have hu := incomeBound hh h.stage hC (h.bands.size j) hf' hw s
  have he : J.income s (fun _ => 1) b o X 0 =
      o.count (board X) (pairHalf X r (approximant n) i j s) := by
    rw [Batch.income,Mode.charge_empty]
    apply congrArg (o.count (board X))
    funext Y Z
    cases s <;> simp only [pairHalf,Batch.outcome,if_true,Bool.false_eq_true,if_false,one_mul] <;> rfl
  have hz' : probe X 0 (fun _ => 1) = 1 := by simp [probe,words,probeWt,digits]
  rw [← he]
  rw [hz',mul_one,one_mul] at hu
  apply le_trans _ (show r^2*(2*(3*(800/r)*(4*(101/50)/r))+1) ≤ 38800 by
    have ht : r^2 ≤ 1 := pow_le_one₀ h₀.le h.bands.small.le
    rw [mul_add,mul_one,show r^2*(2*(3*(800/r)*(4*(101/50)/r))) =
      2*3*800*4*(101/50) by field_simp;ring]
    linarith only [ht])
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg (dy j))).trans ?_
  rw [mul_add]
  apply add_le_add
  · have hs : 0 ≤ 3*((800:ℝ)/r) := by positivity
    rw [mul_left_comm ((dy j)^2),mul_left_comm ((dy j)^2)]
    exact mul_le_mul h.ratio (mul_le_mul_of_nonneg_left
      (bandFloor_ratio h.bands hC.pos.le j) hs) (by have := (h.bands.size j).pos; positivity)
      (by norm_num)
  · exact (mul_le_mul_of_nonneg_left hb.error (sq_nonneg (dy j))).trans
      (by rw [mul_one]; exact pow_le_one₀ (dy_pos j).le (dy_le j))

def compactUnit25 (r : ℝ) := 2*(3*(432:ℝ)*(4*(101/50)/r))+1

theorem markedIncome_compact25 {o : Mode} (h : PairRoom o X r) (hC : Guard X (101/50))
    (hr : 5*r≤Four.width n) (hc : Bills X r n) (hl : 2≤Four.width n*Real.log X)
    (hp : 2*(1/2-Four.width n/2)+3*r ≤ 1-o.loss-r) (i j : ℕ) (s : Bool) :
    (dy j)^2 * o.count (board X) (Marked.halfBand X r (approximant n) i j s) ≤ compactUnit25 r := by
  let F := approximant n
  let w := 1/2-Four.width n/2
  let J := Marked.batch X (bandTop r i) r F
  let b := bandFloor X r j
  have h₀ := h.bands.pos
  have h₁ := h.bands.window
  have hz : Sized X 1 := (floor_size h₁).up (floor_size h₁).le le_rfl
  have hf' : PrefixBound (fun _ => 1) 0 1 :=
    ⟨fun _ => zero_le_one,zero_le_one,fun _ _ _ => (abs_one.le)⟩
  have hh := markedReady_compact25 h.bands hz (bandTop_pos h₀ i) (bandTop_le h₀ i) hr hc hl
  have hw : ∀ x : Parts, x.length = 0 → inBox x → (1:ℝ) ≠ 0 →
      x.sum+(bandTop r i+2*w)+2*b ≤ 1-o.loss-r := by
    intro x hx _ _
    rw [List.length_eq_zero_iff.mp hx,List.sum_nil]
    unfold b w
    linarith only [hp,bandTop_le h₀ i,h.bands.le j]
  have hu := incomeBound hh h.stage hC (h.bands.size j) hf' hw s
  have he : J.income s (fun _ => 1) b o X 0 =
      o.count (board X) (Marked.halfBand X r F i j s) := by
    rw [Batch.income,Mode.charge_empty]
    apply congrArg (o.count (board X))
    funext Y Z
    cases s <;> simp only [Marked.halfBand,Batch.outcome,if_true,Bool.false_eq_true,if_false,one_mul] <;> rfl
  have hz' : probe X 0 (fun _ => 1) = 1 := by simp [probe,words,probeWt,digits]
  rw [← he]
  rw [hz',mul_one,one_mul] at hu
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg (dy j))).trans ?_
  rw [mul_add,compactUnit25]
  apply add_le_add
  · have hc := hC.pos
    have hs : 0 ≤ 3*(432:ℝ) := by norm_num
    rw [mul_left_comm ((dy j)^2),mul_left_comm ((dy j)^2)]
    exact mul_le_mul h.ratio (mul_le_mul_of_nonneg_left
      (bandFloor_ratio h.bands hc.le j) hs) (by have := (h.bands.size j).pos; positivity)
      (by norm_num)
  · exact (mul_le_mul_of_nonneg_left hc.error (sq_nonneg (dy j))).trans
      (by rw [mul_one]; exact pow_le_one₀ (dy_pos j).le (dy_le j))


#print axioms income_compact25
#print axioms markedIncome_compact25
end EHReflect.Resolution.Localize
