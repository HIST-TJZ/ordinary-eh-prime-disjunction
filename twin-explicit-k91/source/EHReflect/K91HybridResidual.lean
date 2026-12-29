import EHReflect.K91HybridPoint
noncomputable section
namespace EHReflect.Resolution.K91Hybrid
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments

theorem diff_vanish_at {F : ℝ→ℝ} {b x : ℝ} {l : List ℝ}
    (hF : ∀ t≥b,F t=0) (hx : b≤x) (hl : ∀ a∈l,0≤a) :
    diff l F x=0 := by
  induction l generalizing x with
  | nil => exact hF x hx
  | cons a l ih =>
    have ha := hl a (by simp)
    have ht : ∀ u∈l,0≤u := fun u hu=>hl u (by simp [hu])
    rw [diff_cons,ih hx ht,ih (hx.trans (le_add_of_nonneg_right ha)) ht,sub_self]

theorem diff_append_large {F : ℝ→ℝ} {b x : ℝ} {l r : List ℝ}
    (hF : ∀ t≥b,F t=0) (hx : 0≤x) (hl : ∀ a∈l,0≤a) (hr : ∀ a∈r,b≤a)
    (hb : 0≤b) : diff (r++l) F x=diff l F x := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    have ha := hr a (by simp)
    have ht : ∀ u∈r,b≤u := fun u hu=>hr u (by simp [hu])
    have hn : ∀ u∈r++l,0≤u := by
      intro u hu
      rcases List.mem_append.mp hu with h|h
      · exact hb.trans (ht u h)
      · exact hl u h
    simp only [List.cons_append,diff_cons]
    rw [ih ht,diff_vanish_at hF (by linarith only [ha,hx]) hn,sub_zero]

theorem Q_append_large {F : ℝ→ℝ} {b : ℝ} {l r : List ℝ}
    (hF : ∀ t≥b,F t=0) (hl : ∀ a∈l,0≤a) (hr : ∀ a∈r,b≤a)
    (hb : 0≤b) : Q F (l++r)=Q F l := by
  rw [Q_perm List.perm_append_comm]
  exact diff_append_large hF le_rfl hl hr hb

theorem Q_exp_append (lam : ℝ) (l r : List ℝ) :
    Q (ExpP lam) (l++r)=Q (ExpP lam) l*Q (ExpP lam) r := by
  simp [Q_exp]

theorem exp_loss {lam : ℝ} (h : 0≤lam) (l : List ℝ) (hl : ∀ a∈l,0≤a) :
    1-Q (ExpP lam) l ≤ (l.map (fun a=>Real.exp (-lam*a))).sum := by
  induction l with
  | nil => simp [Q_exp]
  | cons a l ih =>
    have ha := hl a (by simp)
    have ht : ∀ u∈l,0≤u := fun u hu=>hl u (by simp [hu])
    obtain ⟨h0,h1,h2⟩ := exp_prod_order h l ht
    have h3 : Q (ExpP lam) l≤1 := h1.trans h2
    have h4 := ih ht
    have he : Q (ExpP lam) (a::l)=(1-Real.exp (-lam*a))*Q (ExpP lam) l := by simp [Q_exp]
    rw [he,List.map_cons,List.sum_cons]
    nlinarith only [h4,mul_nonneg (Real.exp_pos (-lam*a)).le (sub_nonneg.mpr h3)]

theorem Q_H_decomp {F : ℝ→ℝ} {lam b : ℝ} {l r : List ℝ}
    (hlam : 0≤lam) (hb : 0≤b) (hF : ∀ t≥b,F t=0)
    (hl : ∀ a∈l,0≤a) (hr : ∀ a∈r,b≤a) :
    |Q (fun x=>F x-baseG lam x) (l++r)| ≤
      |Q (fun x=>F x-baseG lam x) l|+
        3*Q (ExpP (2*lam)) l*(r.map (fun a=>Real.exp (-lam*a))).sum := by
  have hr0 : ∀ a∈r,0≤a := fun a ha=>hb.trans (hr a ha)
  have hG (v : List ℝ) : Q (baseG lam) v=2*Q (ExpP lam) v-Q (ExpP (2*lam)) v := by
    unfold Q baseG
    rw [diff_sub,diff_mul]
  have hH (v : List ℝ) : Q (fun x=>F x-baseG lam x) v=Q F v-Q (baseG lam) v := by
    unfold Q
    rw [diff_sub]
  let A := Q (ExpP lam) l
  let B := Q (ExpP (2*lam)) l
  let C := Q (ExpP lam) r
  let D := Q (ExpP (2*lam)) r
  let M := (r.map (fun a=>Real.exp (-lam*a))).sum
  obtain ⟨hA,hAB,hB⟩ := exp_prod_order hlam l hl
  obtain ⟨hC,hCD,hD⟩ := exp_prod_order hlam r hr0
  have hC1 : C≤1 := hCD.trans hD
  have hM : 1-C≤M := exp_loss hlam r hr0
  have hM' : 1-D≤M := (by linarith only [hCD] : 1-D≤1-C).trans hM
  have hB0 : 0≤B := hA.trans hAB
  have hg : |2*A*(1-C)-B*(1-D)|≤3*B*M := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hC1)),
      abs_of_nonneg (mul_nonneg hB0 (sub_nonneg.mpr hD))]
    have hAM := mul_le_mul (show 2*A≤2*B by linarith only [hAB]) hM (sub_nonneg.mpr hC1) (by positivity : 0≤2*B)
    have hBM := mul_le_mul_of_nonneg_left hM' hB0
    linarith only [hAM,hBM]
  rw [hH,hH,Q_append_large hF hl hr hb,hG,hG,Q_exp_append,Q_exp_append]
  change |Q F l-(2*(A*C)-B*D)|≤|Q F l-(2*A-B)|+3*B*M
  rw [show Q F l-(2*(A*C)-B*D)=Q F l-(2*A-B)+(2*A*(1-C)-B*(1-D)) by ring]
  exact (abs_add_le _ _).trans (add_le_add_left hg _)

theorem fourth_add_le (x y : ℝ) : (x+y)^4≤8*(x^4+y^4) := by
  have h1 : (x+y)^2≤2*(x^2+y^2) := by nlinarith only [sq_nonneg (x-y)]
  have h2 := pow_le_pow_left₀ (sq_nonneg (x+y)) h1 2
  nlinarith only [h2,sq_nonneg (x^2-y^2)]

theorem Q_H_fourth {F : ℝ→ℝ} {lam b : ℝ} {l r : List ℝ}
    (hlam : 0≤lam) (hb : 0≤b) (hF : ∀ t≥b,F t=0)
    (hl : ∀ a∈l,0≤a) (hr : ∀ a∈r,b≤a) :
    (Q (fun x=>F x-baseG lam x) (l++r))^4 ≤
      8*(Q (fun x=>F x-baseG lam x) l)^4+
        648*(Q (ExpP (2*lam)) l)^4*((r.map (fun a=>Real.exp (-lam*a))).sum)^4 := by
  have h := Q_H_decomp hlam hb hF hl hr
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 4
  have hsum := fourth_add_le |Q (fun x=>F x-baseG lam x) l|
    (3*Q (ExpP (2*lam)) l*(r.map (fun a=>Real.exp (-lam*a))).sum)
  have habs (x : ℝ) : |x|^4=x^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]
  rw [habs] at hh hsum
  exact hh.trans (hsum.trans_eq (by ring))
#print axioms Q_H_decomp
#print axioms Q_H_fourth
end EHReflect.Resolution.K91Hybrid
