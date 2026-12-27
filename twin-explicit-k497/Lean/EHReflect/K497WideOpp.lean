import EHReflect.K497WideReference
import EHReflect.ABudgetOppSplitLimit
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff
open Path Short Moments Weighted Separate Leibniz Geo
open ABudgetOppSplit
open Alternate (tests tests_nn bridge)
open ABudgetFlip (Data)

theorem focusCont : Continuous focus :=
  (single_cont.comp fst_cont).mul ((Q_cont broadSmooth.continuous).comp snd_cont)

variable {β : Type*} {v : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {ρ P : ℝ}
theorem reflected_limit (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hret : ∀ᶠ i in (v : Filter ℕ), Holds (R i) (Retain ρ))
    (hp : ∀ᶠ i in (v : Filter ℕ), (R i).Pos)
    (h₁ : unitRows v R first) (h₂ : unitRows v R last)
    (ha : OpenRows v R first last P) :
    ∃ a : ℝ, Tendsto (fun i => (R i).eval blend) v (𝓝 a) ∧
      Tendsto (fun i => (R i).eval focus) v (𝓝 a) := by
  obtain ⟨μ,hμ,hv⟩ := ha.limit hp
  haveI : μ.Regular := hμ
  have hs := hv.fixed hp (List.continuous_sum.comp fst_cont) h₁
  have ht := retained_tight hρ hρ' hret hp h₁ h₂
  have limit (g : Pair → ℝ) (hg : Continuous g) :
      Tendsto (fun i => (R i).eval g) v (𝓝 (∫ w, g w ∂μ)) := by
    obtain ⟨C,hC⟩ := (ht g).bounded hg hp hv
    have hl := bounded_real (f:=fun i => (R i).eval g) (u:=v)
      ⟨C,(hp.and hC).mono fun i h => (Row.abs_le h.1 (fun _ _ => le_refl _)).trans h.2⟩
    rw [(ht g).transfer hg hp hv hl]
    exact hl
  have eq : (∫ w, blend w ∂μ) = ∫ w, focus w ∂μ := by
    apply integral_congr_ae
    filter_upwards [hs,hv.closed hp (retains_closed ρ) hret] with w hw hr
    rw [blend,reflectOdd _ hw hr.2.1,focus]
  refine ⟨_,limit _ blendCont,?_⟩
  rw [eq]
  exact limit _ focusCont


variable {D : Board} {z : Label} {m L a s G q : ℕ} {d : ℝ}
theorem point (b : Budget m L s G q) (hcapacity : L+1 ≤ a) (hρ : Down 2 ρ (-L)) (hd : 0 < d)
    (hd' : d ≤ 1/12) (hb : Path.width (2^m) ≤ d) (hz : z ∈ D.table)
    (hs : Real.log 3 / D.L ≤ 1/2) :
    (trim ρ (D.switched d)).w z * focus ((D.switched d).point z) ≤
      64 * ((D.front false).w z * (tests m L s ((D.front false).point z) + highTests m L a s ((D.front false).point z))) := by
  have hf := D.front_pos false z hz
  have hh := add_nonneg (tests_nn m L s ((D.front false).point z)) (highTests_nn m L a s ((D.front false).point z))
  have hu : 0 ≤ 64 * ((D.front false).w z * (tests m L s ((D.front false).point z) + highTests m L a s ((D.front false).point z))) :=
    mul_nonneg (by norm_num) (mul_nonneg hf hh)
  by_cases hw : (trim ρ (D.switched d)).w z = 0
  · rwa [hw,zero_mul]
  let w := (D.switched d).point z
  let y := (D.front false).point z
  have hr : Retain ρ w := trim_retains ρ (D.switched d) z hz hw
  have he : (trim ρ (D.switched d)).w z = (D.switched d).w z := if_pos hr
  have hz' : (D.switched d).w z ≠ 0 := by rwa [← he]
  by_cases hy : (first w).length = 1
  · have hl : first w = D.Y false z := rfl
    have hj : last w = last y := rfl
    have hm : first y = D.B z := rfl
    obtain ⟨h₁,h₂⟩ := bridge hd hd' hz hs hz' (hl ▸ hy)
    have hs' : |(last y).sum-1| ≤ 1 :=
      (Board.Y_near hz true).trans (hs.trans (by norm_num))
    have h₃ := pays b hcapacity hρ y (show ρ ≤ least (last y) from hr.1.trans (reverseFacing w).2.1)
      hs' (show Odd (last y).length from hr.2.2) (by rw [hm];exact hb.trans h₁)
    have h₄ : focus w ≤ (2:ℝ)^(last y).length := by
      have ht : |Q broad (last w)| ≤ (2:ℝ)^(last w).length :=
        broadQ (reverseFacing w).1 (x:=0) le_rfl
      rw [focus,Four.single,rankOne,if_pos hy,mul_one]
      rw [← hj]
      linarith only [(abs_le.mp ht).2,show (0:ℝ) ≤ 2^(last w).length by positivity]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (h₄.trans h₃) (D.switch_pos hd hd' z hz)).trans
      ((mul_le_mul_of_nonneg_right h₂ (mul_nonneg (by norm_num) (add_nonneg (tests_nn m L s y) (highTests_nn m L a s y)))).trans_eq (by unfold y; ring))
  · change _ * focus w ≤ _
    rw [focus,Four.single,rankOne,if_neg hy,mul_zero,zero_mul,mul_zero]
    exact hu

theorem compare (b : Budget m L s G q) (hcapacity : L+1 ≤ a) (hρ : Down 2 ρ (-L)) (hd : 0 < d)
    (hd' : d ≤ 1/12) (hb : Path.width (2^m) ≤ d)
    (hs : Real.log 3 / D.L ≤ 1/2) :
    (trim ρ (D.switched d)).eval (focus) ≤
      64 * (D.front false).eval (fun z => tests m L s z + highTests m L a s z) := by
  rw [Row.eval,Row.eval,mul_sum]
  exact sum_le_sum (s:=D.table) fun z hz => point b hcapacity hρ hd hd' hb hz hs


variable {S : ℕ → ℕ} {c : Parts → ℝ}
theorem upper (b : Budget m L s G q) (hcapacity : L+1 ≤ a) (hlimit : a+6 ≤ 64*m)
    (hpay : 6+20+64*m+8+5*(L+a+4)+5 ≤ 2^s) (h : Data v S m c)
    (hs : Tendsto S v atTop) (hρ : Down 2 ρ (-L)) (hρ' : ρ < 1) (hd : 0 < d)
    (hd' : d ≤ 1/12) (hb : Path.width (2^m) ≤ d)
    (ha : OpenRows v (fun i => trim ρ ((board (S i)).switched d)) first last P)
    (hl : ∀ᶠ i in (v : Filter ℕ),
      5/16 ≤ (trim ρ ((board (S i)).switched d)).eval blend) : False := by
  let E := fun i => board (S i)
  have he : Tendsto (fun i => (E i).X) v atTop := hs
  have h₁ := Board.switch_basic he false hd hd'
  have h₂ := Board.switch_basic he true hd hd'
  obtain ⟨x,hx,hy⟩ := reflected_limit hρ.pos hρ'
    (Eventually.of_forall (fun i => trim_retains ρ ((E i).switched d)))
    (h₁.pos.mono fun _ hi => trim_pos _ hi)
    (trim_unit _ h₁.unit) (trim_unit _ h₂.unit) ha
  have hu : x ≤ Alternate.bill L s c + highBill L a s c := by
    have ht := (b.limit_sum h hs).add (high_limit_sum b.main hlimit h hs (a:=a) (L:=L) (s:=s))
    apply le_of_tendsto_of_tendsto hy ht
    filter_upwards [(Board.near_zero he).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i hi
    have hp := compare b hcapacity hρ hd hd' hb hi.le
    simpa only [Row.eval,mul_add,sum_add_distrib] using hp
  linarith only [ge_of_tendsto hx hl,hu,b.amount h,high_amount b.main h hpay]


#print axioms reflected_limit
#print axioms upper
end EHReflect.Resolution.K497
