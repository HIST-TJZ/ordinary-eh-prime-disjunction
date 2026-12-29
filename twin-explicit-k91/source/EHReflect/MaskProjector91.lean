import EHReflect.MaskProjectWeights91
noncomputable section
namespace EHReflect.Arithmetic.Mask91
open Short Finset Limit Filter Topology MeasureTheory Set Moments
open Resolution.Triangle224
open Resolution.Thin57 (toll toll_pos)
open scoped Classical

theorem front_last_box (D : Board) (s : Bool) {z : Label} (hz : z ∈ (D.front s).tab) :
    ∀ x∈last ((D.front s).point z),x ≤ 1 := by
  have ht : z∈D.table := hz
  have hh := central_side (Board.good ht).large (Board.good ht).central (!s)
  have hn : 0 < reflected (!s) D.X z.1 := by have := (Board.good ht).large; omega
  have hsum : (last ((D.front s).point z)).sum ≤ 1 := by
    rw [Board.front_last,Board.Y_sum ht]
    exact (div_le_iff₀ (Board.L_pos ht)).mpr (by
      simpa [Board.L] using Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hh.2))
  intro x hx
  exact (List.single_le_sum (fun y hy => ((D.front s).point z).2.2 y hy |>.le) x hx).trans hsum

def raw {β : Type*} (R : Row β Pair) (ell d : ℝ) (k : ℕ) (q : Parts → ℝ) :=
  R.eval (fun v=>selectRank (k+1) q (sliceIndicator ell ((99/100)*d) ((201/100)*d)) (last v) (first v))

theorem raw_sum (D : Board) (s : Bool) {tau : ℝ} (ht : 0<tau) (ht' : tau ≤ 1)
    (ell d : ℝ) (k : ℕ) (q : Parts → ℝ) :
    raw (D.front s) ell d k (refPay tau k q)=
      ∑ i∈range (k+1),∑ j∈grid tau,raw (D.front s) ell d k (piece tau k i j q) := by
  unfold raw
  simp only [Row.eval]
  simp_rw [sum_comm (s:=grid tau) (t:=(D.front s).tab)]
  rw [sum_comm (s:=range (k+1)) (t:=(D.front s).tab)]
  apply sum_congr rfl
  intro z hz
  by_cases hl : (last ((D.front s).point z)).length=k+1
  · simp only [selectRank,if_pos hl,←mul_sum,←sum_mul,total ht ht' hl (front_last_box D s hz) q]
  · simp only [selectRank,if_neg hl,mul_zero,sum_const_zero]

theorem projector_rank {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ} {L : ℕ}
    (he : EHAt L) {δ : ℝ} (he' : EHAt (stride224 δ))
    {s : Bool} {k : ℕ} {ell d tau : ℝ} {q : Parts → ℝ}
    (ht : 0<tau) (ht' : tau ≤ 1) (hδ : 0<δ) (hδ' : δ ≤ tau/1000000)
    (hell : (2:ℝ)^(-78:ℤ) ≤ ell) (hell' : ell ≤ 49/100)
    (hd : 0<d) (hd' : (201/100:ℝ)*d ≤ 9/1000)
    (hc : Continuous q) (hq : ∀ l,0 ≤ q l)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u,GoodBase (S i))
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ n in u,raw ((board (S n)).front s) ell d k (refPay tau k q) ≤
      toll*(85/10)*(∫ t,invMaxPay tau k q t ∂simplex k 1)+eps := by
  let η := eps/(((k+1:ℕ)*(grid tau).card:ℕ)+1:ℝ)
  have hη : 0<η := by dsimp [η]; positivity
  have hf (i : ℕ) (hi : i∈range (k+1)) (j : ℕ) (hj : j∈grid tau) :
      ∀ᶠ n in u,raw ((board (S n)).front s) ell d k (piece tau k i j q) ≤
        toll*((21/10)/rad tau j^2)*(∫ t,weight (piece tau k i j q∘back i) t ∂simplex k 1)+η := by
    obtain ⟨hr,hr',ha⟩:=radius_room ht ht' hδ hδ' hj
    have hp := piece_limit (s:=s) (k:=k) he he' hr hr' hδ ha hell hell' hd hd'
      ((piece_cont ht k i j hc).comp (back_cont i)) (fun l=>piece_nn ht k i j hq (back i l))
      (away ht ht' k i j q) hS hX hη
    filter_upwards [hp] with n hn
    rw [back_row (slice_order ((board (S n)).ordered_other s) ell ((99/100)*d) ((201/100)*d))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),slice_marked] at hn
    exact hn
  have hall : ∀ᶠ n in u,∀ i∈range (k+1),∀ j∈grid tau,
      raw ((board (S n)).front s) ell d k (piece tau k i j q) ≤
        toll*((21/10)/rad tau j^2)*(∫ t,weight (piece tau k i j q∘back i) t ∂simplex k 1)+η := by
    rw [eventually_all_finset]
    intro i hi
    rw [eventually_all_finset]
    intro j hj
    exact hf i hi j hj
  filter_upwards [hall] with n hn
  rw [raw_sum _ _ ht ht' ell d k q]
  refine (sum_le_sum fun i hi=>sum_le_sum fun j hj=>hn i hi j hj).trans ?_
  simp only [sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  simp_rw [mul_assoc toll,←mul_sum]
  -- finite sum error ≤ eps
  have hp:=mul_le_mul_of_nonneg_left (price_integral ht ht' k hc hq) toll_pos.le
  have hη' : ((k+1:ℕ):ℝ)*((grid tau).card:ℝ)*η≤eps := by
    dsimp [η]
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    have h : 0 ≤ ((k+1:ℕ):ℝ)*((grid tau).card:ℝ) := by positivity
    push_cast at h ⊢
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  linarith
#print axioms projector_rank
end EHReflect.Arithmetic.Mask91
