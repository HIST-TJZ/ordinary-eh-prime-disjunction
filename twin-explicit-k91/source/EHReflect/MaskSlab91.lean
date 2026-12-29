import EHReflect.MaskProjector91
import EHReflect.K91HybridSlab
noncomputable section
namespace EHReflect.Arithmetic.Mask91
open Short Finset Limit Filter Topology MeasureTheory Set Moments
open Resolution.Triangle224 Resolution.K91Hybrid
open Resolution.Thin57 (toll toll_pos)
open scoped Classical

def clippedRef (tau : ℝ) (q : Parts → ℝ) :=
  ∑ k∈range ⌈1/tau⌉₊,∫ l,invMaxPay tau k q l ∂simplex k 1

theorem front_first_box (D : Board) (s : Bool) {z : Label} (hz : z ∈ (D.front s).tab) :
    ∀ x∈first ((D.front s).point z),x ≤ 1 := by
  have ht : z∈D.table := hz
  have hh := (Board.good ht).central
  unfold Central at hh
  have hn : 0 < z.1 := by have := (Board.good ht).large; omega
  have hsum : (first ((D.front s).point z)).sum ≤ 1 := by
    rw [Board.front_first,Board.B_sum ht]
    exact (div_le_iff₀ (Board.L_pos ht)).mpr (by
      simpa [Board.L] using Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast (show z.1≤D.X by omega)))
  intro x hx
  exact (List.single_le_sum (fun y hy => ((D.front s).point z).1.2 y hy |>.le) x hx).trans hsum

theorem front_last_sum (D : Board) (s : Bool) {z : Label} (hz : z∈(D.front s).tab) :
    0<(last ((D.front s).point z)).sum ∧ (last ((D.front s).point z)).sum≤1 := by
  have ht : z∈D.table := hz
  have hh := central_side (Board.good ht).large (Board.good ht).central (!s)
  have hn : 1 < reflected (!s) D.X z.1 := by have := (Board.good ht).large; omega
  rw [Board.front_last,Board.Y_sum ht]
  constructor
  · exact div_pos (Real.log_pos (by exact_mod_cast hn)) (Board.L_pos ht)
  · exact (div_le_iff₀ (Board.L_pos ht)).mpr (by
      simpa [Board.L] using Real.log_le_log (by exact_mod_cast (show 0<reflected (!s) D.X z.1 by omega)) (by exact_mod_cast hh.2))

theorem band_least {l : Parts} {d t ell : ℝ} (hd : 0<d) (ht : 0<t) (he : ell ≤ 1)
    (he' : ell ≤ d) (he'' : 2*d*ell≤t) (hl : l.length=3)
    (hp : posList l) (hbox : ∀ x∈l,x≤1) (hband : ∃ x∈l,d≤x ∧ x≤2*d) (hprod : t<l.prod) :
    ell≤least l := by
  apply (least_ge he).mpr
  obtain ⟨a,ha,hab⟩:=hband
  intro y hy
  by_cases hya : y=a
  · rw [hya];exact he'.trans hab.1
  -- erase distinct band coordinate; third factor ≤1
  have ha' := hp a ha
  have hy' := hp y hy
  rcases l with _|⟨x,l⟩
  · simp at hl
  rcases l with _|⟨z,l⟩
  · simp at hl
  rcases l with _|⟨w,l⟩
  · simp at hl
  have hn : l=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl;omega)
  subst l
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha hy
  have hx := hp x (by simp)
  have hz := hp z (by simp)
  have hw := hp w (by simp)
  have hx1 := hbox x (by simp)
  have hz1 := hbox z (by simp)
  have hw1 := hbox w (by simp)
  simp only [List.prod_cons,List.prod_nil,mul_one] at hprod
  rcases ha with h|h|h <;> rcases hy with h'|h'|h' <;> subst a <;> subst y <;>
    try (contradiction)
  all_goals
    by_contra! hlt
    nlinarith only [mul_nonneg hx.le hz.le,mul_nonneg hx.le hw.le,mul_nonneg hz.le hw.le,
      mul_le_mul_of_nonneg_left hz1 (mul_nonneg hx.le hw.le),
      mul_le_mul_of_nonneg_left hw1 (mul_nonneg hx.le hz.le),
      mul_le_mul_of_nonneg_left hx1 (mul_nonneg hz.le hw.le),
      mul_le_mul_of_nonneg_right hab.2 hx.le,mul_le_mul_of_nonneg_right hab.2 hz.le,
      mul_le_mul_of_nonneg_right hab.2 hw.le,
      mul_le_mul_of_nonneg_left hlt.le (show 0≤2*d by positivity),
      he'',hprod]

theorem point_bill (D : Board) (s : Bool) {d t tau ell : ℝ}
    (hd : 0<d) (ht : 0<t) (hτ : 0<tau) (hτ' : tau≤1)
    (he : ell≤1) (he' : ell≤d) (he'' : 2*d*ell≤t)
    {q : Parts → ℝ} (hq : ∀ l,0≤q l) {z : Label} (hz : z∈(D.front s).tab) :
    slabGate d t tau ((D.front s).point z)*q (last ((D.front s).point z)) ≤
      ∑ k∈range ⌈1/tau⌉₊,selectRank (k+1) (refPay tau k q)
        (sliceIndicator ell ((99/100)*d) ((201/100)*d))
        (last ((D.front s).point z)) (first ((D.front s).point z)) := by
  let v := (D.front s).point z
  have hn (k : ℕ) : 0≤selectRank (k+1) (refPay tau k q)
        (sliceIndicator ell ((99/100)*d) ((201/100)*d)) (last v) (first v) := by
    unfold selectRank
    split
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pos_product v.2.2).le)
          (refPay_nn hτ k hq _)) (slice_nn _ _ _ _)
    · exact le_rfl
  by_cases hv : v∈activeSlab d t tau
  · have h := hv
    change (first v).length=3 ∧ (∃ x∈first v,d≤x ∧ x≤2*d) ∧ t<(first v).prod ∧ tau≤least (last v) at h
    have hleast := band_least hd ht he he' he'' h.1 v.1.2 (front_first_box D s hz) h.2.1 h.2.2.1
    have hslice : sliceIndicator ell ((99/100)*d) ((201/100)*d) (first v)=1 := by
      unfold sliceIndicator
      obtain ⟨x,hx,hx1,hx2⟩:=h.2.1
      exact if_pos ⟨h.1,hleast,x,hx,by linarith,by linarith⟩
    have hsum : 0<(last v).sum ∧ (last v).sum≤1 := front_last_sum D s hz
    have hpos : 0<(last v).length := by
      apply Nat.pos_of_ne_zero
      intro h0
      have hz' : last v=[] := List.length_eq_zero_iff.mp h0
      have hz0 : (last v).sum=0 := by rw [hz'];rfl
      exact hsum.1.ne' hz0
    have hk := rank_bound hτ hτ' hsum.2 h.2.2.2
    let k := (last v).length-1
    have hlen : (last v).length=k+1 := by dsimp [k];omega
    have hmem : k∈range ⌈1/tau⌉₊ := mem_range.mpr (by dsimp [k];omega)
    have hterm : selectRank (k+1) (refPay tau k q)
          (sliceIndicator ell ((99/100)*d) ((201/100)*d)) (last v) (first v)=q (last v) := by
      rw [selectRank,if_pos hlen,hslice,mul_one,refPay_exact hτ hτ' hlen h.2.2.2]
    change slabGate d t tau v*q (last v) ≤ _
    rw [slabGate,indicator_of_mem hv,one_mul,←hterm]
    exact single_le_sum (fun j _=>hn j) hmem
  · change slabGate d t tau v*q (last v) ≤ _
    rw [slabGate,indicator_of_not_mem hv,zero_mul]
    exact sum_nonneg (fun k _=>hn k)

theorem raw_bill (D : Board) (s : Bool) {d t tau ell : ℝ}
    (hd : 0<d) (ht : 0<t) (hτ : 0<tau) (hτ' : tau≤1)
    (he : ell≤1) (he' : ell≤d) (he'' : 2*d*ell≤t)
    {q : Parts → ℝ} (hq : ∀ l,0≤q l) :
    (D.front s).eval (fun w=>slabGate d t tau w*q (last w)) ≤
      ∑ k∈range ⌈1/tau⌉₊,raw (D.front s) ell d k (refPay tau k q) := by
  unfold raw Row.eval
  rw [sum_comm (s:=range ⌈1/tau⌉₊)]
  apply sum_le_sum
  intro z hz
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (point_bill D s hd ht hτ hτ' he he' he'' hq hz) (D.front_pos s _ hz)

theorem slab_limit {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ} {L : ℕ}
    (heL : EHAt L) {δ : ℝ} (he' : EHAt (stride224 δ))
    {s : Bool} {ell d tau t : ℝ} {q : Parts → ℝ}
    (hτ : 0<tau) (hτ' : tau ≤ 1) (hδ : 0<δ) (hδ' : δ ≤ tau/1000000)
    (hell : (2:ℝ)^(-78:ℤ) ≤ ell) (hell' : ell ≤ 49/100)
    (hd : 0<d) (hd' : (201/100:ℝ)*d ≤ 9/1000) (ht : 0<t)
    (he : ell≤d) (he2 : 2*d*ell≤t)
    (hc : Continuous q) (hq : ∀ l,0≤q l)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u,GoodBase (S i))
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ n in u,((board (S n)).front s).eval (fun w=>slabGate d t tau w*q (last w)) ≤
       toll*(85/10)*clippedRef tau q+eps := by
  let m := ⌈1/tau⌉₊
  let η := eps/(m+1:ℝ)
  have hη : 0<η := by dsimp [η];positivity
  have hall : ∀ᶠ n in u,∀ k∈range m,
    raw ((board (S n)).front s) ell d k (refPay tau k q) ≤
      toll*(85/10)*(∫ t,invMaxPay tau k q t ∂simplex k 1)+η := by
    rw [eventually_all_finset]
    intro k _
    exact projector_rank heL he' hτ hτ' hδ hδ' hell hell' hd hd' hc hq hS hX hη
  filter_upwards [hall] with n hn
  have hfirst := raw_bill (board (S n)) s hd ht hτ hτ' (by linarith : ell≤1) he he2 hq
  refine hfirst.trans ((sum_le_sum fun k hk=>hn k hk).trans ?_)
  simp only [sum_add_distrib,←mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hh : (m:ℝ)*η≤eps := by
    dsimp [η];rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  unfold clippedRef
  change toll*(85/10)*(∑ k∈range m,∫ l,invMaxPay tau k q l ∂simplex k 1)+_≤_
  linarith

theorem residual_limit {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ} {L : ℕ}
    (heL : EHAt L) {δ : ℝ} (he' : EHAt (stride224 δ))
    {s : Bool} {ell d tau t b lam : ℝ} {F : ℝ → ℝ}
    (hτ : 0<tau) (hτ' : tau ≤ 1) (hδ : 0<δ) (hδ' : δ ≤ tau/1000000)
    (hell : (2:ℝ)^(-78:ℤ) ≤ ell) (hell' : ell ≤ 49/100)
    (hd : 0<d) (hd' : (201/100:ℝ)*d ≤ 9/1000) (ht : 0<t)
    (he : ell≤d) (he2 : 2*d*ell≤t) (hc : Continuous F)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u,GoodBase (S i))
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ n in u,((board (S n)).front s).eval (fun w=>slabGate d t tau w*(residualTest F b lam w)^4) ≤
       toll*(85/10)*clippedRef tau (fun l=>(Q (fun x=>F (x/b)-baseG (lam/b) x) l)^4)+eps := by
  have hb : Continuous (baseG (lam/b)) := by unfold baseG ExpP;fun_prop
  have hq := (Q_cont ((hc.comp (continuous_id.div_const b)).sub hb)).pow 4
  exact slab_limit heL he' hτ hτ' hδ hδ' hell hell' hd hd' ht he he2 hq (fun _=>by positivity) hS hX heps

#print axioms slab_limit
#print axioms residual_limit
#print axioms point_bill
#print axioms raw_bill
end EHReflect.Arithmetic.Mask91
