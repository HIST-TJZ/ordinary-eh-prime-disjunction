import EHReflect.TinyBatch91
import EHReflect.LowerCore91
noncomputable section
namespace EHReflect.Arithmetic.Tiny91
open Short Finset Limit Filter Topology MeasureTheory Set Moments
open Resolution.Aux224
open Resolution.Sharp (aux_guard224)

def markedTiny (a c : Pair→Parts) (F : ℝ→ℝ) (b tau : ℝ) (k : ℕ) (g : Parts→ℝ) (w : Pair) :=
  selectRank (k+1) g (fun z=>if least z<tau then (Q (rescale b F) z)^2 else 0) (a w) (c w)

theorem count_markedTiny {o : Mode} (ho : o.Allowed) (D : Board) (F : ℝ→ℝ) (b tau : ℝ) (k : ℕ) (g : Parts→ℝ) :
    (o.row D).eval (markedTiny o.a o.c F b tau k g)=
      o.count D fun Y Z=>ranked D.L (k+1) Y g*
        (if least (parts D.L Z)<tau then sieve D.L (rescale b F) Z^2 else 0) := by
  apply Mode.count_rank ho
  intro x z hz
  simp only [least_perm hz,Q_perm hz]

def headPay (eta : ℝ) (g : Parts→ℝ) (x : Parts) :=
  if (1/4:ℝ)<1-x.sum then (1-x.sum)*(g (topUp x)+eta) else 0
def radius (b tau δ : ℝ) (x : Parts) := ((1-x.sum)-2*b-tau-δ)/2
def head (b tau δ : ℝ) (x : Parts) := GenericShield224.shield aux (radius b tau δ x)
def test (X : ℕ) (F : ℝ→ℝ) (b tau δ eta : ℝ) (g : Parts→ℝ) :=
  (markedBatch X tau b F).pairedTest false (headPay eta g) (head b tau δ)

theorem radius_bounds {b tau δ : ℝ} (hb : 0<b) (ht : 0<tau) (hδ : 0<δ)
    (hroom : 2*b+tau+δ≤1/200) {x : Parts} (hy : (1/4:ℝ)<1-x.sum) :
    (1/10:ℝ)≤radius b tau δ x ∧ (49/100)*(1-x.sum)≤radius b tau δ x ∧
      radius b tau δ x≤(1-x.sum)/2 := by
  unfold radius
  constructor
  · linarith
  constructor <;> linarith

theorem pay_nn {eta : ℝ} (he : 0<eta) {g : Parts→ℝ} (hg : ∀ t,0≤g t) (x : Parts) :
    0≤headPay eta g x := by
  unfold headPay
  split
  · exact mul_nonneg (by linarith) (add_nonneg (hg _) he.le)
  · exact le_rfl

theorem dominates {b tau δ eta : ℝ} {g : Parts→ℝ} {X k T : ℕ} {x : Parts}
    (hb : 0<b) (htau : 0<tau) (hδ : 0<δ) (hroom : 2*b+tau+δ≤1/200)
    (he : 0<eta) (hg : ∀ t,0≤g t) (hA : ∀ t,firstVal t≤1/4→g t=0)
    (ht : PrefixRoom X k x T) (hgap : Real.log 3/Real.log X≤1/4)
    (hf : g (part (Real.log X) T::x)≤g (topUp x)+eta) :
    (if T.Prime then part (Real.log X) T*g (part (Real.log X) T::x) else 0)≤
      headPay eta g x*(head b tau δ x).actual (Real.log X) T := by
  have hn : 0≤headPay eta g x*(head b tau δ x).actual (Real.log X) T :=
    mul_nonneg (pay_nn he hg x) (GenericShield224.nn _ _ _ _)
  split
  · rename_i hT
    by_cases h0 : part (Real.log X) T≤1/4
    · rw [hA _ (show firstVal (part (Real.log X) T::x)≤1/4 from h0),mul_zero]
      exact hn
    have hy := (lt_of_not_ge h0).trans_le ht.lower
    obtain ⟨hr,_,hu⟩ := radius_bounds hb htau hδ hroom hy
    have hp : 0<radius b tau δ x := (by norm_num : (0:ℝ)<1/10).trans_le hr
    have hh : radius b tau δ x≤part (Real.log X) T :=
      hu.trans (by linarith only [ht.gap,hgap,lt_of_not_ge h0])
    rw [headPay,if_pos hy,head,GenericShield224.shield,Lane.actual,Lower91.prime_unit hp hh hT,one_pow,mul_one]
    exact mul_le_mul ht.lower hf (hg _) ht.coord.1
  · exact hn

theorem actual (s : Bool) {b tau δ eta : ℝ} (hb : 0<b) (htau : 0<tau) (htau' : tau<1)
    (hδ : 0<δ) (hroom : 2*b+tau+δ≤1/200) (he : 0<eta)
    {g : Parts→ℝ} (hc : Continuous g) (hg : ∀ t,0≤g t)
    (hA : ∀ t,firstVal t≤1/4→g t=0) (k : ℕ) (F : ℝ→ℝ) :
    ∀ᶠ X in atTop,((board X).front s).eval (markedTiny first last F b tau k g)≤
      (tau/b)^2*(test X F b tau δ eta g).observed (.direct s) X k (upto X tau) := by
  let o := Mode.direct s
  have ho : o.Allowed := trivial
  filter_upwards [prefix_cont k hc he,log_gap_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    window_eventual] with X hf hX hw
  change (o.row (board X)).eval (markedTiny o.a o.c F b tau k g)≤_
  rw [count_markedTiny ho,board_L]
  have hleft : (o.count (board X) fun Y Z=>ranked (Real.log X) (k+1) Y g*
      (if least (parts (Real.log X) Z)<tau then sieve (Real.log X) (rescale b F) Z^2 else 0))=
      o.charge X k (fun x T Z=>(if T.Prime then part (Real.log X) T*g (part (Real.log X) T::x) else 0)*
      (if bottom X Z<tau then weightAt X b F Z^2 else 0)) := by
    rw [Mode.charge_right]
    apply Mode.count_congr
    intro Y Z hY _ hL
    rw [ranked_prime hY hw.log_pos]
    rfl
  rw [hleft,test,show upto X tau=(markedBatch X tau b F).K by rfl,Batch.paired_observed,← Mode.charge_mul]
  apply ho.charge_mono
  intro x T Z hx hT hZ
  have hhead := dominates hb htau hδ hroom he hg hA hx hX.le (hf _ _ hx)
  have hhead0 : 0≤(if T.Prime then part (Real.log X) T*g (part (Real.log X) T::x) else 0) := by
    split
    · exact mul_nonneg hx.nonneg (hg _)
    · exact le_rfl
  have hright : (if bottom X Z<tau then weightAt X b F Z^2 else 0)≤
      (tau/b)^2*(markedBatch X tau b F).read (Real.log X) Z := by
    split
    · next hh => exact gain hw.log_pos hb htau htau' hZ.residual hh.le F
    · exact mul_nonneg (sq_nonneg _) (read_nonneg _ _ _ _ _)
  have hn : 0≤headPay eta g x*(head b tau δ x).actual (Real.log X) T :=
    mul_nonneg (pay_nn he hg x) (GenericShield224.nn _ _ _ _)
  have hright0 : 0≤(if bottom X Z<tau then weightAt X b F Z^2 else 0) := by split <;> positivity
  exact (mul_le_mul hhead hright hright0 hn).trans_eq (by simp [Batch.outcome] <;> ring)

theorem short {X k : ℕ} {b tau δ eta B C E : ℝ} {F : ℝ→ℝ} {g : Parts→ℝ}
    (hb : 0<b) (ht : 0<tau) (hδ : 0<δ) (hroom : 2*b+tau+δ≤1/200)
    (he : 0<eta) (hg : ∀ t,0≤g t) (hC : 0≤C) (hl : 0<Real.log X)
    (hgb : ∀ x : Parts,x.length=k→inBox x→|g (topUp x)|≤C)
    (hbatch : (markedBatch X tau b F).Ready X B (tau+2*b) E) (s : Bool) :
    (test X F b tau δ eta g).ShortTest (.direct s) X k (upto X tau) δ ((C+eta)*B) := by
  apply hbatch.pair hl (by positivity) ?_ false
  intro x hx hx' hpay
  have hy : (1/4:ℝ)<1-x.sum := by by_contra hn;exact hpay (if_neg hn)
  obtain ⟨hr,_,_⟩ := radius_bounds hb ht hδ hroom hy
  have hr' : 0<radius b tau δ x := (by norm_num : (0:ℝ)<1/10).trans_le hr
  refine ⟨2*radius b tau δ x,GenericShield224.ctrl Lower91.aux_info hr',?_,?_⟩
  · rw [abs_of_nonneg (pay_nn he hg x),headPay,if_pos hy]
    exact (mul_le_of_le_one_left (add_nonneg (hg _) he.le) (sub_le_self _ (box_sum_nonneg hx'))).trans
      (add_le_add_right ((le_abs_self _).trans (hgb _ hx hx')) _)
  · unfold radius Mode.loss
    linarith

theorem value {X k : ℕ} {b tau δ eta E : ℝ} {F : ℝ→ℝ} {g : Parts→ℝ} (hw : Window X (pre X))
    (hb : 0<b) (ht : 0<tau) (hδ : 0<δ) (hroom : 2*b+tau+δ≤1/200)
    (he : 0<eta) (hg : ∀ t,0≤g t)
    (hs : Sized X (1/10))
    (haux : ∀ r,Sized X r→0≤Test.norm X (Lane.squared (fun t=>aux (t/r))) ∧
      Test.norm X (Lane.squared (fun t=>aux (t/r)))≤(101/100)/r)
    (hE0 : 0≤(markedBatch X tau b F).amount X)
    (hE1 : (markedBatch X tau b F).amount X≤E) :
    (test X F b tau δ eta g).value X k (upto X tau)≤
      (21/10)*E*probe X k (fun x=>g (topUp x)+eta) := by
  rw [test,show upto X tau=(markedBatch X tau b F).K by rfl,Batch.paired_value]
  have hbound : probe X k (fun x=>headPay eta g x*Test.norm X (head b tau δ x))≤
      (21/10)*probe X k (fun x=>g (topUp x)+eta) := by
    apply probe_upper hw.log_pos
    intro x _ hx
    unfold headPay
    split
    · rename_i hy
      obtain ⟨hr,hry,hu⟩ := radius_bounds hb ht hδ hroom hy
      have hr' : 0<radius b tau δ x := (by norm_num : (0:ℝ)<1/10).trans_le hr
      have hs' := hs.up hr (hu.trans (by linarith [box_sum_nonneg hx]))
      have ha := (haux _ hs').2
      have hgy : 0≤g (topUp x)+eta := add_nonneg (hg _) he.le
      have hY : 0≤1-x.sum := by linarith
      have hcap : (1-x.sum)*((101/100)/radius b tau δ x)≤21/10 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hr').mpr
        linarith
      change (1-x.sum)*(g (topUp x)+eta)*Test.norm X (Lane.squared (fun t=>aux (t/radius b tau δ x)))≤_
      calc
        _ ≤ (1-x.sum)*(g (topUp x)+eta)*((101/100)/radius b tau δ x) :=
          mul_le_mul_of_nonneg_left ha (mul_nonneg hY hgy)
        _ = ((1-x.sum)*((101/100)/radius b tau δ x))*(g (topUp x)+eta) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcap hgy
    · rw [zero_mul]
      exact mul_nonneg (by norm_num) (add_nonneg (hg _) he.le)
  have hp : 0≤(21/10)*probe X k (fun x=>g (topUp x)+eta) := by
    exact mul_nonneg (by norm_num) (probe_nn (fun x=>add_nonneg (hg _) he.le) _ _)
  calc
    _ ≤ (markedBatch X tau b F).amount X*((21/10)*probe X k (fun x=>g (topUp x)+eta)) :=
      mul_le_mul_of_nonneg_left hbound hE0
    _ ≤ E*((21/10)*probe X k (fun x=>g (topUp x)+eta)) := mul_le_mul_of_nonneg_right hE1 hp
    _ = _ := by ring

#print axioms count_markedTiny
#print axioms actual
#print axioms short
#print axioms value
end EHReflect.Arithmetic.Tiny91
