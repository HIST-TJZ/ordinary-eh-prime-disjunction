import EHReflect.GenericShield224
import EHReflect.RankUpper
import EHReflect.OneProbe
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit Filter Topology MeasureTheory

def markedGeneric (a c : Pair→Parts) (F : ℝ→ℝ) (b : ℝ) (k : ℕ) (g : Parts→ℝ) (p : Pair) :=
  selectRank (k+1) g (fun l=>(Q (rescale b F) l)^2) (a p) (c p)

theorem Mode.count_markedGeneric {o : Mode} (ho : o.Allowed) (D : Board) (F : ℝ→ℝ) (b : ℝ) (k : ℕ) (g : Parts→ℝ) :
    (o.row D).eval (markedGeneric o.a o.c F b k g)=
      o.count D (fun Y Z=>ranked D.L (k+1) Y g*(sieve D.L (rescale b F) Z)^2) :=
  count_rank ho D _ g (fun l=>(Q (rescale b F) l)^2) (fun _ _ h=>by dsimp only;rw [Q_perm h])

theorem Mode.count_primeGeneric {o : Mode} (ho : o.Allowed) (D : Board) (F : ℝ→ℝ) (b : ℝ) (k : ℕ) (g : Parts→ℝ) :
    (o.row D).eval (markedGeneric o.a o.c F b k g)=
      o.count D fun Y Z=>(prefixSum D.L k Y fun x T=>if T.Prime then part D.L T*g (part D.L T::x) else 0)*
        sieve D.L (rescale b F) Z^2 := by
  rw [Mode.count_markedGeneric ho]
  apply count_congr
  intro Y Z hY _ hL
  rw [ranked_prime hY hL k g]

def headGeneric (F : ℝ→ℝ) (b δ η : ℝ) (g : Parts→ℝ) :=
  Test.plain (headPay δ η g) headShield (fun _=>GenericShield224.shield F b)

theorem head_actualGeneric {o : Mode} (ho : o.Allowed) {b η : ℝ} (hb : 0<b) (hη : 0<η)
    {g : Parts→ℝ} (hc : Continuous g) (hp : ∀ t,0≤g t) (hh : Away (b+o.loss) g) (k : ℕ) (F : ℝ→ℝ) :
    ∀ᶠ X in atTop,(o.row (board X)).eval (markedGeneric o.a o.c F b k g)≤
      (headGeneric F b (b+o.loss) η g).observed o X k {1} := by
  have hd := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  filter_upwards [prefix_cont k hc hη,log_gap_zero.eventually (gt_mem_nhds hd)] with X hf hX
  rw [Mode.count_primeGeneric ho,board_L,headGeneric,Test.plain_charge]
  let f := fun (x : Parts) (T : ℕ)=>if T.Prime then part (Real.log X) T*g (part (Real.log X) T::x) else 0
  let G := fun Z=>sieve (Real.log X) (rescale b F) Z^2
  rw [← Mode.charge_right o X k f G]
  apply ho.charge_mono
  intro x T Z ht _ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (head_dominates hp hη hd hh ht hX.le (hf _ _ ht)) (sq_nonneg _)

theorem head_shortGeneric {o : Mode} {b η B δ : ℝ} {k X : ℕ} {g : Parts→ℝ} {F : ℝ→ℝ}
    (hF : GenericShield224.Profile F) (ho : o.Allowed) (hb : 0<b) (hη : 0<η)
    (hδ : δ≤b+o.loss) (hp : ∀ t,0≤g t) (hB : 0≤B)
    (hg : ∀ x : Parts,x.length=k → inBox x → |g (topUp x)|≤B) (hl : 0<Real.log X) :
    (headGeneric F b (b+o.loss) η g).ShortTest o X k {1} δ (B+η) := by
  have hτ := ho.loss_nonneg
  have hd := add_pos_of_pos_of_nonneg hb hτ
  apply Test.Local.short _ hl (singleton_subset_iff.mpr (mem_insert_self _ _)) (by positivity)
  intro x hx hx' p hp' he
  obtain rfl := mem_singleton.mp hp'
  change headPay (b+o.loss) η g x ≠ 0 at he
  have hy : 6*(b+o.loss)<1-x.sum := by
    by_contra hn
    exact he (if_neg hn)
  refine ⟨1,1,2*((1-x.sum)/4),2*b,shield_ctrl (by linarith),GenericShield224.ctrl hF hb,?_,?_⟩
  · change |headPay (b+o.loss) η g x| * _≤_
    rw [one_mul,mul_one,abs_of_nonneg (headPay_nn hp hη hd x),headPay,if_pos hy]
    exact (mul_le_of_le_one_left (add_nonneg (hp _) hη.le)
      (sub_le_self _ (box_sum_nonneg hx'))).trans (add_le_add_right ((le_abs_self _).trans (hg _ hx hx')) _)
  · rw [coord,part_one]
    linarith only [hτ,hy,hδ]

theorem head_valueGeneric {X k : ℕ} {b η δ C D : ℝ} {F : ℝ→ℝ} {g : Parts→ℝ}
    (hC : ShieldBound C) (hw : Window X (pre X)) (hb : Sized X b)
    (h₀ : 0≤Test.norm X (GenericShield224.shield F b))
    (h₁ : Test.norm X (GenericShield224.shield F b)≤D/b)
    (hd : b≤δ) (hp : ∀ t,0≤g t) (hη : 0<η) :
    (headGeneric F b δ η g).value X k {1}≤(4*C*D/b)*probe X k (fun x=>g (topUp x)+η) := by
  rw [headGeneric,Test.plain_value]
  apply probe_upper hw.log_pos
  intro x _ hx
  have hh := head_kernel hC hw hb hd hp hη hx
  rw [← mul_assoc]
  refine (mul_le_mul hh h₁ h₀ (mul_nonneg (by have := hC.pos;positivity)
    (add_nonneg (hp _) hη.le))).trans_eq ?_
  ring

theorem head_limitGeneric {ι : Type*} {u : Filter ι} {S : ι→ℕ} {o : Mode}
    {F : ℝ→ℝ} {δ b C D ε : ℝ} {g : Parts→ℝ}
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hF : GenericShield224.Profile F)
    (hC : ShieldBound C) (hD : 0<D) (hFD : energy497 F<D)
    (hδ : 0<δ) (hδ' : δ≤b+o.loss) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in u,GoodBase (S i)) (hb : 0<b) (hb' : b≤1) (k : ℕ)
    (hc : Continuous g) (hp : ∀ t,0≤g t) (hh : Away (b+o.loss) g) (hε : 0<ε) :
    ∀ᶠ i in u,(o.row (board (S i))).eval (markedGeneric o.a o.c F b k g)≤
      4*C*D/b*(∫ t,g t ∂simplex k 1)+ε := by
  let P := 4*C*D/b
  let η := (ε/2)/P
  have hP : 0<P := by have := hC.pos;unfold P;positivity
  have hη : 0<η := div_pos (half_pos hε) hP
  have hη' : P*η=ε/2 := mul_div_cancel₀ _ hP.ne'
  have hd := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  obtain ⟨B,hB,hg⟩ := (continuous_STest (hc.comp topUp_cont) k).bd
  let J := headGeneric F b (b+o.loss) η g
  have ht : ∀ᶠ i in u,J.ShortTest o (S i) k {1} δ (B+η) :=
    (hS.eventually window_eventual).mono fun _ hw=>head_shortGeneric hF ho hb hη hδ' hp hB hg hw.log_pos
  have hv : ∀ᶠ i in u,J.value (S i) k {1}≤P*probe (S i) k (fun x=>g (topUp x)+η) := by
    filter_upwards [hS.eventually window_eventual,hS.eventually (sized_eventual hb hb'),
      hS.eventually (GenericShield224.norm_fixed hF hb hb' le_rfl (sub_pos.mpr hFD))] with i hw hz hn
    have heq : energy497 F+(D-energy497 F)=D := by ring
    exact head_valueGeneric hC hw hz hn.1 (heq ▸ hn.2) (le_add_of_nonneg_right ho.loss_nonneg) hp hη
  have hu := ((top_plus_limit_at_level he k hc (hh.face hd) η).comp hS).const_mul P
  have hf := Test.observe_upper224_at_level (J:=fun _=>J) (K:=fun _=>{1}) he ho hδ hS hX ht hv hu (half_pos hε)
  filter_upwards [hf,hS.eventually (head_actualGeneric ho hb hη hc hp hh k F)] with i hi ha
  apply ha.trans
  apply hi.trans_eq
  rw [mul_add,hη',add_assoc,add_halves]

#print axioms head_limitGeneric
end EHReflect.Arithmetic
