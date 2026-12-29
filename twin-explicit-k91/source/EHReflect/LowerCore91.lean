import EHReflect.RankUpper
import EHReflect.HybridRank91
import EHReflect.Sharp224
import EHReflect.OneProbe
import EHReflect.OpenPowers
import EHReflect.Charges
import EHReflect.HybridColumnBasic91

noncomputable section
namespace EHReflect.Arithmetic.Lower91
open Finset Limit Moments Filter Topology MeasureTheory

def cap (s : ℝ) (l : Parts) := max 0 (min 1 ((greatest l-(41/10)*s)/(s/10)))
def gain (s : ℝ) (i : ℕ) (l : Parts) := max 0 (l.getD i 0-4*s)
def gains (s : ℝ) (k : ℕ) (l : Parts) := ∑ i∈range (k+1),gain s i l
def piece (s : ℝ) (k : ℕ) (f : Parts→ℝ) (i : ℕ) (t : Parts) :=
  cap s t*f t*(gain s i t/max (s/10) (gains s k t))
def Away (s : ℝ) (g : Parts→ℝ) := ∀ t, firstVal t≤4*s → g t=0
def Large (s : ℝ) (g : Parts→ℝ) := ∀ t, firstVal t≤16*s → g t=0

theorem cap_cont (s : ℝ) : Continuous (cap s) :=
  continuous_const.max (continuous_const.min ((greatest_cont.sub continuous_const).div_const _))
theorem cap_nn (s : ℝ) (l : Parts) : 0≤cap s l := le_max_left _ _
theorem cap_le (s : ℝ) (l : Parts) : cap s l≤1 := max_le zero_le_one (min_le_left _ _)
theorem cap_zero {s : ℝ} (hs : 0<s) {l : Parts} (hl : greatest l≤(41/10)*s) : cap s l=0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (by positivity)))
theorem cap_eq {s : ℝ} (hs : 0<s) {l : Parts} (hl : (42/10)*s≤greatest l) : cap s l=1 := by
  rw [cap,min_eq_left ((le_div_iff₀ (by positivity)).mpr (by linarith)),max_eq_right zero_le_one]
theorem cap_perm (s : ℝ) {l t : Parts} (h : l.Perm t) : cap s l=cap s t := by
  simp only [cap,greatest_perm h]
theorem cap_full {k : ℕ} {s : ℝ} (hs : 0<s) (hd : 50*s*Four.rankFactor k≤1)
    {l : Parts} (hl : l.length=k+1) (ht : 1/2≤l.sum) : cap s l=1 := by
  apply cap_eq hs
  by_contra! h
  have he := sum_max ((greatest_le (show 0≤(42/10)*s by positivity)).mp h.le)
  rw [hl,Nat.cast_add,Nat.cast_one] at he
  unfold Four.rankFactor at hd
  nlinarith

theorem gain_cont (s : ℝ) (i : ℕ) : Continuous (gain s i) :=
  continuous_const.max ((parts_coord i).sub continuous_const)
theorem gains_cont (s : ℝ) (k : ℕ) : Continuous (gains s k) :=
  continuous_finset_sum _ fun i _=>gain_cont s i
theorem piece_cont {s : ℝ} (hs : 0<s) {f : Parts→ℝ} (hc : Continuous f) (k i : ℕ) :
    Continuous (piece s k f i) :=
  ((cap_cont s).mul hc).mul ((gain_cont s i).div (continuous_const.max (gains_cont s k))
    (fun _=>((show 0<s/10 by positivity).trans_le (le_max_left _ _)).ne'))
theorem piece_nn {s : ℝ} (hs : 0<s) {f : Parts→ℝ} (hf : ∀ t,0≤f t) (k i : ℕ) (t : Parts) :
    0≤piece s k f i t := by
  unfold piece
  exact mul_nonneg (mul_nonneg (cap_nn _ _) (hf _))
    (div_nonneg (le_max_left _ _) ((show 0≤s/10 by positivity).trans (le_max_left _ _)))
theorem gains_lower {s : ℝ} (hs : 0<s) {k : ℕ} {t : Parts}
    (ht : t.length=k+1) (he : cap s t≠0) : s/10≤gains s k t := by
  have hh := mt (cap_zero hs) he
  rw [greatest_le (show 0≤(41/10)*s by positivity)] at hh
  push_neg at hh
  obtain ⟨x,hx,hu⟩ := hh
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  refine le_trans ?_ (single_le_sum (f:=fun j=>gain s j t)
    (fun j _=>le_max_left _ _) (show i∈range (k+1) by rw [mem_range,← ht];exact hi))
  change s/10≤gain s i t
  rw [gain,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact le_max_of_le_right (by linarith)
theorem pieces_total {s : ℝ} (hs : 0<s) {k : ℕ} {t : Parts} (ht : t.length=k+1) (f : Parts→ℝ) :
    ∑ i∈range (k+1),piece s k f i t=cap s t*f t := by
  simp only [piece,← mul_sum,← sum_div]
  by_cases he : cap s t=0
  · rw [he,zero_mul,zero_mul]
  have hh := gains_lower hs ht he
  rw [max_eq_right hh,← gains,div_self ((show 0<s/10 by positivity).trans_le hh).ne',mul_one]
theorem piece_away {s : ℝ} (hs : 0<s) (k i : ℕ) (f : Parts→ℝ) :
    Away s (piece s k f i∘back i) := by
  intro t ht
  have hh : (back i t).getD i 0≤4*s := inserted_small t.tail i ht (by positivity)
  simp only [Function.comp_apply,piece,gain,max_eq_left (sub_nonpos.mpr hh),zero_div,mul_zero]

theorem head_cap {m : ℕ} {s : Parts→Parts} (hm : HeadMap m s) {δ : ℝ}
    (hd : 0<δ) {f : Parts→ℝ} (hf : Large δ f) (g : Parts→ℝ) {t : Parts}
    (ht : t.length=m+1) (hs : |t.sum-1|≤δ) :
    cap δ t*Lift s g f t=Lift s g f t := by
  by_cases h : (42/10)*δ≤greatest t
  · rw [cap_eq hd h,one_mul]
  obtain ⟨hl,he,hmax⟩ := hm.support t ht
  have h0 := anchor_le hl (by rw [he];exact hs : |(s t).sum-1|≤δ) hmax
  rw [Lift,hf _ (by linarith),mul_zero,mul_zero]

#print axioms cap_full
#print axioms pieces_total
#print axioms head_cap
end EHReflect.Arithmetic.Lower91

noncomputable section
namespace EHReflect.Arithmetic.Lower91
open Short Finset Limit Filter Topology MeasureTheory Moments
open Resolution.Aux224
open Resolution.Sharp (aux_guard224)

def radius (b loss δ : ℝ) (x : Parts) :=
  ((1-x.sum)-2*b-loss-δ-(b+loss)/100)/2
def pay (s η : ℝ) (g : Parts→ℝ) (x : Parts) :=
  if 4*s<1-x.sum then (1-x.sum)*(g (topUp x)+η) else 0
def head (b loss δ : ℝ) (x : Parts) := GenericShield224.shield aux (radius b loss δ x)
def test (F : ℝ→ℝ) (b loss δ η : ℝ) (g : Parts→ℝ) :=
  Test.plain (pay (b+loss) η g) (head b loss δ) (fun _=>GenericShield224.shield F b)

theorem aux_info : GenericShield224.Profile aux := by
  refine ⟨aux_smooth,aux_ends,?_,aux_zero⟩
  intro x hx
  rw [abs_of_nonneg (aux_bounds x).1]
  exact (aux_bounds x).2

theorem radius_bounds {b loss δ : ℝ} (hb : 0<b) (hl : 0≤loss)
    (hd : 0<δ) (hd' : δ≤b+loss) {x : Parts}
    (hy : 4*(b+loss)<1-x.sum) :
    (49/100)*(b+loss)≤radius b loss δ x ∧
      (99/800)*(1-x.sum)≤radius b loss δ x ∧ radius b loss δ x≤(1-x.sum)/2 := by
  unfold radius
  constructor
  · linarith
  constructor <;> linarith

theorem pay_nn {s η : ℝ} {g : Parts→ℝ} (hs : 0<s) (hη : 0<η) (hg : ∀ t,0≤g t) (x : Parts) :
    0≤pay s η g x := by
  unfold pay
  split
  · exact mul_nonneg (by linarith) (add_nonneg (hg _) hη.le)
  · exact le_rfl

theorem prime_unit {r L : ℝ} {T : ℕ} (hr : 0<r) (ht : r≤part L T) (hT : T.Prime) :
    sieve L (rescale r aux) T=1 := by
  apply Eq.trans (Q_rough hr (fun t hu=>aux_ends _ ((one_le_div hr).mpr hu)) (l:=parts L T) ?_)
    (show rescale r aux 0=1 by simp [rescale,aux_zero])
  intro u hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  have he : p=T := by simpa [hT.primeFactors] using mem_toList.mp hp
  subst p
  exact ht

theorem dominates {b loss δ η : ℝ} {g : Parts→ℝ} {X k T : ℕ} {x : Parts}
    (hb : 0<b) (hl : 0≤loss) (hd : 0<δ) (hd' : δ≤b+loss)
    (hη : 0<η) (hg : ∀ t,0≤g t) (hA : Away (b+loss) g)
    (ht : PrefixRoom X k x T) (hgap : Real.log 3/Real.log X≤b+loss)
    (hf : g (part (Real.log X) T::x)≤g (topUp x)+η) :
    (if T.Prime then part (Real.log X) T*g (part (Real.log X) T::x) else 0)≤
      pay (b+loss) η g x*(head b loss δ x).actual (Real.log X) T := by
  have hs := add_pos_of_pos_of_nonneg hb hl
  have hn : 0≤pay (b+loss) η g x*(head b loss δ x).actual (Real.log X) T :=
    mul_nonneg (pay_nn hs hη hg x) (GenericShield224.nn _ _ _ _)
  split
  · rename_i hT
    by_cases he : part (Real.log X) T≤4*(b+loss)
    · rw [hA _ (show firstVal (part (Real.log X) T::x)≤4*(b+loss) from he),mul_zero]
      exact hn
    have hy := (lt_of_not_ge he).trans_le ht.lower
    obtain ⟨hr,_,hu⟩ := radius_bounds hb hl hd hd' hy
    have hp : 0<radius b loss δ x := (by positivity : 0<(49/100)*(b+loss)).trans_le hr
    have hh : radius b loss δ x≤part (Real.log X) T := hu.trans (by linarith only [ht.gap,hgap,lt_of_not_ge he,hs])
    rw [pay,if_pos hy,head,GenericShield224.shield,Lane.actual,prime_unit hp hh hT,one_pow,mul_one]
    exact mul_le_mul ht.lower hf (hg _) ht.coord.1
  · exact hn

theorem actual {o : Mode} (ho : o.Allowed) {b δ η : ℝ} (hb : 0<b) (hδ : 0<δ) (hδ' : δ≤b+o.loss)
    (hη : 0<η) {g : Parts→ℝ} (hc : Continuous g) (hp : ∀ t,0≤g t)
    (hh : Away (b+o.loss) g) (k : ℕ) (F : ℝ→ℝ) :
    ∀ᶠ X in atTop,(o.row (board X)).eval (markedGeneric o.a o.c F b k g)≤
      (test F b o.loss δ η g).observed o X k {1} := by
  have hds := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  filter_upwards [prefix_cont k hc hη,log_gap_zero.eventually (gt_mem_nhds hds)] with X hf hX
  rw [Mode.count_primeGeneric ho,board_L,test,Test.plain_charge]
  let f := fun (x : Parts) (T : ℕ)=>if T.Prime then part (Real.log X) T*g (part (Real.log X) T::x) else 0
  let G := fun Z=>sieve (Real.log X) (rescale b F) Z^2
  rw [← Mode.charge_right o X k f G]
  apply ho.charge_mono
  intro x T Z ht _ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (dominates hb ho.loss_nonneg hδ hδ' hη hp hh ht hX.le (hf _ _ ht)) (sq_nonneg _)

theorem short {o : Mode} {b δ η B : ℝ} {k X : ℕ} {g : Parts→ℝ} {F : ℝ→ℝ}
    (hF : GenericShield224.Profile F) (ho : o.Allowed) (hb : 0<b) (hη : 0<η)
    (hδ : 0<δ) (hδ' : δ≤b+o.loss) (hp : ∀ t,0≤g t) (hB : 0≤B)
    (hg : ∀ x : Parts,x.length=k → inBox x → |g (topUp x)|≤B) (hl : 0<Real.log X) :
    (test F b o.loss δ η g).ShortTest o X k {1} δ (B+η) := by
  have hs := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  apply Test.Local.short _ hl (singleton_subset_iff.mpr (mem_insert_self _ _)) (by positivity)
  intro x hx hx' p hp' he
  obtain rfl := mem_singleton.mp hp'
  change pay (b+o.loss) η g x≠0 at he
  have hy : 4*(b+o.loss)<1-x.sum := by
    by_contra hn
    exact he (if_neg hn)
  obtain ⟨hr,_,_⟩ := radius_bounds hb ho.loss_nonneg hδ hδ' hy
  have hr' : 0<radius b o.loss δ x := (by positivity : 0<(49/100)*(b+o.loss)).trans_le hr
  refine ⟨1,1,2*radius b o.loss δ x,2*b,GenericShield224.ctrl aux_info hr',GenericShield224.ctrl hF hb,?_,?_⟩
  · change |pay (b+o.loss) η g x| * _ ≤ _
    rw [one_mul,mul_one,abs_of_nonneg (pay_nn hs hη hp x),pay,if_pos hy]
    exact (mul_le_of_le_one_left (add_nonneg (hp _) hη.le)
      (sub_le_self _ (box_sum_nonneg hx'))).trans (add_le_add_right ((le_abs_self _).trans (hg _ hx hx')) _)
  · rw [coord,part_one]
    unfold radius
    linarith

#print axioms dominates
#print axioms actual
#print axioms short
end EHReflect.Arithmetic.Lower91

noncomputable section
namespace EHReflect.Arithmetic.Lower91
open Short Finset Limit Filter Topology MeasureTheory Moments
open Resolution.Aux224
open Resolution.Sharp (aux_guard224)

theorem value {X k : ℕ} {b loss δ η D : ℝ} {F : ℝ→ℝ} {g : Parts→ℝ}
    (hw : Window X (pre X)) (hb : 0<b) (hl : 0≤loss) (hδ : 0<δ) (hδ' : δ≤b+loss)
    (hη : 0<η) (hp : ∀ t,0≤g t) (hD : 0<D)
    (hs : Sized X ((49/100)*(b+loss)))
    (haux : ∀ r,Sized X r→0≤Test.norm X (Lane.squared (fun t=>aux (t/r))) ∧
      Test.norm X (Lane.squared (fun t=>aux (t/r)))≤(101/100)/r)
    (hF0 : 0≤Test.norm X (GenericShield224.shield F b))
    (hF1 : Test.norm X (GenericShield224.shield F b)≤D/b) :
    (test F b loss δ η g).value X k {1}≤(10*D/b)*probe X k (fun x=>g (topUp x)+η) := by
  rw [test,Test.plain_value]
  apply probe_upper hw.log_pos
  intro x _ hx
  have hh : pay (b+loss) η g x*Test.norm X (head b loss δ x)≤10*(g (topUp x)+η) := by
    unfold pay
    split
    · rename_i hy
      obtain ⟨hr,hry,hu⟩ := radius_bounds hb hl hδ hδ' hy
      have hr' : 0<radius b loss δ x := (by positivity : 0<(49/100)*(b+loss)).trans_le hr
      have hs' := hs.up hr (hu.trans (by linarith [box_sum_nonneg hx]))
      have ha := (haux _ hs').2
      have hgy : 0≤g (topUp x)+η := add_nonneg (hp _) hη.le
      have hY : 0≤1-x.sum := by linarith
      have hcap : (1-x.sum)*((101/100)/radius b loss δ x)≤10 := by
        -- explicit division is paid directly below
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hr').mpr
        linarith
      change (1-x.sum)*(g (topUp x)+η)*Test.norm X (Lane.squared (fun t=>aux (t/radius b loss δ x)))≤_
      calc
        _ ≤ (1-x.sum)*(g (topUp x)+η)*((101/100)/radius b loss δ x) :=
          mul_le_mul_of_nonneg_left ha (mul_nonneg hY hgy)
        _ = ((1-x.sum)*((101/100)/radius b loss δ x))*(g (topUp x)+η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcap hgy
    · rw [zero_mul]
      exact mul_nonneg (by norm_num) (add_nonneg (hp _) hη.le)
  rw [← mul_assoc]
  refine (mul_le_mul hh hF1 hF0 (mul_nonneg (by norm_num) (add_nonneg (hp _) hη.le))).trans_eq ?_
  ring

theorem Away.face {s : ℝ} {g : Parts→ℝ} (hh : Away s g) (hs : 0<s) : OnFace g :=
  fun t ht=>hh t (ht.trans (by positivity))

theorem head_limit {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ} {o : Mode}
    {F : ℝ→ℝ} {b δ D ε : ℝ} {g : Parts→ℝ}
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hF : GenericShield224.Profile F)
    (hD : 0<D) (hFD : energy497 F<D)
    (hδ : 0<δ) (hδ' : δ≤b+o.loss) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in u,GoodBase (S i)) (hb : 0<b) (hb' : b≤1)
    (hs' : (49/100)*(b+o.loss)≤1) (k : ℕ)
    (hc : Continuous g) (hp : ∀ t,0≤g t) (hh : Away (b+o.loss) g) (hε : 0<ε) :
    ∀ᶠ i in u,(o.row (board (S i))).eval (markedGeneric o.a o.c F b k g)≤
      10*D/b*(∫ t,g t ∂simplex k 1)+ε := by
  let P := 10*D/b
  let η := (ε/2)/P
  have hP : 0<P := by unfold P;positivity
  have hη : 0<η := div_pos (half_pos hε) hP
  have hη' : P*η=ε/2 := mul_div_cancel₀ _ hP.ne'
  have hs := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  obtain ⟨B,hB,hg⟩ := (continuous_STest (hc.comp topUp_cont) k).bd
  let J := test F b o.loss δ η g
  have ht : ∀ᶠ i in u,J.ShortTest o (S i) k {1} δ (B+η) :=
    (hS.eventually window_eventual).mono fun _ hw=>short hF ho hb hη hδ hδ' hp hB hg hw.log_pos
  have hv : ∀ᶠ i in u,J.value (S i) k {1}≤P*probe (S i) k (fun x=>g (topUp x)+η) := by
    filter_upwards [hS.eventually window_eventual,
      hS.eventually (sized_eventual (show 0<(49/100)*(b+o.loss) by positivity) hs'),
      hS.eventually aux_guard224,
      hS.eventually (GenericShield224.norm_fixed hF hb hb' le_rfl (sub_pos.mpr hFD))] with i hw hz ha hn
    have heq : energy497 F+(D-energy497 F)=D := by ring
    exact value hw hb ho.loss_nonneg hδ hδ' hη hp hD hz ha hn.1 (heq ▸ hn.2)
  have hu := ((top_plus_limit_at_level he k hc (hh.face hs) η).comp hS).const_mul P
  have hf := Test.observe_upper224_at_level (J:=fun _=>J) (K:=fun _=>{1}) he ho hδ hS hX ht hv hu (half_pos hε)
  filter_upwards [hf,hS.eventually (actual ho hb hδ hδ' hη hc hp hh k F)] with i hi ha
  apply ha.trans
  apply hi.trans_eq
  rw [mul_add,hη',add_assoc,add_halves]

#print axioms value
#print axioms head_limit
end EHReflect.Arithmetic.Lower91

noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology Moments Finset

def quadRowGeneric (a c : Pair→Parts) (F : ℝ→ℝ) (b : ℝ) (n : ℕ) (f : Parts→ℝ) : Pair→ℝ :=
  markedGeneric a c F b n (Lift id firstVal f)+
    markedGeneric a c F b (n+1) (Lift fuse (fun _=>1) f)
def cubeRowGeneric (a c : Pair→Parts) (F : ℝ→ℝ) (b : ℝ) (n : ℕ) (f : Parts→ℝ) : Pair→ℝ :=
  markedGeneric a c F b n (Lift id (fun t=>firstVal t^2) f)+
    markedGeneric a c F b (n+1) (Lift fuse (fun t=>3/2*firstVal t) f)+
    markedGeneric a c F b (n+2) (Lift (fuse∘fuse) (fun _=>1) f)
namespace Mode
def momentGeneric (o : Mode) (D : Board) (F : ℝ→ℝ) (b : ℝ) (k j : ℕ) (f : Parts→ℝ) :=
  o.count D fun Y Z=>(prefixSum D.L k Y fun x T=>f (topUp x)*completed D.L j T)*
    sieve D.L (rescale b F) Z^2

theorem count_quadGeneric {o : Mode} (ho : o.Allowed) (D : Board) (F : ℝ→ℝ) (b : ℝ) (k : ℕ) (f : Parts→ℝ) :
    (o.row D).eval (quadRowGeneric o.a o.c F b k f)=o.momentGeneric D F b k 2 f := by
  rw [quadRowGeneric,Row.add,count_markedGeneric ho,count_markedGeneric ho,← count_add,momentGeneric]
  apply count_congr
  intro Y Z hY _ hL
  rw [← add_mul,ranked_quad hY hL k f]

theorem count_cubeGeneric {o : Mode} (ho : o.Allowed) (D : Board) (F : ℝ→ℝ) (b : ℝ) (k : ℕ) (f : Parts→ℝ) :
    (o.row D).eval (cubeRowGeneric o.a o.c F b k f)=o.momentGeneric D F b k 3 f := by
  rw [cubeRowGeneric,Row.add,Row.add,count_markedGeneric ho,count_markedGeneric ho,count_markedGeneric ho,
    ← count_add,← count_add,momentGeneric]
  apply count_congr
  intro Y Z hY _ hL
  rw [← add_mul,← add_mul,ranked_cube hY hL k f]

theorem moment_trueGeneric (o : Mode) (X k j : ℕ) (F : ℝ→ℝ) (b : ℝ) (g : Parts→ℝ) :
    o.momentGeneric (board X) F b k j g=o.charge X k
      (fun x T Z=>g (topUp x)*(completed (Real.log X) j T*GenericShield224.shieldAt F X b Z)) := by
  rw [momentGeneric,board_L,← Mode.charge_right]
  simp only [mul_assoc]
  rfl
end Mode
#print axioms Mode.count_quadGeneric
#print axioms Mode.count_cubeGeneric
#print axioms Mode.moment_trueGeneric
end EHReflect.Arithmetic

noncomputable section
namespace EHReflect.Arithmetic.Lower91
open Short Finset Limit Filter Topology MeasureTheory Set
def columnGeneric {β : Type*} (a c : Pair→Parts) (F : ℝ→ℝ) (b τ : ℝ) (k : ℕ) (r : Row β Pair) : Row β Parts :=
  {tab := r.tab, w := fun j => r.w j * markedGeneric a c F b k (cap τ) (r.point j), point := fun j => a (r.point j)}

theorem column_evalGeneric {β : Type*} (a c : Pair→Parts) (F : ℝ→ℝ) (b τ : ℝ) (k : ℕ) (r : Row β Pair) (f : Parts→ℝ) :
    (columnGeneric a c F b τ k r).eval f=r.eval (markedGeneric a c F b k (fun l=>cap τ l*f l)) := by
  apply sum_congr rfl
  intro j _
  simp only [columnGeneric,markedGeneric,selectRank]
  split <;> ring

theorem generic_piece_row {β : Type*} {τ : ℝ} (hτ : 0<τ) (r : Row β Pair) (a c : Pair→Parts)
    (F : ℝ→ℝ) (b : ℝ) (k : ℕ) (f : Parts→ℝ) :
    (columnGeneric a c F b τ k r).eval f=∑ i∈range (k+1),r.eval (markedGeneric a c F b k (piece τ k f i)) := by
  rw [column_evalGeneric]
  simp only [Row.eval]
  rw [sum_comm (s:=range (k+1))]
  apply sum_congr rfl
  intro z _
  by_cases ht : (a (r.point z)).length=k+1
  · simp only [markedGeneric,selectRank,if_pos ht,← mul_sum,← sum_mul,pieces_total hτ ht]
  · simp only [markedGeneric,selectRank,if_neg ht,mul_zero,sum_const_zero]


theorem piece_int {δ : ℝ} {f : Parts→ℝ} (hδ : 0 < δ) (hc : Continuous f) (hp : ∀ t, 0 ≤ f t) (k : ℕ) :
    (∑ i ∈ range (k+1), ∫ t, piece δ k f i t ∂simplex k 1) ≤ ∫ t, f t ∂simplex k 1 := by
  have hi (i : ℕ) (_ : i ∈ range (k+1)) :
      Integrable (piece δ k f i) (simplex k 1) :=
    (continuous_STest (piece_cont hδ hc k i) _).integrable le_rfl
  rw [← integral_finset_sum _ (f:=piece δ k f) hi]
  refine le_trans (le_of_eq ?_)
    (integral_mono (continuous_STest ((cap_cont δ).mul hc) _ |>.integrable le_rfl)
      ((continuous_STest hc _).integrable le_rfl)
      (fun t => mul_le_of_le_one_left (hp t) (cap_le δ t)))
  apply integral_congr_ae
  filter_upwards [simplex_ae k 1] with t ht
  exact pieces_total hδ ht.1 f

theorem generic_piece_limit {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ} {o : Mode}
    {F : ℝ→ℝ} {δ b D ε : ℝ} {g : Parts→ℝ}
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hF : GenericShield224.Profile F)
    (hD : 0<D) (hFD : energy497 F<D)
    (hδ : 0<δ) (hδ' : δ≤b+o.loss) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i)) (hb : 0<b) (hb' : b≤1) (hs' : (49/100)*(b+o.loss)≤1) (k : ℕ)
    (hc : Continuous g) (hp : ∀ t,0≤g t) (hε : 0<ε) {j : ℕ} (hj : j∈range (k+1)) :
    ∀ᶠ i in (u : Filter ι),(o.row (board (S i))).eval (markedGeneric o.a o.c F b k (piece (b+o.loss) k g j))≤
      10*D/b*(∫ t,piece (b+o.loss) k g j t ∂simplex k 1)+ε := by
  have hd := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  have hl := piece_cont hd hc k j
  have hv : j≤k := Nat.le_of_lt_succ (mem_range.mp hj)
  have hh := head_limit he ho hF hD hFD hδ hδ' hS hX hb hb' hs' k (hl.comp (back_cont j))
    (fun t=>piece_nn hd hp k j (back j t)) (piece_away hd k j g) hε
  filter_upwards [hh] with i hi
  rw [Arithmetic.back_rowGeneric (o.ordered _) hv,back_simplex hv hl] at hi
  exact hi

theorem generic_column_limited {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ} {o : Mode}
    {F : ℝ→ℝ} {δ b D : ℝ}
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hF : GenericShield224.Profile F)
    (hD : 0<D) (hFD : energy497 F<D)
    (hδ : 0<δ) (hδ' : δ≤b+o.loss) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i)) (hb : 0<b) (hb' : b≤1) (hs' : (49/100)*(b+o.loss)≤1) (k : ℕ) :
    Limited u (fun i=>columnGeneric o.a o.c F b (b+o.loss) k (o.row (board (S i)))) k (10*D/b) := by
  intro g hc hp ε hε
  have hd := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  let η := ε/((k+1:ℕ):ℝ)
  have hη : 0<η := by unfold η;positivity
  have hη' : ((k+1:ℕ):ℝ)*η=ε := mul_div_cancel₀ ε (by positivity)
  have hh : ∀ᶠ i in (u : Filter ι),∀ j∈range (k+1),
    (o.row (board (S i))).eval (markedGeneric o.a o.c F b k (piece (b+o.loss) k g j))≤
      10*D/b*(∫ t,piece (b+o.loss) k g j t ∂simplex k 1)+η :=
    (eventually_all_finset _).mpr fun _ hj=>generic_piece_limit he ho hF hD hFD hδ hδ' hS hX hb hb' hs' k hc hp hη hj
  filter_upwards [hh] with i hi
  rw [generic_piece_row hd]
  apply le_trans (sum_le_sum hi)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,hη']
  have hnn : 0≤10*D/b := by positivity
  exact add_le_add_right (mul_le_mul_of_nonneg_left (piece_int hd hc hp k) hnn) _


def samplesGeneric {ι β : Type*} (R : ι→Row β Pair) (a c : Pair→Parts)
    (F : ℝ→ℝ) (b δ : ℝ) := fun n i=>columnGeneric a c F b δ n (R i)

theorem column_pos {β : Type*} {r : Row β Pair} (hr : r.Pos) {a c : Pair→Parts}
    (ha : Facing a c) (F : ℝ→ℝ) (b δ : ℝ) (k : ℕ) :
    (columnGeneric a c F b δ k r).Pos := by
  intro j hj
  change 0≤r.w j*markedGeneric a c F b k (cap δ) (r.point j)
  apply mul_nonneg (hr _ hj)
  unfold markedGeneric selectRank
  split
  · have hh : 0≤(a (r.point j)).prod := (Moments.pos_product (ha _).1).le
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hh) (cap_nn _ _)) (sq_nonneg _)
  · exact le_rfl

theorem column_box {β : Type*} {r : Row β Pair} {a c : Pair→Parts} (ha : Facing a c)
    (hr : Holds r (fun w=>|(a w).sum-1|≤1)) (F : ℝ→ℝ) (b δ : ℝ) (k : ℕ) :
    Holds (columnGeneric a c F b δ k r) (·∈wordBox (k+1) 0 2) := by
  intro j hj hw
  have ht : r.w j≠0 := fun h=>hw (by simp [columnGeneric,h])
  have hs : (a (r.point j)).sum≤2 := by linarith [(abs_le.mp (hr j hj ht)).2]
  have hp := (ha (r.point j)).1
  have hl : (a (r.point j)).length=k+1 := by
    by_contra h
    exact hw (by simp [columnGeneric,markedGeneric,selectRank,h])
  exact ⟨hl.le,fun x hx=>⟨(hp x hx).le,(List.single_le_sum (fun y hy=>(hp y hy).le) x hx).trans hs⟩⟩

theorem invariant {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair} {a c : Pair→Parts}
    (h : ∀ᶠ j in (u : Filter ι),Ordered (R j) a c) (F : ℝ→ℝ) (b δ : ℝ) (n : ℕ) :
    Invariant u (samplesGeneric R a c F b δ n) n := by
  intro i hi f _
  filter_upwards [h] with j hj
  unfold samplesGeneric
  rw [column_evalGeneric,column_evalGeneric]
  let G := fun l t : Parts=>((n+1).factorial:ℝ)*l.prod*(cap δ l*f l)*(Q (rescale b F) t)^2
  refine Eq.trans ?_ (hj n i hi G)
  congr 1
  funext w
  unfold markedGeneric selectRank
  split
  · next hl =>
      have he := back_perm (show i<(a w).length by omega)
      simp only [G,he.prod_eq,cap_perm δ he,Function.comp_apply]
  · rfl

theorem familyGeneric {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair} {a c : Pair→Parts}
    (h : Basic u R a c) (ha : Facing a c) {F : ℝ→ℝ} {b δ C : ℝ}
    (hC : 0≤C) (hL : ∀ n,Limited u (samplesGeneric R a c F b δ n) n C) :
    ∃ d,Family u (samplesGeneric R a c F b δ) C d := by
  refine family_exists hC hL (fun n=>h.pos.mono fun _ hi=>column_pos hi ha F b δ n)
    (fun n=>⟨_,compact_box (n+1) 0 2,?_⟩) (invariant h.ordered _ _ _)
  exact (h.unit 1 one_pos).mono fun _ hi=>column_box ha hi F b δ n

#print axioms generic_column_limited
#print axioms familyGeneric
end EHReflect.Arithmetic.Lower91

noncomputable section
namespace EHReflect.Arithmetic.Lower91
open Finset Limit Moments MeasureTheory Filter Topology Set

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair} {a c : Pair→Parts}
    {F : ℝ→ℝ} {b δ C : ℝ} {d : Parts→ℝ}

theorem exact_rank {n : ℕ} (h : Family u (samplesGeneric R a c F b δ) C d)
    (hs : unitRows u R a) (hδ : 0<δ) (hn : 50*δ*Four.rankFactor n≤1)
    {g : Parts→ℝ} (hg : Continuous g) :
    Tendsto (fun i=>(R i).eval (markedGeneric a c F b n g)) u (𝓝 (dual n d g)) := by
  apply (h.realizes n _ hg).congr'
  filter_upwards [hs (1/2) (by norm_num)] with i hi
  unfold samplesGeneric
  rw [column_evalGeneric]
  apply sum_congr rfl
  intro j hj
  by_cases hw : (R i).w j=0
  · rw [hw,zero_mul,zero_mul]
  have hsum : 1/2≤(a ((R i).point j)).sum := by linarith [(abs_le.mp (hi j hj hw)).1]
  unfold markedGeneric selectRank
  split
  · next hl=>simp only [cap_full hδ hn hl hsum,one_mul]
  · rfl

theorem head_limitFamily (h : Family u (samplesGeneric R a c F b δ) C d)
    (hs : unitRows u R a) (hδ : 0<δ) {m : ℕ} {s : Parts→Parts} (hmap : HeadMap m s)
    {g f : Parts→ℝ} (hg : Continuous g) (hc : Continuous f) (hf : Large δ f) :
    Tendsto (fun i=>(R i).eval (markedGeneric a c F b m (Lift s g f))) u
      (𝓝 (∫ t,d t*Lift s g f t ∂simplex m 1)) := by
  have ht : Continuous (Lift s g f) :=
    (hg.comp hmap.cont).mul (hc.comp (anchor_cont.comp hmap.cont))
  apply (h.realizes m _ ht).congr'
  filter_upwards [hs δ hδ] with i hi
  unfold samplesGeneric
  rw [column_evalGeneric]
  apply sum_congr rfl
  intro j hj
  by_cases hw : (R i).w j=0
  · rw [hw,zero_mul,zero_mul]
  unfold markedGeneric selectRank
  split
  · next hl=>simp only [head_cap hmap hδ hf g hl (hi j hj hw)]
  · rfl

theorem single (h : Family u (samplesGeneric R a c F b δ) C d)
    (hs : unitRows u R a) (hδ : 0<δ) (n : ℕ)
    {g f : Parts→ℝ} (hg : Continuous g) (hc : Continuous f) (hf : Large δ f) :
    Tendsto (fun i=>(R i).eval (markedGeneric a c F b n (Lift id g f))) u
      (𝓝 (dual n (fun t=>g t*d t) f)) := by
  rw [← dual_id]
  exact head_limitFamily h hs hδ (head_one n) hg hc hf

theorem double (h : Family u (samplesGeneric R a c F b δ) C d)
    (hs : unitRows u R a) (hδ : 0<δ) (n : ℕ)
    {g f : Parts→ℝ} (hg : Continuous g) (hc : Continuous f) (hf : Large δ f) :
    Tendsto (fun i=>(R i).eval (markedGeneric a c F b (n+1) (Lift fuse g f))) u
      (𝓝 (dual n (fun t=>g t*branch 0 d t) f)) := by
  rw [← dual_two (h.tests _) hg hc]
  exact head_limitFamily h hs hδ (head_two n) hg hc hf

theorem triple (h : Family u (samplesGeneric R a c F b δ) C d)
    (hs : unitRows u R a) (hδ : 0<δ) (n : ℕ)
    {f : Parts→ℝ} (hc : Continuous f) (hf : Large δ f) :
    Tendsto (fun i=>(R i).eval (markedGeneric a c F b (n+2) (Lift (fuse∘fuse) (fun _=>1) f))) u
      (𝓝 (dual n (branch 0 (branch 0 d)) f)) := by
  rw [← dual_three (h.tests _) hc]
  exact head_limitFamily h hs hδ (head_three n) continuous_const hc hf

variable (h : Family u (samplesGeneric R a c F b δ) C d)
    (hs : unitRows u R a) (hδ : 0<δ) (n : ℕ) {f : Parts→ℝ}
    (hc : Continuous f) (hf : Large δ f) (M : ℝ)
include h hs hδ hc hf

theorem quadratic :
    Tendsto (fun i=>(R i).eval (quadRowGeneric a c F b n f)-dual n (quadMain M) f)
      u (𝓝 (dual n (quad M d) f)) := by
  have hv : STest (n+1) firstVal := STest.coord _ _
  have hb := (h.tests _).branch_test (Nat.succ_pos n)
  have hm : STest (n+1) (fun t=>2*firstVal t*M) := ((STest.const _ 2).mul hv).mul (STest.const _ M)
  have he := double h hs hδ n (continuous_const (y:=(1:ℝ))) hc hf
  simp only [one_mul] at he
  have h1 := single h hs hδ n firstVal_cont hc hf
  unfold quad
  simp only [quadRowGeneric,Row.add]
  rw [dual_sub ((hv.mul (h.tests _)).add hb) hm hc,dual_add (hv.mul (h.tests _)) hb hc]
  exact (h1.add he).sub_const _

theorem cubical :
    Tendsto (fun i=>(R i).eval (cubeRowGeneric a c F b n f)-dual n (cubeMain M) f)
      u (𝓝 (dual n (cubic M d) f)) := by
  have hv : STest (n+1) firstVal := STest.coord _ _
  have hb := (h.tests _).branch_test (Nat.succ_pos n)
  have hbb := ((h.tests _).branch_test (Nat.succ_pos (n+1))).branch_test (Nat.succ_pos n)
  have hm : STest (n+1) (fun t=>3*firstVal t^2*M) :=
    ((STest.const _ 3).mul (hv.pow 2)).mul (STest.const _ M)
  have hn := (hv.pow 2).mul (h.tests _)
  have hk := ((STest.const _ (3/2)).mul hv).mul hb
  have h1 := single h hs hδ n (firstVal_cont.pow 2) hc hf
  have h2 := double h hs hδ n ((continuous_const (y:=(3/2:ℝ))).mul firstVal_cont) hc hf
  have h3 := triple h hs hδ n hc hf
  unfold cubic
  simp only [cubeRowGeneric,Row.add]
  rw [dual_sub ((hn.add hk).add hbb) hm hc,dual_add (hn.add hk) hbb hc,dual_add hn hk hc]
  exact ((h1.add h2).add h3).sub_const _

#print axioms exact_rank
#print axioms quadratic
#print axioms cubical
end EHReflect.Arithmetic.Lower91
