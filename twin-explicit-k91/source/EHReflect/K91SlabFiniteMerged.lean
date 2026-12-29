import EHReflect.K91SlabScalarMerged
import EHReflect.PieceSum
noncomputable section
namespace EHReflect.Resolution.K91
open EHReflect EHReflect.Limit EHReflect.Moments Filter Topology MeasureTheory Finset Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def coord (w : Pair) (i : ℕ) : ℝ := (first w).getD i 0
def liveRank (w : Pair) : Prop :=
  (first w).length=3 ∧ (d:ℝ)≤coord w 0 ∧ coord w 0≤2*(d:ℝ) ∧
  (t:ℝ)<(first w).prod ∧ (tau:ℝ)≤least (last w)
def slabMask (j : ℕ) (o : Bool) (w : Pair) : Prop :=
  liveRank w ∧ (slabU j:ℝ)≤ min (coord w 1) (coord w 2) ∧
  min (coord w 1) (coord w 2)<(slabU (j+1):ℝ) ∧
  (if o then coord w 2<coord w 1 else coord w 1≤coord w 2)
def regularMask (w : Pair) : Prop :=
  liveRank w ∧ 1/64≤ min (coord w 1) (coord w 2)
def maskedCore (p : Pair→Prop) (k : ℕ) (w : Pair) : ℝ := by
  classical
  exact if p w then 6*(first w).prod^k else 0

def slabTest (j : ℕ) (l : Parts) : ℝ :=
  slabG j (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)
def slabOriented (j : ℕ) (o : Bool) : Parts→ℝ :=
  if o then (slabTest j ∘ back 2) ∘ back 1 else slabTest j
def regularTest (l : Parts) : ℝ := (l.getD 0 0 * l.getD 1 0 * l.getD 2 0)^2

theorem triple_of_length {l : Parts} (h : l.length=3) : ∃ x y z, l=[x,y,z] := by
  cases l with
  | nil => simp at h
  | cons x l =>
    cases l with
    | nil => simp at h
    | cons y l =>
      cases l with
      | nil => simp at h
      | cons z l =>
        cases l with
        | nil => exact ⟨x,y,z,rfl⟩
        | cons q l => simp at h
theorem eval_mono_holds {β : Type*} {r : Row β Pair} (hp : r.Pos)
    {p : Pair→Prop} (hs : Holds r p) {F G : Pair→ℝ}
    (h : ∀ w,p w→F w≤G w) : r.eval F≤r.eval G := by
  apply Finset.sum_le_sum
  intro b hb
  by_cases hw : r.w b=0
  · simp [hw]
  · exact mul_le_mul_of_nonneg_left (h _ (hs b hb hw)) (hp b hb)

theorem slabTest_cont (j : ℕ) : Continuous (slabTest j) := by
  unfold slabTest slabG
  fun_prop

theorem oriented_eval {β : Type*} {r : Row β Pair} (ho : Ordered r first last)
    (j : ℕ) (o : Bool) (b : ℝ) :
  r.eval (marked first last b 2 (slabOriented j o)) =
    r.eval (marked first last b 2 (slabTest j)) := by
  cases o
  · rfl
  · change r.eval (marked first last b 2 ((slabTest j ∘ back 2) ∘ back 1))=_
    rw [Arithmetic.back_row ho (by decide : 1≤2),Arithmetic.back_row ho (by decide : 2≤2)]

theorem slab_point_mask (j : ℕ) (hj : j<52) (o : Bool) (k : ℕ)
    (hk : k=1 ∨ k=2) {ε : ℝ} (he : 0<ε) :
    ∃ η>0, ∀ w : Pair, slabMask j o w →
      |(first w).sum-1|≤η →
      maskedCore (slabMask j o) k w ≤
        ((1+ε)*(if k=1 then lowPrice j else weightedPrice j)) *
          marked first last (f:ℝ) 2 (slabOriented j o) w := by
  obtain ⟨η,hη,hpt⟩ := slab_point j hj he
  refine ⟨η,hη,?_⟩
  intro w hw hsum
  have hwcopy := hw
  obtain ⟨hLive,hu,huy,ho⟩ := hw
  obtain ⟨hlen,hd,hdx,hP,htau⟩ := hLive
  obtain ⟨x,y,z,hxyz⟩ := triple_of_length hlen
  have hpos : posList (first w) := w.1.2
  rw [hxyz] at hpos
  have hx : 0<x := hpos x (by simp)
  have hy : 0<y := hpos y (by simp)
  have hz : 0<z := hpos z (by simp)
  have hsum' : |x+y+z-1|≤η := by
    simpa [hxyz,List.sum_cons,add_assoc] using hsum
  simp only [coord,hxyz,List.getD_cons_zero,List.getD_cons_succ] at hd hdx hu huy ho
  have hf : (0:ℝ)<(f:ℝ) := by norm_num [f]
  have hf1 : (f:ℝ)≤1 := by norm_num [f]
  have hft : (f:ℝ)≤(tau:ℝ) := by norm_num [f,tau]
  have hsq := square_rough hf hf1 (hft.trans htau)
  have hp : 0≤6*(x*y*z) := by positivity
  have hp' : 0≤6*(x*z*y) := by positivity
  classical
  simp only [maskedCore,if_pos hwcopy]
  rw [marked,if_pos (by omega : (first w).length=2+1),hsq,mul_one,hxyz]
  norm_num [Nat.factorial,List.prod_cons]
  cases o with
  | false =>
    simp at ho
    rw [min_eq_left ho] at hu huy
    rw [slabU_step_real] at huy
    have hh := hpt x y z hx hy hz hd hdx hu huy.le hsum'
    simp [slabOriented,slabTest]
    rcases hk with rfl|rfl
    · simp
      calc
        _ = 6*(x*y*z)*1 := by ring
        _ ≤ 6*(x*y*z)*((1+ε)*lowPrice j*slabG j x y z) := mul_le_mul_of_nonneg_left hh.1 hp
        _ = _ := by ring
    · norm_num
      calc
        _ = 6*(x*y*z)*(x*y*z) := by ring
        _ ≤ 6*(x*y*z)*((1+ε)*weightedPrice j*slabG j x y z) := mul_le_mul_of_nonneg_left hh.2 hp
        _ = _ := by ring
  | true =>
    simp at ho
    rw [min_eq_right ho.le] at hu huy
    rw [slabU_step_real] at huy
    have hsum'' : |x+z+y-1|≤η := by convert hsum' using 1; ring_nf
    have hh := hpt x z y hx hz hy hd hdx hu huy.le hsum''
    simp [slabOriented,slabTest,back]
    rcases hk with rfl|rfl
    · simp
      calc
        _ = 6*(x*z*y)*1 := by ring
        _ ≤ 6*(x*z*y)*((1+ε)*lowPrice j*slabG j x z y) := mul_le_mul_of_nonneg_left hh.1 hp'
        _ = _ := by ring
    · norm_num
      calc
        _ = 6*(x*z*y)*(x*z*y) := by ring
        _ ≤ 6*(x*z*y)*((1+ε)*weightedPrice j*slabG j x z y) := mul_le_mul_of_nonneg_left hh.2 hp'
        _ = _ := by ring


theorem regular_point_mask (k : ℕ) (hk : k=1 ∨ k=2) {ε : ℝ} (he : 0<ε) :
    ∃ η>0, ∀ w : Pair, regularMask w →
      |(first w).sum-1|≤η →
      maskedCore regularMask k w ≤
        ((1+ε)^(if k=1 then 2 else 1)*(if k=1 then regLowPrice else regWeightedPrice)) *
          marked first last (f:ℝ) 2 regularTest w := by
  obtain ⟨η,hη,hpt⟩ := regular_point he
  refine ⟨η,hη,?_⟩
  intro w hw hsum
  have hwcopy := hw
  obtain ⟨hLive,hu⟩ := hw
  obtain ⟨hlen,hd,hdx,hP,htau⟩ := hLive
  obtain ⟨x,y,z,hxyz⟩ := triple_of_length hlen
  have hpos : posList (first w) := w.1.2
  rw [hxyz] at hpos
  have hx : 0<x := hpos x (by simp)
  have hy : 0<y := hpos y (by simp)
  have hz : 0<z := hpos z (by simp)
  have hsum' : |x+y+z-1|≤η := by simpa [hxyz,List.sum_cons,add_assoc] using hsum
  simp only [coord,hxyz,List.getD_cons_zero,List.getD_cons_succ] at hd hdx hu
  obtain ⟨huy,huz⟩ := le_min_iff.mp hu
  have hh := hpt x y z hx hd hdx huy huz hsum'
  have hf : (0:ℝ)<(f:ℝ) := by norm_num [f]
  have hf1 : (f:ℝ)≤1 := by norm_num [f]
  have hft : (f:ℝ)≤(tau:ℝ) := by norm_num [f,tau]
  have hsq := square_rough hf hf1 (hft.trans htau)
  have hp : 0≤6*(x*y*z) := by positivity
  classical
  simp only [maskedCore,if_pos hwcopy]
  rw [marked,if_pos (by omega : (first w).length=2+1),hsq,mul_one,hxyz]
  norm_num [Nat.factorial,List.prod_cons,regularTest]
  rcases hk with rfl|rfl
  · norm_num
    calc
      _ = 6*(x*y*z)*1 := by ring
      _ ≤ 6*(x*y*z)*((1+ε)^2*regLowPrice*(x*y*z)^2) := mul_le_mul_of_nonneg_left hh.1 hp
      _ = _ := by ring
  · norm_num
    calc
      _ = 6*(x*y*z)*(x*y*z) := by ring
      _ ≤ 6*(x*y*z)*((1+ε)*regWeightedPrice*(x*y*z)^2) := mul_le_mul_of_nonneg_left hh.2 hp
      _ = _ := by ring

theorem regularTest_cont : Continuous regularTest := by unfold regularTest; fun_prop



theorem live_cover (w : Pair) (h : liveRank w) (hs : (first w).sum≤2) :
    regularMask w ∨ ∃ j<52, ∃ o : Bool, slabMask j o w := by
  have hcopy:=h
  obtain ⟨hlen,hd,hdx,hprod,htau⟩ := h
  obtain ⟨x,y,z,hxyz⟩ := triple_of_length hlen
  have hpos : posList (first w) := w.1.2
  rw [hxyz] at hpos
  have hx:0<x:=hpos x (by simp)
  have hy:0<y:=hpos y (by simp)
  have hz:0<z:=hpos z (by simp)
  have hmin : (slabU 0:ℝ)< min y z := min_pos_of_product hx hy hz
    (by simpa [coord,hxyz] using hdx)
    (by simpa [hxyz,List.sum_cons,add_assoc] using hs)
    (by simpa [hxyz,List.prod_cons,mul_assoc] using hprod)
  by_cases hcut : (1/64:ℝ)≤ min y z
  · left
    exact ⟨hcopy,by simpa [coord,hxyz] using hcut⟩
  · right
    have hcut' : min y z < (slabU 52:ℝ) := by rw [slabU_end_real];exact lt_of_not_ge hcut
    obtain ⟨j,hj,hl,hu⟩:=slab_partition hmin.le hcut'
    use j,hj
    by_cases hyz : y≤z
    · exact ⟨false,hcopy,by simpa [coord,hxyz] using hl,by simpa [coord,hxyz] using hu,by simpa [coord,hxyz] using hyz⟩
    · exact ⟨true,hcopy,by simpa [coord,hxyz] using hl,by simpa [coord,hxyz] using hu,by simpa [coord,hxyz] using lt_of_not_ge hyz⟩

theorem maskedCore_nn (p : Pair→Prop) (k : ℕ) (w : Pair) : 0≤ maskedCore p k w := by
  classical
  unfold maskedCore
  split
  · exact mul_nonneg (by norm_num) (pow_nonneg (pos_product w.1.2).le _)
  · exact le_rfl

theorem cover_point (w : Pair) (hs : (first w).sum≤2) (k : ℕ) :
    maskedCore liveRank k w ≤
    (∑ j∈range 52, (maskedCore (slabMask j false) k w+maskedCore (slabMask j true) k w))+
      maskedCore regularMask k w := by
  classical
  have hsum0 : 0≤∑ j∈range 52, (maskedCore (slabMask j false) k w+maskedCore (slabMask j true) k w) :=
    Finset.sum_nonneg fun j _=>add_nonneg (maskedCore_nn _ _ _) (maskedCore_nn _ _ _)
  by_cases h : liveRank w
  · rcases live_cover w h hs with hreg|⟨j,hj,o,ho⟩
    · have he : maskedCore liveRank k w=maskedCore regularMask k w := by simp [maskedCore,h,hreg]
      rw [he]
      linarith
    · have he : maskedCore liveRank k w=maskedCore (slabMask j o) k w := by simp [maskedCore,h,ho]
      rw [he]
      have hh : maskedCore (slabMask j o) k w≤ maskedCore (slabMask j false) k w+maskedCore (slabMask j true) k w := by
        cases o
        · exact le_add_of_nonneg_right (maskedCore_nn _ _ _)
        · exact le_add_of_nonneg_left (maskedCore_nn _ _ _)
      have hsum : maskedCore (slabMask j false) k w+maskedCore (slabMask j true) k w ≤ (∑ i∈range 52,(maskedCore (slabMask i false) k w+maskedCore (slabMask i true) k w)) :=
        Finset.single_le_sum (f:=fun i=>maskedCore (slabMask i false) k w+maskedCore (slabMask i true) k w)
          (fun i _=>add_nonneg (maskedCore_nn _ _ _) (maskedCore_nn _ _ _)) (mem_range.mpr hj)
      exact hh.trans (hsum.trans (le_add_of_nonneg_right (maskedCore_nn _ _ _)))
  · simp [maskedCore,h]
    exact add_nonneg hsum0 (maskedCore_nn _ _ _)


theorem oriented_marked_nn (j : ℕ) (o : Bool) (b : ℝ) (w : Pair) :
    0≤ marked first last b 2 (slabOriented j o) w := by
  unfold marked
  split
  · next hl =>
      obtain ⟨x,y,z,hxyz⟩:=triple_of_length (by omega : (first w).length=3)
      have hpos : posList (first w) := w.1.2
      rw [hxyz] at hpos
      have hx:0<x:=hpos x (by simp)
      have hy:0<y:=hpos y (by simp)
      have hz:0<z:=hpos z (by simp)
      have hn:=slabNorm_pos (slabN j)
      have htest : 0≤slabOriented j o (first w) := by
        rw [hxyz]
        cases o <;> simp [slabOriented,slabTest,back,slabG] <;> positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pos_product w.1.2).le) htest) (square_nn _ _)
  · rfl

theorem slab_row_approx {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
    (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos) (hs : unitRows u R first)
    (ho : ∀ᶠ i in (u:Filter ι),Ordered (R i) first last)
    (j : ℕ) (hj : j<52) (o : Bool) (k : ℕ) (hk:k=1∨k=2) (ε : ℝ) (he:0<ε) :
    ∀ᶠ i in (u:Filter ι),
      (R i).eval (maskedCore (slabMask j o) k) ≤
      (1+ε)*(if k=1 then lowPrice j else weightedPrice j) *
        (R i).eval (marked first last (f:ℝ) 2 (slabTest j)) := by
  obtain ⟨η,hη,hpoint⟩:=slab_point_mask j hj o k hk he
  filter_upwards [hp,hs η hη,ho] with i hip his hio
  rw [←oriented_eval hio j o (f:ℝ),←Row.smul]
  apply eval_mono_holds hip his
  intro w hw
  classical
  change maskedCore (slabMask j o) k w ≤ (1+ε)*(if k=1 then lowPrice j else weightedPrice j) *
    marked first last (f:ℝ) 2 (slabOriented j o) w
  by_cases h : slabMask j o w
  · exact hpoint w h hw
  · rw [maskedCore,if_neg h]
    have hc : 0≤(if k=1 then lowPrice j else weightedPrice j) := by split <;> first | exact (lowPrice_pos j).le | exact (weightedPrice_pos j).le
    exact mul_nonneg (mul_nonneg (by linarith) hc) (oriented_marked_nn j o (f:ℝ) w)

theorem regular_row_approx {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
    (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos) (hs : unitRows u R first)
    (k : ℕ) (hk:k=1∨k=2) (ε : ℝ) (he:0<ε) :
    ∀ᶠ i in (u:Filter ι),
      (R i).eval (maskedCore regularMask k) ≤
      (1+ε)^(if k=1 then 2 else 1)*(if k=1 then regLowPrice else regWeightedPrice) *
        (R i).eval (marked first last (f:ℝ) 2 regularTest) := by
  obtain ⟨η,hη,hpoint⟩:=regular_point_mask k hk he
  filter_upwards [hp,hs η hη] with i hip his
  rw [←Row.smul]
  apply eval_mono_holds hip his
  intro w hw
  classical
  change maskedCore regularMask k w ≤ (1+ε)^(if k=1 then 2 else 1)*(if k=1 then regLowPrice else regWeightedPrice)*
    marked first last (f:ℝ) 2 regularTest w
  by_cases h : regularMask w
  · exact hpoint w h hw
  · rw [maskedCore,if_neg h]
    have hc : 0≤(if k=1 then regLowPrice else regWeightedPrice) := by
      unfold regLowPrice regWeightedPrice
      have := cutP_pos
      split <;> positivity
    have hn:=marked_nn forwardFacing (f:ℝ) 2 (f:=regularTest) (fun l _=>sq_nonneg _) w
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hc) hn



theorem row_cover {β:Type*} (r:Row β Pair) (hp:r.Pos) (hs:Holds r (fun w=>(first w).sum≤2)) (k:ℕ) :
  r.eval (maskedCore liveRank k) ≤
    (∑ j∈range 52,(r.eval (maskedCore (slabMask j false) k)+r.eval (maskedCore (slabMask j true) k)))+r.eval (maskedCore regularMask k) := by
  have h:=eval_mono_holds hp hs (fun w hw=>cover_point w hw k)
  refine h.trans (le_of_eq ?_)
  unfold Row.eval
  simp only [mul_add,sum_add_distrib,mul_sum]
  congr 1
  rw [sum_comm (s:=r.tab) (t:=range 52),sum_comm (s:=r.tab) (t:=range 52)]

theorem slab_aggregate {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
    (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos) (hs : unitRows u R first)
    (k : ℕ) (hk:k=1∨k=2)
    (hslab : ∀ j<52, ∀ o : Bool, ∀ ε>0, ∀ᶠ i in (u:Filter ι),
      (R i).eval (maskedCore (slabMask j o) k) ≤
      (if k=1 then (slabLow j (slabC j) (slabN j):ℝ) else (slabWeighted j (slabC j) (slabN j):ℝ))/2+ε)
    (hregular : ∀ ε>0, ∀ᶠ i in (u:Filter ι),
      (R i).eval (maskedCore regularMask k) ≤ (if k=1 then (regLow:ℝ) else (regWeighted:ℝ))+ε) :
    ∀ᶠ i in (u:Filter ι), (R i).eval (maskedCore liveRank k) ≤
      if k=1 then (LUpper:ℝ) else (JUpper:ℝ) := by
  let P := fun j => if k=1 then (slabLow j (slabC j) (slabN j):ℝ) else (slabWeighted j (slabC j) (slabN j):ℝ)
  let Q := if k=1 then (regLow:ℝ) else (regWeighted:ℝ)
  let B := if k=1 then (LUpper:ℝ) else (JUpper:ℝ)
  have hB : (∑ j∈range 52,P j)+Q < B := by
    have hl : (lowSum:ℝ)<(LUpper:ℝ) := by exact_mod_cast slabLow_strict
    have hj : (weightedSum:ℝ)<(JUpper:ℝ) := by exact_mod_cast slabWeighted_strict
    unfold lowSum at hl
    unfold weightedSum at hj
    push_cast at hl hj
    rcases hk with rfl|rfl <;> simp [P,Q,B] <;> assumption
  let ε := (B-((∑ j∈range 52,P j)+Q))/106
  have he : 0<ε := div_pos (sub_pos.mpr hB) (by norm_num)
  have hrows : ∀ᶠ i in (u:Filter ι), ∀ j∈range 52,
      (R i).eval (maskedCore (slabMask j false) k)+(R i).eval (maskedCore (slabMask j true) k)≤P j+2*ε := by
    rw [Filter.eventually_all_finset]
    intro j hj
    filter_upwards [hslab j (mem_range.mp hj) false ε he,hslab j (mem_range.mp hj) true ε he] with i hf ht
    change _≤P j/2+ε at hf ht
    linarith
  filter_upwards [hp,hs 1 one_pos,hrows,hregular ε he] with i hi hu hrows hreg
  have hU : Holds (R i) (fun w=>(first w).sum≤2) := fun b hb hw=>by
    have := (abs_le.mp (hu b hb hw)).2
    linarith
  have h:=row_cover (R i) hi hU k
  have hsum:=sum_le_sum hrows
  have hconst : (∑ j∈range 52,(2*ε:ℝ))=104*ε := by simp; ring
  have hsum' : (∑ j∈range 52,((R i).eval (maskedCore (slabMask j false) k)+(R i).eval (maskedCore (slabMask j true) k))) ≤ (∑ j∈range 52,P j)+104*ε := hsum.trans (le_of_eq (by rw [sum_add_distrib,hconst]))
  change _≤Q+ε at hreg
  change _≤B
  unfold ε at hreg hsum'
  linarith only [h,hsum',hreg,hB]


#print axioms slab_row_approx
#print axioms regular_row_approx
#print axioms slab_aggregate
end EHReflect.Resolution.K91
