import EHReflect.TiltPay
import EHReflect.TiltPrices

/-! Truncation with an explicit exponential tail. The retained lower bound is 3/8 and the upper bound is 1/4. -/
noncomputable section
namespace EHReflect.Resolution.Tilt
open Filter Topology MeasureTheory Limit Four Arithmetic Path Finset Set Tower

variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β}
    {ρ α δ t τ : ℝ} {r j k J L m p n i d : ℕ}

theorem obstruction (f : Front j k J L) (he : Evidence u numericRates δ T)
    (hm : 2 ≤ m) (hw : Window (gap j k J) α r)
    (hd : δ ≤ gap j k J/400) (hb : 2*Path.band m ≤ gap j k J/400)
    (hr : 9*L+6100 ≤ r) (ha : OnlyLow u T m (gap j k J) α r) : False := by
  have hρ := downGap f.order f.space
  have hx := highNumeric hρ hr
  have ht := retained he hm hw hd hb (tailPaid f.order f.boundary) hx ha
  have hf := he.rear false m (at_step hm)
  have hq := retained_bound hw.pos hw.small
    (Eventually.of_forall fun i => trim_retains _ (T.switched m i))
    (hf.pos.mono fun _ hi => trim_pos _ hi)
    ((he.noPair m (at_step hm)).mono fun _ hi => trim_holds _ hi)
    (trim_unit _ hf.unit) (trim_unit _ (he.rear true m (at_step hm)).unit)
    (retained_columns he (at_step hm) hw.small.le hd hb false)
    (retained_columns he (at_step hm) hw.small.le hd hb true)
    gain_numeric (mul_nonneg (by norm_num) numericRates.nn)
    j k (priced_fourth (profile_numeric k)) ht
  linarith only [hq,f.payFirst,f.paySecond]

theorem useRanks (f : Front j k J L) (hw : Window (gap j k J) α r)
    (hr : 9*L+6100 ≤ r) (hb : 2*Path.band m ≤ gap j k J/400)
    (h : RanksBudget numericRates α m p t τ)
    (hn : 64 ≤ n) (hd : rad n ≤ Path.width m) (hd' : rad n ≤ Path.width p)
    (β : Type*) (u : Ultrafilter ℕ) :
    Refutes β u numericRates n := by
  refine ⟨hn,?_⟩
  intro T he
  have hx : rad n ≤ gap j k J/400 :=
    hd.trans ((Path.width_band h.m_ge).trans
      (by linarith only [hb,Path.band_pos h.m_ge]))
  exact obstruction f he h.m_ge hw hx hb hr (lowPaid h hw hb he hd hd')

structure Size (L r i d : ℕ) : Prop where
  high : 9*L+6100 ≤ r
  low : r ≤ 2^(i+1)
  product : (L+1)*r ≤ (i+1)*2^(i+1)
  rho : L ≤ d
  cost : 6100+4*i ≤ d
  room : 2*(i+1)*2^(i+1)+2*2^(i+1)+(i+1)+5 ≤ d
  index : 1 ≤ i

theorem Size.large (h : Size L r i d) : 10 ≤ d := by have := h.cost; omega

theorem Size.box (h : Size L r i d) :
    Box (2^d) (Four.dy i) := by
  have hh := h.cost
  have hd := h.large
  have hl : 1024 ≤ (2:ℕ)^d :=
    le_trans (by decide : 1024 ≤ (2:ℕ)^10) (pow_le_pow_right₀ (by decide) hd)
  have hi : Four.dy i < 1 := by
    apply lt_of_le_of_lt ((upDy i).raise (by have := h.index;omega : -(i:ℤ) ≤ -1)).hi
    norm_num
  have hy := downDy i
  exact ⟨hl,hi,fromPower hy hd (by omega),fromPower (dyRoom h.room) hd le_rfl,
    toPower (upRank hy) hd (by omega),toPower upA hd (by omega),
    toPower upT5.squareCost hd (by omega),toPower upShield hd (by omega),
    toPower (upEven hy) hd (by omega),toPower upOdd hd (by omega)⟩

theorem Size.rough (h : Size L r i d) (hρ : Down 2 ρ (-L)) :
    2*Path.band (bulk (2^d)) ≤ ρ/400 := by
  have v := h.box.smallConst (by norm_num : (0:ℝ) ≤ 400) (by norm_num)
  have w := h.box.smallConst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have u := fromPower hρ h.large (by have := h.rho;omega)
  exact (w.mul h.box.upBand).le (u.div v (by norm_num)) (by decide)

theorem Size.window (h : Size L r i d) (f : Front j k J L) :
    Window (gap j k J) (Four.dy i) r :=
  windowDy (downGap f.order f.space) (gap_range _ _ _).2 h.low h.product

theorem Size.refutation (h : Size L r i d) (f : Front j k J L)
    (β : Type*) (u : Ultrafilter ℕ) :
    Refutes β u numericRates (stepIndex (2^d)) :=
  useRanks f (h.window f) h.high (h.rough (downGap f.order f.space)) h.box.ranks
    (stepGe h.box.two) h.box.firstStep (stepWidth _).le β u

#print axioms obstruction
#print axioms Size.refutation

end EHReflect.Resolution.Tilt
