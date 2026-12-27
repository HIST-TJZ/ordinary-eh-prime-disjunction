import EHReflect.WinLimit

/-! Passage from an exact finite switching equality to the rank-one
mass of a switched column, with the order of limits fixed. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set Moments Four

variable {ι β γ : Type*} {u : Ultrafilter ι} {R : ι → Row β Pair} {F : ι → Row γ Pair}
    {a c : Pair → Parts} {d e : Parts → ℝ} {b δ C D r : ℝ}

def linked (F : Row γ Pair) (R : Row β Pair) (a c : Pair → Parts) (b r : ℝ) :=
  R.eval (marked a c b 0 (fun _ => 1))*switchWindow r =
    F.eval (marked first last b 1 (payment r))

theorem Family.atom (h : Family u (samples R a c b δ) C d)
    (hs : unitRows u R a) (hδ : 0 < δ) (hd : 50*δ*rankFactor 0 ≤ 1) :
    Tendsto (fun i => (R i).eval (marked a c b 0 (fun _ => 1))) u (𝓝 (d [1])) := by
  have he := h.exact hs hδ hd (fun _ => 1) continuous_const
  simpa only [simplex_atom zero_lt_one,integral_dirac,mul_one] using he

theorem Family.product (h : Family u (samples R a c b δ) C d)
    (hs : unitRows u R a) (hδ : 0 < δ) {n : ℕ} (hd : 50*δ*rankFactor n ≤ 1) :
    Tendsto (fun i => (R i).eval (marked a c b n List.prod)) u (𝓝 (productMass d n)) := by
  rw [productMass,show (fun l : Parts => l.prod*d l) = fun l => d l*l.prod from funext
    fun l => mul_comm _ _]
  exact h.exact hs hδ hd _ List.continuous_prod

theorem Family.noFirst (h : Family u (samples R a c b δ) C d)
    (hn : ∀ᶠ i in (u : Filter ι), Holds (R i) (fun w => (a w).length ≠ 1)) :
    d [1] = 0 := by
  have he := h.realizes 0 (fun _ => 1) continuous_const
  simp only [simplex_atom zero_lt_one,integral_dirac,mul_one] at he
  apply tendsto_nhds_unique he
  apply tendsto_const_nhds.congr'
  filter_upwards [hn] with i hi
  unfold samples
  rw [column_eval]
  symm
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hw : (R i).w j = 0
  · rw [hw,zero_mul]
  simp [marked,hi j hj hw]

theorem Family.window (h : Family u (samples F first last b b) C d)
    (hs : unitRows u F first) (hp : ∀ᶠ i in (u : Filter ι), (F i).Pos)
    (hb : 0 < b) (hd : 50*b*rankFactor 1 ≤ 1) (hr : 0 < r) (hr' : r ≤ 1/12) :
    Tendsto (fun i => (F i).eval (marked first last b 1 (payment r))) u
      (𝓝 (switchMoment d r)) := by
  have hp' : ∀ᶠ i in (u : Filter ι), (samples F first last b b 1 i).Pos :=
    hp.mono fun _ hi => column_pos hi forwardFacing b b 1
  apply ((h.realizes 1).window (h.tests _) hp' hr hr').congr'
  exact (hs (1/2) (by norm_num)).mono fun _ hi => column_full hi hb hd _

theorem Family.link (h : Family u (samples F first last b b) C d)
    (he : Family u (samples R a c b δ) D e)
    (hs : unitRows u F first) (ht : unitRows u R a)
    (hp : ∀ᶠ i in (u : Filter ι), (F i).Pos)
    (hb : 0 < b) (hd : 50*b*rankFactor 1 ≤ 1) (hr : 0 < r) (hr' : r ≤ 1/12)
    (hδ : 0 < δ) (he₀ : 50*δ*rankFactor 0 ≤ 1)
    (hl : ∀ᶠ i in (u : Filter ι), linked (F i) (R i) a c b r) :
    e [1] * switchWindow r = switchMoment d r :=
  tendsto_nhds_unique (((he.atom ht hδ he₀).mul_const _).congr' hl)
    (h.window hs hp hb hd hr hr')

#print axioms Family.link
#print axioms Family.noFirst
end EHReflect.Limit
