import EHReflect.ThirdTail
import EHReflect.SwitchRows

/-! The forward projection: a fixed-width vanishing statement derived
by first taking the arithmetic limit and only then letting the width vary. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set Moments Path

theorem choose_eventual {α β : Type*} [Nonempty β] {L : Filter α} {p : α → β → Prop}
    (h : ∀ᶠ x in L, ∃ y, p x y) : ∃ f : α → β, ∀ᶠ x in L, p x (f x) := by
  classical
  let f := fun x => if h : ∃ y, p x y then Classical.choose h else Classical.arbitrary β
  refine ⟨f,?_⟩
  filter_upwards [h] with x hx
  simpa only [f,dif_pos hx] using Classical.choose_spec hx

def changeWidth (m : ℕ) := width m + 2*band m

theorem change_zero : Tendsto changeWidth atTop (𝓝 0) := by
  simpa only [changeWidth,mul_zero,add_zero] using width_zero.add (band_zero.const_mul 2)

theorem change_pos {m : ℕ} (hm : 2 ≤ m) : 0 < changeWidth m :=
  add_pos (width_pos hm) (mul_pos (by norm_num) (band_pos hm))

theorem rank_eventually {v : ℕ → ℝ} (h : Tendsto v atTop (𝓝 0)) (n : ℕ) :
    ∀ᶠ m in atTop, 50*v m*Four.rankFactor n ≤ 1 := by
  have he : Tendsto (fun m => 50*v m*Four.rankFactor n) atTop (𝓝 0) := by
    simpa using (h.const_mul 50).mul_const (Four.rankFactor n)
  exact (he.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le

structure Basic (u : Ultrafilter ι) (R : ι → Row β Pair) (a c : Pair → Parts) : Prop where
  pos : ∀ᶠ i in (u : Filter ι), (R i).Pos
  unit : unitRows u R a
  ordered : ∀ᶠ i in (u : Filter ι), Ordered (R i) a c

structure Fixed (u : Ultrafilter ι) (R : ι → Row β Pair) (a c : Pair → Parts)
    (b τ M A : ℝ) : Prop where
  main : 0 ≤ M ∧ M ≤ A/b
  upper : UpperRanks u R a c b τ A
  poly : PolynomialRows u R a c b τ M A

structure Forward (u : Ultrafilter ι) (F : ι → Row β Pair) (M : ℕ → ℝ) (A : ℝ) : Prop where
  base : Basic u F first last
  other : unitRows u F last
  absent : ∀ᶠ i in (u : Filter ι), Holds (F i) (fun w => (first w).length ≠ 1)
  est : ∀ᶠ m in atTop, Fixed u F first last (width m) 0 (M m) A ∧ ThirdTail u F (width m)

variable {ι β : Type*} {u : Ultrafilter ι} {F : ι → Row β Pair} {M : ℕ → ℝ} {A : ℝ}

theorem Forward.choose (h : Forward u F M A) :
    ∃ d : ℕ → Parts → ℝ, ∀ᶠ m in atTop,
      Family u (samples F first last (width m) (width m)) (A/width m) (d m) ∧
      Completion (d m) (M m) (width m) 0 A ∧ d m [1] = 0 := by
  refine choose_eventual (p:=fun (m : ℕ) (d : Parts → ℝ) =>
    Family u (samples F first last (width m) (width m)) (A/width m) d ∧
      Completion d (M m) (width m) 0 A ∧ d [1] = 0) ?_
  filter_upwards [h.est,eventually_ge_atTop 2] with m hm h₂
  have hδ : 0 < width m + 0 := by simpa using width_pos h₂
  obtain ⟨d,hd,hc⟩ := fixed_density hδ hm.1.main forwardFacing h.base.pos h.base.unit
    h.base.ordered hm.1.upper hm.1.poly
  rw [add_zero] at hd
  exact ⟨d,hd,hc,hd.noFirst h.absent⟩

theorem Forward.zero (h : Forward u F M A) (hA : 0 ≤ A) :
    ∃ d : ℕ → Parts → ℝ, ∀ᶠ m in atTop,
      Family u (samples F first last (width m) (width m)) (A/width m) (d m) ∧
      Completion (d m) (M m) (width m) 0 A ∧
      ∀ᵐ t ∂simplex 2 1, d m t = 0 := by
  obtain ⟨d,hd⟩ := h.choose
  have hz := odd_product_zero hA (hd.mono fun _ hi => hi.2) 2 ⟨1,rfl⟩
  have hh : ∀ᶠ m in atTop, Tendsto (fun i => (F i).eval (third (width m)))
      u (𝓝 (productMass (d m) 2)) := by
    filter_upwards [hd,rank_eventually width_zero 2,eventually_ge_atTop 2] with m hm h₁ h₂
    exact hm.1.product h.base.unit (width_pos h₂) h₁
  refine ⟨d,?_⟩
  filter_upwards [hd,h.est,hh] with m hm he ht
  refine ⟨hm.1,hm.2.1,product_detects hm.2.1.basic hm.2.1.positive ?_⟩
  exact he.2.vanish h.base.pos h.other hz (product_nonneg hm.2.1.positive 2) ht hh

#print axioms Forward.zero
end EHReflect.Limit
