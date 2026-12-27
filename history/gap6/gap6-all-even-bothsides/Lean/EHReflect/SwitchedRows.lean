import EHReflect.ForwardRows

/-! Both orientations share the same switched rows and the same
inner ultrafilter. The opposite forward measures need not coincide. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set Moments Path

variable {ι β γ : Type*} {u : Ultrafilter ι} {v : Ultrafilter ℕ}
    {F : ι → Row γ Pair} {R : ℕ × ι → Row β Pair}
    {a c : Pair → Parts} {M : ℕ → ℝ} {A : ℝ}

def atWidth (R : ℕ × ι → Row β Pair) (m : ℕ) := fun i => R (m,i)

structure Direction (u : Ultrafilter ι) (F : ι → Row γ Pair)
    (R : ℕ × ι → Row β Pair) (a c : Pair → Parts) (M : ℕ → ℝ) (A : ℝ) : Prop where
  prior : Forward u F M A
  base : ∀ᶠ m in atTop, Basic u (atWidth R m) a c
  est : ∀ᶠ m in atTop, Fixed u (atWidth R m) a c (width m) (2*band m) (M m) A
  link : ∀ᶠ m in atTop, ∀ᶠ i in (u : Filter ι), linked (F i) (R (m,i)) a c (width m) (band m)
  aux : ∀ (n : ℕ) (b : ℝ), 0 < b → 100*b*Four.rankFactor n ≤ 1 →
    ∀ᶠ m in atTop, Limited u (samples (atWidth R m) a c b (b+2*band m) n) n (A/b)

theorem Direction.positive (h : Direction u F R a c M A)
    (hv : (v : Filter ℕ) ≤ atTop) :
    ∀ᶠ i in (nested v u : Filter (ℕ × ι)), (R i).Pos :=
  nested_eventually.mpr <| (h.base.filter_mono hv).mono fun _ hi => hi.pos

theorem Direction.unit (h : Direction u F R a c M A)
    (hv : (v : Filter ℕ) ≤ atTop) : unitRows (nested v u) R a :=
  fun ε he => nested_eventually.mpr <| (h.base.filter_mono hv).mono fun _ hi => hi.unit ε he

theorem Direction.column (h : Direction u F R a c M A)
    (hv : (v : Filter ℕ) ≤ atTop) : ColumnBound (nested v u) R a c A := by
  intro n b hb hd f hf hp ε he
  have hz : Tendsto (fun m => 50*(b+2*band m)*Four.rankFactor n) atTop
      (𝓝 (50*b*Four.rankFactor n)) := by
    simpa using (((band_zero.const_mul 2).const_add b).const_mul 50).mul_const (Four.rankFactor n)
  have h₀ : 50*b*Four.rankFactor n < 1 := by linarith
  rw [nested_eventually]
  apply Filter.Eventually.filter_mono hv
  filter_upwards [h.base,h.aux n b hb hd,hz.eventually (gt_mem_nhds h₀),
    eventually_ge_atTop 2] with m hm hh hl h₂
  have hδ : 0 < b+2*band m := add_pos hb (mul_pos (by norm_num) (band_pos h₂))
  exact hh.exact hm.unit hδ hl.le _ hf hp _ he

theorem Direction.choose (h : Direction u F R a c M A) (ha : Facing a c) :
    ∃ e : ℕ → Parts → ℝ, ∀ᶠ m in atTop,
      Family u (samples (atWidth R m) a c (width m) (changeWidth m)) (A/width m) (e m) ∧
      Completion (e m) (M m) (width m) (2*band m) A := by
  refine choose_eventual (p:=fun (m : ℕ) (e : Parts → ℝ) =>
    Family u (samples (atWidth R m) a c (width m) (changeWidth m)) (A/width m) e ∧
      Completion e (M m) (width m) (2*band m) A) ?_
  filter_upwards [h.base,h.est,eventually_ge_atTop 2] with m hm he h₂
  exact fixed_density (change_pos h₂) he.main ha hm.pos hm.unit hm.ordered he.upper he.poly

theorem Direction.even (h : Direction u F R a c M A) (ha : Facing a c)
    (hv : (v : Filter ℕ) ≤ atTop) (hA : 0 ≤ A) :
    evenRows (nested v u) R a := by
  obtain ⟨d,hd⟩ := h.prior.zero hA
  obtain ⟨e,he⟩ := h.choose ha
  refine marked_even (d:=d) (e:=e) (M:=M) hv ha (h.positive hv) hA ?_ ?_
  · filter_upwards [hd,he,h.link,h.base,rank_eventually width_zero 1,
      rank_eventually change_zero 0,eventually_ge_atTop 2] with m h₁ h₂ hl hm hw ht h₃
    exact ⟨h₁.2.1,h₁.2.2,h₁.1.link h₂.1 h.prior.base.unit hm.unit h.prior.base.pos
      (width_pos h₃) hw (band_pos h₃) (band_limit h₃) (change_pos h₃) ht hl,h₂.2⟩
  · intro n
    filter_upwards [he,h.base,rank_eventually change_zero n,eventually_ge_atTop 2]
      with m hem hm ht h₂
    exact hem.1.product hm.unit (change_pos h₂) ht

#print axioms Direction.even
#print axioms Direction.column
end EHReflect.Limit
