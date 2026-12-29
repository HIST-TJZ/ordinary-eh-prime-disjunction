import EHReflect.MixedActual

/-! After the two absolute tails and the upper ranks, only the
quadratic and cubic completion estimates remain in the reduction. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology

variable {ι : Type*} {S : ι → ℕ} {u : Ultrafilter ι}

def ActualPowers (u : Ultrafilter ι) (S : ι → ℕ) :=
  ∀ A₀ : ℝ, ∃ A : ℝ, A₀ ≤ A ∧ ∀ (o : Mode), o.Allowed → ∀ b : ℝ, 0 < b →
    b+o.loss < 1/12 → PolynomialRows u (fun i => o.row (board (S i))) o.a o.c b o.loss
      (common u S b) A

theorem fixed_from_power (he : OrdinaryEH) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i)) (hp : ActualPowers u S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (o : Mode), o.Allowed → ∀ b : ℝ, 0 < b →
      b+o.loss < 1/12 → Fixed u (fun i => o.row (board (S i))) o.a o.c b o.loss
        (common u S b) A := by
  obtain ⟨B,hB,hM⟩ := common_limit u S hS
  obtain ⟨C,hC⟩ := shield_exists
  obtain ⟨A,hA,hh⟩ := hp (max B (4*C^2))
  have h₁ := (le_max_left _ _).trans hA
  have h₂ := (le_max_right _ _).trans hA
  refine ⟨A,hB.trans h₁,?_⟩
  intro o ho b hb hl
  have hb' : b ≤ 1 := by linarith only [hl,ho.loss_nonneg]
  have hm := (hM b hb hb').1
  exact ⟨⟨hm.1,hm.2.trans (div_le_div_of_nonneg_right h₁ hb.le)⟩,
    rank_upper he ho hC hS hX hb hb' h₂,hh o ho b hb hl⟩

theorem no_bad_from_power (he : OrdinaryEH) (hS : Tendsto S u atTop)
    (bad : ∀ i, Bad (S i)) (hp : ActualPowers u S) : False := by
  have hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i) := Eventually.of_forall fun i => (bad i).1
  obtain ⟨A,hA,hh⟩ := fixed_from_power he hS hX hp
  refine Board.incompatible (E:=fun i => board (S i)) (u:=u) (M:=common u S)
    hS bad hA ?_ ?_ (mixed_tail he hS hX) (mixed_main he hS hX)
  · intro s b hb hl
    exact ⟨hh (.direct s) trivial b hb (by simpa [Mode.loss] using hl),
      third_tail he hS hX s hb hl⟩
  · intro s b d hb hd hl
    exact hh (.reverse s d) ⟨hd,by linarith⟩ b hb hl

theorem conclusion_from_powers (he : OrdinaryEH)
    (hp : ∀ (u : Ultrafilter ℕ) (S : ℕ → ℕ), Tendsto S u atTop →
      (∀ᶠ i in (u : Filter ℕ), GoodBase (S i)) → ActualPowers u S) :
    GapTwo ∨ AdjacentGoldbach := by
  apply disjunction_of_no_bad_sequence
  intro S hS bad
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hv : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have ht := hS.mono_left hv
  exact no_bad_from_power he ht bad
    (hp u S ht (Eventually.of_forall fun i => (bad i).1))

#print axioms conclusion_from_powers
end EHReflect.Arithmetic
