import EHReflect.SwitchedRows

/-! Endpoint of the analytic reductions before prime progression
estimates: there is no family of rows with these simultaneous bounds. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set

variable {ι β γ η : Type*} {u : Ultrafilter ι}
    {F : ι → Row γ Pair} {G : ι → Row η Pair} {R : ℕ × ι → Row β Pair}
    {M : ℕ → ℝ} {A : ℝ}

def mixedTail (u : Ultrafilter ι) (R : ℕ × ι → Row β Pair) : Prop :=
  ∀ j k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ᶠ m in atTop, ∀ᶠ i in (u : Filter ι),
      (R (m,i)).eval ({w | inner w < ρ}.indicator fun w => |mixed j k w|) ≤ ε

def mixedMain (u : Ultrafilter ι) (R : ℕ × ι → Row β Pair) : Prop :=
  ∀ j k, ∀ᶠ m in atTop, Tendsto (fun i => (R (m,i)).eval (mixed j k)) u (𝓝 1)

theorem rows_impossible (hA : 0 ≤ A)
    (ha : Direction u F R first last M A)
    (hc : Direction u G R last first M A)
    (hn : ∀ᶠ m in atTop, ∀ᶠ i in (u : Filter ι), Holds (R (m,i)) noAtoms)
    (ht : mixedTail u R) (hm : mixedMain u R) : False := by
  let v := Ultrafilter.of (atTop : Filter ℕ)
  have hv : (v : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hp := ha.positive hv
  have hs := ha.unit hv
  have hs' := hc.unit hv
  refine finite_contradiction (P:=200*A) (by positivity) hp
    (nested_eventually.mpr (hn.filter_mono hv)) hs hs'
    ((ha.column hv).openRows hA forwardFacing hp hs)
    ((hc.column hv).openRows hA reverseFacing hp hs')
    (ha.even forwardFacing hv hA) (hc.even reverseFacing hv hA) ?_ ?_
  · intro j k ε he
    obtain ⟨ρ,hρ,hρ',hh⟩ := ht j k ε he
    exact ⟨ρ,hρ,hρ',nested_eventually.mpr (hh.filter_mono hv)⟩
  · intro j k
    exact nested_tendsto (g:=fun _ => 1) ((hm j k).filter_mono hv) tendsto_const_nhds

#print axioms rows_impossible
end EHReflect.Limit
