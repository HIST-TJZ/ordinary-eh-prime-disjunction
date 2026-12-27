import EHReflect.MovedAbsolute
import EHReflect.PowerEnd

/-! All margins for the quadratic and cubic rows.
The power index does not enter the support calculation. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology Moments

structure PowerDomain (o : Mode) (b : ℝ) (k : ℕ) (D : ℝ) (g : Parts → ℝ) : Prop where
  mode : o.Allowed
  pos : 0 < b
  small : b+o.loss < 1/12
  cont : Continuous g
  nn : ∀ t, 0 ≤ g t
  away : Large (b+o.loss) g
  bounded : PrefixBound (g ∘ topUp) k D

variable {o : Mode} {b D : ℝ} {k X : ℕ} {g : Parts → ℝ}

theorem domain_exists (ho : o.Allowed) (hb : 0 < b) (hl : b+o.loss < 1/12) (k : ℕ)
    (hc : Continuous g) (hp : ∀ t, 0 ≤ g t) (hh : Large (b+o.loss) g) :
    ∃ D, PowerDomain o b k D g := by
  obtain ⟨D,hD,hd⟩ := (continuous_STest (hc.comp topUp_cont) k).bd
  exact ⟨D,ho,hb,hl,hc,hp,hh,fun _ => hp _,hD,hd⟩

namespace PowerDomain

variable (p : PowerDomain o b k D g)
include p

theorem slack : 0 < b+o.loss := add_pos_of_pos_of_nonneg p.pos p.mode.loss_nonneg
theorem le : b ≤ 1 := by linarith only [p.small,p.mode.loss_nonneg]
theorem span : 0 < cutoff b o.loss := mul_pos (by norm_num : (0:ℝ) < 4) p.slack
theorem span_two : 2*cutoff b o.loss < 1 := by
  rw [cutoff]
  linarith only [p.small]

theorem high {x : Parts} (hx : (g ∘ topUp) x ≠ 0) :
    50*cutoff b o.loss < 1-x.sum := by
  have ht := lt_of_not_ge (mt (p.away (topUp x)) hx)
  rw [top_first] at ht
  rw [cutoff]
  linarith only [ht]

theorem face : OnFace g := fun t ht =>
  p.away _ (ht.trans (mul_nonneg (by norm_num) p.slack.le))

theorem room : ∀ᶠ X in atTop, GoodBase (X) →
    AbsRoom o X k (b+o.loss) b (2*cutoff b o.loss) D (g ∘ topUp) := by
  filter_upwards [p.mode.stage p.slack,room_eventual
    (mul_pos (by norm_num : (0:ℝ)<2) p.span) p.span_two,
    sized_eventual p.pos p.le] with X hs hr hz hX
  refine ⟨hs hX,hr,hz,p.bounded,?_⟩
  intro x _ _ hx
  have hh := p.high hx
  rw [cutoff] at hh ⊢
  linarith only [hh,p.pos,p.mode.loss_nonneg]

theorem linear_width (x : Parts) :
    x.sum + (1-x.sum-cutoff b o.loss) + 2*b ≤ 1-o.loss-(b+o.loss) := by
  rw [cutoff]
  linarith only [p.pos,p.mode.loss_nonneg]

#print axioms room
end PowerDomain
end EHReflect.Arithmetic
