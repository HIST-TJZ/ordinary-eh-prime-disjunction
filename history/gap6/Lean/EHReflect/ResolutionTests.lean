import EHReflect.ResolutionLimit
import EHReflect.Board

/-! A purely abstract family of tests at positive resolution.
No predicate about primes or the truth of an EH estimate occurs in
the obstruction. The row entries and weights can be arbitrary. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Topology Limit Path Arithmetic

structure Rates where
  A : ℝ
  thirdCost : ℕ → ℝ
  pairCost : ℕ → ℕ → ℝ
  nn : 0 ≤ A

structure Tables (β : Type*) where
  forward : Bool → ℕ → Row β Pair
  switched : ℕ → ℕ → Row β Pair
  mean : ℕ → ℝ

def Step (m : ℕ) : Prop := 2 ≤ m ∧ changeWidth m < 1/12

theorem step_eventually : ∀ᶠ m in atTop, Step m :=
  (eventually_ge_atTop 2).and (change_zero.eventually (gt_mem_nhds (by norm_num)))

theorem Step.small {m : ℕ} (h : Step m) : width m < 1/12 := by
  have ht := h.2
  unfold changeWidth at ht
  linarith [band_pos h.1]

def edge (j k : ℕ) : ℝ := min (Four.width j) (Four.width k) / 5
def gap (j k J : ℕ) : ℝ := edge j k * (Four.dy J)^2 / 4

theorem edge_pos (j k : ℕ) : 0 < edge j k :=
  div_pos (lt_min (Four.width_pos _) (Four.width_pos _)) (by norm_num)

theorem edge_first (j k : ℕ) : 5*edge j k ≤ Four.width j := by
  unfold edge
  linarith only [min_le_left (Four.width j) (Four.width k)]

theorem edge_last (j k : ℕ) : 5*edge j k ≤ Four.width k := by
  unfold edge
  linarith only [min_le_right (Four.width j) (Four.width k)]

theorem edge_lt (j k : ℕ) : edge j k < 1 := by
  linarith only [edge_first j k,Four.width_le j]

theorem gap_range (j k J : ℕ) : 0 < gap j k J ∧ gap j k J < 1 := by
  have hp := edge_pos j k
  have hz := Four.dy_pos J
  have hs := pow_le_one₀ hz.le (Four.dy_le J) (n:=2)
  unfold gap
  exact ⟨by positivity,by nlinarith [edge_lt j k]⟩

def absPair (j k J : ℕ) :=
  {w : Pair | inner w < gap j k J}.indicator fun w => |mixed j k w|

/-- Resolution δ restricts only the support margins in the progression
estimates. In particular the rank bound is required for every fixed
rank and the log-saving constants need not be uniform in that rank. -/
structure Evidence {β : Type*} (u : Ultrafilter ℕ) (r : Rates) (δ : ℝ)
    (T : Tables β) : Prop where
  front : ∀ s, Basic u (T.forward s) first last
  other : ∀ s, unitRows u (T.forward s) last
  absent : ∀ s, ∀ᶠ i in (u : Filter ℕ), Holds (T.forward s i) (fun w => (first w).length ≠ 1)
  rear : ∀ s m, Step m → Basic u (T.switched m) (choice s) (choice (!s))
  noPair : ∀ m, Step m → ∀ᶠ i in (u : Filter ℕ), Holds (T.switched m i) noAtoms
  link : ∀ s m, Step m → ∀ᶠ i in (u : Filter ℕ),
    linked (T.forward s i) (T.switched m i) (choice s) (choice (!s)) (width m) (band m)
  forward_fixed : ∀ s m, Step m → δ ≤ width m →
    Fixed u (T.forward s) first last (width m) 0 (T.mean m) r.A
  reverse_fixed : ∀ s m, Step m → δ ≤ width m →
    Fixed u (T.switched m) (choice s) (choice (!s)) (width m) (2*band m) (T.mean m) r.A
  auxiliary : ∀ s m, Step m → ∀ b : ℝ, 0 < b → δ ≤ b → b+2*band m < 1/12 →
    UpperRanks u (T.switched m) (choice s) (choice (!s)) b (2*band m) r.A
  smallThird : δ ≤ 1/64 → ∀ s m, Step m → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/64 →
    ∀ᶠ i in (u : Filter ℕ),
      (T.forward s i).eval ((tiny ρ).indicator (third (width m))) ≤
        6*(ρ/width m)^2*r.thirdCost m
  main : ∀ j k, δ ≤ edge j k → ∀ m, Step m → 2*band m ≤ edge j k →
    Tendsto (fun i => (T.switched m i).eval (mixed j k)) u (𝓝 1)
  smallPair : ∀ j k, δ ≤ edge j k → ∀ m, Step m → 2*band m ≤ edge j k →
    ∀ J, ∀ᶠ i in (u : Filter ℕ),
      (T.switched m i).eval (absPair j k J) ≤ 8*Four.dy J*r.pairCost j k

#print axioms gap_range
end EHReflect.Resolution
