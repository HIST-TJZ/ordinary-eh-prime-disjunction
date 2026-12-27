import EHReflect.PrimeRange
import EHReflect.Extension
import EHReflect.ResidueArray

/-! Ordinary prime counts at the two integer endpoints suffice for
each fixed arithmetic configuration. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Short Finset

def primeSum (o : Mode) (X m : ℕ) (f : ℕ → ℝ) :=
  ∑ p ∈ o.primeInterval X m, Real.log p * f (o.pull X m p)

def endsError (o : Mode) (X m q : ℕ) :=
  maxErr (o.rightEnd X m) q + maxErr (o.leftEnd X m) q

variable {o : Mode} {X m : ℕ} {U V : Finset ℕ}

theorem endsError_nn (o : Mode) (X m q : ℕ) : 0 ≤ o.endsError X m q :=
  add_nonneg (maxErr_nonneg _ _) (maxErr_nonneg _ _)

theorem primeSum_add (o : Mode) (X m : ℕ) (f g : ℕ → ℝ) :
    o.primeSum X m (fun n => f n + g n) = o.primeSum X m f + o.primeSum X m g := by
  simp only [primeSum,mul_add,sum_add_distrib]

theorem primeSum_mul (o : Mode) (X m : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    o.primeSum X m (fun n => c * f n) = c * o.primeSum X m f := by
  rw [primeSum,primeSum,mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

theorem primeSum_sum (o : Mode) (X m : ℕ) {α : Type*} (I : Finset α) (f : α → ℕ → ℝ) :
    o.primeSum X m (fun n => ∑ i ∈ I, f i n) = ∑ i ∈ I, o.primeSum X m (f i) := by
  simp only [primeSum,mul_sum]
  rw [sum_comm]

theorem primeSum_congr (h : o.Location X m) {f g : ℕ → ℝ}
    (he : ∀ n p, p ∈ o.primeInterval X m → Central X n → o.On X m n p → f n = g n) :
    o.primeSum X m f = o.primeSum X m g := by
  apply sum_congr rfl
  intro p hp
  have hh := h.on_interval (prime_interval.mp hp).1
  rw [he _ _ hp hh.1 hh.2]

theorem primeSum_abs (o : Mode) (X m : ℕ) (f : ℕ → ℝ) :
    |o.primeSum X m f| ≤ o.primeSum X m (fun n => |f n|) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  rw [abs_mul,abs_of_nonneg (Real.log_natCast_nonneg p)]

theorem primeSum_mono (h : o.Location X m) {f g : ℕ → ℝ}
    (he : ∀ n p, p ∈ o.primeInterval X m → Central X n → o.On X m n p → f n ≤ g n) :
    o.primeSum X m f ≤ o.primeSum X m g := by
  apply sum_le_sum
  intro p hp
  have hh := h.on_interval (prime_interval.mp hp).1
  exact mul_le_mul_of_nonneg_left (he _ _ hp hh.1 hh.2) (Real.log_natCast_nonneg p)

theorem primeSum_class (h : o.Location X m) (f : ℕ → ℝ) (a q : ℕ)
    (he : ∀ n p, Central X n → o.On X m n p → f n = if p % q = a then 1 else 0) :
    o.primeSum X m f = thetaAP (o.rightEnd X m) q a - thetaAP (o.leftEnd X m) q a := by
  rw [thetaAP,thetaAP,← sum_Ico_eq_sub _ (Nat.succ_le_succ h.end_bounds.2.1),
    Nat.Ico_succ_succ,primeSum,primeInterval,sum_filter]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hn,ho⟩ := h.on_interval hp
  rw [he _ _ hn ho]
  by_cases h₁ : p.Prime <;> by_cases h₂ : p % q = a <;> simp [h₁,h₂]

theorem Clean.AP (hc : o.Clean X m U V) (h : o.Location X m) :
    |o.primeSum X m (fun n => o.event X n U V) - o.volume X m / tot (U ∪ V)| ≤
      o.endsError X m (Short.val (U ∪ V)) := by
  obtain ⟨a,ha,had,he⟩ := hc.reduced_residue
  have he' : ∀ n p, Central X n → o.On X m n p →
      o.event X n U V = if p % Short.val (U ∪ V) = a then 1 else 0 := by
    intro n p hn hp
    simp only [event_eq,he n p hn hp]
  rw [primeSum_class h _ _ _ he',← val_totient hc.prime,volume,sub_div,
    sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (le_maxErr ha had) (le_maxErr ha had))

#print axioms Clean.AP
end EHReflect.Arithmetic.Mode
