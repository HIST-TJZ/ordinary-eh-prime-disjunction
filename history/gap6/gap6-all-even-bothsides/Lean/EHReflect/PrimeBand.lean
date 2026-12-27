import EHReflect.PrimeCdf

/-! Exact half-open windows. -/
noncomputable section
namespace EHReflect.Arithmetic

namespace PrimeBand
open Short Finset Filter Topology

def cut (X : ℕ) (a b : ℝ) := (primes X).filter fun p => coord X p ∈ Set.Ioc a b
def integral (X : ℕ) (a b : ℝ) (f : ℝ → ℝ) :=
  ∑ p ∈ cut X a b, primeWt X p * f (coord X p)
def mass (X : ℕ) (a b : ℝ) := ∑ p ∈ cut X a b, primeWt X p

variable {a b c : ℝ} {X p : ℕ}

theorem cut_mem : p ∈ cut X a b ↔ p ∈ primes X ∧ coord X p ∈ Set.Ioc a b := mem_filter

theorem cut_all (hl : 0 < Real.log X) : cut X 0 1 = primes X :=
  filter_true_of_mem fun _ hp => coord_range hl hp

theorem sum_split (X : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℝ → ℝ) :
    integral X a b f + integral X b c f = integral X a c f := by
  have hd : Disjoint (cut X a b) (cut X b c) :=
    disjoint_left.mpr fun _ hp hq => not_lt_of_ge (cut_mem.mp hp).2.2 (cut_mem.mp hq).2.1
  have hh : cut X a b ∪ cut X b c = cut X a c := by
    ext p
    simp only [mem_union,cut_mem,Set.mem_Ioc]
    constructor
    · rintro (⟨hp,hl,hr⟩|⟨hp,hl,hr⟩)
      · exact ⟨hp,hl,hr.trans hbc⟩
      · exact ⟨hp,hab.trans_lt hl,hr⟩
    · rintro ⟨hp,hl,hr⟩
      exact (le_or_gt (coord X p) b).imp (fun e => ⟨hp,hl,e⟩) (fun e => ⟨hp,e,hr⟩)
  rw [integral,integral,integral,← sum_union hd,hh]

theorem mass_eq (X : ℕ) (hab : a ≤ b) : mass X a b = cum X b - cum X a := by
  have hd : Disjoint (cut X a b) (upto X a) :=
    disjoint_left.mpr fun _ hp hq => not_lt_of_ge (mem_filter.mp hq).2 (cut_mem.mp hp).2.1
  have hh : cut X a b ∪ upto X a = upto X b := by
    ext p
    simp only [mem_union,cut_mem,Set.mem_Ioc,upto,mem_filter]
    constructor
    · rintro (⟨hp,_,hr⟩|⟨hp,hl⟩)
      · exact ⟨hp,hr⟩
      · exact ⟨hp,hl.trans hab⟩
    · rintro ⟨hp,hr⟩
      exact (lt_or_ge a (coord X p)).imp (fun e => ⟨hp,e,hr⟩) (fun e => ⟨hp,e⟩)
  rw [mass,cum,cum,← hh,sum_union hd,add_sub_cancel_right]

theorem mass_limit (he : OrdinaryEH) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    Tendsto (fun X => mass X a b) atTop (𝓝 (b-a)) := by
  simp_rw [mass_eq _ hab]
  exact (cum_limit he (ha.trans hab) hb).sub (cum_limit he ha (hab.trans hb))

theorem oscillation {f : ℝ → ℝ} {ε t : ℝ} (h : ∀ x ∈ Set.Ioc a b, |f x - t| ≤ ε)
    (X : ℕ) :
    |integral X a b f - mass X a b * t| ≤ mass X a b * ε := by
  rw [integral,mass,sum_mul,← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro p hp
  rw [← mul_sub,abs_mul,abs_of_nonneg (primeWt_nn _ _)]
  exact mul_le_mul_of_nonneg_left (h _ (cut_mem.mp hp).2) (primeWt_nn _ _)

#print axioms mass_limit
end PrimeBand
end EHReflect.Arithmetic
