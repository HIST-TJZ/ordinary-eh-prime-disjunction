import EHReflect.PrimeSets

/-! The total absolute expansion of a bounded number of arithmetic
sieve slots is polynomial in the logarithm. -/
noncomputable section
namespace EHReflect.Short
open Finset

variable {P : Finset ℕ} {X : ℕ}

theorem down_divisors (n : ℕ) : Down n.divisors := by
  intro m hm
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hm
  exact ⟨Nat.pos_of_dvd_of_pos hd hn.bot_lt,fun _ e => Nat.mem_divisors.mpr ⟨e.trans hd,hn⟩⟩

theorem subset_mass (hp : Primes P) (hx : ∀ p ∈ P, p ≤ X) :
    ∑ S ∈ P.powerset, 1/(val S:ℝ) ≤ 18*logOne X := by
  have hA : ∀ n ∈ (val P).divisors, n.primeFactors ⊆ P := by
    intro n hn p h
    obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hn
    rw [← val_factors hp]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,
      (Nat.dvd_of_mem_primeFactors h).trans hd,hn⟩
  have hl := logOne_ge X
  have hc : cost P ≤ 4*logOne X := (prime_cost hp hx).trans (by unfold logOne; linarith)
  have hh := wt_bound (down_divisors _) hp hA (by linarith) hc
  have hs : P.powerset.image val ⊆ (val P).divisors := by
    intro n hn
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hn
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset S P id (mem_powerset.mp hS),
      (val_pos hp).ne'⟩
  rw [← sum_image (s:=P.powerset) (g:=val) (f:=fun n : ℕ => 1/(n:ℝ))
    (fun _ ha _ hb => val_inj hp ha hb)]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (hh.trans ?_)
  linarith

theorem euler_le (hp : Primes P) (hx : ∀ p ∈ P, p ≤ X) :
    ∏ p ∈ P, (1+1/(p:ℝ)) ≤ 18*logOne X := by
  rw [prod_one_add]
  simp only [one_div,prod_inv_distrib]
  simpa only [val,Nat.cast_prod,one_div] using subset_mass hp hx

theorem euler_power (hp : Primes P) (hx : ∀ p ∈ P, p ≤ X) (k : ℕ) :
    ∏ p ∈ P, (1+(k:ℝ)/p) ≤ (18*logOne X)^k := by
  refine le_trans ?_ (pow_le_pow_left₀ (prod_nonneg (fun _ _ => by positivity))
    (euler_le hp hx) k)
  rw [← prod_pow]
  apply prod_le_prod (fun _ _ => by positivity)
  intro p _
  rw [show (k:ℝ)/p = k*(1/(p:ℝ)) by ring]
  exact one_add_mul_le_pow (by linarith [show 0 ≤ 1/(p:ℝ) by positivity]) k

#print axioms euler_power
end EHReflect.Short
