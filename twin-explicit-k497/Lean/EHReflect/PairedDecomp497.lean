import EHReflect.PairedRaw497

noncomputable section
namespace EHReflect.Short
open Finset

abbrev smooth497 (X w : ℕ) := avoid X (large X w)
abbrev rough497 (X w : ℕ) := avoid X (below w)

theorem prod_pow_pos497 {P : Finset ℕ} (hP : Primes P) (k : ℕ → ℕ) :
    0 < ∏ p ∈ P, p ^ k p := by
  exact prod_pos fun p hp => pow_pos (hP p hp).pos _

theorem prod_pow_factors497 {P : Finset ℕ} (hP : Primes P) (k : ℕ → ℕ) :
    (∏ p ∈ P, p ^ k p).primeFactors ⊆ P := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hpp := hP p (mem_insert_self _ _)
    have hP' : Primes P := fun q hq => hP q (mem_insert_of_mem hq)
    rw [prod_insert hp,Nat.primeFactors_mul (pow_ne_zero _ hpp.ne_zero) (prod_pow_pos497 hP' k).ne']
    apply union_subset
    · by_cases hk : k p = 0
      · rw [hk,pow_zero,Nat.primeFactors_one]; exact empty_subset _
      · rw [Nat.primeFactors_pow _ hk,hpp.primeFactors]
        exact singleton_subset_iff.mpr (mem_insert_self _ _)
    · exact (ih hP').trans (subset_insert _ _)

theorem smooth_rough_split497 {X w n : ℕ} (hn : n ∈ Icc 1 X) :
    ∃ a ∈ smooth497 X w, ∃ r ∈ rough497 X w, a*r=n := by
  classical
  let P := n.primeFactors.filter (fun p => p≤w)
  let R := n.primeFactors.filter (fun p => ¬p≤w)
  let a := ∏ p ∈ P, p ^ n.factorization p
  let r := ∏ p ∈ R, p ^ n.factorization p
  have hp : Primes P := fun p he => Nat.prime_of_mem_primeFactors (mem_filter.mp he).1
  have hr : Primes R := fun p he => Nat.prime_of_mem_primeFactors (mem_filter.mp he).1
  have hapos : 0 < a := prod_pow_pos497 hp _
  have hrpos : 0 < r := prod_pow_pos497 hr _
  have hnp := (mem_Icc.mp hn).1
  have hne : n ≠ 0 := by omega
  have hprod : a*r=n := by
    change (∏ p ∈ P, p ^ n.factorization p) * (∏ p ∈ R, p ^ n.factorization p) = n
    rw [show P = n.primeFactors.filter (fun p => p≤w) from rfl, show R = n.primeFactors.filter (fun p => ¬p≤w) from rfl,
      prod_filter_mul_prod_filter_not]
    have he := Nat.factorization_prod_pow_eq_self hne
    rw [Finsupp.prod,Nat.support_factorization] at he
    exact he
  have haX : a≤X := (Nat.le_of_dvd (by omega : 0<n) (hprod ▸ dvd_mul_right a r)).trans (mem_Icc.mp hn).2
  have hrX : r≤X := (Nat.le_of_dvd (by omega : 0<n) (hprod ▸ dvd_mul_left r a)).trans (mem_Icc.mp hn).2
  have ha : a ∈ smooth497 X w := by
    apply avoid_mem.mpr
    refine ⟨⟨hapos,haX⟩,?_⟩
    intro p he hpd
    have hpm := Nat.mem_primeFactors.mpr ⟨prime_large X w p he,hpd,hapos.ne'⟩
    have hP := prod_pow_factors497 hp (fun p => n.factorization p) hpm
    exact not_le_of_gt (large_mem.mp he).2.2 (mem_filter.mp hP).2
  have hs : r ∈ rough497 X w := by
    apply avoid_mem.mpr
    refine ⟨⟨hrpos,hrX⟩,?_⟩
    intro p he hpd
    have hpm := Nat.mem_primeFactors.mpr ⟨prime_below w p he,hpd,hrpos.ne'⟩
    have hR := prod_pow_factors497 hr (fun p => n.factorization p) hpm
    exact (mem_filter.mp hR).2 (below_mem.mp he).2
  exact ⟨a,ha,r,hs,hprod⟩

theorem smooth_rough_coprime497 {X w a r : ℕ} (ha : a ∈ smooth497 X w)
    (hr : r ∈ rough497 X w) : a.Coprime r := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h
  have hpa := hpd.trans (Nat.gcd_dvd_left a r)
  have hpr := hpd.trans (Nat.gcd_dvd_right a r)
  have hpm := Nat.mem_primeFactors.mpr ⟨hp,hpa,(show 0<a from (avoid_mem.mp ha).1.1).ne'⟩
  have hbelow := avoid_large ha hpm
  exact (avoid_mem.mp hr).2 p hbelow hpr

theorem smooth_rough_inj497 {X w a r c s : ℕ} (ha : a∈smooth497 X w) (hr : r∈rough497 X w)
    (hc : c∈smooth497 X w) (hs : s∈rough497 X w) (he : a*r=c*s) : a=c ∧ r=s := by
  have h₀ : a∣c := (smooth_rough_coprime497 ha hs).dvd_of_dvd_mul_right (he ▸ dvd_mul_right a r)
  have h₁ : c∣a := (smooth_rough_coprime497 hc hr).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right c s)
  have hac := Nat.dvd_antisymm h₀ h₁
  exact ⟨hac, Nat.eq_of_mul_eq_mul_left (avoid_mem.mp ha).1.1 (hac.symm ▸ he)⟩

theorem smooth_rough_sum497 {X w : ℕ} (f : ℕ → ℝ) :
    ∑ ar ∈ (smooth497 X w ×ˢ rough497 X w).filter (fun z=>z.1*z.2≤X), f (ar.1*ar.2) =
      ∑ n ∈ Icc 1 X, f n := by
  classical
  refine sum_bij (fun ar _=>ar.1*ar.2) ?_ ?_ ?_ (fun _ _=>rfl)
  · intro ar har
    obtain ⟨ha,hr⟩ := mem_product.mp (mem_filter.mp har).1
    exact mem_Icc.mpr ⟨Nat.mul_pos (avoid_mem.mp ha).1.1 (avoid_mem.mp hr).1.1,(mem_filter.mp har).2⟩
  · intro x hx y hy he
    obtain ⟨ha,hr⟩ := mem_product.mp (mem_filter.mp hx).1
    obtain ⟨hc,hs⟩ := mem_product.mp (mem_filter.mp hy).1
    exact Prod.ext_iff.mpr (smooth_rough_inj497 ha hr hc hs he)
  · intro n hn
    obtain ⟨a,ha,r,hr,he⟩ := smooth_rough_split497 (w:=w) hn
    exact ⟨(a,r),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hr⟩, he ▸ (mem_Icc.mp hn).2⟩,he⟩

#print axioms prod_pow_factors497
#print axioms smooth_rough_split497
#print axioms smooth_rough_coprime497
#print axioms smooth_rough_inj497
#print axioms smooth_rough_sum497
end EHReflect.Short
