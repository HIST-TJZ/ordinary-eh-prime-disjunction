import EHReflect.ABudgetMassSharp
noncomputable section
namespace EHReflect.Short
open Finset

theorem prime_cost3 {P : Finset ℕ} {Y : ℕ} (hp : Primes P) (hY : ∀ p ∈ P, p ≤ Y) :
    ∑ p ∈ P, Real.log p / ((p:ℝ)-1) ≤ 3*Real.log Y := by
  classical
  have h (p : ℕ) (hm : p ∈ P) : Real.log p / ((p:ℝ)-1) ≤
      (5/4:ℝ)*(Real.log p/p) + (if p=2 then (3/8:ℝ)*Real.log Y else 0) +
      (if p=3 then (1/12:ℝ)*Real.log Y else 0) := by
    have hL := Real.log_natCast_nonneg p
    have hY' := Real.log_le_log (by exact_mod_cast (hp p hm).pos) (by exact_mod_cast hY p hm : (p:ℝ)≤Y)
    by_cases h2 : p=2
    · subst p
      norm_num at *
      linarith
    by_cases h3 : p=3
    · subst p
      norm_num at *
      linarith
    have hge : 5≤p := by
      have h4 : p≠4 := by intro he; subst p; exact (by decide : ¬Nat.Prime 4) (hp 4 hm)
      have hh := (hp p hm).two_le
      omega
    have hge' : (5:ℝ)≤p := by exact_mod_cast hge
    have hpos : (0:ℝ)<p := by positivity
    rw [if_neg h2,if_neg h3,add_zero,add_zero,← mul_div_assoc]
    apply (div_le_div_iff₀ (by linarith) hpos).mpr
    nlinarith [mul_nonneg hL (show 0≤(p:ℝ)-5 by linarith)]
  have hs := sum_le_sum h
  simp only [sum_add_distrib,←mul_sum] at hs
  have h2 : (∑ p ∈ P, if p=2 then (3/8:ℝ)*Real.log Y else 0) ≤ (3/8:ℝ)*Real.log Y := by
    rw [sum_ite_eq']
    split <;> first | exact le_rfl | positivity
  have h3 : (∑ p ∈ P, if p=3 then (1/12:ℝ)*Real.log Y else 0) ≤ (1/12:ℝ)*Real.log Y := by
    rw [sum_ite_eq']
    split <;> first | exact le_rfl | positivity
  have ha := prime_log_le hp hY
  linarith [Real.log_natCast_nonneg Y]

theorem cost_below3 (w : ℕ) : cost (below w) ≤ 3*Real.log w :=
  prime_cost3 (prime_below w) fun _ h => (below_mem.mp h).2

theorem Window.mass_extra10 {X w : ℕ} {U : Finset ℕ} (h : Window X w) (hu : U ⊆ large X w)
    (hl : Real.log (val U) ≤ Real.log X) : mass X (large X w \ U) ≤ 10*Real.log w := by
  have hp : Primes (below w ∪ U) := fun p e =>
    (mem_union.mp e).elim (prime_below w p) (fun he => prime_large X w _ (hu he))
  have hd : Disjoint (below w) U := disjoint_left.mpr fun _ ha hb =>
    (not_le_of_gt (large_mem.mp (hu hb)).2.2) (below_mem.mp ha).2
  have he : cost (below w ∪ U) ≤ 4*Real.log w := by
    rw [cost,sum_union hd]
    exact (add_le_add (cost_below3 w) (h.cost_extra hu hl)).trans (by linarith [h.lower])
  refine (mass_bound_sharp hp (fun _ e => avoid_sdiff e) (by linarith [h.lower]) he).trans ?_
  linarith [h.lower]



#print axioms prime_cost3
#print axioms Window.mass_extra10
end EHReflect.Short
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt
open scoped ContDiff

variable {X w : ℕ} {U : Finset ℕ} {B D₁ x v : ℝ} {F : ℝ → ℝ}

def cap10 (D₁ : ℝ) := 4 * (10*(1+D₁))^2

theorem marked10 (h : Window X w) (hu : U ⊆ large X w)
    (hl : Real.log (val U) ≤ Real.log X) (hv : 1 ≤ v) (hv' : v ≤ Real.log X)
    (hF : Ends F) (hc : SmoothCost 6 B F) (hd : SmoothCost 1 D₁ F)
    (hB : 66*B ≤ v) (hx : 0 ≤ x) :
    v * |raw v (large X w \ U) F x| ≤ 10*(1+D₁)*Real.log w := by
  have hp : Primes (large X w \ U) := fun p e => prime_large _ _ p (mem_sdiff.mp e).1
  have h₀ := zero_lt_one.trans_le hv
  have hh := raw_main (k:=0) hv hv' hp hF hc hx
  have he := harm_le h₀ hx hd.down.bound X (large X w \ U)
  let P := large X w \ U
  have hb : |v * raw v P F x + harm v X P (deriv F) x| ≤ mass X P := by
    apply le_of_mul_le_mul_left _ h₀
    exact hh.trans (mul_le_mul_of_nonneg_right hB (mass_nn _ _))
  have ht : v * |raw v P F x| ≤ (1+D₁)*mass X P := by
    have hi := abs_sub (v * raw v P F x + harm v X P (deriv F) x)
      (harm v X P (deriv F) x)
    rw [add_sub_cancel_right,abs_mul,abs_of_pos h₀] at hi
    rw [add_mul,one_mul]
    exact hi.trans (add_le_add hb he)
  have hn := hd.nn
  exact ht.trans ((mul_le_mul_of_nonneg_left (h.mass_extra10 hu hl)
    (by positivity : 0 ≤ 1+D₁)).trans_eq (by ring))

theorem square10 (h : Window X w) (hv : 1 ≤ v) (hv' : v ≤ Real.log X)
    (hl : Real.log w ≤ 2*v) (hF : Ends F) (hc : SmoothCost 6 B F)
    (hd : SmoothCost 1 D₁ F) (hB : 66*B ≤ v) :
    v * squareKernel v (large X w) F ≤ cap10 D₁ * Real.log w := by
  have hv₀ := zero_lt_one.trans_le hv
  have hw₀ := zero_lt_one.trans_le h.lower
  let A := 10*(1+D₁)*Real.log w / v
  have hh : squareKernel v (large X w) F ≤
      (∑ U ∈ roughTags X w v, 1/(val U:ℝ)) * A^2 := by
    rw [square_roughTags hv₀ hF,sum_mul]
    apply sum_le_sum
    intro U hU
    obtain ⟨hu,ht⟩ := rough_mem.mp hU
    have hp : Primes U := fun _ he => prime_large X w _ (hu he)
    have ha := marked10 h hu (ht.trans hv') hv hv' hF hc hd hB (part_nn hv₀ (val U))
    refine (diagTerm_le hp v _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((le_div_iff₀' hv₀).mpr ha) 2
  refine (mul_le_mul_of_nonneg_left hh hv₀.le).trans ?_
  have hm := (le_div_iff₀ hw₀).mpr (rough_weight h hv hl)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (sq_nonneg A)) hv₀.le).trans ?_
  unfold cap10 A
  exact le_of_eq (by field_simp; ring)

#print axioms marked10
#print axioms square10

end EHReflect.Resolution.SizedLimit
