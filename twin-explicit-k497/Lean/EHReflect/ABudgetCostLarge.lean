import EHReflect.ABudgetCostSharp
noncomputable section
namespace EHReflect.Short
open Finset

theorem scaledFloor {p Y : ℕ} (hp : 0<p) (hY : p≤Y) :
    ((8*Y:ℕ):ℝ)/p ≤ (9/8:ℝ)*↑((8*Y)/p) := by
  have hq : 8≤(8*Y)/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hr := Nat.mod_lt (8*Y) hp
  have he := Nat.div_add_mod (8*Y) p
  have hprod : 8*p≤p*((8*Y)/p) := by rw [mul_comm 8 p]; exact Nat.mul_le_mul_left p hq
  rw [div_le_iff₀ (by exact_mod_cast hp : 0<(p:ℝ))]
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hr' : (((8*Y)%p:ℕ):ℝ)<p := by exact_mod_cast hr
  have he' : (p:ℝ)*↑((8*Y)/p)+↑((8*Y)%p)=↑(8*Y:ℕ) := by exact_mod_cast he
  have hprod' : 8*(p:ℝ)≤(p:ℝ)*↑((8*Y)/p) := by exact_mod_cast hprod
  nlinarith only [hr',he',hprod']

theorem prime_log_scaled {P : Finset ℕ} {Y : ℕ} (hp : Primes P) (hY : ∀ p∈P,p≤Y) (hy:0<Y) :
    ∑ p∈P, Real.log p/p ≤ (9/8:ℝ)*Real.log (8*Y:ℕ) := by
  have hy' : 0<((8*Y:ℕ):ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hy'
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (log_count (8*Y) hp) (by norm_num : (0:ℝ)≤9/8)).trans (le_of_eq (by ring)))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro p hm
  have hi := mul_le_mul_of_nonneg_left (scaledFloor (hp p hm).pos (hY p hm)) (Real.log_natCast_nonneg p)
  convert hi using 1 <;> ring

theorem prime_cost_large {P : Finset ℕ} {Y : ℕ} (hp : Primes P) (hY : ∀ p∈P,p≤Y) (hL : 32≤Real.log Y) :
    ∑ p∈P, Real.log p / ((p:ℝ)-1) ≤ (7/4:ℝ)*Real.log Y := by
  have hy : 0<Y := by
    by_contra! hn
    have he : Y=0 := by omega
    simp [he] at hL
    norm_num at hL
  have hs0 := prime_log_scaled hp hY hy
  have h8 : Real.log 8 ≤ 3 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
    norm_num at *; linarith
  have h8Y : Real.log (8*Y:ℕ) = Real.log 8 + Real.log Y := by
    push_cast
    exact Real.log_mul (by norm_num) (by positivity)
  have h (p : ℕ) (hm : p∈P) : Real.log p / ((p:ℝ)-1) ≤
      (5/4:ℝ)*(Real.log p/p) + (if p=2 then (3/8:ℝ) else 0) +
      (if p=3 then (1/6:ℝ) else 0) := by
    have hL := Real.log_natCast_nonneg p
    by_cases h2 : p=2
    · subst p
      norm_num
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
      norm_num at *; linarith
    by_cases h3 : p=3
    · subst p
      norm_num
      have h3 := Real.log_le_sub_one_of_pos (by norm_num : 0<(3:ℝ))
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
  have h2 : (∑ p∈P, if p=2 then (3/8:ℝ) else 0)≤(3/8:ℝ) := by rw [sum_ite_eq']; split <;> norm_num
  have h3 : (∑ p∈P, if p=3 then (1/6:ℝ) else 0)≤(1/6:ℝ) := by rw [sum_ite_eq']; split <;> norm_num
  rw [h8Y] at hs0
  linarith

theorem cost_belowLarge (w : ℕ) (hlog:32≤Real.log w) : cost (below w) ≤ (7/4:ℝ)*Real.log w :=
  prime_cost_large (prime_below w) (fun _ h => (below_mem.mp h).2) hlog

theorem Window.mass_extra4 {X w : ℕ} {U : Finset ℕ} (h : Window X w) (hlog : 32≤Real.log w) (hu : U ⊆ large X w)
    (hl : Real.log (val U) ≤ Real.log X) : mass X (large X w \ U) ≤ 4*Real.log w := by
  have hp : Primes (below w ∪ U) := fun p e =>
    (mem_union.mp e).elim (prime_below w p) (fun he => prime_large X w _ (hu he))
  have hd : Disjoint (below w) U := disjoint_left.mpr fun _ ha hb =>
    (not_le_of_gt (large_mem.mp (hu hb)).2.2) (below_mem.mp ha).2
  have he : cost (below w ∪ U) ≤ (7/4:ℝ)*Real.log w+1 := by
    rw [cost,sum_union hd]
    exact (add_le_add (cost_belowLarge w hlog) (h.cost_extra hu hl)).trans (by linarith [h.lower])
  refine (mass_bound_sharp hp (fun _ e => avoid_sdiff e) (by linarith [h.lower]) he).trans ?_
  linarith [h.lower]




#print axioms prime_cost_large
#print axioms Window.mass_extra4
end EHReflect.Short
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt
open scoped ContDiff

variable {X w : ℕ} {U : Finset ℕ} {B D₁ x v : ℝ} {F : ℝ → ℝ}

def cap4 (D₁ : ℝ) := 4 * (4*(1+D₁))^2

theorem marked4 (h : Window X w) (hlog : 32≤Real.log w) (hu : U ⊆ large X w)
    (hl : Real.log (val U) ≤ Real.log X) (hv : 1 ≤ v) (hv' : v ≤ Real.log X)
    (hF : Ends F) (hc : SmoothCost 6 B F) (hd : SmoothCost 1 D₁ F)
    (hB : 66*B ≤ v) (hx : 0 ≤ x) :
    v * |raw v (large X w \ U) F x| ≤ 4*(1+D₁)*Real.log w := by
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
  exact ht.trans ((mul_le_mul_of_nonneg_left (h.mass_extra4 hlog hu hl)
    (by positivity : 0 ≤ 1+D₁)).trans_eq (by ring))

theorem square4 (h : Window X w) (hlog : 32≤Real.log w) (hv : 1 ≤ v) (hv' : v ≤ Real.log X)
    (hl : Real.log w ≤ 2*v) (hF : Ends F) (hc : SmoothCost 6 B F)
    (hd : SmoothCost 1 D₁ F) (hB : 66*B ≤ v) :
    v * squareKernel v (large X w) F ≤ cap4 D₁ * Real.log w := by
  have hv₀ := zero_lt_one.trans_le hv
  have hw₀ := zero_lt_one.trans_le h.lower
  let A := 4*(1+D₁)*Real.log w / v
  have hh : squareKernel v (large X w) F ≤
      (∑ U ∈ roughTags X w v, 1/(val U:ℝ)) * A^2 := by
    rw [square_roughTags hv₀ hF,sum_mul]
    apply sum_le_sum
    intro U hU
    obtain ⟨hu,ht⟩ := rough_mem.mp hU
    have hp : Primes U := fun _ he => prime_large X w _ (hu he)
    have ha := marked4 h hlog hu (ht.trans hv') hv hv' hF hc hd hB (part_nn hv₀ (val U))
    refine (diagTerm_le hp v _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((le_div_iff₀' hv₀).mpr ha) 2
  refine (mul_le_mul_of_nonneg_left hh hv₀.le).trans ?_
  have hm := (le_div_iff₀ hw₀).mpr (rough_weight h hv hl)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (sq_nonneg A)) hv₀.le).trans ?_
  unfold cap4 A
  exact le_of_eq (by field_simp; ring)

#print axioms marked4
#print axioms square4

end EHReflect.Resolution.SizedLimit
