import EHReflect.SizedRaw
noncomputable section
namespace EHReflect.Short
open Finset

theorem wt_prefix_energy (A : Finset ℕ) :
    (wt A)^2 ≤ 2 * ∑ n ∈ A, (1/(n:ℝ))*wt (A.filter (fun m => m≤n)) := by
  classical
  let w : ℕ → ℝ := fun n => 1/(n:ℝ)
  have h (n m : ℕ) : w n*w m ≤ (if m≤n then w n*w m else 0) + (if n≤m then w n*w m else 0) := by
    rcases le_total m n with he|he
    · rw [if_pos he]; exact le_add_of_nonneg_right (by split <;> positivity)
    · rw [if_pos he]; exact le_add_of_nonneg_left (by split <;> positivity)
  have hs := sum_le_sum (s:=A) fun n hn => sum_le_sum (s:=A) fun m hm => h n m
  calc
    (wt A)^2 = ∑ n ∈ A, ∑ m ∈ A, w n*w m := by
      change (∑ n ∈ A,w n)^2 = _
      rw [pow_two,sum_mul]
      apply sum_congr rfl
      intro n hn
      rw [mul_sum]
    _ ≤ ∑ n ∈ A, ∑ m ∈ A, ((if m≤n then w n*w m else 0) + (if n≤m then w n*w m else 0)) := hs
    _ = 2 * ∑ n ∈ A, w n*wt (A.filter (fun m=>m≤n)) := by
      simp only [sum_add_distrib]
      have hswap : (∑ n ∈ A, ∑ m ∈ A, if n≤m then w n*w m else 0) =
          ∑ n ∈ A, ∑ m ∈ A, if m≤n then w n*w m else 0 := by
        rw [sum_comm]
        congr 1
        funext n
        congr 1
        funext m
        rw [mul_comm]
      rw [hswap,← two_mul]
      congr 1
      apply sum_congr rfl
      intro n hn
      unfold wt
      rw [mul_sum,sum_filter]

theorem wt_log_lower (A : Finset ℕ) (h : Down A) :
    (wt A)^2 ≤ 2*(wt A+logWt A) := by
  have hp (n : ℕ) (hn : n ∈ A) : wt (A.filter fun m=>m≤n) ≤ 1+Real.log n := by
    apply reciprocal_log (A.filter fun m=>m≤n) id (Set.injOn_id _)
    · intro m hm
      exact (h m (mem_filter.mp hm).1).1
    · exact Real.log_natCast_nonneg n
    · intro m hm
      exact Real.log_le_log (by exact_mod_cast (h m (mem_filter.mp hm).1).1) (by exact_mod_cast (mem_filter.mp hm).2)
  have hs : (∑ n ∈ A, (1/(n:ℝ))*wt (A.filter fun m=>m≤n)) ≤ wt A+logWt A := by
    unfold wt logWt
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    exact (mul_le_mul_of_nonneg_left (hp n hn) (by positivity)).trans_eq (by ring)
  exact (wt_prefix_energy A).trans (mul_le_mul_of_nonneg_left hs (by norm_num))

theorem wt_limit_sharp {A : Finset ℕ} {a : ℝ} (h : Down A) (ha : 0<a) (hh : logWt A ≤ wt A*a) :
    wt A ≤ 2+2*a := by
  have hx := wt_log_lower A h
  have hy := wt_nn A
  nlinarith [mul_nonneg hy (show 0 ≤ 2+2*a by linarith)]

theorem mass_bound_sharp {X : ℕ} {R P : Finset ℕ} {a : ℝ} (hp : Primes P)
    (hP : ∀ n ∈ avoid X R, n.primeFactors ⊆ P) (ha : 0 < a) (hh : cost P ≤ a) : mass X R ≤ 2+2*a :=
  wt_limit_sharp (avoid_down _ _) ha ((logWt_le (avoid_down _ _) hp hP).trans (mul_le_mul_of_nonneg_left hh (wt_nn _)))

theorem Window.mass_extra12 {X w : ℕ} {U : Finset ℕ} (h : Window X w) (hu : U ⊆ large X w)
    (hl : Real.log (val U) ≤ Real.log X) : mass X (large X w \ U) ≤ 12*Real.log w := by
  have hp : Primes (below w ∪ U) := fun p e =>
    (mem_union.mp e).elim (prime_below w p) (fun he => prime_large X w _ (hu he))
  have hd : Disjoint (below w) U := disjoint_left.mpr fun _ ha hb =>
    (not_le_of_gt (large_mem.mp (hu hb)).2.2) (below_mem.mp ha).2
  have he : cost (below w ∪ U) ≤ 5*Real.log w := by
    rw [cost,sum_union hd]
    exact (add_le_add (cost_below w) (h.cost_extra hu hl)).trans (by linarith [h.lower])
  refine (mass_bound_sharp hp (fun _ e => avoid_sdiff e) (by linarith [h.lower]) he).trans ?_
  linarith [h.lower]


#print axioms wt_limit_sharp
#print axioms Window.mass_extra12
end EHReflect.Short
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt
open scoped ContDiff

variable {X w : ℕ} {U : Finset ℕ} {B D₁ x v : ℝ} {F : ℝ → ℝ}

def cap12 (D₁ : ℝ) := 4 * (12*(1+D₁))^2

theorem marked12 (h : Window X w) (hu : U ⊆ large X w)
    (hl : Real.log (val U) ≤ Real.log X) (hv : 1 ≤ v) (hv' : v ≤ Real.log X)
    (hF : Ends F) (hc : SmoothCost 6 B F) (hd : SmoothCost 1 D₁ F)
    (hB : 66*B ≤ v) (hx : 0 ≤ x) :
    v * |raw v (large X w \ U) F x| ≤ 12*(1+D₁)*Real.log w := by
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
  exact ht.trans ((mul_le_mul_of_nonneg_left (h.mass_extra12 hu hl)
    (by positivity : 0 ≤ 1+D₁)).trans_eq (by ring))

theorem square12 (h : Window X w) (hv : 1 ≤ v) (hv' : v ≤ Real.log X)
    (hl : Real.log w ≤ 2*v) (hF : Ends F) (hc : SmoothCost 6 B F)
    (hd : SmoothCost 1 D₁ F) (hB : 66*B ≤ v) :
    v * squareKernel v (large X w) F ≤ cap12 D₁ * Real.log w := by
  have hv₀ := zero_lt_one.trans_le hv
  have hw₀ := zero_lt_one.trans_le h.lower
  let A := 12*(1+D₁)*Real.log w / v
  have hh : squareKernel v (large X w) F ≤
      (∑ U ∈ roughTags X w v, 1/(val U:ℝ)) * A^2 := by
    rw [square_roughTags hv₀ hF,sum_mul]
    apply sum_le_sum
    intro U hU
    obtain ⟨hu,ht⟩ := rough_mem.mp hU
    have hp : Primes U := fun _ he => prime_large X w _ (hu he)
    have ha := marked12 h hu (ht.trans hv') hv hv' hF hc hd hB (part_nn hv₀ (val U))
    refine (diagTerm_le hp v _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((le_div_iff₀' hv₀).mpr ha) 2
  refine (mul_le_mul_of_nonneg_left hh hv₀.le).trans ?_
  have hm := (le_div_iff₀ hw₀).mpr (rough_weight h hv hl)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (sq_nonneg A)) hv₀.le).trans ?_
  unfold cap12 A
  exact le_of_eq (by field_simp; ring)

#print axioms marked12
#print axioms square12

end EHReflect.Resolution.SizedLimit
