import EHReflect.OrderMean
import EHReflect.SplitOrders

/-! The two orders of a semiprime, with the moving prime window
included on the smaller of its prime factors. -/
noncomputable section
namespace EHReflect.Arithmetic
open Finset Limit Set

theorem mean_gate (n k : ℕ) (f : Seq → ℝ) :
    mean n (fun t => if t.length = k then (k.factorial:ℝ) * f t else 0) =
    ∑ t ∈ (orders n).filter (fun t => t.length = k), f t := by
  rw [mean,Finset.sum_div,Finset.sum_filter]
  apply sum_congr rfl
  intro t ht
  split
  · next h =>
      rw [orders_card,← orders_length ht,h,mul_div_cancel_left₀]
      positivity
  · exact zero_div _

def twoPrimes (n : ℕ) := n.divisors.filter fun p => p.Prime ∧ (n/p).Prime

theorem two_mem {n p : ℕ} : p ∈ twoPrimes n ↔ p ∣ n ∧ n ≠ 0 ∧ p.Prime ∧ (n/p).Prime := by
  simp only [twoPrimes,Finset.mem_filter,Nat.mem_divisors,and_assoc]

variable {n p q : ℕ} {L d : ℝ}

theorem two_list (hn : Squarefree n) (ht : [p,q] ∈ orders n) :
    p ∈ twoPrimes n ∧ n/p = q := by
  have he : p*q = n := by simpa using order_prod ht hn
  have hp : p.Prime := orders_prime ht (by simp)
  have hq : q.Prime := orders_prime ht (by simp)
  have h : n/p = q := Nat.div_eq_of_eq_mul_right hp.pos he.symm
  exact ⟨two_mem.mpr ⟨he ▸ dvd_mul_right _ _,hn.ne_zero,hp,h.symm ▸ hq⟩,h⟩

theorem two_orders (hn : Squarefree n) (hp : p ∈ twoPrimes n) : [p,n/p] ∈ orders n := by
  obtain ⟨hd,_,ha,hb⟩ := two_mem.mp hp
  apply in_orders hn
  · simpa using And.intro ha hb
  · simpa using Nat.mul_div_cancel' hd

theorem sum_two (hn : Squarefree n) (f : Seq → ℝ) :
    ∑ t ∈ (orders n).filter (fun t => t.length = 2), f t =
    ∑ p ∈ twoPrimes n, f [p,n/p] := by
  refine sum_bij' (fun t _ => t.getD 0 0) (fun p _ => [p,n/p]) ?_
    (fun p h => Finset.mem_filter.mpr ⟨two_orders hn h,rfl⟩) ?_ (fun p _ => rfl) ?_
  · intro t ht
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp ht
    obtain ⟨p,q,rfl⟩ := List.length_eq_two.mp hb
    exact (two_list hn ha).1
  · intro t ht
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp ht
    obtain ⟨p,q,rfl⟩ := List.length_eq_two.mp hb
    change [p,n/p] = [p,q]
    rw [(two_list hn ha).2]
  · intro t ht
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp ht
    obtain ⟨p,q,rfl⟩ := List.length_eq_two.mp hb
    change f [p,q] = f [p,n/p]
    rw [(two_list hn ha).2]

def mark (L d : ℝ) (p : ℕ) : ℝ :=
  part L p * (Set.Ioc d (2*d)).indicator (fun x => 1-2*x) (part L p) / switchWindow d

def markMass (L d : ℝ) (n : ℕ) :=
  ∑ p ∈ twoPrimes n, mark L d p * Real.log (n/p : ℕ)

def middleMass (L d : ℝ) (t : Seq) := if t.length = 2 then
  2 * (L * (digits L t).prod * payment d (digits L t) / switchWindow d) else 0

theorem mean_middle (hn : Squarefree n) (hL : 0 < L) (hd : 0 < d) (hd' : d ≤ 1/12) :
    mean n (middleMass L d) = markMass L d n := by
  let g := fun t : Seq => L * (digits L t).prod * payment d (digits L t) / switchWindow d
  have hh : middleMass L d = fun t : Seq =>
      if t.length = 2 then ((2:ℕ).factorial:ℝ) * g t else 0 := by
    funext t
    simp only [middleMass,g,Nat.factorial_two,Nat.cast_ofNat]
  rw [hh,mean_gate,sum_two hn,markMass]
  apply sum_congr rfl
  intro p hp
  unfold g
  rw [digits_eq hL (two_orders hn hp),payment_eq hd hd',mark]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Moments.firstVal,List.getD_cons_zero]
  rw [show part L (n/p) = Real.log (n/p : ℕ) / L by rfl]
  field_simp [hL.ne']
  ring

#print axioms mean_middle
end EHReflect.Arithmetic
