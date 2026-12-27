import EHReflect.TwoOrders

/-! The weighted prefix has no remaining factor of its factorial.
A residual of length s contributes a factor s! from its own orders. -/
noncomputable section
namespace EHReflect.Arithmetic
open Finset Limit

def prefixSum (L : ℝ) (k Y : ℕ) (F : Parts → ℕ → ℝ) :=
  ∑ m ∈ Y.divisors, ∑ l ∈ (orders m).filter (fun l => l.length = k),
    (digits L l).prod * F (digits L l) (Y/m)

def ranked (L : ℝ) (r Y : ℕ) (f : Parts → ℝ) :=
  ∑ t ∈ (orders Y).filter (fun t => t.length = r), (digits L t).prod * f (digits L t)

def slice (s : ℕ) (g : Parts → Parts → ℝ) (x z : Parts) : ℝ :=
  if z.length = s then (s.factorial:ℝ) * z.prod * g x z else 0

theorem prefix_add (L : ℝ) (k Y : ℕ) (f g : Parts → ℕ → ℝ) :
    prefixSum L k Y (fun x T => f x T + g x T) = prefixSum L k Y f + prefixSum L k Y g := by
  simp only [prefixSum,mul_add,sum_add_distrib]

theorem prefix_congr {L : ℝ} {k Y : ℕ} {f g : Parts → ℕ → ℝ}
    (h : ∀ m ∈ Y.divisors, ∀ l ∈ orders m, l.length = k →
      f (digits L l) (Y/m) = g (digits L l) (Y/m)) : prefixSum L k Y f = prefixSum L k Y g := by
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro l hl
  rw [h m hm l (mem_filter.mp hl).1 (mem_filter.mp hl).2]

theorem ranked_split {Y : ℕ} (hY : Squarefree Y) (L : ℝ) (k s : ℕ) (f : Parts → ℝ) :
    ranked L (k+s) Y f =
      ∑ m ∈ Y.divisors, ∑ l ∈ (orders m).filter (fun l => l.length = k),
        ∑ a ∈ (orders (Y/m)).filter (fun a => a.length = s),
        (digits L (a++l)).prod * f (digits L (a++l)) := by
  let g := fun t : Seq => if t.length = k+s then
      (digits L t).prod * f (digits L t) else 0
  have hh : ranked L (k+s) Y f = ∑ t ∈ (orders Y).filter (fun t => s ≤ t.length), g t := by
    rw [ranked,sum_filter,sum_filter]
    apply sum_congr rfl
    intro t _
    unfold g
    by_cases h : t.length = k+s
    · rw [if_pos (show s ≤ t.length by omega)]
    · simp only [if_neg h,ite_self]
  rw [hh,sum_chunks hY s g]
  apply sum_congr rfl
  intro m _
  rw [sum_filter (fun l : Seq => l.length = k)]
  apply sum_congr rfl
  intro l _
  by_cases hl : l.length = k
  · rw [if_pos hl]
    apply sum_congr rfl
    intro a ha
    have hh' := (mem_filter.mp ha).2
    exact if_pos (show (a++l).length = k+s by rw [List.length_append]; omega)
  · rw [if_neg hl]
    apply sum_eq_zero
    intro a ha
    have hh' := (mem_filter.mp ha).2
    exact if_neg (show (a++l).length ≠ k+s by rw [List.length_append]; omega)

theorem sum_residue {L : ℝ} (hL : 0 < L) (T s : ℕ) (l : Seq) (f : Parts → ℝ)
    (g : Parts → Parts → ℝ)
    (hg : ∀ x z, z.length = s → f (z ++ x) = g x z)
    (hp : ∀ x z w, z.Perm w → g x z = g x w) :
    ∑ a ∈ (orders T).filter (fun a => a.length = s),
        (digits L (a++l)).prod * f (digits L (a++l)) =
      (digits L l).prod * slice s g (digits L l) (parts L T) := by
  have h := prime_parts_length L T
  by_cases ht : T.primeFactors.card = s
  · have he : (orders T).filter (fun a => a.length = s) = orders T :=
      filter_true_of_mem fun a ha => (orders_length ha).trans ht
    rw [he,slice,if_pos (h.trans ht)]
    have hh : ∀ a ∈ orders T, (digits L (a++l)).prod * f (digits L (a++l)) =
        (parts L T).prod * (digits L l).prod * g (digits L l) (parts L T) := by
      intro a ha
      have hv := digits_perm hL ha
      have hl : (digits L a).length = s := (digits_length _ _).trans ((orders_length ha).trans ht)
      rw [show digits L (a++l) = digits L a ++ digits L l by simp [digits],
        List.prod_append,hg _ _ hl,hv.prod_eq,hp _ _ _ hv]
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,orders_card,ht]
    ring
  · rw [slice,if_neg (show (parts L T).length ≠ s by rwa [h]),mul_zero]
    apply sum_eq_zero
    intro a ha
    exact (ht ((orders_length (mem_filter.mp ha).1).symm.trans (mem_filter.mp ha).2)).elim

theorem ranked_slice {Y : ℕ} (hY : Squarefree Y) {L : ℝ} (hL : 0 < L) (k s : ℕ)
    (f : Parts → ℝ) (g : Parts → Parts → ℝ)
    (hg : ∀ x z, z.length = s → f (z ++ x) = g x z)
    (hp : ∀ x z w, z.Perm w → g x z = g x w) :
    ranked L (k+s) Y f = prefixSum L k Y fun x T => slice s g x (parts L T) := by
  rw [ranked_split hY]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro l _
  exact sum_residue hL _ s l f g hg hp

#print axioms ranked_slice
end EHReflect.Arithmetic
