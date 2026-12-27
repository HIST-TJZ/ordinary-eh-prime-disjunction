import EHReflect.PsiBase

/-! Off-diagonal pairs in one residue class, counted over
any finite set of moduli, with no restriction on the chosen residues. -/
noncomputable section
namespace EHReflect.Psi
open Finset

def hit (q n m : ℕ) : ℝ := if q ∈ (n-m).divisors then 1 else 0
def collisions (S : Finset ℕ) (q : ℕ) := ∑ n ∈ S, ∑ m ∈ S, hit q n m

theorem hit_nn (q n m : ℕ) : 0 ≤ hit q n m := by unfold hit; split <;> norm_num

theorem hit_one {q n m : ℕ} (hn : m < n) (he : m % q = n % q) : hit q n m = 1 :=
  if_pos (Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' hn.le).mp he,by omega⟩)

theorem hit_bound {q n m : ℕ} (he : m % q = n % q) :
    1 ≤ (if n = m then (1:ℝ) else 0) + hit q n m + hit q m n := by
  rcases lt_trichotomy n m with h|h|h
  · rw [if_neg h.ne,hit_one h he.symm,zero_add]
    exact le_add_of_nonneg_left (hit_nn _ _ _)
  · rw [if_pos h]
    exact (le_add_of_nonneg_right (hit_nn _ _ _)).trans
      (le_add_of_nonneg_right (hit_nn _ _ _))
  · rw [if_neg h.ne',hit_one h he,zero_add]
    exact le_add_of_nonneg_right (hit_nn _ _ _)

theorem collisions_mono {A S : Finset ℕ} (h : A ⊆ S) (q : ℕ) :
    collisions A q ≤ collisions S q := by
  unfold collisions
  exact (sum_le_sum (fun n _ => sum_le_sum_of_subset_of_nonneg h
    (fun m _ _ => hit_nn q n m))).trans
    (sum_le_sum_of_subset_of_nonneg h (fun n _ _ =>
      sum_nonneg fun m _ => hit_nn q n m))

theorem one_residue (S : Finset ℕ) (q a : ℕ) :
    ((fibre S q a).card:ℝ)^2 ≤ (fibre S q a).card + 2 * collisions S q := by
  let A := fibre S q a
  have hsum : (∑ n ∈ A, ∑ m ∈ A, (1:ℝ)) ≤
      ∑ n ∈ A, ∑ m ∈ A, ((if n = m then (1:ℝ) else 0) + hit q n m + hit q m n) := by
    apply sum_le_sum
    intro n hn
    apply sum_le_sum
    intro m hm
    exact hit_bound ((mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm)
  have hd : (∑ n ∈ A, ∑ m ∈ A, if n = m then (1:ℝ) else 0) = A.card := by
    simp
  have he : (∑ n ∈ A, ∑ m ∈ A, hit q m n) = collisions A q := by
    rw [sum_comm]
    rfl
  simp only [sum_add_distrib] at hsum
  rw [hd,he] at hsum
  simp only [sum_const,nsmul_eq_mul,mul_one] at hsum
  change (A.card:ℝ)^2 ≤ (A.card:ℝ) + 2 * collisions S q
  have hm := collisions_mono (show A ⊆ S from filter_subset _ _) q
  change (A.card:ℝ) * A.card ≤ A.card + collisions A q + collisions A q at hsum
  linarith

theorem hit_total (I : Finset ℕ) (n m : ℕ) : ∑ q ∈ I, hit q n m ≤ tau (n-m) := by
  simp only [hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one,tau]
  exact_mod_cast card_le_card (show (I.filter fun q => q ∈ (n-m).divisors) ⊆
    (n-m).divisors from fun _ h => (mem_filter.mp h).2)

theorem collisions_total (I S : Finset ℕ) :
    ∑ q ∈ I, collisions S q ≤ ∑ n ∈ S, ∑ m ∈ S, tau (n-m) := by
  unfold collisions
  rw [sum_comm]
  apply sum_le_sum
  intro n _
  rw [sum_comm]
  exact sum_le_sum fun m _ => hit_total I n m

#print axioms one_residue
#print axioms collisions_total
end EHReflect.Psi
