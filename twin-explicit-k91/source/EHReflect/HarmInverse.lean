import EHReflect.ShortKernel

/-! Partial harmonic inversion by deletion of one prime at a time. -/
noncomputable section
namespace EHReflect.Short
open Finset
variable {X n p : ℕ} {P : Finset ℕ} {v x : ℝ} {F : ℝ → ℝ}

theorem scaled_avoid (hP : Primes P) (hp : p.Prime) (he : p ∉ P) :
    p*n ∈ avoid X P ↔ n ∈ avoid X P ∧ p*n ≤ X := by
  simp only [avoid_mem]
  have heq : (∀ q ∈ P, ¬ q ∣ p*n) ↔ (∀ q ∈ P, ¬ q ∣ n) := by
    constructor
    · exact fun h q hq hd => h q hq (dvd_mul_of_dvd_right hd p)
    · intro h q hq hd
      rcases (hP q hq).dvd_mul.mp hd with h₁|h₁
      · exact he (((Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp h₁) ▸ hq)
      · exact h q hq h₁
  rw [heq]
  have ha : 0 < p*n ↔ 0 < n := Nat.mul_pos_iff_of_pos_left hp.pos
  have hb := Nat.le_mul_of_pos_left n hp.pos
  exact ⟨fun h => ⟨⟨⟨ha.mp h.1.1,hb.trans h.1.2⟩,h.2⟩,h.1.2⟩,
    fun h => ⟨⟨ha.mpr h.1.1.1,h.2⟩,h.1.2⟩⟩

theorem harm_scale (hP : Primes P) (hp : p.Prime) (he : p ∉ P)
    (hv : 0 < v) (hX : v ≤ Real.log X) (hF : Ends F) (hx : 0 ≤ x) :
    ∑ m ∈ (avoid X P).filter (fun m => p ∣ m), F (x+part v m) / m =
      harm v X P F (x+part v p) / p := by
  rw [harm,Finset.sum_div]
  let B := (avoid X P).filter fun n => p*n ≤ X
  have hs : ∑ n ∈ B, F (x + part v p + part v n) / n / p =
      ∑ n ∈ avoid X P, F (x + part v p + part v n) / n / p := by
    apply sum_subset (filter_subset _ _)
    intro n hn hh
    have hn' := (avoid_mem.mp hn).1.1
    have hm : X < p*n := lt_of_not_ge (fun h => hh (mem_filter.mpr ⟨hn,h⟩))
    rw [add_assoc,← part_mul v hp.pos hn',hF _ (by linarith [part_big hv hX hm.le])]
    simp
  rw [← hs]
  symm
  refine sum_bij' (fun n _ => p*n) (fun m _ => m/p) ?_ ?_
    (fun _ _ => Nat.mul_div_cancel_left _ hp.pos)
    (fun _ hm => Nat.mul_div_cancel' (mem_filter.mp hm).2) ?_
  · intro n hn
    exact mem_filter.mpr ⟨(scaled_avoid hP hp he).mpr (mem_filter.mp hn),dvd_mul_right _ _⟩
  · intro m hm
    dsimp only [B]
    rw [mem_filter,← scaled_avoid hP hp he,
      Nat.mul_div_cancel' (mem_filter.mp hm).2]
    exact (mem_filter.mp hm).1
  · intro n hn
    have hpos := (avoid_mem.mp (mem_filter.mp hn).1).1.1
    rw [part_mul v hp.pos hpos,Nat.cast_mul,add_assoc]
    ring

theorem harm_insert (hP : Primes P) (hp : p.Prime) (he : p ∉ P)
    (hv : 0 < v) (hX : v ≤ Real.log X) (hF : Ends F) (hx : 0 ≤ x) :
    harm v X (insert p P) F x = harm v X P F x - harm v X P F (x+part v p) / p := by
  have heq : avoid X (insert p P) = (avoid X P).filter (fun m => ¬ p ∣ m) := by
    ext m
    simp only [mem_filter,avoid_mem,forall_mem_insert]
    tauto
  rw [← harm_scale hP hp he hv hX hF hx,harm,heq,harm,eq_sub_iff_add_eq,add_comm]
  exact sum_filter_add_sum_filter_not _ _ _

theorem inverse (hP : Primes P) (hv : 0 < v) (hX : v ≤ Real.log X)
    (hF : Ends F) (hx : 0 ≤ x) :
    raw v P (harm v X ∅ F) x = harm v X P F x := by
  induction P using Finset.induction_on generalizing x with
  | empty => rw [raw_empty]
  | @insert p P he ih =>
    have hp := hP p (mem_insert_self _ _)
    have ht : Primes P := fun q hq => hP q (mem_insert_of_mem hq)
    rw [raw_insert ht hp he,ih ht hx,ih ht (add_nonneg hx (part_nn hv p)),
      harm_insert ht hp he hv hX hF hx]

#print axioms inverse
end EHReflect.Short
