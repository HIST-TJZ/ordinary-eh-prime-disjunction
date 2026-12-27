import EHReflect.HarmInverse

/-! A crude absolute bound in the actual support length. -/
noncomputable section
namespace EHReflect.Short
open Finset

def mass (X : ℕ) (P : Finset ℕ) := ∑ n ∈ avoid X P, 1/(n:ℝ)

theorem reciprocal_upper (a : ℝ) (ha : 0 ≤ a) :
    ∑ n ∈ Icc 1 ⌊Real.exp a⌋₊, 1/(n:ℝ) ≤ 1+a := by
  have h := harmonic_floor_le_one_add_log (Real.exp a) (Real.one_le_exp ha)
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
    one_div,Real.log_exp] using h

theorem reciprocal_log {V : Type*} (U : Finset V) (g : V → ℕ)
    (hinj : Set.InjOn g U) (hpos : ∀ m ∈ U, 0 < g m)
    {a : ℝ} (ha : 0 ≤ a) (hle : ∀ m ∈ U, Real.log (g m) ≤ a) :
    ∑ m ∈ U, 1/(g m:ℝ) ≤ 1+a := by
  have hs : U.image g ⊆ Icc 1 ⌊Real.exp a⌋₊ := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨hpos _ hm,Nat.le_floor
      ((Real.log_le_iff_le_exp (by exact_mod_cast hpos _ hm)).mp (hle m hm))⟩
  rw [← sum_image (s:=U) (g:=g) (f:=fun n : ℕ => 1/(n:ℝ)) (fun _ ha _ hb => hinj ha hb)]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (reciprocal_upper a ha)

variable {X : ℕ} {P : Finset ℕ} {v x B : ℝ} {F G : ℝ → ℝ}

theorem mass_nn (X : ℕ) (P : Finset ℕ) : 0 ≤ mass X P :=
  sum_nonneg fun _ _ => by positivity

theorem mass_one (hX : 1 ≤ X) (hp : Primes P) : 1 ≤ mass X P := by
  have h : 1 ∈ avoid X P := avoid_mem.mpr ⟨⟨le_rfl,hX⟩,fun p h =>
    (hp p h).not_dvd_one⟩
  simpa [mass] using single_le_sum (f:=fun n : ℕ => 1/(n:ℝ)) (fun n _ => div_nonneg zero_le_one (Nat.cast_nonneg n)) h

theorem harm_le (hv : 0 < v) (hx : 0 ≤ x) (h : ∀ t, 0 ≤ t → |F t| ≤ B)
    (X : ℕ) (P : Finset ℕ) : |harm v X P F x| ≤ B * mass X P := by
  rw [mass,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro n _
  simp only [abs_div,Nat.abs_cast,mul_one_div]
  exact div_le_div_of_nonneg_right (h _ (add_nonneg hx (part_nn hv n))) (Nat.cast_nonneg _)

theorem raw_le (hv : 0 < v) (hp : Primes P) (hF : Ends F)
    (hx : 0 ≤ x) (h : ∀ t, 0 ≤ t → |F t| ≤ B) :
    |raw v P F x| ≤ B * (1+v) := by
  let U := P.powerset.filter fun S => Real.log (val S) ≤ v
  have hsub : U ⊆ P.powerset := filter_subset _ _
  have hn : ∀ S ∈ U, 0 < val S := fun _ hU => val_pos fun _ hq =>
    hp _ (mem_powerset.mp (hsub hU) hq)
  have hi : Set.InjOn val U := (val_inj hp).mono hsub
  have he : (∑ S ∈ U, coeff S * F (x+part v (val S))) = raw v P F x := by
    apply sum_subset hsub
    intro S hS hu
    have ht : v < Real.log (val S) := lt_of_not_ge fun h => hu (mem_filter.mpr ⟨hS,h⟩)
    have ht' : 1 ≤ part v (val S) := (one_le_div hv).mpr ht.le
    rw [hF _ (by linarith),mul_zero]
  have hh := reciprocal_log U val hi hn hv.le fun _ hu => (mem_filter.mp hu).2
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans <| le_trans ?_
    (mul_le_mul_of_nonneg_left hh ((abs_nonneg _).trans (h 0 le_rfl)))
  rw [mul_sum]
  apply sum_le_sum
  intro S _
  rw [abs_mul,coeff_abs,mul_comm B]
  exact mul_le_mul_of_nonneg_left (h _ (add_nonneg hx (part_nn hv _))) (by positivity)

theorem raw_eq (v : ℝ) (P : Finset ℕ) (X : ℕ) (F G : ℝ → ℝ) (x : ℝ) :
    raw v P (fun t => harm v X ∅ G t + v*F t) x =
      raw v P (harm v X ∅ G) x + v*raw v P F x := by
  simp only [raw,mul_add,sum_add_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intro _ _
  ring

#print axioms raw_le
#print axioms harm_le
end EHReflect.Short
