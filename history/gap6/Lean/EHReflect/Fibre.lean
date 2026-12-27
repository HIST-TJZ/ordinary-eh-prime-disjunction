import EHReflect.ResidueArray
import EHReflect.ShortKernel
import Mathlib.Data.Finset.Sigma

/-! Representation counts attached to one actual modulus.
A new subset slot of small primes adds just one divisor index. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset

variable {α β : Type*} {I : Finset α} {q : α → ℕ} {j n r : ℕ}

def Fibre (I : Finset α) (q : α → ℕ) (j : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ((I.filter fun i => q i = n).card:ℝ) ≤ tau n ^ j

theorem divisors_mono (hn : 0 < n) (hr : r ∣ n) : r.divisors ⊆ n.divisors := by
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans hr,hn.ne'⟩

theorem tau_mono (hn : 0 < n) (hr : r ∣ n) : tau r ≤ tau n := by
  unfold tau
  exact_mod_cast card_le_card (divisors_mono hn hr)

theorem Fibre.sigma (h : Fibre I q j) (hn : 0 < n) :
    ((n.divisors.sigma (fun d => I.filter fun i => q i = d)).card:ℝ) ≤ tau n ^ (j+1) := by
  rw [card_sigma,Nat.cast_sum,pow_succ,mul_comm]
  conv_rhs => lhs; unfold tau
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro r hr
  have hd := (Nat.mem_divisors.mp hr).1
  exact (h r (Nat.pos_of_dvd_of_pos hd hn)).trans
    (pow_le_pow_left₀ (tau_nn _) (tau_mono hn hd) j)

theorem Fibre.append (h : Fibre I q j) {J : Finset β} {p : β → ℕ}
    (he : Set.InjOn p J) : Fibre (I ×ˢ J) (fun z => q z.1 * p z.2) (j+1) := by
  intro n hn
  apply le_trans _ (h.sigma hn)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z : α × β => (⟨q z.1,z.1⟩ : Σ _ : ℕ, α))
  · intro z hz
    obtain ⟨ht,hq⟩ := mem_filter.mp hz
    apply mem_sigma.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨⟨p z.2,hq.symm⟩,hn.ne'⟩,mem_filter.mpr ⟨(mem_product.mp ht).1,rfl⟩⟩
  · rintro ⟨i,a⟩ hi ⟨l,b⟩ hl heq
    obtain ⟨ha,ha'⟩ := mem_filter.mp hi
    obtain ⟨hb,hb'⟩ := mem_filter.mp hl
    have hi' : i = l := congrArg (fun z : Σ _ : ℕ, α => z.2) heq
    subst l
    have hu : q i * p a = n := ha'
    have hv : q i * p b = n := hb'
    have hp : 0 < q i := Nat.pos_of_dvd_of_pos (show q i ∣ n from ⟨p a,hu.symm⟩) hn
    have haeq := he (mem_product.mp ha).2 (mem_product.mp hb).2
      (Nat.eq_of_mul_eq_mul_left hp (hu.trans hv.symm))
    exact Prod.ext rfl haeq

theorem Fibre.extend (h : Fibre I q j) {J : Finset (Finset ℕ)} {P : Finset ℕ}
    (hp : Primes P) (hs : J ⊆ P.powerset) :
    Fibre (I ×ˢ J) (fun z => q z.1 * Short.val z.2) (j+1) :=
  h.append ((val_inj hp).mono hs)

theorem subset_tau {S : Finset ℕ} (hs : Primes S) (hn : 0 < n) (hd : Short.val S ∣ n) :
    (2:ℝ)^S.card ≤ tau n := by
  have hh := primes_subsets_le_divisors (val_pos hs).ne'
  rw [val_factors hs] at hh
  exact (show (2:ℝ)^S.card ≤ tau (Short.val S) by unfold tau; exact_mod_cast hh).trans
    (tau_mono hn hd)

#print axioms Fibre.extend
#print axioms subset_tau
end EHReflect.Arithmetic
