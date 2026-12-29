import EHReflect.Transport
import EHReflect.KernelSquare

/-! Each opened divisor configuration determines a single reduced class
of the prime variable. This includes modulus one. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Short Finset

structure Clean (o : Mode) (X m : ℕ) (U V : Finset ℕ) : Prop where
  prime : Primes (U ∪ V)
  apart : Disjoint U V
  unit : ∀ p ∈ U ∪ V, ¬ p ∣ m
  y : ∀ p ∈ U, o.yFree X p = 1
  z : ∀ p ∈ V, o.zFree X p = 1

variable {o : Mode} {X m n p : ℕ} {U V : Finset ℕ}

theorem Clean.left (h : o.Clean X m U V) : Primes U :=
  fun _ e => h.prime _ (mem_union_left _ e)
theorem Clean.right (h : o.Clean X m U V) : Primes V :=
  fun _ e => h.prime _ (mem_union_right _ e)

theorem val_dvd_iff (hp : p.Prime) (h : Primes U) : p ∣ Short.val U ↔ p ∈ U := by
  have he : p ∈ (Short.val U).primeFactors ↔ p ∣ Short.val U := by
    rw [Nat.mem_primeFactors_of_ne_zero (val_pos h).ne',and_iff_right hp]
  rwa [val_factors h,iff_comm] at he

theorem Clean.coprime (h : o.Clean X m U V) : (Short.val U).Coprime (Short.val V) :=
  Nat.coprime_of_dvd fun _ hp hu hv =>
    disjoint_left.mp h.apart ((val_dvd_iff hp h.left).mp hu) ((val_dvd_iff hp h.right).mp hv)

theorem Clean.coprime_mark (h : o.Clean X m U V) : m.Coprime (Short.val (U ∪ V)) :=
  Nat.coprime_of_dvd fun _ hp hm hd => h.unit _ ((val_dvd_iff hp h.prime).mp hd) hm

theorem Clean.reduced_residue (h : o.Clean X m U V) :
    ∃ a : ℕ, a < Short.val (U ∪ V) ∧ a.Coprime (Short.val (U ∪ V)) ∧
      ∀ n p, Central X n → o.On X m n p →
        ((Short.val U ∣ o.Y X n ∧ Short.val V ∣ o.Z X n) ↔ p % Short.val (U ∪ V) = a) := by
  let u := Nat.chineseRemainder h.coprime (o.iY X) (o.iZ X)
  obtain ⟨a,ha,h₁,h₂⟩ := transport o X u.val (val_pos h.prime) h.coprime_mark
  refine ⟨a,ha,Nat.coprime_of_dvd ?_,?_⟩
  · intro l hl hd he
    have hh := h₂ l he hd
    rcases mem_union.mp ((val_dvd_iff hl h.prime).mp he) with hy|hz
    · have hmod := ((u.property.1.of_dvd ((val_dvd_iff hl h.left).mpr hy)).symm.trans hh)
      have hbad := h.y l hy
      rw [yFree,rA,if_pos (show o.iY X % l = o.base X % l from hmod)] at hbad
      exact zero_ne_one hbad
    · have hmod := ((u.property.2.of_dvd ((val_dvd_iff hl h.right).mpr hz)).symm.trans hh)
      have hbad := h.z l hz
      rw [zFree,rB,if_pos (Or.inl (show o.iZ X % l = o.base X % l from hmod))] at hbad
      exact zero_ne_one hbad
  · intro n p hn hp
    have hh : p % Short.val (U ∪ V) = a ↔ p ≡ a [MOD Short.val (U ∪ V)] := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt ha]
    rw [hh,← h₁ n p hp,Y_dvd o hn,Z_dvd o hn,val_union h.apart]
    exact ⟨fun h' => Nat.chineseRemainder_modEq_unique h.coprime h'.1 h'.2,fun h' =>
      ⟨(h'.of_mul_right _).trans u.property.1,(h'.of_mul_left _).trans u.property.2⟩⟩

#print axioms Clean.reduced_residue
end EHReflect.Arithmetic.Mode
