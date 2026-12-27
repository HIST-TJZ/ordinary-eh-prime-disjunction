import EHReflect.Roots
import Mathlib.Data.Nat.ModEq

/-! Transfer congruences on n to the actual prime P, preserving reduced
classes. The two affine charts are n + P = b and n = m P. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Finset

def On : Mode → ℕ → ℕ → ℕ → ℕ → Prop
  | .direct s, X, _, n, p => n + p = reflected s X 0
  | .reverse _ _, _, m, n, p => n = m * p

variable {X m n p q a b r : ℕ} {o : Mode}

theorem on_base (h : o.On X m n p) (hp : q ∣ p) :
    n ≡ o.base X [MOD q] := by
  cases o with
  | direct s =>
    change n + p = reflected s X 0 at h
    change n ≡ reflected s X 0 [MOD q]
    rw [← h]
    exact Nat.ModEq.symm (by simpa using hp.modEq_zero_nat.add_left n)
  | reverse s d =>
    change n = m*p at h
    exact Nat.modEq_zero_iff_dvd.mpr (h.symm ▸ dvd_mul_of_dvd_right hp m)

theorem mirror_residue (b a : ℕ) (hq : 0 < q) :
    ∃ r : ℕ, r < q ∧ a + r ≡ b [MOD q] := by
  let u := b+q*a-a
  have he : a+u = b+q*a := Nat.add_sub_of_le
    (le_add_left (Nat.le_mul_of_pos_left a hq))
  refine ⟨u%q,Nat.mod_lt _ hq,((Nat.mod_modEq u q).add_left a).trans ?_⟩
  rw [he]
  simpa using (dvd_mul_right q a).modEq_zero_nat.add_left b

theorem product_residue (a : ℕ) (hq : 0 < q) (hc : m.Coprime q) :
    ∃ r : ℕ, r < q ∧ m*r ≡ a [MOD q] := by
  let z := Nat.chineseRemainder hc 0 a
  have hd := Nat.modEq_zero_iff_dvd.mp z.property.1
  refine ⟨(z.val/m)%q,Nat.mod_lt _ hq,((Nat.mod_modEq _ q).mul_left m).trans ?_⟩
  rw [Nat.mul_div_cancel' hd]
  exact z.property.2

theorem transport (o : Mode) (X a : ℕ) (hq : 0 < q) (hc : m.Coprime q) :
    ∃ r : ℕ, r < q ∧
      (∀ n p, o.On X m n p → (n ≡ a [MOD q] ↔ p ≡ r [MOD q])) ∧
      (∀ l, l ∣ q → l ∣ r → a ≡ o.base X [MOD l]) := by
  cases o with
  | direct s =>
    obtain ⟨r,hr,he⟩ := mirror_residue (reflected s X 0) a hq
    refine ⟨r,hr,?_,?_⟩
    · intro n p h
      change n + p = reflected s X 0 at h
      have hh : n+p ≡ a+r [MOD q] := h.symm ▸ he.symm
      exact ⟨fun h => h.add_left_cancel hh,fun h => h.add_right_cancel hh⟩
    · intro l hl hd
      have h := (he.of_dvd hl)
      exact (show a ≡ a+r [MOD l] by simpa using hd.zero_modEq_nat.add_left a).trans h
  | reverse s d =>
    obtain ⟨r,hr,he⟩ := product_residue a hq hc
    refine ⟨r,hr,?_,?_⟩
    · intro n p h
      change n = m*p at h
      rw [h]
      exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime hc.symm (h.trans he.symm),
        fun h => (h.mul_left m).trans he⟩
    · intro l hl hd
      exact (he.of_dvd hl).symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd m))

theorem Y_dvd (o : Mode) (hn : Central X n) (q : ℕ) :
    q ∣ o.Y X n ↔ n ≡ o.iY X [MOD q] := by
  have hh := hn.2
  rcases o with s | ⟨_|_,d⟩
  · exact Nat.modEq_zero_iff_dvd.symm
  · exact (Nat.modEq_iff_dvd' (show n ≤ X by omega)).symm
  · exact (Nat.modEq_iff_dvd' (show n ≤ X+6 by omega)).symm

theorem Z_dvd (o : Mode) (hn : Central X n) (q : ℕ) :
    q ∣ o.Z X n ↔ n ≡ o.iZ X [MOD q] := by
  have hh := hn.2
  rcases o with (_|_) | ⟨_|_,d⟩
  · exact (Nat.modEq_iff_dvd' (show n ≤ X+6 by omega)).symm
  · exact (Nat.modEq_iff_dvd' (show n ≤ X by omega)).symm
  · exact (Nat.modEq_iff_dvd' (show n ≤ X+6 by omega)).symm
  · exact (Nat.modEq_iff_dvd' (show n ≤ X by omega)).symm

#print axioms transport
#print axioms Y_dvd
#print axioms Z_dvd
end EHReflect.Arithmetic.Mode
