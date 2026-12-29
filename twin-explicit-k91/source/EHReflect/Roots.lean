import EHReflect.ModeEval

/-! Canonical order of excluded roots: the base residue is already
excluded by primality. Among the others only distinct residues are used. -/
noncomputable section
namespace EHReflect.Arithmetic
open Finset

def roots (X p : ℕ) : Finset ℕ := {0, X % p, (X+2) % p}
def excluded (X p : ℕ) : ℝ := ((roots X p).card:ℝ) - 1

def rA (a b : ℕ) : ℝ := if b = a then 0 else 1
def rB (a b c : ℕ) : ℝ := if c = a ∨ c = b then 0 else 1

theorem count_extra (a b c : ℕ) :
    (({c,b,a} : Finset ℕ).card:ℝ) - 1 = rA a b + rB a b c := by
  have h₁ : (({b,a} : Finset ℕ).card:ℝ) = 1 + rA a b := by
    by_cases h : b = a
    · simp [h,rA]
    · rw [card_insert_of_not_mem (by simpa using h : b ∉ ({a}:Finset ℕ)),card_singleton,
        rA,if_neg h]
      norm_num
  by_cases h : c = a ∨ c = b
  · rw [card_insert_of_mem (by simpa [or_comm] using h : c ∈ ({b,a}:Finset ℕ)),
      rB,if_pos h,h₁]
    ring
  · rw [card_insert_of_not_mem (by simpa [or_comm] using h : c ∉ ({b,a}:Finset ℕ)),
      Nat.cast_add,Nat.cast_one,rB,if_neg h,h₁]
    ring

namespace Mode

def base : Mode → ℕ → ℕ
  | .direct s => fun X => reflected s X 0
  | .reverse _ _ => fun _ => 0

def iY : Mode → ℕ → ℕ
  | .direct _ => fun _ => 0
  | .reverse s _ => fun X => reflected s X 0

def iZ : Mode → ℕ → ℕ
  | .direct s => fun X => reflected (!s) X 0
  | .reverse s _ => fun X => reflected (!s) X 0

def yFree (o : Mode) (X p : ℕ) := rA (o.base X % p) (o.iY X % p)
def zFree (o : Mode) (X p : ℕ) := rB (o.base X % p) (o.iY X % p) (o.iZ X % p)

theorem root_order (o : Mode) (X p : ℕ) :
    roots X p = {o.iZ X % p,o.iY X % p,o.base X % p} := by
  ext r
  rcases o with (_|_) | ⟨_|_,d⟩ <;>
    simp only [roots,mem_insert,mem_singleton,iY,iZ,base,reflected,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false,Nat.sub_zero,Nat.zero_mod] <;> tauto

theorem roots_count (o : Mode) (X p : ℕ) :
    excluded X p = o.yFree X p + o.zFree X p := by
  rw [excluded,root_order o]
  exact count_extra _ _ _

theorem y_binary (o : Mode) (X p : ℕ) : o.yFree X p = 0 ∨ o.yFree X p = 1 := by
  unfold yFree rA
  split <;> simp

theorem z_binary (o : Mode) (X p : ℕ) : o.zFree X p = 0 ∨ o.zFree X p = 1 := by
  unfold zFree rB
  split <;> simp

end Mode

theorem excluded_bounds (X p : ℕ) : 0 ≤ excluded X p ∧ excluded X p ≤ 2 := by
  let o := Mode.direct false
  rw [Mode.roots_count o]
  rcases o.y_binary X p with h|h <;> rcases o.z_binary X p with e|e <;> norm_num [h,e]

theorem excluded_small {X p : ℕ} (h : GoodBase X) (hp : p.Prime) (hl : p < 5) :
    excluded X p = if p = 2 then 0 else 1 := by
  unfold GoodBase at h
  have ht := hp.two_le
  have hf : p ≠ 4 := by intro e; exact (by decide : ¬Nat.Prime 4) (e ▸ hp)
  rcases (show p = 2 ∨ p = 3 by omega) with hp2|hp3
  · subst p
    have ha : X%2 = 0 := by omega
    have hb : (X+2)%2 = 0 := by omega
    norm_num [excluded,roots,ha,hb]
  · subst p
    rcases h with h0|h4
    · have ha : X%3 = 0 := by omega
      have hb : (X+2)%3 = 2 := by omega
      norm_num [excluded,roots,ha,hb]
    · have ha : X%3 = 1 := by omega
      have hb : (X+2)%3 = 0 := by omega
      norm_num [excluded,roots,ha,hb]

#print axioms Mode.roots_count
#print axioms excluded_small
end EHReflect.Arithmetic
