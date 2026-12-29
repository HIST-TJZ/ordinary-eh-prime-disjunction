import EHReflect.Eligible
import EHReflect.SmallProduct

/-! The forbidden root events are binary even when two of the three
roots coalesce. Their product equals the original zero-one restriction. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset

def clearSmall (X n : ℕ) := ∀ l ∈ Short.below (pre X), ¬ l ∣ n
def passSmall (X n : ℕ) := clearSmall X n ∧ clearSmall X (X-n) ∧ clearSmall X (X+2-n)
def divides (l n : ℕ) : ℝ := if l ∣ n then 1 else 0

namespace Mode

def hit (o : Mode) (X n l : ℕ) :=
  o.yFree X l * divides l (o.Y X n) + o.zFree X l * divides l (o.Z X n)

variable {o : Mode} {X n m p l : ℕ}

theorem on_away (h : o.On X m n p) (hl : l.Prime) (hm : ¬ l ∣ m) (hp : ¬ l ∣ p) :
    ¬ n ≡ o.base X [MOD l] := by
  cases o with
  | direct s =>
    intro e
    change n ≡ reflected s X 0 [MOD l] at e
    change n+p = reflected s X 0 at h
    rw [← h] at e
    exact hp (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' n
      (show n+p ≡ n+0 [MOD l] by simpa using e.symm)))
  | reverse s d =>
    intro e
    change n = m*p at h
    have he : l ∣ n := Nat.modEq_zero_iff_dvd.mp e
    rw [h] at he
    exact (hl.dvd_mul.mp he).elim hm hp

theorem hit_binary (o : Mode) (hn : Central X n) (l : ℕ) :
    o.hit X n l = 0 ∨ o.hit X n l = 1 := by
  rw [hit,divides,divides]
  by_cases hy : l ∣ o.Y X n
  · rw [if_pos hy,mul_one]
    by_cases hz : l ∣ o.Z X n
    · have he : o.iZ X % l = o.iY X % l :=
        ((o.Z_dvd hn _).mp hz).symm.trans ((o.Y_dvd hn _).mp hy)
      rw [zFree,rB,if_pos (Or.inr he),zero_mul,add_zero]
      exact o.y_binary _ _
    · rw [if_neg hz,mul_zero,add_zero]
      exact o.y_binary _ _
  · rw [if_neg hy,mul_zero,zero_add]
    split
    · rw [mul_one]
      exact o.z_binary _ _
    · exact .inl (mul_zero _)

theorem hit_zero (hn : Central X n) (h : ¬ n ≡ o.base X [MOD l]) :
    o.hit X n l = 0 ↔ ¬ l ∣ o.Y X n ∧ ¬ l ∣ o.Z X n := by
  rw [hit,divides,divides]
  by_cases hy : l ∣ o.Y X n
  · have hh : o.iY X % l ≠ o.base X % l := fun he => h (((o.Y_dvd hn _).mp hy).trans he)
    rw [if_pos hy,yFree,rA,if_neg hh,mul_one]
    rcases o.z_binary X l with hz|hz <;> split <;> simp [hz,hy]
  · rw [if_neg hy,mul_zero,zero_add]
    by_cases hz : l ∣ o.Z X n
    · have hh := (o.Z_dvd hn _).mp hz
      have he : ¬ (o.iZ X % l = o.base X % l ∨ o.iZ X % l = o.iY X % l) :=
        fun e => e.elim (fun e' => h (hh.trans e')) (fun e' => hy ((o.Y_dvd hn _).mpr (hh.trans e')))
      rw [if_pos hz,zFree,rB,if_neg he]
      simp [hz]
    · simp [hy,hz]

theorem hits_pass (h : o.On X m n p) (hn : Central X n)
    (hm : clearSmall X m) (hp : clearSmall X p) :
    (∀ l ∈ Short.below (pre X), o.hit X n l = 0) ↔ passSmall X n := by
  have he (l : ℕ) (hl : l ∈ Short.below (pre X)) :
      o.hit X n l = 0 ↔ ¬ l ∣ n ∧ ¬ l ∣ X-n ∧ ¬ l ∣ X+2-n := by
    have ha := on_away h (prime_below _ l hl) (hm l hl) (hp l hl)
    rw [hit_zero hn ha]
    have hb := hn.2
    rcases o with (_|_) | ⟨_|_,d⟩
    · have ht : ¬ l ∣ X-n := fun e => ha ((Nat.modEq_iff_dvd' (show n ≤ X by omega)).mpr e)
      exact ⟨fun e => ⟨e.1,ht,e.2⟩,fun e => ⟨e.1,e.2.2⟩⟩
    · have ht : ¬ l ∣ X+2-n := fun e => ha ((Nat.modEq_iff_dvd' (show n ≤ X+2 by omega)).mpr e)
      exact ⟨fun e => ⟨e.1,e.2,ht⟩,fun e => ⟨e.1,e.2.1⟩⟩
    · have ht : ¬ l ∣ n := fun e => ha (Nat.modEq_zero_iff_dvd.mpr e)
      exact ⟨fun e => ⟨ht,e.1,e.2⟩,fun e => ⟨e.2.1,e.2.2⟩⟩
    · have ht : ¬ l ∣ n := fun e => ha (Nat.modEq_zero_iff_dvd.mpr e)
      exact ⟨fun e => ⟨ht,e.2,e.1⟩,fun e => ⟨e.2.2,e.2.1⟩⟩
  simp only [passSmall,clearSmall]
  exact ⟨fun h => ⟨fun l hl => ((he l hl).mp (h l hl)).1,
    fun l hl => ((he l hl).mp (h l hl)).2.1,fun l hl => ((he l hl).mp (h l hl)).2.2⟩,
    fun h l hl => (he l hl).mpr ⟨h.1 _ hl,h.2.1 _ hl,h.2.2 _ hl⟩⟩

open scoped Classical in
theorem pass_product (h : o.On X m n p) (hn : Central X n)
    (hm : clearSmall X m) (hp : clearSmall X p) :
    ∏ l ∈ Short.below (pre X), (1-o.hit X n l) = if passSmall X n then (1:ℝ) else 0 := by
  by_cases ha : passSmall X n
  · rw [if_pos ha]
    exact prod_eq_one fun l hl => by rw [(hits_pass h hn hm hp).mpr ha l hl,sub_zero]
  · rw [if_neg ha]
    have he := mt (hits_pass h hn hm hp).mp ha
    push_neg at he
    obtain ⟨l,hl,ht⟩ := he
    apply prod_eq_zero hl
    rw [(o.hit_binary hn l).resolve_left ht,sub_self]

#print axioms pass_product
#print axioms hit_binary
end Mode
end EHReflect.Arithmetic
