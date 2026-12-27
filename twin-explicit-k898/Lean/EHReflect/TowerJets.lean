import EHReflect.TowerEnclosure

/-! Small numerical bounds for the smooth cutoff and its reciprocal. -/
noncomputable section
namespace EHReflect.Resolution.Tower
open Path Arithmetic Limit Short

variable {x y : ℝ} {a b : ℤ}

theorem Up.product (u : Up 2 x a) (n : ℕ) (v : Up 2 y b) :
    Up 2 (productPrice n x y) (n+a+b) :=
  ((up2Pow n).mul u).mul v

def invExp (a : ℤ) : ℕ → ℤ
  | 0 => 4
  | k+1 => max 4 (k+a+(k+invExp a k+invExp a k)) + 1

theorem Up.reciprocal (u : Up 2 x a) (n : ℕ) :
    Up 2 (inversePrice x 9 n) (invExp a n) := by
  induction n with
  | zero => exact up2 9 4 (by norm_num) (by norm_num)
  | succ n ih =>
    exact (up2 9 4 (by norm_num) (by norm_num)).add (u.product n (ih.product n ih))

theorem upTransition {n : ℕ} (u : Up 2 (atomPrice n 0) a) :
    Up 2 (transitionPrice n) (n+a+invExp (max a a + 1) n) :=
  u.product n ((u.add u).reciprocal n)

set_option maxHeartbeats 1200000 in
theorem atomSix : atomPrice 6 0 = 3293958423 := by
  norm_num [atomPrice,Nat.factorial]

theorem upT6 : Up 2 (transitionPrice 6) 2550 := by
  have ha := up2 (atomPrice 6 0) 32 (by rw [atomSix]; norm_num) (by rw [atomSix]; norm_num)
  exact (upTransition ha).raise (by norm_num [invExp])

theorem upT5 : Up 2 (transitionPrice 5) 1047 := by
  have e : atomPrice 5 0 = 17152023 := by norm_num [atomPrice,Nat.factorial]
  have ha := up2 (atomPrice 5 0) 25 (by rw [e]; norm_num) (by rw [e]; norm_num)
  exact (upTransition ha).raise (by norm_num [invExp])

theorem upT4 : Up 2 (transitionPrice 4) 408 := by
  have e : atomPrice 4 0 = 131223 := by norm_num [atomPrice,Nat.factorial]
  have ha := up2 (atomPrice 4 0) 18 (by rw [e]; norm_num) (by rw [e]; norm_num)
  exact (upTransition ha).raise (by norm_num [invExp])

theorem upT2 : Up 2 (transitionPrice 2) 50 := by
  have e : atomPrice 2 0 = 39 := by norm_num [atomPrice,Nat.factorial]
  have ha := up2 (atomPrice 2 0) 6 (by rw [e]; norm_num) (by rw [e]; norm_num)
  exact (upTransition ha).raise (by norm_num [invExp])

#print axioms upT6
#print axioms upT5
#print axioms upT4
#print axioms upT2

end EHReflect.Resolution.Tower
