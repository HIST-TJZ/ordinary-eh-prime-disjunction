import EHReflect.K91SignedLaw
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset

def harmonic91 : ℕ → ℝ
  | 0 => 0
  | n+1 => harmonic91 n + 1/(n+1 : ℕ)

def beta91 (a : ℕ) : ℝ := 3/2*harmonic91 (a+1)-11/4

def gg91 (a : ℕ) : ℝ := 3/2*harmonic91 (a+1)+1/2*harmonic91 (a+2)-3

def sigma91 (a b : ℕ) : ℝ :=
  if a=0 then if b=0 then -1 else beta91 b else if b=0 then beta91 a else gg91 a+gg91 b

theorem harmonic91_succ (n : ℕ) :
    harmonic91 (n+1) = harmonic91 n+1/((n:ℝ)+1) := by simp [harmonic91]

theorem beta_step91 (a : ℕ) :
    beta91 (a+1)-beta91 a=3/2/((a:ℝ)+2) := by
  unfold beta91
  rw [harmonic91_succ (a+1)]
  push_cast
  ring

theorem gg_step91 (a : ℕ) :
    gg91 (a+1)-gg91 a=3/2/((a:ℝ)+2)+1/2/((a:ℝ)+3) := by
  unfold gg91
  rw [harmonic91_succ (a+2),harmonic91_succ (a+1)]
  push_cast
  ring

theorem gg_axis91 (a : ℕ) (ha : 0<a) :
    ((a:ℝ)+2)*gg91 a - (∑ i∈range (a-1), gg91 (i+1)) - beta91 a = 2*a-1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  induction n with
  | zero => norm_num [gg91,beta91,harmonic91]
  | succ n ih =>
    have hh := gg_step91 (n+1)
    have hb := beta_step91 (n+1)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at ih ⊢
    rw [sum_range_succ]
    push_cast at hh hb ⊢
    have H : ((n:ℝ)+1+3)*(gg91 (n+1+1)-gg91 (n+1))-(beta91 (n+1+1)-beta91 (n+1))=2 := by
      rw [hh,hb]
      field_simp
      ring
    nlinarith only [H,ih (by omega)]

theorem beta_axis91 (a : ℕ) (ha : 0<a) :
    ((a:ℝ)+1)*beta91 a - (∑ i∈range (a-1), beta91 (i+1)) = (3:ℝ)/2*a-5/2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  induction n with
  | zero => norm_num [beta91,harmonic91]
  | succ n ih =>
    have hh := beta_step91 (n+1)
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at ih ⊢
    rw [sum_range_succ]
    push_cast at hh ⊢
    have H : ((n:ℝ)+1+2)*(beta91 (n+1+1)-beta91 (n+1))=3/2 := by
      rw [hh]
      field_simp
      ring
    nlinarith only [H,ih (by omega)]


def affinePrice91 (a b r : ℕ) : ℝ := tau91 a b*(r:ℝ)+sigma91 a b

theorem affineSymm91 (a b r : ℕ) : affinePrice91 a b r=affinePrice91 b a r := by
  unfold affinePrice91 tau91 sigma91
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [ha,hb] <;> ring

theorem affineBoundarySum91 (a r : ℕ) (ha : 0<a) :
    (∑ j ∈ range a,affinePrice91 0 j (r+1)) =
      (r:ℝ) + (3/2)*(a-1 : ℕ)*((r:ℝ)+1) +
        ∑ j ∈ range (a-1),beta91 (j+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [sum_range_succ']
  simp only [affinePrice91,tau91,sigma91,if_true,Nat.succ_sub_one,Nat.cast_succ]
  have he (j : ℕ) : (if j+1=0 then 1 else (3:ℝ)/2)*((r:ℝ)+1) +
        (if j+1=0 then -1 else beta91 (j+1)) =
          (3:ℝ)/2*((r:ℝ)+1)+beta91 (j+1) := by simp
  simp only [he,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  ring

theorem affineInteriorSum91 (a b r : ℕ) (ha : 0<a) (hb : 0<b) :
    (∑ j ∈ range a,affinePrice91 j b (r+1)) =
      (3/2)*((r:ℝ)+1)+beta91 b +
       (a-1 : ℕ)*(2*((r:ℝ)+1)+gg91 b) +
       ∑ j ∈ range (a-1),gg91 (j+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [sum_range_succ']
  simp only [affinePrice91,tau91,sigma91,show b≠0 by omega,if_false,
    Nat.add_one_ne_zero,if_true,Nat.cast_succ,Nat.succ_sub_one]
  have he (j : ℕ) : (2:ℝ)*((r:ℝ)+1)+(gg91 (j+1)+gg91 b) =
      2*((r:ℝ)+1)+gg91 b+gg91 (j+1) := by ring
  simp only [he,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  ring

theorem affineStep91 (a b r : ℕ) :
    ((a:ℝ)+b+1)*affinePrice91 a b r =
      source91 a b r + ∑ j ∈ range a, affinePrice91 (a-1-j) b (r+1) +
       ∑ j ∈ range b, affinePrice91 a j (r+1) := by
  have hL : (∑ j ∈ range a,affinePrice91 (a-1-j) b (r+1)) =
      ∑ j ∈ range a,affinePrice91 j b (r+1) := by
    exact sum_range_reflect (fun j => affinePrice91 j b (r+1)) a
  rw [hL, sum_congr rfl (fun j hj => affineSymm91 a j (r+1))]
  rcases a with _|a
  · rcases b with _|b
    · simp [affinePrice91,tau91,sigma91,source91];ring
    · rw [show (∑ j ∈ range (b+1),affinePrice91 j 0 (r+1)) =
          ∑ j ∈ range (b+1),affinePrice91 0 j (r+1) by exact sum_congr rfl (fun j hj=>affineSymm91 j 0 (r+1))]
      rw [affineBoundarySum91 _ _ (by omega)]
      have h := beta_axis91 (b+1) (by omega)
      simp [affinePrice91,tau91,sigma91,source91] at *
      push_cast at *
      nlinarith only [h]
  · rcases b with _|b
    · rw [show (∑ j ∈ range (a+1),affinePrice91 j 0 (r+1)) =
          ∑ j ∈ range (a+1),affinePrice91 0 j (r+1) by exact sum_congr rfl (fun j hj=>affineSymm91 j 0 (r+1))]
      rw [affineBoundarySum91 _ _ (by omega)]
      have h := beta_axis91 (a+1) (by omega)
      simp [affinePrice91,tau91,sigma91,source91] at *
      push_cast at *
      nlinarith only [h]
    · rw [affineInteriorSum91 _ _ _ (by omega) (by omega),
        affineInteriorSum91 _ _ _ (by omega) (by omega)]
      have h1 := gg_axis91 (a+1) (by omega)
      have h2 := gg_axis91 (b+1) (by omega)
      simp [affinePrice91,tau91,sigma91,source91] at *
      push_cast at *
      nlinarith only [h1,h2]

theorem spanAffine91 (a b r : ℕ) : spanPrice91 a b r=affinePrice91 a b r := by
  have H (k : ℕ) : ∀ a b r,a+b=k → spanPrice91 a b r=affinePrice91 a b r := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a b r he
      subst k
      rw [spanPrice91_step]
      have hL : (∑ j∈range a,spanPrice91 (a-1-j) b (r+1))=
          ∑ j∈range a,affinePrice91 (a-1-j) b (r+1) := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        exact ih _ (by omega) _ _ _ rfl
      have hR : (∑ j∈range b,spanPrice91 a j (r+1))=
          ∑ j∈range b,affinePrice91 a j (r+1) := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        exact ih _ (by omega) _ _ _ rfl
      rw [hL,hR,← affineStep91]
      push_cast
      field_simp
  exact H _ _ _ _ rfl

#print axioms spanAffine91
end EHReflect.Moments.Coupled
