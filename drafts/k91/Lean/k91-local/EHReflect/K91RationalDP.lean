import EHReflect.K91AffineDP
namespace EHReflect.Moments.Coupled
open Finset

def qQ91 (i : ℕ) : ℚ := if i=0 then 0 else 1-2/(2:ℚ)^i
def apQ91 (k : ℕ) (p : Bool) : ℚ :=
  if k=0 then if p then 0 else 1 else if k=1 then 0
  else 1/8 + (if p then -1 else 1)*((1:ℚ)-k)/(2:ℚ)^(k+1)
def stepQ91 (k : ℕ) (p : Bool) (i : ℕ) : ℚ :=
  qQ91 i * apQ91 (k-i) (!p) / ((k:ℚ)*apQ91 k p)
def harmonicQ91 : ℕ → ℚ
  | 0 => 0
  | n+1 => harmonicQ91 n + 1/(n+1 : ℕ)
def betaQ91 (a : ℕ) : ℚ := 3/2*harmonicQ91 (a+1)-11/4
def ggQ91 (a : ℕ) : ℚ := 3/2*harmonicQ91 (a+1)+1/2*harmonicQ91 (a+2)-3
def tauQ91 (a b : ℕ) : ℚ := if a=0 then if b=0 then 1 else 3/2 else if b=0 then 3/2 else 2
def sigQ91 (a b : ℕ) : ℚ :=
  if a=0 then if b=0 then -1 else betaQ91 b else if b=0 then betaQ91 a else ggQ91 a+ggQ91 b

@[simp] theorem cast_qQ91 (i : ℕ) : (qQ91 i:ℝ)=q91 i := by
  unfold qQ91 q91
  split <;> simp
@[simp] theorem cast_apQ91 (k : ℕ) (p : Bool) : (apQ91 k p:ℝ)=ap91 k p := by
  unfold apQ91 ap91
  split <;> split <;> try rfl
  all_goals cases p <;> simp [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_pow]
@[simp] theorem cast_stepQ91 (k : ℕ) (p : Bool) (i : ℕ) : (stepQ91 k p i:ℝ)=step91 k p i := by
  simp [stepQ91,step91]
@[simp] theorem cast_harmonicQ91 (n : ℕ) : (harmonicQ91 n:ℝ)=harmonic91 n := by
  induction n with
  | zero => simp [harmonicQ91,harmonic91]
  | succ n ih => simp [harmonicQ91,harmonic91,ih]
@[simp] theorem cast_betaQ91 (a : ℕ) : (betaQ91 a:ℝ)=beta91 a := by simp [betaQ91,beta91]
@[simp] theorem cast_ggQ91 (a : ℕ) : (ggQ91 a:ℝ)=gg91 a := by simp [ggQ91,gg91]
@[simp] theorem cast_tauQ91 (a b : ℕ) : (tauQ91 a b:ℝ)=tau91 a b := by
  unfold tauQ91 tau91
  split <;> split <;> norm_num
@[simp] theorem cast_sigQ91 (a b : ℕ) : (sigQ91 a b:ℝ)=sigma91 a b := by
  unfold sigQ91 sigma91
  split <;> split <;> simp

def costAQ91 (α : ℕ→Bool→ℚ) (k : ℕ) (p : Bool) :=
  α k p + ∑ j ∈ range (k-1), |stepQ91 k p (j+1)-α k p| * tauQ91 j (k-2-j)
def costCQ91 (α : ℕ→Bool→ℚ) (k : ℕ) (p : Bool) :=
  -α k p + ∑ j ∈ range (k-1), |stepQ91 k p (j+1)-α k p| * sigQ91 j (k-2-j)

@[simp] theorem cast_costAQ91 (α : ℕ→Bool→ℚ) (k : ℕ) (p : Bool) :
    (costAQ91 α k p:ℝ)=costA91 (fun k p=>(α k p:ℝ)) k p := by
  simp [costAQ91,costA91,Rat.cast_abs]
@[simp] theorem cast_costCQ91 (α : ℕ→Bool→ℚ) (k : ℕ) (p : Bool) :
    (costCQ91 α k p:ℝ)=costC91 (fun k p=>(α k p:ℝ)) k p := by
  simp [costCQ91,costC91,Rat.cast_abs]

def checkRowQ91 (α A C : ℕ→Bool→ℚ) (k : ℕ) (p : Bool) : Prop :=
  0≤A k p ∧ 0≤A k p+C k p ∧
  costAQ91 α k p+∑ j ∈ range (k-1),stepQ91 k p (j+1)*A (k-1-j) (!p) ≤ A k p ∧
  costCQ91 α k p+∑ j ∈ range (k-1),stepQ91 k p (j+1)*(A (k-1-j) (!p)+C (k-1-j) (!p)) ≤ C k p

instance (α A C : ℕ→Bool→ℚ) (k : ℕ) (p : Bool) : Decidable (checkRowQ91 α A C k p) := by
  unfold checkRowQ91
  infer_instance

theorem cert_of_Q91 (α A C : ℕ→Bool→ℚ) (J : ℕ)
    (h : ∀ k≤J,∀ p,checkRowQ91 α A C k p) :
    AffineCert91 (fun k p=>(α k p:ℝ)) (fun k p=>(A k p:ℝ)) (fun k p=>(C k p:ℝ)) J := by
  constructor
  · intro k hk p
    exact_mod_cast (h k hk p).1
  · intro k hk p
    exact_mod_cast (h k hk p).2.1
  · intro k hk p
    have H := (h k hk p).2.2.1
    have H' := (Rat.cast_le (K:=ℝ)).mpr H
    simpa only [Rat.cast_add,Rat.cast_sum,Rat.cast_mul,cast_costAQ91,cast_costCQ91,cast_stepQ91] using H'
  · intro k hk p
    have H := (h k hk p).2.2.2
    have H' := (Rat.cast_le (K:=ℝ)).mpr H
    simpa only [Rat.cast_add,Rat.cast_sum,Rat.cast_mul,cast_costAQ91,cast_costCQ91,cast_stepQ91] using H'

#print axioms cert_of_Q91
end EHReflect.Moments.Coupled
