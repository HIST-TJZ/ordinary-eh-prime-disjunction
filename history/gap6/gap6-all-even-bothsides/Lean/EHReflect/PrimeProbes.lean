import EHReflect.PrimeBand
import EHReflect.OpenTest

/-! Product-model sums for all ordered prefixes, with exactly their
logarithmic weights. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Pack Limit

def probeWt (X : ℕ) (l : List ℕ) := seqWt l * (digits (Real.log X) l).prod
def probe (X k : ℕ) (f : Parts → ℝ) :=
  ∑ l ∈ words (primes X) k, probeWt X l * f (digits (Real.log X) l)

variable {X k : ℕ} {l : List ℕ} {p : ℕ} {B : ℝ} {f g : Parts → ℝ}

@[simp] theorem seqWt_nil : seqWt [] = 1 := rfl

@[simp] theorem seqWt_cons (p : ℕ) (l : List ℕ) :
    seqWt (p::l) = (1/(p:ℝ)) * seqWt l := rfl

theorem probeWt_nn (X : ℕ) (l : List ℕ) : 0 ≤ probeWt X l := by
  have hh : 0 ≤ seqWt l := by
    induction l with
    | nil => rw [seqWt_nil]; norm_num
    | cons p l ih => rw [seqWt_cons]; positivity
  exact mul_nonneg hh (digits_prod _ _).le

theorem digit_box (hl : 0 < Real.log X) (hw : l ∈ words (primes X) k) :
    (digits (Real.log X) l).length = k ∧ inBox (digits (Real.log X) l) := by
  obtain ⟨ha,hb⟩ := words_mem.mp hw
  refine ⟨(digits_length _ _).trans ha,?_⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  rw [digit_eq hl (prime_large _ _ p (hb p hp))]
  exact Set.Ioc_subset_Icc_self (coord_range hl (hb p hp))

theorem probe_cons (hl : 0 < Real.log X) (hp : p ∈ primes X) (l : List ℕ) :
    probeWt X (p::l) = probeWt X l * primeWt X p := by
  simp only [probeWt,seqWt_cons,digits,List.map_cons,List.prod_cons,digit_eq hl (prime_large _ _ p hp),
    primeWt,coord]
  ring

theorem probe_total (hl : 0 < Real.log X) (k : ℕ) :
    ∑ l ∈ words (primes X) k, probeWt X l ≤ (2:ℝ)^k := by
  induction k with
  | zero => simp [words,probeWt,seqWt,digits]
  | succ k ih =>
    rw [words_sum,pow_succ']
    refine le_trans ?_ (mul_le_mul (prefix_total hl) ih (sum_nonneg fun _ _ => probeWt_nn _ _)
      (by norm_num))
    rw [sum_mul_sum]
    apply sum_le_sum
    intro p hp
    apply sum_le_sum
    intro l _
    rw [probe_cons hl hp,mul_comm]

theorem probe_distance (hl : 0 < Real.log X) (hb : 0 ≤ B)
    (h : ∀ x : Parts, x.length = k → inBox x → |f x - g x| ≤ B) :
    |probe X k f - probe X k g| ≤ 2^k * B := by
  rw [probe,probe,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (probe_total hl _) hb)
  rw [sum_mul]
  apply sum_le_sum
  intro l hw
  have hh := digit_box hl hw
  rw [← mul_sub,abs_mul,abs_of_nonneg (probeWt_nn _ _)]
  exact mul_le_mul_of_nonneg_left (h _ hh.1 hh.2) (probeWt_nn _ _)

theorem probe_step (hl : 0 < Real.log X) (k : ℕ) (f : Parts → ℝ) :
    probe X (k+1) f = probe X k (fun l => PrimeBand.integral X 0 1 (fun x => f (x::l))) := by
  rw [probe,words_sum,sum_comm,probe]
  apply sum_congr rfl
  intro l _
  rw [PrimeBand.integral,PrimeBand.cut_all hl,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [probe_cons hl hp,mul_assoc]
  simp only [digits,List.map_cons,digit_eq hl (prime_large _ _ _ hp),coord]

#print axioms probe_step
#print axioms probe_distance
end EHReflect.Arithmetic
