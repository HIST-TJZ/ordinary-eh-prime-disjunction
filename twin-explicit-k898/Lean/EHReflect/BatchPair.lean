import EHReflect.Batches

/-! Put a batch in either of the two columns. The same test
factorizes in the product model, including its optional prime mark. -/
noncomputable section
namespace EHReflect.Arithmetic.Batch
open Short Finset Limit

def pairedTest (J : Batch) (s : Bool) (f : Parts → ℝ) (R : Parts → Lane) : Test where
  side := s
  weight := fun x p => f x * J.pay p
  left := fun x p => if s then J.slot p else R x
  right := fun x p => if s then R x else J.slot p

def outcome (J : Batch) (s : Bool) (f : Parts → ℝ) (R : Parts → Lane)
    (L : ℝ) (x : Parts) (T Z : ℕ) :=
  if s then f x * (J.read L T * (R x).actual L Z)
  else f x * ((R x).actual L T * J.read L Z)

theorem residual_eq (J : Batch) (s : Bool) (f : Parts → ℝ) (R : Parts → Lane)
    (L : ℝ) (x : Parts) (T Z : ℕ) :
    (J.pairedTest s f R).residual L J.K x T Z = J.outcome s f R L x T Z := by
  cases s <;>
    simp only [pairedTest,Test.residual,Test.useY,Test.useZ,outcome,Bool.false_eq_true,if_true,
      if_false,one_dvd,and_true,true_and,Nat.div_one,read,mul_sum,sum_mul] <;>
    apply sum_congr rfl <;> intro p _ <;> split <;> ring

theorem paired_observed (J : Batch) (s : Bool) (f : Parts → ℝ) (R : Parts → Lane)
    (o : Mode) (X k : ℕ) :
    (J.pairedTest s f R).observed o X k J.K =
      o.charge X k (J.outcome s f R (Real.log X)) := by
  rw [Test.as_charge]
  apply congrArg (o.charge X k)
  funext x T Z
  exact residual_eq _ _ _ _ _ _ _ _

theorem paired_value (J : Batch) (s : Bool) (f : Parts → ℝ) (R : Parts → Lane) (X k : ℕ) :
    (J.pairedTest s f R).value X k J.K =
      J.amount X * probe X k (fun x => f x * Test.norm X (R x)) := by
  rw [Test.value_probe,← probe_mul]
  apply congrArg (probe X k)
  funext x
  rw [Test.response,amount,sum_mul]
  apply sum_congr rfl
  intro p _
  cases s <;> simp only [pairedTest,Bool.false_eq_true,if_false,if_true] <;> ring

variable {J : Batch} {X k : ℕ} {M w E B δ : ℝ} {f : Parts → ℝ}
    {R : Parts → Lane} {o : Mode}

theorem Ready.pair (h : J.Ready X M w E) (hl : 0 < Real.log X) (hB : 0 ≤ B)
    (hc : ∀ x : Parts, x.length = k → inBox x → f x ≠ 0 →
      ∃ b, (R x).Controls 1 b ∧ |f x| ≤ B ∧ x.sum+w+b ≤ 1-o.loss-δ) (s : Bool) :
    (J.pairedTest s f R).ShortTest o X k J.K δ (B*M) := by
  apply Test.Local.short _ hl h.pts (mul_nonneg hB h.nn)
  intro x hx hx' p hp he
  obtain ⟨a,ha,hb,hu⟩ := hc x hx hx' (left_ne_zero_of_mul he)
  obtain ⟨D,d,hd,hp',ht⟩ := h.local_ctrl p hp
  have hh : |f x * J.pay p| * D ≤ B*M := by
    rw [abs_mul,mul_assoc]
    exact mul_le_mul hb hp' (mul_nonneg (abs_nonneg _) hd.nn) hB
  cases s
  · exact ⟨1,D,a,d,ha,hd,by simpa only [pairedTest,one_mul] using hh,by linarith only [hu,ht]⟩
  · exact ⟨D,1,d,a,hd,ha,by simpa only [pairedTest,mul_one] using hh,by linarith only [hu,ht]⟩

#print axioms Ready.pair
#print axioms paired_value
end EHReflect.Arithmetic.Batch
