import EHReflect.ThinMask
import EHReflect.ThinOdds
import EHReflect.SizedHead

/-! The deleted lane and its value estimate. The same bound on ShortTest applies for every deletion. -/
noncomputable section
namespace EHReflect.Resolution.Thin
open Short Finset Arithmetic Limit SizedLimit

variable {X k : ℕ} {C b B η : ℝ} {s : Bool} {D : Finset ℕ} {g : Parts → ℝ}

def lane (X : ℕ) (b : ℝ) (D : Finset ℕ) :=
  Lane.squared (mask (Real.log X) b (primes X) D)

def bill (X : ℕ) (b η : ℝ) (g : Parts → ℝ) (D : Finset ℕ) :=
  Test.plain (headPay b η g) headShield (fun _ => lane X b D)

theorem norm_paid (hC : Guard X C) (hw : Window X (pre X)) (hb : Sized X b)
    (hd : D ⊆ primes X) :
    0 ≤ keep D * Test.norm X (lane X b D) ∧ keep D * Test.norm X (lane X b D) ≤ C/b := by
  have hP : Primes (primes X) := prime_large _ _
  have hk := keep_nn (primes_mono hP hd)
  have hs := factor_pos hw
  refine ⟨mul_nonneg hk (mul_nonneg hs.le (Short.square_nn hP _ _)),?_⟩
  apply le_trans _ (hC.bound hb).2
  rw [Test.norm,lane,Lane.kernel,mask_kernel hP hw.log_pos,mul_left_comm,Test.norm,shield,
    Lane.kernel]
  exact mul_le_mul_of_nonneg_left (erase_square hP hd _ _) hs.le

theorem bill_short (hb : 0 < b) (hη : 0 < η)
    (hp : ∀ t, 0 ≤ g t) (hB : 0 ≤ B)
    (hg : ∀ x : Parts, x.length = k → inBox x → |g (topUp x)| ≤ B)
    (hl : 0 < Real.log X) (s : Bool) (D : Finset ℕ) :
    (bill X b η g D).ShortTest (.direct s) X k {1} b (B+η) := by
  apply Test.Local.short _ hl (singleton_subset_iff.mpr (mem_insert_self _ _)) (by positivity)
  intro x hx hx' p hp' he
  obtain rfl := mem_singleton.mp hp'
  change headPay b η g x ≠ 0 at he
  have hy : 6*b < 1-x.sum := by
    by_contra hn
    exact he (if_neg hn)
  refine ⟨1,1,2*((1-x.sum)/4),2*b,shield_ctrl (by linarith),mask_control _ hb _ _,?_,?_⟩
  · change |headPay b η g x| * _ ≤ _
    rw [one_mul,mul_one,abs_of_nonneg (headPay_nn hp hη hb x),headPay,if_pos hy]
    exact (mul_le_of_le_one_left (add_nonneg (hp _) hη.le)
      (sub_le_self _ (box_sum_nonneg hx'))).trans (add_le_add_right
        ((le_abs_self _).trans (hg _ hx hx')) _)
  · rw [coord,part_one,Mode.loss]
    linarith only [hy]

theorem bill_value (hC : Guard X C) (hw : Window X (pre X)) (hb : Sized X b)
    (hp : ∀ t, 0 ≤ g t) (hη : 0 < η) (k : ℕ) (hd : D ⊆ primes X) :
    keep D * (bill X b η g D).value X k {1} ≤
      (4*C^2/b) * probe X k (fun x => g (topUp x)+η) := by
  have h₀ : ∀ (c : ℝ) (f : Parts → ℝ), c*probe X k f = probe X k (fun x => c*f x) := by
    intro c f
    rw [probe,probe,mul_sum]
    apply sum_congr rfl
    intro l _
    ring
  rw [bill,Test.plain_value,h₀]
  apply probe_upper hw.log_pos
  intro x _ hx
  have hh := head_kernel hC hb (le_refl b) hp hη hx
  obtain ⟨hz,h₁⟩ := norm_paid hC hw hb hd
  refine le_trans (le_of_eq ?_) ((mul_le_mul hh h₁ hz (mul_nonneg (by have := hC.pos; positivity)
    (add_nonneg (hp _) hη.le))).trans_eq ?_) <;> ring

#print axioms norm_paid
#print axioms bill_short
#print axioms bill_value

end EHReflect.Resolution.Thin
