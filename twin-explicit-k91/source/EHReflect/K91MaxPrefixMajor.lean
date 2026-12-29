import EHReflect.K91MaxPrefix
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Set Moments

theorem prefix_divisor_lower91 {X Y k m : ℕ} (hY : RealColumn X Y) (hm : m∣Y)
    (hcard : m.primeFactors.card=k) {F : Parts→ℕ→ℝ} {C : ℝ}
    (hF : ∀ x T,0≤F x T)
    (hC : ∀ l∈orders m,(digits (Real.log X) l).prod*F (digits (Real.log X) l) (Y/m)≥C) :
    (k.factorial:ℝ)*C≤prefixSum (Real.log X) k Y F := by
  unfold prefixSum
  have hM : m∈Y.divisors := Nat.mem_divisors.mpr ⟨hm,hY.sq.ne_zero⟩
  have hN : ∀ n∈Y.divisors,0≤∑ l∈(orders n).filter (fun l=>l.length=k),
      (digits (Real.log X) l).prod*F (digits (Real.log X) l) (Y/n) := by
    intro n hn
    exact sum_nonneg fun l _=>mul_nonneg (digits_prod _ _).le (hF _ _)
  have HH := single_le_sum hN hM
  have he : (orders m).filter (fun l=>l.length=k)=orders m :=
    filter_true_of_mem fun l hl=>(orders_length hl).trans hcard
  rw [he] at HH
  refine le_trans ?_ HH
  rw [← hcard,←orders_card,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum hC

theorem maxPrefix_lower91 {X Y r : ℕ} (hY : RealColumn X Y) (hr : 2≤r)
    (hcard : Y.primeFactors.card=r) {F : Parts→ℕ→ℝ} {C : ℝ}
    (hF : ∀ x T,0≤F x T)
    (hC : ∀ p∈Y.primeFactors, (∀ q∈Y.primeFactors,coord X q≤coord X p) →
      ∀ l∈orders (Y/p), (digits (Real.log X) l).prod*F (digits (Real.log X) l) p≥C) :
    ((r-1).factorial:ℝ)*C≤prefixSum (Real.log X) (r-1) Y F := by
  obtain ⟨p,hp,hmax,hTcard,_,_⟩ := maxPrime_choice91 hY hr hcard
  have hD := Nat.dvd_of_mem_primeFactors hp
  have hR := hY.residual.div hD
  have hT : 0<Y/p := Nat.pos_of_ne_zero hR.sq.ne_zero
  have hdiv : Y/(Y/p)=p := Nat.div_eq_of_eq_mul_left hT (Nat.mul_div_cancel' hD).symm
  apply prefix_divisor_lower91 hY (Nat.div_dvd_of_dvd hD) hTcard hF
  intro l hl
  rw [hdiv]
  exact hC p hp hmax l hl
#print axioms maxPrefix_lower91
end EHReflect.Arithmetic
