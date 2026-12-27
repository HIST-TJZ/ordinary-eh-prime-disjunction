import EHReflect.DirectMark224
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Finset Limit
open Resolution.Aux224

def major (X : ℕ) (w l0 l1 : ℝ) (H : ℝ→ℝ) (T : ℕ) :=
  (singletonBatch (1/(2*l0)) H).read (Real.log X) T+
  (singletonBatch (l0/2) (rescale w aux)).read (Real.log X) T+
  (markedQ X w l1 H).read (Real.log X) T+(markedR X w l1).read (Real.log X) T

theorem point {X T : ℕ} {w l0 l1 : ℝ}
    (hw : 0<w) (hl0 : 0<l0) (hl1 : 0<l1)
    (hl : 0<Real.log X) (ht : ResidualInt X T) (H : ℝ→ℝ) :
    |sieve (Real.log X) H T|≤major X w l0 l1 H T := by
  by_cases hh : ∀ p ∈ T.primeFactors,w≤coord X p
  · have hu := aux_unit hw hh
    change (sieve (Real.log X) (rescale w aux) T)^2=1 at hu
    unfold major
    rw [singleton_read,singleton_read,hu,mul_one]
    exact (young_abs _ hl0).trans (le_add_of_nonneg_right (batchQ_nn hl1 hl H) |>.trans
      (le_add_of_nonneg_right (batchR_nn hl1 hl)))
  · push_neg at hh
    obtain ⟨q,hq,hq'⟩ := hh
    obtain ⟨p,hp,hmin⟩ := exists_min_image T.primeFactors (coord X) ⟨q,hq⟩
    have hpu : p ∈ upto X w := upto_mem.mpr ⟨ht.primes_mem hp,(hmin q hq).trans hq'.le⟩
    have hz := (coord_range hl (ht.primes_mem hp)).1
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hu : (auxLane (coord X p)).actual (Real.log X) (T/p)=1 := by
      apply aux_unit hz
      intro r hr
      exact hmin r (by
        have he := Opened.leftover ht.sq hd
        rw [he] at hr
        exact (mem_sdiff.mp hr).1)
    have hqp : coord X p/(2*(l1*Real.sqrt (coord X p)))*
        (sieve (Real.log X) (quotientStep H (coord X p)) (T/p))^2 ≤
        (markedQ X w l1 H).read (Real.log X) T := by
      have ha := single_le_sum (f:=fun r=>if r ∣ T then
        (markedQ X w l1 H).pay r*((markedQ X w l1 H).slot r).actual (Real.log X) (T/r) else 0)
        (fun r hr=>by
          have hh := (coord_range hl (upto_mem.mp hr).1).1
          dsimp only []; split
          · exact mul_nonneg (by change 0≤coord X r/(2*(l1*Real.sqrt (coord X r))); positivity) (sq_nonneg _)
          · exact le_rfl) hpu
      simpa only [if_pos hd,markedQ,Lane.actual,Batch.read] using ha
    have hrp : coord X p*(l1*Real.sqrt (coord X p))/2 ≤
        (markedR X w l1).read (Real.log X) T := by
      have ha := single_le_sum (f:=fun r=>if r ∣ T then
        (markedR X w l1).pay r*((markedR X w l1).slot r).actual (Real.log X) (T/r) else 0)
        (fun r hr=>by
          have hh := (coord_range hl (upto_mem.mp hr).1).1
          dsimp only []; split
          · exact mul_nonneg (by change 0≤coord X r*(l1*Real.sqrt (coord X r))/2; positivity) (sq_nonneg _)
          · exact le_rfl) hpu
      change (if p ∣ T then coord X p*(l1*Real.sqrt (coord X p))/2*
        (auxLane (coord X p)).actual (Real.log X) (T/p) else 0)≤_ at ha
      rw [if_pos hd,hu,mul_one] at ha
      exact ha
    rw [remove_physical hl ht.sq hp H,abs_mul,abs_of_pos hz]
    have hY := mul_le_mul_of_nonneg_left (young_abs (sieve (Real.log X)
      (quotientStep H (coord X p)) (T/p)) (show 0<l1*Real.sqrt (coord X p) by positivity)) hz.le
    have he := add_le_add hqp hrp
    unfold major
    rw [singleton_read,singleton_read]
    have h₁ : 0≤1/(2*l0)*(sieve (Real.log X) H T)^2 := by positivity
    have h₂ : 0≤l0/2*(sieve (Real.log X) (rescale w aux) T)^2 := by positivity
    calc
      _ ≤ coord X p * (1/(2*(l1*Real.sqrt (coord X p)))*(sieve (Real.log X)
        (quotientStep H (coord X p)) (T/p))^2+(l1*Real.sqrt (coord X p))/2) := hY
      _ = coord X p/(2*(l1*Real.sqrt (coord X p)))*(sieve (Real.log X) (quotientStep H (coord X p)) (T/p))^2 + coord X p*(l1*Real.sqrt (coord X p))/2 := by
        ring
      _ ≤ _ := by linarith only [he,h₁,h₂]

#print axioms point
end EHReflect.Arithmetic.DirectMark224
