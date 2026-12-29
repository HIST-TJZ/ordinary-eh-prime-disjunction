import EHReflect.BatchEstimate224
import EHReflect.Sharp224
import EHReflect.DivisorStep
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Finset Limit
open Resolution.Aux224

def auxLane (w : ℝ) := Lane.squared (rescale w aux)
def singletonBatch (c : ℝ) (F : ℝ→ℝ) : Batch :=
  ⟨{1},fun _=>c,fun _=>Lane.squared F⟩
def markedQ (X : ℕ) (w lam : ℝ) (H : ℝ→ℝ) : Batch :=
  ⟨upto X w,fun p=>coord X p/(2*(lam*Real.sqrt (coord X p))),
    fun p=>Lane.squared (quotientStep H (coord X p))⟩
def markedR (X : ℕ) (w lam : ℝ) : Batch :=
  ⟨upto X w,fun p=>coord X p*(lam*Real.sqrt (coord X p))/2,
    fun p=>auxLane (coord X p)⟩

theorem aux_unit {X T : ℕ} {w : ℝ} (hw : 0<w)
    (ht : ∀ p ∈ T.primeFactors,w≤coord X p) :
    (auxLane w).actual (Real.log X) T=1 := by
  change (sieve (Real.log X) (rescale w aux) T)^2=1
  rw [sieve,Q_rough (F:=rescale w aux) hw (fun x hx=>show rescale w aux x=0 from aux_zero_right ((one_le_div hw).mpr hx)),rescale,zero_div,aux_zero,one_pow]
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact ht p (mem_toList.mp hp)

theorem singleton_read (c : ℝ) (F : ℝ→ℝ) (L : ℝ) (T : ℕ) :
    (singletonBatch c F).read L T=c*(sieve L F T)^2 := by
  simp [singletonBatch,Batch.read,Lane.actual]

theorem young_abs (a : ℝ) {lam : ℝ} (hlam : 0<lam) :
    |a|≤1/(2*lam)*a^2+lam/2 := by

  have ha := sq_nonneg (|a|-lam)
  rw [sub_sq,sq_abs] at ha
  apply (mul_le_mul_right (show 0<2*lam by positivity)).mp
  calc
    |a| * (2*lam) ≤ a^2+lam^2 := by linarith only [ha]
    _ = (1/(2*lam)*a^2+lam/2)*(2*lam) := by field_simp [hlam.ne']; ring

theorem remove_physical {X T p : ℕ} (hl : 0<Real.log X) (ht : Squarefree T)
    (hp : p ∈ T.primeFactors) (H : ℝ→ℝ) :
    sieve (Real.log X) H T=coord X p*sieve (Real.log X) (quotientStep H (coord X p)) (T/p) := by
  have hpos : 0<coord X p := div_pos (Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)) hl
  have he : stepDiff H (part (Real.log X) p)=fun x=>coord X p*quotientStep H (coord X p) x := by
    funext x
    rw [quotientStep,mul_div_cancel₀ _ hpos.ne']
    rfl
  rw [sieve_remove _ ht hp,he,sieve,sieve,Q,Q,diff_mul]

theorem batchQ_nn {X T : ℕ} {w lam : ℝ} (hlam : 0<lam) (hl : 0<Real.log X) (H : ℝ→ℝ) :
    0≤(markedQ X w lam H).read (Real.log X) T := by
  apply sum_nonneg
  intro p hp
  have hz := (coord_range hl (upto_mem.mp hp).1).1
  split
  · change 0≤coord X p/(2*(lam*Real.sqrt (coord X p)))*_
    exact mul_nonneg (by positivity) (sq_nonneg _)
  · exact le_rfl

theorem batchR_nn {X T : ℕ} {w lam : ℝ} (hlam : 0<lam) (hl : 0<Real.log X) :
    0≤(markedR X w lam).read (Real.log X) T := by
  apply sum_nonneg
  intro p hp
  have hz := (coord_range hl (upto_mem.mp hp).1).1
  split
  · change 0≤coord X p*(lam*Real.sqrt (coord X p))/2*_
    exact mul_nonneg (by positivity) (sq_nonneg _)
  · exact le_rfl

#print axioms aux_unit
#print axioms remove_physical
end EHReflect.Arithmetic.DirectMark224
