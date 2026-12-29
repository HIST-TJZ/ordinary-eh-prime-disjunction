import Mathlib
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Finset
theorem rank3_sum_bound91 {ι : Type*} {u : Filter ι}
    (R : ι→ℝ) (L : ι→Fin 4→ℝ) (A : Fin 4→ℝ)
    {K : ℝ} (hK : 0<K)
    (hcase : ∀ᶠ i in u,∀ j∈(Finset.univ : Finset (Fin 4)),L i j≤A j)
    (hmajor : ∀ᶠ i in u,K*R i≤∑ j:Fin 4,L i j) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ i in u,R i≤C := by
  let C := max 0 (∑ j:Fin 4,A j)/K
  have h0 : 0≤C := div_nonneg (le_max_left _ _) hK.le
  refine ⟨C,h0,?_⟩
  filter_upwards [hcase,hmajor] with i hi hm
  have h := hm.trans (sum_le_sum (fun j hj=>hi j hj))
  change R i ≤ max 0 (∑ j:Fin 4,A j)/K
  exact (le_div_iff₀ hK).mpr ((mul_comm (R i) K).trans_le (h.trans (le_max_right _ _)))
#print axioms rank3_sum_bound91
end EHReflect.Arithmetic.Frozen91
