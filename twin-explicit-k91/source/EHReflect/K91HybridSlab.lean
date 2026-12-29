import EHReflect.K91HybridActual
noncomputable section
namespace EHReflect.Resolution.K91Hybrid
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments

def activeSlab (d t tau : ℝ) : Set Pair :=
  {w | (first w).length=3 ∧ (∃ x ∈ first w, d≤x ∧ x≤2*d) ∧ t<(first w).prod ∧ tau≤least (last w)}

def slabGate (d t tau : ℝ) (w : Pair) : ℝ :=
  (activeSlab d t tau).indicator (fun _=> (1:ℝ)) w

theorem slabGate_nn (d t tau : ℝ) (w : Pair) : 0≤slabGate d t tau w :=
  indicator_nonneg (fun _ _=>zero_le_one) _

theorem prodFirst_nn (w : Pair) : 0≤(first w).prod := by
  exact (Moments.pos_product w.1.2).le

theorem slab_low_exact {b d t tau : ℝ} (hb : 0<b) (hbt : b≤tau) (ht : tau≤1) (w : Pair) :
    slabGate d t tau w*(6*(first w).prod)=
      (activeSlab d t tau).indicator (marked first last b 2 (fun _=>1)) w := by
  by_cases hw : w∈activeSlab d t tau
  · have h := hw
    change (first w).length=3 ∧ _ ∧ _ ∧ tau≤least (last w) at h
    rw [slabGate,indicator_of_mem hw,indicator_of_mem hw,marked,if_pos (show (first w).length=2+1 from h.1),
      square_rough hb (hbt.trans ht) (hbt.trans h.2.2.2)]
    norm_num [Nat.factorial]
  · rw [slabGate,indicator_of_not_mem hw,indicator_of_not_mem hw,zero_mul]

theorem slab_weighted_exact {b d t tau : ℝ} (hb : 0<b) (hbt : b≤tau) (ht : tau≤1) (w : Pair) :
    slabGate d t tau w*(6*(first w).prod*(first w).prod)=
      (activeSlab d t tau).indicator (marked first last b 2 List.prod) w := by
  by_cases hw : w∈activeSlab d t tau
  · have h := hw
    change (first w).length=3 ∧ _ ∧ _ ∧ tau≤least (last w) at h
    rw [slabGate,indicator_of_mem hw,indicator_of_mem hw,marked,if_pos (show (first w).length=2+1 from h.1),
      square_rough hb (hbt.trans ht) (hbt.trans h.2.2.2)]
    norm_num [Nat.factorial]
  · rw [slabGate,indicator_of_not_mem hw,indicator_of_not_mem hw,zero_mul]

theorem slab_hybrid_sum {β : Type*} {R : Row β Pair} (hp : R.Pos)
    {F : ℝ→ℝ} {b f d t tau lam : ℝ} (hb : 0<b) (hlam : 0≤lam)
    (hf : 0<f) (hft : f≤tau) (ht : tau≤1) :
    R.eval (fun w=>slabGate d t tau w*(6*(first w).prod*(coarseTest F b w)^2))≤
      (3/2)*R.eval ((activeSlab d t tau).indicator (marked first last f 2 (fun _=>1)))+
      3*(2:ℝ)^59*R.eval ((activeSlab d t tau).indicator (marked first last f 2 List.prod))+
      (6/(2:ℝ)^59)*R.eval (fun w=>slabGate d t tau w*(residualTest F b lam w)^4) := by
  have h := fixedHybridActual (R:=R) hp (F:=F) (χ:=slabGate d t tau) (P:=fun w=>(first w).prod)
    hb hlam (slabGate_nn d t tau) prodFirst_nn
  simp_rw [slab_low_exact hf hft ht,slab_weighted_exact hf hft ht] at h
  exact h

#print axioms slab_low_exact
#print axioms slab_weighted_exact
#print axioms slab_hybrid_sum
end EHReflect.Resolution.K91Hybrid
