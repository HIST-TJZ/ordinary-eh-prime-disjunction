import EHReflect.K91HybridSlab
noncomputable section
namespace EHReflect.Resolution.K91Hybrid
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments

def bandRank3 (d : ℝ) : Set Pair :=
  {w | (first w).length=3 ∧ ∃ x∈first w,d≤x ∧ x≤2*d}
def faceSlab (d t : ℝ) : Set Pair :=
  {w | w∈bandRank3 d ∧ (first w).prod≤t}
def tinySlab (d t tau : ℝ) : Set Pair :=
  {w | w∈bandRank3 d ∧ t<(first w).prod ∧ least (last w)<tau}
def coarsePayload (F : ℝ→ℝ) (b : ℝ) (w : Pair) : ℝ :=
  6*(first w).prod*(coarseTest F b w)^2

theorem slab_partition (F : ℝ→ℝ) (b d t tau : ℝ) (w : Pair) :
    (bandRank3 d).indicator (coarsePayload F b) w =
      (faceSlab d t).indicator (coarsePayload F b) w+
      (tinySlab d t tau).indicator (coarsePayload F b) w+
      slabGate d t tau w*coarsePayload F b w := by
  by_cases hb : w ∈ bandRank3 d
  · by_cases hP : (first w).prod≤t
    · have hf : w∈faceSlab d t := ⟨hb,hP⟩
      have hT : w∉tinySlab d t tau := fun h=>not_lt.mpr hP h.2.1
      have hS : w∉activeSlab d t tau := fun h=>not_lt.mpr hP h.2.2.1
      rw [indicator_of_mem hb,indicator_of_mem hf,indicator_of_not_mem hT,slabGate,indicator_of_not_mem hS,zero_mul,add_zero,add_zero]
    · have hp : t<(first w).prod := lt_of_not_ge hP
      have hf : w∉faceSlab d t := fun h=>hP h.2
      by_cases hT : least (last w)<tau
      · have ht : w∈tinySlab d t tau := ⟨hb,hp,hT⟩
        have hS : w∉activeSlab d t tau := fun h=>not_le.mpr hT h.2.2.2
        rw [indicator_of_mem hb,indicator_of_not_mem hf,indicator_of_mem ht,slabGate,indicator_of_not_mem hS,zero_mul,zero_add,add_zero]
      · have h' : tau≤least (last w) := le_of_not_gt hT
        have ht : w∉tinySlab d t tau := fun h=>hT h.2.2
        have hs : w∈activeSlab d t tau := ⟨hb.1,hb.2,hp,h'⟩
        rw [indicator_of_mem hb,indicator_of_not_mem hf,indicator_of_not_mem ht,slabGate,indicator_of_mem hs,one_mul,zero_add,zero_add]
  · have hf : w∉faceSlab d t := fun h=>hb h.1
    have ht : w∉tinySlab d t tau := fun h=>hb h.1
    have hs : w∉activeSlab d t tau := fun h=>hb ⟨h.1,h.2.1⟩
    rw [indicator_of_not_mem hb,indicator_of_not_mem hf,indicator_of_not_mem ht,slabGate,indicator_of_not_mem hs,zero_mul,zero_add,zero_add]

theorem row_slab_partition {β : Type*} (R : Row β Pair) (F : ℝ→ℝ) (b d t tau : ℝ) :
    R.eval ((bandRank3 d).indicator (coarsePayload F b)) =
      R.eval ((faceSlab d t).indicator (coarsePayload F b))+
      R.eval ((tinySlab d t tau).indicator (coarsePayload F b))+
      R.eval (fun w=>slabGate d t tau w*coarsePayload F b w) := by
  rw [←Row.add,←Row.add]
  unfold Row.eval
  apply sum_congr rfl
  intro i hi
  rw [slab_partition]
  rfl

theorem full_hybrid {β : Type*} {R : Row β Pair} (hR : R.Pos)
    {F : ℝ→ℝ} {b f d t tau lam : ℝ} (hb : 0<b) (hlam : 0≤lam)
    (hf : 0<f) (hft : f≤tau) (ht : tau≤1)
    {L J U V E : ℝ}
    (hL : R.eval ((activeSlab d t tau).indicator (marked first last f 2 (fun _=>1)))≤L)
    (hJ : R.eval ((activeSlab d t tau).indicator (marked first last f 2 List.prod))≤J)
    (hE : R.eval (fun w=>slabGate d t tau w*(residualTest F b lam w)^4)≤E)
    (hU : R.eval ((faceSlab d t).indicator (coarsePayload F b))≤U)
    (hV : R.eval ((tinySlab d t tau).indicator (coarsePayload F b))≤V) :
    R.eval ((bandRank3 d).indicator (coarsePayload F b))≤
      (3/2)*L+3*(2:ℝ)^59*J+(6/(2:ℝ)^59)*E+U+V := by
  have H := slab_hybrid_sum (R:=R) (F:=F) (b:=b) (d:=d) (t:=t) (tau:=tau) (lam:=lam) hR hb hlam hf hft ht
  change R.eval (fun w=>slabGate d t tau w*coarsePayload F b w)≤_ at H
  rw [row_slab_partition R F b d t tau]
  have h1 := mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ)≤3/2)
  have h2 := mul_le_mul_of_nonneg_left hJ (show (0:ℝ)≤3*2^59 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hE (show (0:ℝ)≤6/2^59 by positivity)
  linarith only [H,h1,h2,h3,hU,hV]

#print axioms row_slab_partition
#print axioms full_hybrid
end EHReflect.Resolution.K91Hybrid
