import EHReflect.K91BandColumn
noncomputable section
namespace EHReflect.Resolution.K91Hybrid
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments

/-! Retain precisely the first coordinate band, not a union over all three
coordinates: the frozen slab integral is oriented and has no spare factor 3. -/
def orientedBand (d : ℝ) : Set Pair :=
  {w | (first w).length=3 ∧ first w∈firstBand91 d}
def orientedFace (d t : ℝ) : Set Pair :=
  {w | w∈orientedBand d ∧ (first w).prod≤t}
def orientedTiny (d t tau : ℝ) : Set Pair :=
  {w | w∈orientedBand d ∧ t<(first w).prod ∧ least (last w)<tau}
def orientedActive (d t tau : ℝ) : Set Pair :=
  {w | w∈orientedBand d ∧ t<(first w).prod ∧ tau≤least (last w)}
def orientedGate (d t tau : ℝ) (w : Pair) : ℝ :=
  (orientedActive d t tau).indicator (fun _=>1) w

theorem orientedGate_nn (d t tau : ℝ) (w : Pair) : 0≤orientedGate d t tau w :=
  indicator_nonneg (fun _ _=>zero_le_one) _

theorem orientedColumn_eq91 {β : Type*} (R : Row β Pair) (F : ℝ→ℝ) (b d : ℝ) :
    (coarseColumn91 R F b).eval (bandTest91 d)=
      R.eval ((orientedBand d).indicator (coarsePayload F b)) := by
  unfold Row.eval
  apply sum_congr rfl
  intro j hj
  let w := R.point j
  change (R.w j*(if (first w).length=3 then coarsePayload F b w else 0))*bandTest91 d (first w)=_
  rw [mul_assoc]
  congr 1
  by_cases hl : (first w).length=3
  · rw [if_pos hl,bandTest91]
    by_cases hm : first w∈firstBand91 d
    · rw [indicator_of_mem hm,mul_one,indicator_of_mem (show w∈orientedBand d from ⟨hl,hm⟩)]
    · rw [indicator_of_not_mem hm,mul_zero,indicator_of_not_mem (fun h: w∈orientedBand d=>hm h.2)]
  · rw [if_neg hl,zero_mul,indicator_of_not_mem (fun h: w∈orientedBand d=>hl h.1)]

theorem oriented_partition (F : ℝ→ℝ) (b d t tau : ℝ) (w : Pair) :
    (orientedBand d).indicator (coarsePayload F b) w =
      (orientedFace d t).indicator (coarsePayload F b) w+
      (orientedTiny d t tau).indicator (coarsePayload F b) w+
      orientedGate d t tau w*coarsePayload F b w := by
  by_cases hb : w∈orientedBand d
  · by_cases hP : (first w).prod≤t
    · have hf : w∈orientedFace d t := ⟨hb,hP⟩
      have hT : w∉orientedTiny d t tau := fun h=>not_lt.mpr hP h.2.1
      have hS : w∉orientedActive d t tau := fun h=>not_lt.mpr hP h.2.1
      rw [indicator_of_mem hb,indicator_of_mem hf,indicator_of_not_mem hT,orientedGate,indicator_of_not_mem hS,zero_mul,add_zero,add_zero]
    · have hp : t<(first w).prod := lt_of_not_ge hP
      have hf : w∉orientedFace d t := fun h=>hP h.2
      by_cases hT : least (last w)<tau
      · have ht : w∈orientedTiny d t tau := ⟨hb,hp,hT⟩
        have hS : w∉orientedActive d t tau := fun h=>not_le.mpr hT h.2.2
        rw [indicator_of_mem hb,indicator_of_not_mem hf,indicator_of_mem ht,orientedGate,indicator_of_not_mem hS,zero_mul,zero_add,add_zero]
      · have h' : tau≤least (last w) := le_of_not_gt hT
        have ht : w∉orientedTiny d t tau := fun h=>hT h.2.2
        have hs : w∈orientedActive d t tau := ⟨hb,hp,h'⟩
        rw [indicator_of_mem hb,indicator_of_not_mem hf,indicator_of_not_mem ht,orientedGate,indicator_of_mem hs,one_mul,zero_add,zero_add]
  · have hf : w∉orientedFace d t := fun h=>hb h.1
    have ht : w∉orientedTiny d t tau := fun h=>hb h.1
    have hs : w∉orientedActive d t tau := fun h=>hb h.1
    rw [indicator_of_not_mem hb,indicator_of_not_mem hf,indicator_of_not_mem ht,orientedGate,indicator_of_not_mem hs,zero_mul,add_zero,add_zero]

theorem oriented_row_partition {β : Type*} (R : Row β Pair) (F : ℝ→ℝ) (b d t tau : ℝ) :
    R.eval ((orientedBand d).indicator (coarsePayload F b)) =
      R.eval ((orientedFace d t).indicator (coarsePayload F b))+
      R.eval ((orientedTiny d t tau).indicator (coarsePayload F b))+
      R.eval (fun w=>orientedGate d t tau w*coarsePayload F b w) := by
  rw [←Row.add,←Row.add]
  unfold Row.eval
  apply sum_congr rfl
  intro i hi
  rw [oriented_partition]
  rfl

theorem orient_low_exact {b d t tau : ℝ} (hb : 0<b) (hbt : b≤tau) (ht : tau≤1) (w : Pair) :
    orientedGate d t tau w*(6*(first w).prod)=
      (orientedActive d t tau).indicator (marked first last b 2 (fun _=>1)) w := by
  by_cases hw : w∈orientedActive d t tau
  · rw [orientedGate,indicator_of_mem hw,indicator_of_mem hw,marked,if_pos (show (first w).length=2+1 from hw.1.1),
      square_rough hb (hbt.trans ht) (hbt.trans hw.2.2)]
    norm_num [Nat.factorial]
  · rw [orientedGate,indicator_of_not_mem hw,indicator_of_not_mem hw,zero_mul]

theorem orient_weighted_exact {b d t tau : ℝ} (hb : 0<b) (hbt : b≤tau) (ht : tau≤1) (w : Pair) :
    orientedGate d t tau w*(6*(first w).prod*(first w).prod)=
      (orientedActive d t tau).indicator (marked first last b 2 List.prod) w := by
  by_cases hw : w∈orientedActive d t tau
  · rw [orientedGate,indicator_of_mem hw,indicator_of_mem hw,marked,if_pos (show (first w).length=2+1 from hw.1.1),
      square_rough hb (hbt.trans ht) (hbt.trans hw.2.2)]
    norm_num [Nat.factorial]
  · rw [orientedGate,indicator_of_not_mem hw,indicator_of_not_mem hw,zero_mul]

theorem oriented_full_hybrid {β : Type*} {R : Row β Pair} (hR : R.Pos)
    {F : ℝ→ℝ} {b f d t tau lam : ℝ} (hb : 0<b) (hlam : 0≤lam)
    (hf : 0<f) (hft : f≤tau) (ht : tau≤1)
    {L J U V E : ℝ}
    (hL : R.eval ((orientedActive d t tau).indicator (marked first last f 2 (fun _=>1)))≤L)
    (hJ : R.eval ((orientedActive d t tau).indicator (marked first last f 2 List.prod))≤J)
    (hE : R.eval (fun w=>orientedGate d t tau w*(residualTest F b lam w)^4)≤E)
    (hU : R.eval ((orientedFace d t).indicator (coarsePayload F b))≤U)
    (hV : R.eval ((orientedTiny d t tau).indicator (coarsePayload F b))≤V) :
    R.eval ((orientedBand d).indicator (coarsePayload F b))≤
      (3/2)*L+3*(2:ℝ)^59*J+(6/(2:ℝ)^59)*E+U+V := by
  have H := fixedHybridActual (R:=R) hR (F:=F) (χ:=orientedGate d t tau) (P:=fun w=>(first w).prod)
    hb hlam (orientedGate_nn d t tau) prodFirst_nn
  simp_rw [orient_low_exact hf hft ht,orient_weighted_exact hf hft ht] at H
  change R.eval (fun w=>orientedGate d t tau w*coarsePayload F b w)≤_ at H
  rw [oriented_row_partition R F b d t tau]
  have h1 := mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ)≤3/2)
  have h2 := mul_le_mul_of_nonneg_left hJ (show (0:ℝ)≤3*2^59 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hE (show (0:ℝ)≤6/2^59 by positivity)
  linarith only [H,h1,h2,h3,hU,hV]

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
theorem oriented_band_limit91 {a : Parts→ℝ} {F : ℝ→ℝ} {b d : ℝ}
    (h : Realizes u (fun i=>coarseColumn91 (R i) F b) 2 a)
    (ha : AllTests a) (hs : SymmetricTest a) (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos)
    (hd : 0<d) (hu : 2*d≤1) :
    Tendsto (fun i=>(R i).eval ((orientedBand d).indicator (coarsePayload F b))) u (𝓝 (ABudget.branchBand91 a d)) := by
  have hc : ∀ᶠ i in (u:Filter ι),(coarseColumn91 (R i) F b).Pos :=
    hp.mono fun i hi=>coarseColumn_pos91 hi F b
  exact (realizes_band91 h ha hs hc hd hu).congr (fun i=>orientedColumn_eq91 _ _ _ _)

#print axioms orientedColumn_eq91
#print axioms oriented_full_hybrid
#print axioms oriented_band_limit91
end EHReflect.Resolution.K91Hybrid
