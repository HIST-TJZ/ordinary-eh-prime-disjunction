import EHReflect.ThinRanks
import EHReflect.ABudgetHeteroFourth
import EHReflect.ABudgetThinSmallRanks
import EHReflect.ThinSplit

/-! Sum low ranks at a fixed width. Estimate only the exceptional high ranks at the original narrow width. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetHeteroShort
open ABudget (heteroFourthSum)
open Thin Short Finset Arithmetic Limit Filter Topology Set MeasureTheory Path Tower Moments Opposite

variable {β : Type*} {v : Ultrafilter ℕ} {S : ℕ → ℕ} {T : Tables β} {r : Rates}
    {δ a d τ : ℝ} {n : ℕ}

def scope : ℝ := Four.dy 21
def reserve : ℝ := 2^48
def cutoff : ℕ := 32768
def fourth (a : ℝ) := reserve/scope * ((2^82:ℝ)*(1/a)) + 2

theorem scope_pos : 0 < scope := Four.dy_pos _
theorem scope_one : scope ≤ 1 := Four.dy_le _
theorem reserve_nn : 0 ≤ reserve := by norm_num [reserve]

theorem width_rank (h : n ∈ range cutoff) : 50*(scope+0)*Four.rankFactor n ≤ 1 := by
  have ht : (n:ℝ)+1 ≤ 32768 := by exact_mod_cast (show n+1 ≤ 32768 from mem_range.mp h)
  unfold Four.rankFactor scope Four.dy
  norm_num
  linarith only [ht]

theorem short_sum {R : ℕ → Row β Pair} (h : UpperRanks v R last first scope 0 reserve)
    (hs : unitRows v R last) (hτ : 0 < τ) (ht : τ ≤ a) (ha : 0 < a) (ha' : a ≤ 1) (ha8 : a ≤ 1/8) :
    ∀ᶠ i in (v : Filter ℕ), (∑ n ∈ range cutoff, (R i).eval
      (Speed.piece τ scope last first (testFour (sieveProfile a)) n)) ≤
      reserve/scope * ((2^82:ℝ)*(1/a)) + 1 := by
  have hc : Continuous (testFour (sieveProfile a)) :=
    (Q_cont (Limit.profile_smooth a).continuous).pow 4
  let ε := 1/(cutoff+1:ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have hx : (cutoff:ℝ)*ε ≤ 1 := by
    rw [show (cutoff:ℝ)*ε = cutoff/(cutoff+1:ℝ) by unfold ε; ring]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have he' : ∀ᶠ i in (v : Filter ℕ), ∀ n ∈ range cutoff,
      (R i).eval (Speed.piece τ scope last first (testFour (sieveProfile a)) n) ≤
        reserve/scope * natInt n (τ/2) 1 (testFour (sieveProfile a)) + ε :=
    (eventually_all_finset _).mpr fun n hn =>
      Speed.testOne h hs reserve_nn scope_pos (by rw [add_zero];exact scope_pos)
        hτ (ht.trans ha') (width_rank hn) hc (testFour_nn _) ε he
  filter_upwards [he'] with i hi
  refine (sum_le_sum hi).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (heteroFourthSum ha ha8 hτ ht _)
    (div_nonneg reserve_nn scope_pos.le)) hx

theorem merged (he : Evidence v r δ T) (ho : Other v T r d)
    (hτ : 0 < τ) (ht : τ ≤ a) (hd : 0 < d) (hu : d ≤ τ/200)
    (ha : 0 < a) (ha' : a ≤ 1) (ha8 : a ≤ 1/8) (s : Bool)
    (hr : UpperRanks v (fun i => scopedRow d (T.forward s i)) last first scope 0 reserve)
    (htail : Four.dy cutoff * Tilt.total r.A τ d 32 ≤ 1) :
    ∀ᶠ i in (v : Filter ℕ), (T.forward s i).eval (earned a τ d) ≤ fourth a := by
  have hv := ht.trans ha'
  have hs := short_sum hr (scoped_unit (he.other s) d) hτ ht ha ha' ha8
  have hp := (he.front s).pos
  have hx := Tilt.exponential (ho s) (he.other s) hp reverseFacing r.nn hd
    (by linarith only [hu,hv]) (by linarith only [hd])
    hτ hv (by linarith only [hu]) 32
  filter_upwards [hs,hx,hp,he.other s (1/2) (by norm_num)] with i hi hi' hp' hz
  refine (separate_row a d cutoff hτ hv scope_pos scope_one hp' hz).trans ?_
  have hy := (mul_le_mul_of_nonneg_left hi' (Four.dy_pos cutoff).le).trans htail
  exact (add_le_add hi hy).trans_eq (by rw [fourth,add_assoc];norm_num)

theorem real_ranks (hl : EHAt (stride scope)) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ), GoodBase (S i))
    (hn : n ≤ 1023) (hx : Four.dy n ≤ d) (hy : d ≤ 1) (s : Bool) :
    UpperRanks v (fun i => scopedRow d ((reflectTables v S).forward s i)) last first scope 0 reserve :=
  ThinSmall.thin_rank hl s Sharp.guardEventually hS hX hn hx hy scope_pos scope_one
    (by norm_num [ThinSmall.toll,reserve])

#print axioms scope_pos
#print axioms scope_one
#print axioms reserve_nn
#print axioms width_rank
#print axioms short_sum
#print axioms merged
#print axioms real_ranks

end EHReflect.Resolution.ABudgetHeteroShort
