import EHReflect.RadiusGuardDirect
import EHReflect.RadiusTightReference
import Mathlib.Analysis.SpecialFunctions.Integrals
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology Set Finset MeasureTheory Grid Four Mirror

def rankedSlice (n : ℕ) (u s : ℝ) (f : Parts→ℝ) (x : ℝ) :=
  densityAtom u x * natInt n u (s-x) (fun l => f (x::l))

theorem rank_residual (n : ℕ) (u s : ℝ) (f : Parts→ℝ) :
    rankedSlice n u s f =
      fun x => residual n s (fun l => density u l * f l) x / ((n+1).factorial:ℝ) := by
  funext x
  unfold rankedSlice residual natInt
  simp_rw [density_cons,mul_assoc,MeasureTheory.integral_const_mul]
  ring

theorem rankedSlice_int {n : ℕ} {u s : ℝ} (hu : 0<u) (hs : 0≤s) (hs' : s≤1)
    {f : Parts→ℝ} (hf : STest (n+2) f) : IntervalIntegrable (rankedSlice n u s f) volume 0 s := by
  rw [rank_residual]
  exact (((density_test hu _).mul hf).split_int hs hs').div_const _

theorem natInt_rank_split {n : ℕ} {u s : ℝ} (hu : 0<u) (hs : 0≤s) (hs' : s≤1)
    {f : Parts→ℝ} (hf : STest (n+2) f) :
    ((n+2:ℕ):ℝ)*natInt (n+1) u s f = ∫ x in (0:ℝ)..s, rankedSlice n u s f x := by
  have ht := (density_test hu _).mul hf
  rw [natInt,ht.split hs hs',rank_residual,intervalIntegral.integral_div,Nat.factorial_succ,Nat.cast_mul]
  have hp : ((n+1+1:ℕ):ℝ)≠0 := by positivity
  rw [show n+2=n+1+1 by omega]
  field_simp [hp]
  <;> ring

def rankedRef (m : ℕ) (u s : ℝ) (F : ℝ→ℝ) : ℝ :=
  ∑ n ∈ range m, ((n+1:ℕ):ℝ)*natInt n u s (rankSq F)

theorem rankedRef_eq {u : ℝ} (hu : 0<u) {F : ℝ→ℝ} (hF : ProfileTest F) (m : ℕ) :
    rankedRef (m+1) u 1 F = natInt 0 u 1 (rankSq F) +
      ∫ h in (0:ℝ)..1, densityAtom u h * refSq m u (1-h) (stepDiff F h) := by
  unfold rankedRef
  rw [sum_range_succ',Nat.zero_add,Nat.cast_one,one_mul,add_comm]
  congr 1
  simp_rw [natInt_rank_split hu zero_le_one le_rfl (rankSq_test hF _)]
  rw [← intervalIntegral.integral_finset_sum (s:=range m) (f:=fun n => rankedSlice n u 1 (rankSq F))
    (fun i _ => rankedSlice_int hu zero_le_one le_rfl (rankSq_test hF _))]
  apply intervalIntegral.integral_congr
  intro h _
  dsimp only
  unfold refSq
  rw [mul_sum]
  exact sum_congr rfl (fun n _ => by unfold rankedSlice rankSq; simp only [Q_step])

theorem rankedRef_int {u : ℝ} (hu : 0<u) {F : ℝ→ℝ} (hF : ProfileTest F) (m : ℕ) :
    IntervalIntegrable (fun h => densityAtom u h * refSq m u (1-h) (stepDiff F h)) volume 0 1 := by
  have h := IntervalIntegrable.sum (range m) (f:=fun n => rankedSlice n u 1 (rankSq F))
    (fun i _ => rankedSlice_int hu zero_le_one le_rfl (rankSq_test hF _))
  convert h using 1
  funext x
  rw [Finset.sum_apply,refSq,mul_sum]
  exact (sum_congr rfl (fun n _ => by unfold rankedSlice rankSq; simp only [Q_step])).symm

#print axioms natInt_rank_split
#print axioms rankedRef_eq
#print axioms rankedRef_int
end EHReflect.Resolution.Radius
