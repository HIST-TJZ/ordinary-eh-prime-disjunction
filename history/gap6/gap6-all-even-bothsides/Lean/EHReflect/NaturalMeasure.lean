import EHReflect.Marking
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp

/-! Truncated natural factor-list integrals. Positive cutoff u removes every
part ≤ u. Rank is n+1. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter

def sieveGate (u t z : ℝ) := if u < t then z else 0
def densityAtom (u t : ℝ) := sieveGate u t (1/t)
def density (u : ℝ) (l : Parts) := (l.map (densityAtom u)).prod

theorem density_cons (u x : ℝ) (l : Parts) :
    density u (x::l) = densityAtom u x * density u l := by simp [density]

theorem density_nonneg {u : ℝ} (hu : 0 < u) (l : Parts) : 0 ≤ density u l := by
  induction l with
  | nil => simp [density]
  | cons x l ih =>
    rw [density_cons]
    apply mul_nonneg _ ih
    unfold densityAtom sieveGate
    split
    · next h => exact div_nonneg zero_le_one (hu.trans h).le
    · exact le_rfl

theorem density_bound {u : ℝ} (hu : 0 < u) (l : Parts) :
    density u l ≤ (1/u)^l.length := by
  induction l with
  | nil => simp [density]
  | cons x l ih =>
    rw [density_cons,List.length_cons,pow_succ',density]
    apply mul_le_mul _ ih (density_nonneg hu l) (by positivity)
    unfold densityAtom sieveGate
    split
    · next h => exact one_div_le_one_div_of_le hu h.le
    · positivity

theorem density_meas (u : ℝ) : Measurable (density u) := by
  have h : Measurable (densityAtom u) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_const.div measurable_id) measurable_const
  apply parts_by_chart
  intro a ha
  induction a with
  | nil => simp [density]
  | cons x a ih =>
    rw [List.forall_mem_cons] at ha
    simp only [List.map_cons,density_cons]
    exact (h.comp ha.1).mul (ih ha.2)

theorem density_test {u : ℝ} (hu : 0 < u) (k : ℕ) : STest k (density u) := by
  refine ⟨density_meas _,(1/u)^k,by positivity,?_⟩
  intro l hl _
  rw [abs_of_nonneg (density_nonneg hu l),← hl]
  exact density_bound hu l

theorem density_symm (u : ℝ) : SymmetricTest (density u) :=
  fun _ _ h => (h.map _).prod_eq

def natInt (n : ℕ) (u s : ℝ) (f : Parts → ℝ) : ℝ :=
  (∫ l, density u l * f l ∂simplex n s) / ((n+1).factorial:ℝ)

def gateSlice (n : ℕ) (u s : ℝ) (f : Parts → ℝ) (x : ℝ) : ℝ :=
  sieveGate u x (natInt n u (s-x) (fun l => f (x::l)))

theorem natInt_pos {u : ℝ} (hu : 0 < u) (n : ℕ) (s : ℝ) {f : Parts → ℝ}
    (hf : ∀ l, 0 ≤ f l) : 0 ≤ natInt n u s f := by
  unfold natInt
  exact div_nonneg (integral_nonneg (fun l => mul_nonneg (density_nonneg hu l) (hf l)))
    (by positivity)

theorem natInt_atom {u s : ℝ} (hs : 0 < s) (f : Parts → ℝ) :
    s * natInt 0 u s f = sieveGate u s (f [s]) := by
  have hn : s ≠ 0 := hs.ne'
  simp [natInt,simplex_atom hs,density,densityAtom,sieveGate]
  split <;> field_simp

theorem marked_density {u : ℝ} (hu : 0 < u) (x : ℝ) (f : Parts → ℝ) (l : Parts) :
    mark 0 (fun k => density u k * f k) (x::l) =
    sieveGate u x (density u l * f (x::l)) := by
  simp only [mark,List.getD_cons_zero,density_cons,densityAtom,sieveGate]
  split
  · next h => have hx := (hu.trans h).ne'; field_simp
  · ring

theorem marked_resid {u : ℝ} (hu : 0 < u) (n : ℕ) (s : ℝ) (f : Parts → ℝ) :
    gateSlice n u s f = fun x =>
      residual n s (mark 0 (fun k => density u k * f k)) x / ((n+1).factorial:ℝ) := by
  funext x
  simp only [gateSlice,residual,marked_density hu,sieveGate,natInt]
  split <;> simp_all

theorem gateSlice_int {n : ℕ} {u s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) (hs' : s ≤ 1)
    {f : Parts → ℝ} (hf : STest (n+2) f) :
    IntervalIntegrable (gateSlice n u s f) volume 0 s := by
  rw [marked_resid hu]
  exact ((((density_test hu _).mul hf).mark_test 0).split_int hs hs').div_const _

theorem natInt_split {n : ℕ} {u s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) (hs' : s ≤ 1)
    {f : Parts → ℝ} (hf : STest (n+2) f) (hy : SymmetricTest f) :
    s * natInt (n+1) u s f = ∫ x in (0:ℝ)..s, gateSlice n u s f x := by
  have hn : SymmetricTest (fun l => density u l * f l) := by
    intro l k h
    dsimp only
    rw [density_symm u l k h, hy l k h]
  have ht := (density_test hu _).mul hf
  rw [natInt,← mul_div_assoc,size_mark hn ht hs hs',(ht.mark_test 0).split hs hs',
    marked_resid hu,intervalIntegral.integral_div,Nat.factorial_succ,Nat.cast_mul]
  have hne : ((n+1+1:ℕ):ℝ) ≠ 0 := by positivity
  rw [show ((n+1:ℕ):ℝ)+1 = ((n+1+1:ℕ):ℝ) by push_cast; ring]
  field_simp
  ring

#print axioms natInt_split
end EHReflect
