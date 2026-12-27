import EHReflect.ResolutionMerge

/-! An unconditional resolution theorem. The integer is independent of
the prime distribution hypothesis and of any sequence of translates. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Topology Limit Path Arithmetic

def Refutes (β : Type*) (u : Ultrafilter ℕ) (r : Rates) (n : ℕ) : Prop :=
  64 ≤ n ∧ ∀ T : Tables β, ¬ Evidence u r (rad n) T

theorem fixed_resolution (β : Type*) (u : Ultrafilter ℕ) (r : Rates) :
    ∃ n, Refutes β u r n := by
  classical
  by_contra! h
  have hw : ∀ i : ℕ, ∃ T : Tables β, Evidence u r (rad (i+64)) T := by
    intro i
    by_contra! hn
    exact h (i+64) ⟨by omega,hn⟩
  choose T hT using hw
  let v := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (v : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hi : Tendsto (fun i : ℕ => i+64) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i _) tendsto_id
  exact obstruction ((rad_zero.comp hi).mono_left hl) (T:=T) (Eventually.of_forall hT)

def cutoff (β : Type*) (u : Ultrafilter ℕ) (r : Rates) : ℕ := by
  classical
  exact Nat.find (fixed_resolution β u r)

theorem cutoff_refutes (β : Type*) (u : Ultrafilter ℕ) (r : Rates) :
    Refutes β u r (cutoff β u r) := by
  classical
  exact Nat.find_spec (fixed_resolution β u r)

#print axioms cutoff_refutes
end EHReflect.Resolution
