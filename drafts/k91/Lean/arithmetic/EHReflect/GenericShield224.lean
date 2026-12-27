import EHReflect.Shield224
noncomputable section
namespace EHReflect.Arithmetic.GenericShield224
open Short Filter Topology Limit
open scoped ContDiff
structure Profile (F : ℝ→ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  ends : Ends F
  bounded : ∀ x≥0,|F x|≤1
  unit : F 0=1

def shield (F : ℝ→ℝ) (b : ℝ) := Lane.squared (rescale b F)
def shieldAt (F : ℝ→ℝ) (X : ℕ) (b : ℝ) (Y : ℕ) := (shield F b).actual (Real.log X) Y

theorem nn (F : ℝ→ℝ) (b L : ℝ) (Y : ℕ) : 0≤(shield F b).actual L Y := sq_nonneg _
theorem ctrl {F : ℝ→ℝ} (p : Profile F) {b : ℝ} (hb : 0<b) : (shield F b).Controls 1 (2*b) := by
  rw [← one_pow 2]
  apply Lane.square_ctrl
  · intro x hx
    exact p.bounded _ (div_nonneg hx hb.le)
  · intro x hx
    exact p.ends _ ((one_le_div hb).mpr hx.le)

theorem norm_eq (F : ℝ→ℝ) (X : ℕ) (b : ℝ) :
    Test.norm X (shield F b)=paired X b F := Lane.squared_scaled X b F

theorem norm_fixed {F : ℝ→ℝ} (p : Profile F) {b C eps : ℝ}
    (hb : 0<b) (hb' : b≤1) (hC : energy497 F≤C) (heps : 0<eps) :
    ∀ᶠ X : ℕ in atTop,0≤Test.norm X (shield F b) ∧ Test.norm X (shield F b)≤(C+eps)/b := by
  obtain ⟨B,hB⟩ := Four.smooth_cost (b:=1) p.smooth (fun x hx=>p.ends x hx.le) 6
  filter_upwards [window_eventual,paired_eventual497 hb hb' hB.nn heps] with X hw hX
  have hh := hX _ p.ends hB
  rw [norm_eq]
  exact ⟨mul_nonneg (factor_pos hw).le (Short.square_nn (prime_large _ _) _ _),
    (le_div_iff₀ hb).mpr (by linarith only [hh,hC])⟩

def common {ι : Type*} (u : Ultrafilter ι) (S : ι→ℕ) (F : ℝ→ℝ) (b : ℝ) :=
  limUnder (u : Filter ι) (fun i=>paired (S i) b F)

theorem common_limit {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ} (hS : Tendsto S u atTop)
    {F : ℝ→ℝ} (p : Profile F) {b : ℝ} (hb : 0<b) (hb' : b≤1) :
    Tendsto (fun i=>paired (S i) b F) u (𝓝 (common u S F b)) := by
  have hh := hS.eventually (norm_fixed p hb hb' (le_refl (energy497 F)) zero_lt_one)
  have q : ∀ᶠ i in (u : Filter ι), |paired (S i) b F|≤(energy497 F+1)/b := by
    filter_upwards [hh] with i hi
    rw [norm_eq] at hi
    rw [abs_of_nonneg hi.1]; exact hi.2
  exact bounded_real ⟨_,q⟩

#print axioms norm_fixed
#print axioms common_limit
end EHReflect.Arithmetic.GenericShield224
