import EHReflect.EvenBounds224
import EHReflect.PairedEventual497
import EHReflect.Estimate224
noncomputable section
namespace EHReflect.Arithmetic
open Short Filter Topology Limit
open scoped ContDiff

def sieveProfile224 (b : ℝ) (x : ℝ) := Resolution.Even224.profile (x/b)
def shield224 (b : ℝ) := Lane.squared (sieveProfile224 b)
def shieldAt224 (X : ℕ) (b : ℝ) (Y : ℕ) := (shield224 b).actual (Real.log X) Y

theorem shield224_nn (b L : ℝ) (Y : ℕ) : 0≤(shield224 b).actual L Y := sq_nonneg _
theorem shield224_ctrl {b : ℝ} (hb : 0<b) : (shield224 b).Controls 1 (2*b) := by
  rw [← one_pow 2]
  apply Lane.square_ctrl
  · intro x hx
    unfold sieveProfile224
    rw [abs_of_nonneg (Resolution.EvenBounds224.profile_bounds _).1]
    exact (Resolution.EvenBounds224.profile_bounds _).2
  · intro x hx
    unfold sieveProfile224
    exact Resolution.Even224.profile_ends _ ((one_le_div hb).mpr hx.le)
theorem shield224_norm (X : ℕ) (b : ℝ) :
    Test.norm X (shield224 b)=paired X b Resolution.Even224.profile :=
  Lane.squared_scaled X b Resolution.Even224.profile

theorem shield224_fixed {b : ℝ} (hb : 0<b) (hb' : b≤1) :
    ∀ᶠ X : ℕ in atTop, Test.norm X (shield224 b)≤(27/20)/b := by
  obtain ⟨B,hB⟩ := Resolution.Even224.profile_cost 6
  filter_upwards [paired_eventual497 hb hb' hB.nn (show 0<(1/100:ℝ) by norm_num)] with X hX
  have hh := hX _ Resolution.Even224.profile_ends hB
  have he : energy497 Resolution.Even224.profile≤134/100 := Resolution.EvenEnergy224.energy_bound1
  rw [shield224_norm]
  apply (le_div_iff₀ hb).mpr
  linarith only [hh,he]

def common224 {ι : Type*} (u : Ultrafilter ι) (S : ι→ℕ) (b : ℝ) :=
  limUnder (u : Filter ι) (fun i=>paired (S i) b Resolution.Even224.profile)

theorem common224_limit {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ} (hS : Tendsto S u atTop)
    {b : ℝ} (hb : 0<b) (hb' : b≤1) :
    (0≤common224 u S b ∧ common224 u S b≤(27/20)/b) ∧
    Tendsto (fun i=>paired (S i) b Resolution.Even224.profile) u (𝓝 (common224 u S b)) := by
  have hh : ∀ᶠ i in (u : Filter ι),0≤paired (S i) b Resolution.Even224.profile ∧
      paired (S i) b Resolution.Even224.profile≤(27/20)/b := by
    filter_upwards [hS.eventually window_eventual,hS.eventually (shield224_fixed hb hb')] with i hw hc
    rw [shield224_norm] at hc
    exact ⟨mul_nonneg (factor_pos hw).le (Short.square_nn (prime_large _ _) _ _),hc⟩
  have he : Tendsto (fun i=>paired (S i) b Resolution.Even224.profile) u (𝓝 (common224 u S b)) :=
    bounded_real ⟨(27/20)/b,hh.mono fun _ h=>by rw [abs_of_nonneg h.1]; exact h.2⟩
  exact ⟨⟨ge_of_tendsto he (hh.mono fun _ h=>h.1),le_of_tendsto he (hh.mono fun _ h=>h.2)⟩,he⟩

#print axioms shield224_fixed
#print axioms common224_limit
end EHReflect.Arithmetic
