import EHReflect.K497TiltTable
import EHReflect.K497TiltRough
import EHReflect.ABudgetRationalInterface
noncomputable section
namespace EHReflect.Resolution.K497Tilt
open Support
open K497Integration (b b_pos)
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff
open ABudget.Interval
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Mixed (d : ℕ) (F : ℝ → ℝ) : Prop := ∀ k : ℕ, d+k≤5 → SmoothCost k (heteroCap (d+k):ℝ) F

theorem grid_eq (n : ℕ) : grid n=(halfGrid n:ℝ) := by unfold grid halfGrid;push_cast;rfl
theorem a_eq : a=(aRat:ℝ) := by norm_num [a,aRat,lam]
def Good (d n : ℕ) (C : ℝ) : Prop :=
  ∀ s : ℝ, (6-(d:ℝ))/8≤s → s≤1 → ∀ F, Mixed d F → Ends F → ∀ m, b*tiltCost m (grid n) s F≤C

theorem Good.mono {d n : ℕ} {C D : ℝ} (h : Good d n C) (hle : C≤D) : Good d n D := by
  intro s hs hs' F hF he m
  exact (h s hs hs' F hF he m).trans hle

theorem mixed_step {d : ℕ} {F : ℝ → ℝ} (hF : Mixed d F) {x : ℝ} (hx : 0<x) : Mixed (d+1) (quotientStep F x) := by
  intro k hk
  have h := (hF (k+1) (by omega)).quotient hx
  simpa only [Nat.add_assoc, Nat.add_comm k 1] using h

theorem good_rough {d n : ℕ} (hd : d≤5) :
    Good d n (202*(heteroCap d:ℝ)^4/(6/7:ℝ)^e n) := by
  intro s hs hs' F hF he m
  have h0 := hF 0 (by omega)
  have hds : (d:ℝ)≤5 := by exact_mod_cast hd
  exact tiltRough (by linarith) hs' h0 he m n

theorem good_step {d n : ℕ} (hd : d<5)
    {C D : ℝ} (hD : 0≤D) (hp : Good d n C) (hn : Good (d+1) (n+1) D) :
    Good d (n+1) (C+a*D*(grid n)^4) := by
  intro s hs hs' F hF he m
  have h0 := hF 0 (by omega)
  have hds : (d:ℝ)<5 := by exact_mod_cast hd
  have hle : grid (n+1) ≤ grid n := by rw [grid_succ]; exact mul_le_of_le_one_right (grid_pos n).le (by norm_num)
  have hb8 : b≤1/8 := by norm_num [b]
  have hv : b*grid n < s := by
    have h := mul_le_of_le_one_right b_pos.le (grid_one n)
    linarith
  have hband : tiltBand m (grid (n+1)) (grid n) s F ≤ a*(D/b)*(grid n)^4 := by
    have hx := tiltEstimate (grid_pos (n+1)) hle hv hs' h0.profile (div_nonneg hD b_pos.le) (m:=m) ?_
    · refine hx.trans_eq ?_
      rw [grid_succ]
      unfold a
      ring
    · intro x hx j
      apply (le_div_iff₀ b_pos).mpr
      rw [mul_comm]
      have hx0 : 0<x := (mul_pos b_pos (grid_pos (n+1))).trans hx.1
      have hx1 : x≤b := hx.2.trans (mul_le_of_le_one_right b_pos.le (grid_one n))
      exact hn (s-x) (by push_cast;linarith) (by linarith) _ (mixed_step hF (div_pos hx0 b_pos)) (step_ends he (div_pos hx0 b_pos)) j
  rw [tiltCut (grid_pos (n+1)) hle hs' F h0.profile,mul_add]
  exact (add_le_add (hp s hs hs' F hF he m) (mul_le_mul_of_nonneg_left hband b_pos.le)).trans_eq (by field_simp [b_pos.ne'])

theorem table_nonneg (n d : ℕ) : 0≤(costTable n d:ℝ) := by unfold costTable; positivity

theorem good_finite_step {d n : ℕ} (hd : d<5) (hn : n<60)
    (hp : Good d n (costTable n d:ℝ)) (hnext : Good (d+1) (n+1) (costTable (n+1) (d+1):ℝ)) :
    Good d (n+1) (costTable (n+1) d:ℝ) := by
  rcases table_step ⟨n,hn⟩ ⟨d,hd⟩ with hr|hr
  · have h := good_rough hd.le (n:=n+1)
    apply h.mono
    have hh := (Rat.cast_le (K:=ℝ)).mpr hr
    push_cast at hh
    simpa [e,eRat] using hh
  · have h := good_step hd (table_nonneg _ _) hp hnext
    apply h.mono
    have hh := (Rat.cast_le (K:=ℝ)).mpr hr
    push_cast at hh
    rw [grid_eq,a_eq]
    linarith only [hh]

theorem good_finite (n : ℕ) (hn : n≤60) :
    ∀ d≤5, Good d n (costTable n d:ℝ) := by
  induction n with
  | zero =>
    intro d hd
    apply (good_rough hd (n:=0)).mono
    have hh := (Rat.cast_le (K:=ℝ)).mpr (table_zero ⟨d,by omega⟩)
    push_cast at hh
    simpa [e,eRat,grid,halfGrid] using hh
  | succ n ih =>
    have hp := ih (by omega)
    have h5 : Good 5 (n+1) (costTable (n+1) 5:ℝ) := by
      apply (good_rough le_rfl (n:=n+1)).mono
      have hh := (Rat.cast_le (K:=ℝ)).mpr (table_last ⟨n+1,by omega⟩)
      push_cast at hh
      simpa [e,eRat] using hh
    have h4 := good_finite_step (d:=4) (by decide) (by omega) (hp 4 (by decide)) h5
    have h3 := good_finite_step (d:=3) (by decide) (by omega) (hp 3 (by decide)) h4
    have h2 := good_finite_step (d:=2) (by decide) (by omega) (hp 2 (by decide)) h3
    have h1 := good_finite_step (d:=1) (by decide) (by omega) (hp 1 (by decide)) h2
    have h0 := good_finite_step (d:=0) (by decide) (by omega) (hp 0 (by decide)) h1
    intro d hd
    interval_cases d <;> assumption

#print axioms good_finite
end EHReflect.Resolution.K497Tilt
