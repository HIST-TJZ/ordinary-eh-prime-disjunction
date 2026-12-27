import EHReflect.ABudgetHeteroTable
import EHReflect.ABudgetRationalInterface
noncomputable section
namespace EHReflect.Resolution.Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff
open ABudget.Interval
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Mixed (d : ℕ) (F : ℝ → ℝ) : Prop := ∀ k : ℕ, d+k≤5 → SmoothCost k (heteroCap (d+k):ℝ) F

def grid (n : ℕ) : ℝ := (halfGrid n:ℝ)
theorem grid_eq (n : ℕ) : grid n=(6/7:ℝ)^n := by unfold grid halfGrid; push_cast; rfl
theorem grid_pos (n : ℕ) : 0<grid n := by rw [grid_eq]; positivity
theorem grid_one (n : ℕ) : grid n≤1 := by rw [grid_eq]; exact pow_le_one₀ (by norm_num) (by norm_num)
theorem grid_succ (n : ℕ) : grid (n+1)=grid n*(6/7) := by simp [grid_eq,pow_succ]

def Good (f : ℝ) (d n : ℕ) (C : ℝ) : Prop :=
  ∀ s : ℝ, (6-(d:ℝ))/8≤s → s≤1 → ∀ F, Mixed d F → Ends F → ∀ m, f*cost m (grid n) f s F≤C

theorem Good.mono {f : ℝ} {d n : ℕ} {C D : ℝ} (h : Good f d n C) (hle : C≤D) : Good f d n D := by
  intro s hs hs' F hF he m
  exact (h s hs hs' F hF he m).trans hle

theorem mixed_step {d : ℕ} {F : ℝ → ℝ} (hF : Mixed d F) {x : ℝ} (hx : 0<x) : Mixed (d+1) (quotientStep F x) := by
  intro k hk
  have h := (hF (k+1) (by omega)).quotient hx
  simpa only [Nat.add_assoc, Nat.add_comm k 1] using h

theorem good_rough {f : ℝ} (hf : 0<f) (hf8 : f≤1/8) {d n : ℕ} (hd : d≤5) :
    Good f d n (144*(heteroCap d:ℝ)^4/(grid n)^18) := by
  intro s hs hs' F hF he m
  have h0 := hF 0 (by omega)
  have hds : (d:ℝ)≤5 := by exact_mod_cast hd
  have h := rough (grid_pos n) (grid_one n) hf (by linarith) (by linarith) hs' h0 he m
  simp only [Nat.add_zero] at h
  exact (mul_le_mul_of_nonneg_left h hf.le).trans_eq (by field_simp [(grid_pos n).ne',hf.ne']; ring)

theorem good_step {f : ℝ} (hf : 0<f) (hf8 : f≤1/8) {d n : ℕ} (hd : d<5)
    {C D : ℝ} (hD : 0≤D) (hp : Good f d n C) (hn : Good f (d+1) (n+1) D) :
    Good f d (n+1) (C+(9/8)*D*(grid n)^4) := by
  intro s hs hs' F hF he m
  have h0 := hF 0 (by omega)
  have hds : (d:ℝ)<5 := by exact_mod_cast hd
  have hle : grid (n+1) ≤ grid n := by rw [grid_succ]; exact mul_le_of_le_one_right (grid_pos n).le (by norm_num)
  have hv : f*grid n < s := by
    have h := mul_le_of_le_one_right hf.le (grid_one n)
    linarith
  have hband : band m (grid (n+1)) (grid n) f s F ≤ (9/8)*(D/f)*(grid n)^4 := by
    apply estimate h0.profile hf (grid_pos (n+1)) hle hv hs' (by positivity)
    intro x hx j
    apply (le_div_iff₀ hf).mpr
    rw [mul_comm]
    have hx0 : 0<x := (mul_pos hf (grid_pos (n+1))).trans hx.1
    have hx1 : x≤f := hx.2.trans (mul_le_of_le_one_right hf.le (grid_one n))
    exact hn (s-x) (by push_cast; linarith) (by linarith) _ (mixed_step hF (div_pos hx0 hf)) (step_ends he (div_pos hx0 hf)) j
  rw [cut (grid_pos (n+1)) hle hf hs' h0.profile,mul_add]
  exact (add_le_add (hp s hs hs' F hF he m) (mul_le_mul_of_nonneg_left hband hf.le)).trans_eq (by field_simp [hf.ne'];ring)

theorem table_nonneg (n d : ℕ) : 0≤(costTable n d:ℝ) := by unfold costTable; positivity

theorem good_finite_step {f : ℝ} (hf : 0<f) (hf8 : f≤1/8) {d n : ℕ} (hd : d<5) (hn : n<60)
    (hp : Good f d n (costTable n d:ℝ)) (hnext : Good f (d+1) (n+1) (costTable (n+1) (d+1):ℝ)) :
    Good f d (n+1) (costTable (n+1) d:ℝ) := by
  rcases table_step ⟨n,hn⟩ ⟨d,hd⟩ with hr|hr
  · have h := good_rough hf hf8 hd.le (n:=n+1)
    apply h.mono
    have hh := (Rat.cast_le (K:=ℝ)).mpr hr
    push_cast at hh
    exact hh
  · have h := good_step hf hf8 hd (table_nonneg _ _) hp hnext
    apply h.mono
    have hh := (Rat.cast_le (K:=ℝ)).mpr hr
    push_cast at hh
    unfold grid
    linarith only [hh]

theorem good_finite {f : ℝ} (hf : 0<f) (hf8 : f≤1/8) (n : ℕ) (hn : n≤60) :
    ∀ d≤5, Good f d n (costTable n d:ℝ) := by
  induction n with
  | zero =>
    intro d hd
    apply (good_rough hf hf8 hd (n:=0)).mono
    have hh := (Rat.cast_le (K:=ℝ)).mpr (table_zero ⟨d,by omega⟩)
    push_cast at hh
    simpa [grid,halfGrid] using hh
  | succ n ih =>
    have hp := ih (by omega)
    have h5 : Good f 5 (n+1) (costTable (n+1) 5:ℝ) := by
      apply (good_rough hf hf8 le_rfl (n:=n+1)).mono
      have hh := (Rat.cast_le (K:=ℝ)).mpr (table_last ⟨n+1,by omega⟩)
      push_cast at hh
      exact hh
    have h4 := good_finite_step hf hf8 (d:=4) (by decide) (by omega) (hp 4 (by decide)) h5
    have h3 := good_finite_step hf hf8 (d:=3) (by decide) (by omega) (hp 3 (by decide)) h4
    have h2 := good_finite_step hf hf8 (d:=2) (by decide) (by omega) (hp 2 (by decide)) h3
    have h1 := good_finite_step hf hf8 (d:=1) (by decide) (by omega) (hp 1 (by decide)) h2
    have h0 := good_finite_step hf hf8 (d:=0) (by decide) (by omega) (hp 0 (by decide)) h1
    intro d hd
    interval_cases d <;> assumption

#print axioms good_finite
end EHReflect.Resolution.Support
