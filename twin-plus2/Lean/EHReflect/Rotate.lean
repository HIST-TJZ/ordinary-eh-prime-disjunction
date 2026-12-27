import EHReflect.SplitBase

/-! Move the i-th part to the front, preserving the other parts' order. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter

def skipAt : ℕ → Parts → Parts
  | 0,t => t.tail
  | i+1,t => t.getD 0 0 :: skipAt i t.tail

def bring (i : ℕ) (t : Parts) : Parts := t.getD i 0 :: skipAt i t
def hold (i : ℕ) (t : Parts) : Parts := t.getD 0 0 :: bring i t.tail

@[simp] theorem bring_first (x : ℝ) (l : Parts) : bring 0 (x::l) = x::l := by simp [bring,skipAt]
@[simp] theorem skip_next (i : ℕ) (x : ℝ) (l : Parts) : skipAt (i+1) (x::l) = x::skipAt i l := by
  simp [skipAt]
@[simp] theorem bring_next (i : ℕ) (x : ℝ) (l : Parts) :
    bring (i+1) (x::l) = l.getD i 0 :: x :: skipAt i l := by simp [bring]
@[simp] theorem hold_cons (i : ℕ) (x : ℝ) (l : Parts) :
    hold i (x::l) = x::bring i l := by simp [hold]

theorem skip_meas (i : ℕ) : Measurable (skipAt i) := by
  induction i with
  | zero => exact tail_meas
  | succ i ih => exact mcons (coord_meas 0) (ih.comp tail_meas)

theorem bring_meas (i : ℕ) : Measurable (bring i) := mcons (coord_meas i) (skip_meas i)

theorem hold_meas (i : ℕ) : Measurable (hold i) :=
  mcons (coord_meas 0) ((bring_meas i).comp tail_meas)

theorem bring_perm {i : ℕ} {t : Parts} (hi : i < t.length) : (bring i t).Perm t := by
  induction i generalizing t with
  | zero =>
    cases t with
    | nil => simp at hi
    | cons x l => rw [bring_first]
  | succ i ih =>
    cases t with
    | nil => simp at hi
    | cons x t =>
      rw [bring_next]
      exact (List.Perm.swap x _ _).trans ((ih (by simpa using hi : i < t.length)).cons x)

theorem hold_perm {i : ℕ} {t : Parts} (hi : i+1 < t.length) : (hold i t).Perm t := by
  cases t with
  | nil => simp at hi
  | cons x l =>
    rw [hold_cons]
    exact (bring_perm (i:=i) (t:=l) (by simpa using hi)).cons x

theorem STest.rearrange {f : Parts → ℝ} {k : ℕ} (hf : STest k f) {g : Parts → Parts}
    (hg : Measurable g) (hp : ∀ t, t.length = k → (g t).Perm t) : STest k (fun t => f (g t)) := by
  obtain ⟨B,hB,h⟩ := hf.bd
  refine ⟨hf.meas.comp hg,B,hB,?_⟩
  intro t hl hb
  exact h _ ((hp t hl).length_eq.trans hl) (fun x hx => hb x ((hp t hl).mem_iff.mp hx))

def rotateOK (n : ℕ) (g : Parts → Parts) :=
  ∀ s, 0 ≤ s → s ≤ 1 → ∀ f, STest (n+1) f →
    (∫ t, f (g t) ∂simplex n s) = ∫ t, f t ∂simplex n s

theorem hold_of_bring {n i : ℕ} (hi : i ≤ n) (h : rotateOK n (bring i)) :
    rotateOK (n+1) (hold i) := by
  intro s hs hs' f hf
  have hh := hf.rearrange (hold_meas i) (fun t ht => hold_perm (by omega))
  rw [hh.split hs hs',hf.split hs hs']
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hs] at hx
  simp only [residual,hold_cons]
  exact h _ (sub_nonneg.mpr hx.2) (by linarith [hx.1]) _ (hf.cons ⟨hx.1,hx.2.trans hs'⟩)

theorem bring_ok {n i : ℕ} (hi : i ≤ n) : rotateOK n (bring i) := by
  induction i generalizing n with
  | zero =>
    intro s _ _ f _
    apply integral_congr_ae
    filter_upwards [simplex_ae n s] with t ht
    cases t with
    | nil => simp at ht
    | cons x l => rw [bring_first]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h₁ := hold_of_bring (Nat.le_of_succ_le_succ hi) (ih (by omega : i ≤ n))
      intro s hs hs' f hf
      have hg := hf.rearrange (bring_meas (i+1)) (fun t ht => bring_perm (by omega))
      let g := fun t : Parts => f (bring 1 t)
      have hg' : STest (n+2) g := hf.rearrange (bring_meas 1) (fun t ht => bring_perm (by omega))
      have hh := hg'.rearrange (hold_meas i) (fun t ht => hold_perm (by omega))
      have h₂ : (∫ t, f (bring (i+1) t) ∂simplex (n+1) s) =
          ∫ t, g (hold i t) ∂simplex (n+1) s := by
        apply integral_congr_ae
        filter_upwards [simplex_ae (n+1) s] with t ht
        cases t with
        | nil => simp at ht
        | cons x l => simp [g,bring,skipAt]
      rw [h₂,h₁ s hs hs' g hg']
      apply hg'.exchange hf _ hs hs'
      intro x y t
      simp [g,bring,skipAt]

theorem hold_ok {n i : ℕ} (hi : i ≤ n) : rotateOK (n+1) (hold i) :=
  hold_of_bring hi (bring_ok hi)

#print axioms bring_ok
end EHReflect
