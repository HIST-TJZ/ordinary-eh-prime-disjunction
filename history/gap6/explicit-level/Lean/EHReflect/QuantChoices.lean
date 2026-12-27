import EHReflect.QuantFinite
import EHReflect.QuantNumbers

/-! Closed choices of both sieve widths, the simplex face cut, and the
small-prime cut, in an order independent of the arithmetic table. -/
noncomputable section
namespace EHReflect.Resolution
open Path Limit Moments

variable {ρ X Y τ t : ℝ} {r : Rates} {m : ℕ}

def primary (A ρ : ℝ) :=
  above (max (2/(ρ/400)) (max (150*(maxRank ρ:ℝ)/1) (evenCost A ρ / room ρ)))

theorem primary_ge (A ρ : ℝ) : 2 ≤ primary A ρ := above_two _

theorem primary_cost (A : ℝ) (hρ : 0 < ρ) :
    let m := primary A ρ
    2*band m ≤ ρ/400 ∧ 50*changeWidth m*(maxRank ρ:ℝ) ≤ 1 ∧
      evenCost A ρ * rad m ≤ room ρ := by
  intro m
  have hm : 2 ≤ m := primary_ge _ _
  have hh : 2*rad m ≤ ρ/400 := rad_budget (by positivity) (le_max_left _ _)
  have h₁ : 150*(maxRank ρ:ℝ)*rad m ≤ 1 :=
    rad_budget zero_lt_one (le_max_of_le_right (le_max_left _ _))
  have h₂ : evenCost A ρ * rad m ≤ room ρ :=
    rad_budget (room_pos hρ) (le_max_of_le_right (le_max_right _ _))
  obtain ⟨hw,hb⟩ := rad_bounds hm
  refine ⟨by linarith only [hh,hb],?_,h₂⟩
  have he : 50*changeWidth m ≤ 150*rad m := by
    rw [changeWidth]
    linarith only [hw,hb]
  exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (maxRank ρ))).trans
    (by rw [mul_right_comm]; exact h₁)

def faceCut (r : Rates) (m : ℕ) (X : ℝ) :=
  rad (above ((3*(r.A/width m))/(X/2)))

theorem face_cost (r : Rates) (m : ℕ) (hX : 0 < X) :
    let t := faceCut r m X
    0 < t ∧ t ≤ 1 ∧ r.A/width m*(3*t) ≤ X/2 := by
  intro t
  have h : 3*(r.A/width m)*t ≤ X/2 := rad_budget (half_pos hX) le_rfl
  exact ⟨rad_pos (above_two _),rad_one (above_two _),by linarith only [h]⟩

def factorCut (r : Rates) (m : ℕ) (Y : ℝ) :=
  rad (above (max (1/width m) ((6*|r.thirdCost m|/width m)/(Y/2))))

theorem factor_cost (r : Rates) (hm : 2 ≤ m) (hY : 0 < Y) :
    let τ := factorCut r m Y
    0 < τ ∧ τ ≤ 1/64 ∧ 6*(τ/width m)^2*r.thirdCost m ≤ Y/2 := by
  intro τ
  have ht : 0 < τ := rad_pos (above_two _)
  have hw := width_pos hm
  have hu : τ ≤ width m := rad_budget_one hw (le_max_left _ _)
  have hv : 6*|r.thirdCost m|/width m*τ ≤ Y/2 :=
    rad_budget (half_pos hY) (le_max_right _ _)
  refine ⟨ht,by linarith only [hu,width_tiny hm],?_⟩
  have hx := div_nonneg ht.le hw.le
  have hy := (div_le_one hw).mpr hu
  calc
    _ ≤ 6*(τ/width m)^2*|r.thirdCost m| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ 6*(τ/width m)*|r.thirdCost m| := by
        gcongr
        exact pow_le_of_le_one hx hy (by decide)
    _ = 6*|r.thirdCost m|/width m*τ := by ring
    _ ≤ _ := hv

def secondary (A τ Y : ℝ) :=
  above (max (1/τ) ((coarse τ * oddCost A)/(Y/2)))

theorem secondary_cost (A : ℝ) (hτ : 0 < τ) (hY : 0 < Y) :
    let p := secondary A τ Y
    2 ≤ p ∧ width p ≤ τ ∧ coarse τ * (oddCost A * rad p) ≤ Y/2 := by
  intro p
  have hp : 2 ≤ p := above_two _
  refine ⟨hp,(rad_bounds hp).1.trans (rad_budget_one hτ (le_max_left _ _)),?_⟩
  rw [← mul_assoc]
  exact rad_budget (half_pos hY) (le_max_right _ _)

def allocation (ρ : ℝ) (m : ℕ) := room ρ * switchWindow (band m)
def need (t X : ℝ) := t^3*(X/2)
def deeper (r : Rates) (m : ℕ) (X : ℝ) := need (faceCut r m X) X
def fine (r : Rates) (m : ℕ) (X : ℝ) :=
  secondary r.A (factorCut r m (deeper r m X)) (deeper r m X)

theorem plain_cost (r : Rates) (hm : 2 ≤ m) (hX : 0 < X) :
    let t := faceCut r m X
    let τ := factorCut r m (deeper r m X)
    let p := fine r m X
    2 ≤ p ∧ 0 < t ∧ t ≤ 1 ∧ 0 < τ ∧ τ ≤ 1/64 ∧ width p ≤ τ ∧
      plainBill r m p t τ ≤ X := by
  intro t τ p
  obtain ⟨ht,ht',h₁⟩ := face_cost r m hX
  have hY : 0 < deeper r m X := mul_pos (pow_pos ht 3) (half_pos hX)
  obtain ⟨hτ,hτ',h₂⟩ := factor_cost r hm hY
  obtain ⟨hp,hw,h₃⟩ := secondary_cost r.A hτ hY
  refine ⟨hp,ht,ht',hτ,hτ',hw,?_⟩
  have hu : thirdBill r m p τ ≤ t^3*(X/2) :=
    (add_le_add h₂ h₃).trans_eq (add_halves (deeper r m X))
  have hv : (t^3)⁻¹ * thirdBill r m p τ ≤ X/2 :=
    (inv_mul_le_iff₀ (pow_pos ht 3)).mpr hu
  exact (add_le_add h₁ hv).trans_eq (add_halves X)

theorem explicit_ranks (r : Rates) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    let m := primary r.A ρ
    let X := allocation ρ m
    RanksBudget r ρ m (fine r m X) (faceCut r m X) (factorCut r m (deeper r m X)) := by
  intro m X
  have hm := primary_ge r.A ρ
  have hx : 0 < X := mul_pos (room_pos hρ) (switchWindow_bounds (band_pos hm) (band_limit hm)).1
  obtain ⟨hb,hr,hmom⟩ := primary_cost r.A hρ
  obtain ⟨hp,ht,ht',hτ,hτ',hw,hp'⟩ := plain_cost r hm hx
  exact ⟨hm,hp,hρ,hρ',ht,ht',hτ,hτ',hw,hb,hr,hmom,hp'⟩

#print axioms explicit_ranks
end EHReflect.Resolution
