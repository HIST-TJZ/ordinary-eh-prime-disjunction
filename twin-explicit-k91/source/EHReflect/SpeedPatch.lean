import EHReflect.SpeedLower
import EHReflect.GeoIntegral
import EHReflect.GeoMoment

/-! Transfer the polynomial estimate back to a rough patch with a fixed loss of two. -/
noncomputable section
namespace EHReflect.Resolution.Speed
open Geo
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {β : Type*} {u : Ultrafilter ℕ} {R : ℕ → Row β Pair} {a c : Pair → Parts}
    {n r M : ℕ} {ρ b U B : ℝ}

theorem patchProbe (h : Facing a c) (hs : ρ < 1) (hb : 0 < b) (hw : b ≤ ρ/2)
    (hm : Odd M) (ht : 4*(r:ℝ) ≤ (M:ℝ)*(ρ/2)) (hn : n < r) (w : Pair) :
    (((n+1).factorial:ℝ)*(1/2:ℝ))*((evenPatch ρ a n).indicator (fun _ => 1) w)
      ≤ marked a c b n (Geo.probe M) w := by
  by_cases he : w ∈ evenPatch ρ a n
  · obtain ⟨hp,ha,hc⟩ := h w
    have h₁ : ρ/2 ≤ 1 := by linarith only [hs]
    have hu := (least_ge h₁).mp (he.1.le.trans ha)
    have hx := probeStrong (r:=r) (by omega) hm hp (by rw [he.2];exact hn) (fun x hx =>
      ht.trans (mul_le_mul_of_nonneg_left (hu x hx) (Nat.cast_nonneg _)))
    have hz := square_rough hb (hw.trans h₁) ((hw.trans he.1.le).trans hc)
    rw [indicator_of_mem he,mul_one,marked,if_pos he.2,hz,mul_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  rw [indicator_of_not_mem he,mul_zero]
  exact marked_nn h b n (probeNN M) w

theorem patchBound (h : Facing a c) (hs : ρ < 1) (hb : 0 < b) (hw : b ≤ ρ/2)
    (hm : Odd M) (hM : 2 ≤ M) (ht : 4*(r:ℝ) ≤ (M:ℝ)*(ρ/2)) (hn : n < r)
    (hp : ∀ᶠ i in (u : Filter ℕ), (R i).Pos) {d : Parts → ℝ}
    (he : Tendsto (fun i => (R i).eval (marked a c b n (Geo.probe M))) u
      (𝓝 (∫ t, d t * Geo.probe M t ∂simplex n 1)))
    (hx : (∫ t, d t * Geo.probe M t ∂simplex n 1) ≤ U*(∫ t, Geo.probe M t ∂simplex n 1))
    (hu : 0 ≤ U) (hh : U*(3*(M:ℝ)^2) < (1/2:ℝ) * B) :
    ∀ᶠ i in (u : Filter ℕ), (R i).mass (evenPatch ρ a n) ≤ B := by
  have hi : (∫ t, d t*probe M t ∂simplex n 1) < ((n+1).factorial:ℝ)*(1/2:ℝ)*B := by
    apply (hx.trans (mul_le_mul_of_nonneg_left (scaledMass hM n) hu)).trans_lt
    rw [mul_left_comm U,mul_assoc _ _ B]
    exact mul_lt_mul_of_pos_left hh (by positivity)
  filter_upwards [hp,he.eventually (gt_mem_nhds hi)] with i hi' hv
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n+1).factorial:ℝ)*(1/2:ℝ))
  apply le_trans _ hv.le
  rw [Row.mass,← Row.smul]
  exact Row.mono hi' fun _ _ => patchProbe h hs hb hw hm ht hn _

#print axioms patchProbe
#print axioms patchBound

end EHReflect.Resolution.Speed
