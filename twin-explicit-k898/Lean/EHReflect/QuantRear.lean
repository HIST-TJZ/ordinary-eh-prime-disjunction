import EHReflect.QuantSwitch
import EHReflect.QuantThird

/-! Transfer a single pair of positive widths into quantitative even-rank
bounds for both orientations of the switched rows. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Topology MeasureTheory Limit Moments Set Path Arithmetic

variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {δ : ℝ} {r : Rates}
    {m p : ℕ} {a c : Parts → ℝ} {t τ ρ : ℝ} {s : Bool}

structure RearData (u : Ultrafilter ℕ) (T : Tables β) (r : Rates)
    (s : Bool) (m : ℕ) (a c : Parts → ℝ) : Prop where
  family : Family u (samples (T.switched m) (choice s) (choice (!s)) (width m) (changeWidth m))
    (r.A/width m) c
  done : Completion c (T.mean m) (width m) (2*band m) r.A
  link : c [1] * switchWindow (band m) = switchMoment a (band m)

theorem rear_exists (he : Evidence u r δ T) (hm : 2 ≤ m) (hd : δ ≤ width m)
    (ha : FrontData u T r s m a) : ∃ c, RearData u T r s m a c := by
  have hh := he.reverse_fixed s m (at_step hm) hd
  have hp := he.rear s m (at_step hm)
  obtain ⟨c,hf,hc⟩ := fixed_density (change_pos hm) hh.main (choice_facing s) hp.pos hp.unit
    hp.ordered hh.upper hh.poly
  refine ⟨c,hf,hc,?_⟩
  have hy := he.front s
  refine ha.family.link hf hy.unit hp.unit hy.pos (width_pos hm) ?_ (band_pos hm)
    (band_limit hm) (change_pos hm) ?_ (he.link s m (at_step hm))
  · norm_num [Four.rankFactor]
    linarith only [width_tiny hm]
  · norm_num [Four.rankFactor]
    linarith only [width_tiny hm,band_tiny hm]

def evenCost (A ρ : ℝ) :=
  (16*(2*(maxRank ρ:ℝ))^4+2500)*Completion.budget A
def room (ρ : ℝ) := ((ρ/2)^maxRank ρ)^2*evenBudget ρ/4

theorem room_pos (hρ : 0 < ρ) : 0 < room ρ := by
  have he := evenBudget_pos hρ
  unfold room
  positivity

theorem room_le (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    {n : ℕ} (hn : n < maxRank ρ) :
    room ρ + room ρ < ((ρ/2)^(n+1))^2 * evenBudget ρ := by
  have he := evenBudget_pos hρ
  have hb := pow_le_pow_of_le_one (half_pos hρ).le (show ρ/2 ≤ 1 by linarith)
    (show n+1 ≤ maxRank ρ from hn)
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2) he.le
  unfold room
  exact lt_of_lt_of_le (by linarith only [show 0 < ((ρ/2)^maxRank ρ)^2 * evenBudget ρ by positivity]) h

theorem even_bound (hm : 2 ≤ m) (ha : FrontData u T r s m a) (hc : RearData u T r s m a c)
    {n : ℕ} (hn : n < maxRank ρ) (he : Even (n+1)) :
    productMass c n ≤ evenCost r.A ρ * rad m +
      (∫ l, a l ∂simplex 2 1) / switchWindow (band m) := by
  have h := switch_bound hm r.nn ha.done hc.link hc.done (w:=ones (n+1))
    (by simp) (ones_pos _) (by simpa using he)
  refine (weighted_mass_le hc.done.positive).trans (h.trans (add_le_add_right ?_ _))
  have hq : (grade (ones (n+1)):ℝ) ≤ 2*(maxRank ρ:ℝ) := by
    rw [ones_grade,two_mul]
    exact_mod_cast Nat.add_le_add hn hn
  unfold evenCost
  have h₀ := budget_nn r.nn
  have h₁ := rad_pos hm
  gcongr

theorem pay_mass {n : ℕ} (hm : 2 ≤ m) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hb : width m ≤ ρ/2) (hn : n < maxRank ρ)
    (hp : ∀ᶠ i in (u : Filter ℕ), (T.switched m i).Pos)
    (ht : Tendsto (fun i => (T.switched m i).eval
      (marked (choice s) (choice (!s)) (width m) n List.prod)) u (𝓝 (productMass c n)))
    (hc : productMass c n ≤ room ρ + room ρ) :
    ∀ᶠ i in (u : Filter ℕ), (T.switched m i).mass (evenPatch ρ (choice s) n) ≤ evenBudget ρ := by
  have hq := hc.trans_lt (room_le hρ hρ'.le hn)
  filter_upwards [hp,ht.eventually (gt_mem_nhds hq)] with i hi hh
  apply le_of_mul_le_mul_left _ (show 0 < ((ρ/2)^(n+1))^2 by positivity)
  apply le_trans _ hh.le
  rw [Row.mass,← Row.smul]
  exact Row.mono hi fun _ _ => marked_prod (choice_facing s) (half_pos hρ) (by linarith)
    (width_pos hm) hb n _

#print axioms rear_exists
#print axioms even_bound
#print axioms pay_mass
end EHReflect.Resolution
