import EHReflect.GeoTensor

/-! The polynomial lift uses only words with exclusively positive exponents, at bounded grade. -/
noncomputable section
namespace EHReflect.Resolution.Geo
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {n M N : ℕ} {c : Parts → ℝ} {B : ℝ}

theorem probeComparison (hc : AllTests c)
    (hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ N → integralMom c w ≤ B)
    (hn : ((n+1)+(n+1))+(n+1)*M+(n+1)*M ≤ N) :
    (∫ t, c t * probe M t ∂simplex n 1) ≤ B * (∫ t, probe M t ∂simplex n 1) := by
  have h₀ := (oneDom hm).down hn
  have h₁ := h₀.byTensor (M:=M) hc
  have h₂ := h₁.byTensor (M:=M) hc
  have hw := h₂.bound (ones (n+1)) (ones_len _) (ones_pos _) (ones_grade _).le
  refine le_trans ?_ (hw.trans_eq (congrArg (fun x => B*x) ?_))
  · apply le_of_eq
    apply integral_congr_ae
    filter_upwards [simplex_ae n 1] with t ht
    simp only [probe,mon_ones ht.1,mul_one,one_mul,sq,mul_comm]
  · apply integral_congr_ae
    filter_upwards [simplex_ae n 1] with t ht
    simp only [probe,mon_ones ht.1,mul_one,sq]

theorem gradeSuffices {r : ℕ} (hn : n < r) (hm : 1 ≤ M) :
    ((n+1)+(n+1))+(n+1)*M+(n+1)*M ≤ 4*M*r := by
  have h₁ : n+1 ≤ r*M := (Nat.succ_le_of_lt hn).trans (Nat.le_mul_of_pos_right _ hm)
  have h₂ : (n+1)*M ≤ r*M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hn)
  rw [mul_assoc,mul_comm M r]
  omega

theorem evenProbe {r m : ℕ} {a : Parts → ℝ} {s : Bool} {R : Rates} {β : Type*}
    {T : Tables β} {u : Ultrafilter ℕ} {b : ℝ}
    (ha : FrontData u T R s m a) (hc : RearData u T R s m a c)
    (hn : n < r) (he : Even (n+1)) (hm : 2 ≤ m) (hM : 1 ≤ M)
    (h : (16*((4*M*r:ℕ):ℝ)^4+2500)*Completion.budget R.A*rad m +
      (∫ t, a t ∂simplex 2 1)/switchWindow (band m) ≤ b) :
    (∫ t, c t*probe M t ∂simplex n 1) ≤ b*(∫ t, probe M t ∂simplex n 1) := by
  apply probeComparison hc.done.basic _ (gradeSuffices hn hM)
  intro w hl hp hg
  have hw := switch_bound hm R.nn ha.done hc.link hc.done (w:=w)
    (by omega) hp (by rw [hl];exact he)
  refine hw.trans (le_trans ?_ h)
  have hp' := budget_nn R.nn
  have hq := rad_pos hm
  gcongr

#print axioms probeComparison
#print axioms gradeSuffices
#print axioms evenProbe

end EHReflect.Resolution.Geo
