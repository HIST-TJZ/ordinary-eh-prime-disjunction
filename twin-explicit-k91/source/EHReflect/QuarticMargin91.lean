import EHReflect.QuarticRate91
import EHReflect.Quartic224
import EHReflect.MomentClamp
noncomputable section
namespace EHReflect.Arithmetic.Quartic91
open Short Limit Filter Topology MeasureTheory Moments Finset
open DirectMark224

def truePay (X : ℕ) (b : ℝ) (g : Parts→ℝ) : Payoff :=
  fun x T Z=>g (topUp x)*(completed (Real.log X) 4 T*shieldAt224 X b Z)
def idealPay (X : ℕ) (b : ℝ) (g : Parts→ℝ) : Payoff :=
  fun x T Z=>g (topUp x)*(sieve (Real.log X) (complete 4 (1-x.sum)) T*shieldAt224 X b Z)
def drift4 (h : ℝ) (X : ℕ) := 14*((Real.log 3/Real.log X)/h)

theorem compare4 {X k T : ℕ} {h : ℝ} {x : Parts}
    (hl : 0<Real.log X) (hh : 0<h) (hg : Real.log 3/Real.log X≤h)
    (hs : 2*h<1-x.sum) (ht : PrefixRoom X k x T) (hT : ResidualInt X T) :
    Clamped (drift4 h X) (completed (Real.log X) 4 T) (sieve (Real.log X) (complete 4 (1-x.sum)) T) := by
  let l := parts (Real.log X) T
  let a := (Real.log 3/Real.log X)/h
  let e := 1-x.sum-l.sum
  have he : l.sum=part (Real.log X) T := parts_sum _ hT.sq
  have hp : posList l := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact (coord_range hl (hT.primes_mem (Finset.mem_toList.mp hp))).1
  have ha : 0≤a := div_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hl.le) hh.le
  have h₁ : 0≤e := sub_nonneg.mpr (by rw [he];exact ht.lower)
  have h₂ : e≤Real.log 3/Real.log X := by unfold e;rw [he];exact ht.gap
  have h₃ : h≤l.sum := by unfold e at h₂;linarith
  have h₄ : e≤a*l.sum := h₂.trans ((div_mul_cancel₀ _ hh.ne').ge.trans (mul_le_mul_of_nonneg_left h₃ ha))
  have h₅ := hh.trans_le h₃
  have h₆ := h₂.trans (hg.trans h₃)
  change Clamped (14*a) (Q (complete 4 (part (Real.log X) T)) l) (Q (complete 4 (1-x.sum)) l)
  rw [← he,show 1-x.sum=l.sum+e by unfold e;ring]
  exact comparison_quartic hp ha h₁ h₄ (hh.trans_le h₃) h₆

theorem shifted_actual4 {e h : ℝ} (he : 0<e) (he' : e≤ell) (hh : 0<h)
    (X : ℕ) {T : ℕ} (ht : Squarefree T) (y : ℝ) :
    |sieve (Real.log X) (complete 4 y) T-sieve (Real.log X) (WidePower224.short 4 h y (clip e)) T|=
      h^4*|sieve (Real.log X) (slide (physical e h) (y-part (Real.log X) T)) T| := by
  rw [WidePower224.shifted_abs (clip_info he he') X 4 ht y hh]
  congr 2
  unfold weightAt
  congr 1
  funext x
  have hL : 0<L := by norm_num [L,c,a,ell]
  have hs : L*(x/(L*h)+(y-part (Real.log X) T)/(L*h))=(x+(y-part (Real.log X) T))/h := by
    field_simp [hh.ne',hL.ne'];ring
  rw [rescale,slide,WidePower224.reverse,hs,clip_actual he he']
  rfl

theorem actual_profile : GenericShield224.Profile Resolution.Even224.profile := by
  refine ⟨Resolution.Even224.profile_smooth,Resolution.Even224.profile_ends,?_,?_⟩
  · intro x _
    rw [abs_of_nonneg (Resolution.EvenBounds224.profile_bounds _).1]
    exact (Resolution.EvenBounds224.profile_bounds _).2
  · exact Resolution.Even224.profile_zero

theorem clamp_row {o : Mode} {X k : ℕ} {b h : ℝ} {g : Parts→ℝ}
    (ho : o.Allowed) (hh : 0<h) (hn : ∀ t,0≤g t)
    (hs : ∀ x,(g∘topUp) x≠0 → 2*h<1-x.sum)
    (hl : 0<Real.log X) (hg : Real.log 3/Real.log X≤h) :
    Clamped (drift4 h X) (o.charge X k (truePay X b g)) (o.charge X k (idealPay X b g)) := by
  apply ho.charge_clamp
  intro x T Z hx ht _
  by_cases he : (g∘topUp) x=0
  · change g (topUp x)=0 at he
    simp only [Clamped,truePay,idealPay,he,zero_mul,mul_zero,le_refl,and_self]
  exact (compare4 hl hh hg (hs x he) hx ht).scale (hn _) (shield224_nn b _ _)

theorem error_row {o : Mode} {X k : ℕ} {b h e : ℝ} {g : Parts→ℝ}
    (ho : o.Allowed) (hh : 0<h) (he : 0<e) (he' : e≤ell) (hn : ∀ t,0≤g t) :
    |o.charge X k (idealPay X b g)-
      (WidePower224.test (clip e) Resolution.Even224.profile 4 h b g).observed o X k {1}|≤
      h^4*o.charge X k (movePay X b (g∘topUp) (physical e h)) := by
  rw [WidePower224.test,Test.plain_charge,← Mode.charge_mul]
  apply ho.charge_error
  intro x T Z _ ht _
  change |g (topUp x)*(sieve (Real.log X) (complete 4 (1-x.sum)) T*shieldAt224 X b Z)-
    g (topUp x)*(sieve (Real.log X) (WidePower224.short 4 h (1-x.sum) (clip e)) T*shieldAt224 X b Z)|≤_
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (hn _),abs_of_nonneg (show 0≤shieldAt224 X b Z from shield224_nn b (Real.log X) Z),
    shifted_actual4 he he' hh X ht.sq]
  simp only [movePay,absPay,Function.comp_apply]
  exact le_of_eq (by ring)

#print axioms compare4
#print axioms error_row
end EHReflect.Arithmetic.Quartic91
