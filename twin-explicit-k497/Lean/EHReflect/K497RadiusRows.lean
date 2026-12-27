import EHReflect.K497RetainAlgebra
import EHReflect.K497Guard51
import EHReflect.RadiusD45Residual

noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open Weighted Separate Coupling Radius
open scoped ContDiff

def D497 : ℕ := 2^23
def R497 : ℕ := 2^36

/-! The remaining analytic profile certificates are explicit hypotheses of
this transport theorem, not axioms. They will be supplied by the exact
marked-energy and Bernstein-jet proofs. -/
structure ProfileCert (F : ℝ→ℝ) (k : ℕ) (E U eps : ℝ) : Prop where
  rem : Jet (Icc 0 1) 1 eps (Grid.remN D497 k F)
  marked : ((D497:ℝ)^2)*(∑ n∈ranks 168,markedMass (n+1) D497 (Grid.coeffs D497 k F))≤E
  unit : (R497:ℝ)*D497*(∑ n∈ranks 168,unitMass (n+1) D497 (Grid.coeffs D497 k F))≤U

def evenCap (c : Parts→ℝ) : Prop :=
  ∀ w : Word, 0<w.length → 0∉w → Even w.length → w.length≤168 →
    grade w≤2^24 → integralMom c w≤Four.dy 18

def spend (n k : ℕ) (c : Parts→ℝ) (F : ℝ→ℝ) :=
  4/((n+1).factorial:ℝ)*(∫ t,c t*(Grid.tested (Speed.length 36 8) (Grid.mainN D497 k F) t*radius R497 t) ∂simplex n 1)

variable {β : Type*} {v : Ultrafilter ℕ} {R : ℕ→Row β Pair} {x y : Pair→Parts}
    {c : Parts→ℝ} {b τ C E U eps : ℝ} {F : ℝ→ℝ} {k n : ℕ}

theorem spend_piece (hc : AllTests c) (hp : Almost (fun t=>0≤c t))
    (hm : evenCap c) (hF : Continuous (Grid.mainN D497 k F)) (hn : n∈ranks 168) :
    spend n k c F≤4*Four.dy 18*((2*(D497:ℝ)^2)*markedMass (n+1) D497 (Grid.coeffs D497 k F)+
      (R497:ℝ)*D497*unitMass (n+1) D497 (Grid.coeffs D497 k F)) := by
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  have hn' := mem_range.mp hn
  have hcap : ∀ w : Word, w.length=n+1 → 0∉w → grade w≤2*D497 → integralMom c w≤Four.dy 18 := by
    intro w hw hz hg
    refine hm w (by omega) hz (by rw [hw];exact he) (by omega) ?_
    simpa only [D497,show 2*2^23=2^24 by decide] using hg
  have h := radius_rank_two (R:=R497) (M:=Speed.length 36 8) hc hp hcap (by decide) (by decide)
    (Four.dy_pos _).le hF (Grid.mainN_eq _ _ _)
  unfold spend
  refine (mul_le_mul_of_nonneg_left h (show 0≤4/((n+1).factorial:ℝ) by positivity)).trans_eq ?_
  have hh : ((n+1).factorial:ℝ)≠0 := by positivity
  field_simp [hh]
  ring

theorem spend_sum (hc : AllTests c) (hp : Almost (fun t=>0≤c t))
    (hm : evenCap c) (hF : Continuous (Grid.mainN D497 k F))
    (hcert : ProfileCert F k E U eps) :
    (∑ n∈ranks 168,spend n k c F)≤4*Four.dy 18*(2*E+U) := by
  have hh := sum_le_sum (fun n hn=>spend_piece hc hp hm hF hn)
  refine hh.trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Four.dy_pos _).le)
  refine add_le_add ?_ hcert.unit
  have he := mul_le_mul_of_nonneg_left hcert.marked (show (0:ℝ)≤2 by norm_num)
  convert he using 1
  ring

theorem main_event (hc : Family v (samples R x y b (b+τ)) C c)
    (hm : evenCap c) (hs : unitRows v R x)
    (hδ : 0<b+τ) (hwidth : 50*(b+τ)*168≤1)
    (hF : Continuous (Grid.mainN D497 k F)) (hcert : ProfileCert F k E U eps) :
    ∀ᶠ i in (v:Filter ℕ),
      (∑ n∈ranks 168,(R i).eval (twoTile x y b 36 8 n D497 R497 (Grid.mainN D497 k F)))≤
        4*Four.dy 18*(2*E+U)+Four.dy 40 := by
  have hlim : Tendsto (fun i=>∑ n∈ranks 168,(R i).eval
      (twoTile x y b 36 8 n D497 R497 (Grid.mainN D497 k F))) v
      (𝓝 (∑ n∈ranks 168,spend n k c F)) := by
    apply tendsto_finset_sum
    intro n hn
    have hn' := mem_range.mp (mem_filter.mp hn).1
    have h₁ : Four.rankFactor n≤168 := by
      rw [Four.rankFactor];exact_mod_cast (show n+1≤168 from hn')
    have h₂ := (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num : (0:ℝ)≤50) hδ.le)).trans hwidth
    have ht := hc.exact hs hδ h₂ _ ((Grid.test_cont hF (Speed.length 36 8)).mul (rad_cont (show 0<R497 by decide)))
    simpa only [twoTile,Row.smul,spend] using ht.const_mul (4/((n+1).factorial:ℝ))
  have he := spend_sum hc.tests (fun n=>.of_forall fun t=>(hc.bounds t).1) hm hF hcert
  exact (hlim.eventually (gt_mem_nhds (he.trans_lt (lt_add_of_pos_right _ (Four.dy_pos 40))))).mono fun _ hi=>le_of_lt hi

theorem residual_event (ht : UpperRanks v R x y (gap/400) τ Sharp.allowance)
    (hs : unitRows v R x) (hp : ∀ᶠ i in (v:Filter ℕ),(R i).Pos)
    (ha : Facing x y) (hτ : 0<τ) (hu : τ≤gap/400)
    (hcert : ProfileCert F k E U eps) :
    ∀ᶠ i in (v:Filter ℕ),(R i).eval
      (Speed.gain gap (gap/400) x y (rankSq (Grid.remN D497 k F)))≤
        6800*(2:ℝ)^36*eps^2+Four.dy 100 := by
  have hρ' : gap≤1 := gap_lt.le
  have hv := Lattice.tolerance (g:=rankSq (Grid.remN D497 k F)) ht hs hp ha Sharp.allowNN
    (div_pos gap_pos (by norm_num)) (by linarith only [hρ',gap_pos]) (add_pos (div_pos gap_pos (by norm_num)) hτ) gap_pos hρ'
    (by linarith only [hu]) ((Q_cont hcert.rem.cont).pow 2) (fun _=>sq_nonneg _)
    (Grid.remN_reference hcert.rem (half_pos gap_pos) _) _ (Four.dy_pos 100)
  have hconst : Sharp.allowance/(gap/400)≤6800*(2:ℝ)^36 := by
    rw [div_le_iff₀ (div_pos gap_pos (by norm_num))]
    norm_num [Sharp.allowance,gap,edge,Four.dy]
  filter_upwards [hv] with i hi
  exact hi.trans (add_le_add (mul_le_mul_of_nonneg_right hconst (sq_nonneg _)) le_rfl)

theorem charge_event (hc : Family v (samples R x y b (b+τ)) C c)
    (hm : evenCap c) (hs : unitRows v R x)
    (hp : ∀ᶠ i in (v:Filter ℕ),(R i).Pos) (ha : Facing x y)
    (hb : 0<b) (hb' : b≤gap) (hτ : 0<τ) (hu : τ≤gap/400)
    (hwidth : 50*(b+τ)*168≤1) (hF : Continuous F)
    (ht : UpperRanks v R x y (gap/400) τ Sharp.allowance)
    (hcert : ProfileCert F k E U eps) :
    ∀ᶠ i in (v:Filter ℕ),(R i).eval (chargeCut gap 168 R497 x F)≤
      4*Four.dy 18*(2*E+U)+Four.dy 40+2*(R497:ℝ)*(6800*(2:ℝ)^36*eps^2+Four.dy 100) := by
  have hmain : Continuous (Grid.mainN D497 k F) := hF.sub hcert.rem.cont
  have h₁ := main_event hc hm hs (add_pos hb hτ) hwidth hmain hcert
  have h₂ := residual_event ht hs hp ha hτ hu hcert
  filter_upwards [hp,hs (1/2) (by norm_num),h₁,h₂] with i hi hsum hm' hr
  exact ((twoRowCoverN (d:=D497) (k:=k) ha gap_down gap_lt.le hb hb' (by decide : 168≤2^8)
    hi hsum (by decide : 0<R497) F).trans
      (add_le_add hm' (mul_le_mul_of_nonneg_left hr (by positivity))))

#print axioms charge_event
end EHReflect.Resolution.K497
