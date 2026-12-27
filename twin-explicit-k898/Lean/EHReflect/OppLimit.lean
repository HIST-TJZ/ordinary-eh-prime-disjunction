import EHReflect.OppPoint

/-! On the retained weak limit the reflected factor is exactly the singleton test. The other factor is unchanged. -/
noncomputable section
namespace EHReflect.Resolution.Alternate
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Weighted Separate Leibniz Geo Mirror

variable {β : Type*} {v : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {ρ P : ℝ} {j k : ℕ}

theorem reflected_limit (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hret : ∀ᶠ i in (v : Filter ℕ), Holds (R i) (Retain ρ))
    (hp : ∀ᶠ i in (v : Filter ℕ), (R i).Pos)
    (h₁ : unitRows v R first) (h₂ : unitRows v R last)
    (ha : OpenRows v R first last P) (j k : ℕ) :
    ∃ a : ℝ, Tendsto (fun i => (R i).eval (blend j k)) v (𝓝 a) ∧
      Tendsto (fun i => (R i).eval (focus k)) v (𝓝 a) := by
  obtain ⟨μ,hμ,hv⟩ := ha.limit hp
  haveI : μ.Regular := hμ
  have hs := hv.fixed hp (List.continuous_sum.comp fst_cont) h₁
  have ht := retained_tight hρ hρ' hret hp h₁ h₂
  have limit (g : Pair → ℝ) (hg : Continuous g) :
      Tendsto (fun i => (R i).eval g) v (𝓝 (∫ w, g w ∂μ)) := by
    obtain ⟨C,hC⟩ := (ht g).bounded hg hp hv
    have hl := bounded_real (f:=fun i => (R i).eval g) (u:=v)
      ⟨C,(hp.and hC).mono fun i h => (Row.abs_le h.1 (fun _ _ => le_refl _)).trans h.2⟩
    rw [(ht g).transfer hg hp hv hl]
    exact hl
  have eq : (∫ w, blend j k w ∂μ) = ∫ w, focus k w ∂μ := by
    apply integral_congr_ae
    filter_upwards [hs,hv.closed hp (retains_closed ρ) hret] with w hw hr
    rw [blend,symOdd _ _ hw hr.2.1,focus]
  refine ⟨_,limit _ (blendCont j k),?_⟩
  rw [eq]
  exact limit _ (focus_cont k)

variable {m L a G q : ℕ} {S : ℕ → ℕ} {c : Parts → ℝ} {d : ℝ}

theorem upper (b : Budget m L a G q) (h : Data v S m c)
    (hs : Tendsto S v atTop) (hρ : Down 2 ρ (-L)) (hρ' : ρ < 1) (hd : 0 < d)
    (hd' : d ≤ 1/12) (hb : Path.width (2^m) ≤ d)
    (ha : OpenRows v (fun i => trim ρ ((board (S i)).switched d)) first last P)
    (hl : ∀ᶠ i in (v : Filter ℕ),
      5/16 ≤ (trim ρ ((board (S i)).switched d)).eval (blend j k)) : False := by
  let E := fun i => board (S i)
  have he : Tendsto (fun i => (E i).X) v atTop := hs
  have h₁ := Board.switch_basic he false hd hd'
  have h₂ := Board.switch_basic he true hd hd'
  obtain ⟨x,hx,hy⟩ := reflected_limit hρ.pos hρ'
    (Eventually.of_forall (fun i => trim_retains ρ ((E i).switched d)))
    (h₁.pos.mono fun _ hi => trim_pos _ hi)
    (trim_unit _ h₁.unit) (trim_unit _ h₂.unit) ha j k
  have hu : x ≤ bill L a c := by
    apply le_of_tendsto_of_tendsto hy (b.limit_sum h hs)
    filter_upwards [(Board.near_zero he).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i hi
    exact compare b hρ hd hd' hb hi.le k
  linarith only [ge_of_tendsto hx hl,hu,b.amount h]

#print axioms reflected_limit
#print axioms upper

end EHReflect.Resolution.Alternate
