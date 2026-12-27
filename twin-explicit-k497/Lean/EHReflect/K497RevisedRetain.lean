import EHReflect.K497RadiusRows
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open Weighted Separate Radius
theorem low_numeric_revised {β : Type*} {R : Row β Pair}
    (hb : R.eval (chargeCut gap 168 (2^36) last broad)≤4*Four.dy 18*(2*(390/100:ℝ)+123/1000)+Four.dy 40+2*(R497:ℝ)*(6800*(2:ℝ)^36*(Four.dy 88)^2+Four.dy 100))
    (hr : R.eval (chargeCut gap 168 (2^36) first reflect)≤4*Four.dy 18*(2*(1390/100:ℝ)+251/1000)+Four.dy 40+2*(R497:ℝ)*(6800*(2:ℝ)^36*((3/4)*Four.dy 50)^2+Four.dy 100))
    (hpb : R.eval (partner gap 168 last first broad)≤17*(37*(7/8:ℝ)+51*(17/10))+1)
    (hpr : R.eval (partner gap 168 first last reflect)≤17*(37*(9/8:ℝ)+51*(7/4))+1) :
    R.eval lowFee≤(3:ℝ)/2 := by
  rw [lowFee,Row.smul,Row.add,Row.add,Row.add,Row.smul,Row.smul,Row.smul,Row.smul]
  norm_num [R497,Four.dy] at *
  linarith only [hb,hr,hpb,hpr]

theorem retain_event_revised {β : Type*} {v : Ultrafilter ℕ} {R : ℕ→Row β Pair}
    (hp : ∀ᶠ i in (v:Filter ℕ),(R i).Pos)
    (hs : Tendsto (fun i=>(R i).eval blend) v (𝓝 (5/2)))
    (hsmall : ∀ᶠ i in (v:Filter ℕ),(R i).eval small≤(601:ℝ)/1000+1/16)
    (hlow : ∀ᶠ i in (v:Filter ℕ),(R i).eval lowFee≤(3:ℝ)/2)
    {hi : Pair→ℝ} (hn : ∀ w,0≤hi w)
    (hc : ∀ w, gap≤Limit.inner w → (168<(first w).length ∨ 168<(last w).length) → |blend w|≤hi w)
    (hh : ∀ᶠ i in (v:Filter ℕ),(R i).eval hi≤1/128) :
    ∀ᶠ i in (v:Filter ℕ),5/16≤(trim gap (R i)).eval blend := by
  have ht := hs.eventually (lt_mem_nhds (by norm_num : (5/2:ℝ)-1/128<5/2))
  filter_upwards [hp,hsmall,hlow,hh,ht] with i hpos hsm hl hhi hsig
  have h := splitRow hpos hn hc
  linarith only [h,hsm,hl,hhi,show (5/2:ℝ)-1/128 < (R i).eval blend from hsig]


#print axioms retain_event_revised
end EHReflect.Resolution.K497
