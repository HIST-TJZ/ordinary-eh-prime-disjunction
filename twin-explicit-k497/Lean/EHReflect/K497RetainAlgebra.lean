import EHReflect.K497WideReference
import EHReflect.RadiusFlex45A9Q34Gate

noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open Weighted Separate Radius
open scoped ContDiff

def small : Pair→ℝ := {w | Limit.inner w<gap}.indicator fun w=>|blend w|
def lowFee : Pair→ℝ :=
  (1/2:ℝ) • ((4303:ℝ) • chargeCut gap 168 (2^36) last broad +
    (4303:ℝ)⁻¹ • partner gap 168 first last reflect +
    (1925:ℝ) • chargeCut gap 168 (2^36) first reflect +
    (1925:ℝ)⁻¹ • partner gap 168 last first broad)

theorem youngRadius {M t : ℝ} (hm : 0<M) (ht : 0<t) (x y : ℝ) :
    |x*y|≤(M*(x^2*(1/t))+M⁻¹*(t*y^2))/2 := by
  let P := M/t
  have hp : 0<P := div_pos hm ht
  have he : |x*y|≤(P*x^2+P⁻¹*y^2)/2 := by
    rw [abs_mul]
    apply le_of_mul_le_mul_left _ hp
    have h := sq_nonneg (P*|x|-|y|)
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at h
    have h' : P*((P*x^2+P⁻¹*y^2)/2)=(P^2*x^2+y^2)/2 := by
      field_simp [hp.ne'];ring
    rw [h']
    nlinarith only [h]
  exact he.trans_eq (by unfold P;rw [inv_div];ring)
theorem armYoung {x y : Pair→Parts} {w : Pair} {M : ℝ}
    (ha : Facing x y) (hm : 0<M) (he : w∈discarded gap 168 x) (hl : (y w).length≤168)
    (F G : ℝ→ℝ) :
    |Q F (x w)*Q G (y w)|≤
      (M*chargeCut gap 168 (2^36) x F w+M⁻¹*partner gap 168 y x G w)/2 := by
  have hs : w∈{z|gap≤Limit.inner z ∧ (y z).length≤168} := ⟨he.1,hl⟩
  have hu := he.1.trans (ha w).2.1
  rw [chargeCut,cut,indicator_of_mem he,radius_exact gap_down hu,partner,indicator_of_mem hs]
  exact youngRadius hm (gap_pos.trans_le hu) _ _

theorem lowFee_nn (w : Pair) : 0≤lowFee w := by
  have h1 := mul_nonneg (cutNN gap 168 last broad w) (rad_nn (D:=2^36) (last w))
  have h2 := partner_nn forwardFacing gap_pos 168 reflect w
  have h3 := mul_nonneg (cutNN gap 168 first reflect w) (rad_nn (D:=2^36) (first w))
  have h4 := partner_nn reverseFacing gap_pos 168 broad w
  simp only [lowFee,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  change 0≤(1/2:ℝ)*(4303*(cut gap 168 last broad w*radius (2^36) (last w))+
    (4303:ℝ)⁻¹*partner gap 168 first last reflect w+
    1925*(cut gap 168 first reflect w*radius (2^36) (first w))+
    (1925:ℝ)⁻¹*partner gap 168 last first broad w)
  positivity

theorem low_cover {w : Pair} (hw : gap≤Limit.inner w) (ho : ¬Retain gap w)
    (h1 : (first w).length≤168) (h2 : (last w).length≤168) :
    |blend w|≤lowFee w := by
  have hb := mul_nonneg (cutNN gap 168 last broad w) (rad_nn (D:=2^36) (last w))
  have hr := mul_nonneg (cutNN gap 168 first reflect w) (rad_nn (D:=2^36) (first w))
  have hp1 := partner_nn forwardFacing gap_pos 168 reflect w
  have hp2 := partner_nn reverseFacing gap_pos 168 broad w
  rcases Nat.even_or_odd (first w).length with he|he
  · have h := armYoung forwardFacing (M:=1925) (by norm_num) ⟨hw,he,h1⟩ h2 reflect broad
    rw [← blend] at h
    refine h.trans ?_
    simp only [lowFee,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    unfold chargeCut at *
    norm_num at *
    linarith only [hb,hp1]
  rcases Nat.even_or_odd (last w).length with hf|hf
  · have h := armYoung reverseFacing (M:=4303) (by norm_num) ⟨hw,hf,h2⟩ h1 broad reflect
    rw [mul_comm,← blend] at h
    refine h.trans ?_
    simp only [lowFee,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    unfold chargeCut at *
    norm_num at *
    linarith only [hr,hp2]
  exact (ho ⟨hw,he,hf⟩).elim

theorem splitPoint {hi : Pair→ℝ} (hn : ∀ w,0≤hi w)
    (hh : ∀ w, gap≤Limit.inner w → (168<(first w).length ∨ 168<(last w).length) → |blend w|≤hi w)
    (w : Pair) :
    blend w - {x|Retain gap x}.indicator blend w ≤ small w+lowFee w+hi w := by
  have hl := lowFee_nn w
  have hg := hn w
  by_cases hw : gap≤Limit.inner w
  · have hx : small w=0 := indicator_of_not_mem (show w∉{x|Limit.inner x<gap} from not_lt.mpr hw) _
    rw [hx,zero_add]
    by_cases ho : Retain gap w
    · rw [indicator_of_mem (show w∈{x|Retain gap x} from ho),sub_self]
      exact add_nonneg hl hg
    rw [indicator_of_not_mem (show w∉{x|Retain gap x} from ho),sub_zero]
    apply (le_abs_self _).trans
    by_cases ht : (first w).length≤168 ∧ (last w).length≤168
    · exact (low_cover hw ho ht.1 ht.2).trans (le_add_of_nonneg_right hg)
    exact (hh w hw (by omega)).trans (le_add_of_nonneg_left hl)
  · have hx : small w=|blend w| := indicator_of_mem (show w∈{x|Limit.inner x<gap} from lt_of_not_ge hw) _
    rw [hx,indicator_of_not_mem (show w∉{x|Retain gap x} from fun h=>hw h.1),sub_zero]
    exact (le_abs_self _).trans ((le_add_of_nonneg_right hl).trans (le_add_of_nonneg_right hg))

theorem splitRow {β : Type*} {R : Row β Pair} (hp : R.Pos)
    {hi : Pair→ℝ} (hn : ∀ w,0≤hi w)
    (hh : ∀ w, gap≤Limit.inner w → (168<(first w).length ∨ 168<(last w).length) → |blend w|≤hi w) :
    R.eval blend-(trim gap R).eval blend≤R.eval small+R.eval lowFee+R.eval hi := by
  rw [trim_eval,← eval_sub,← Row.add,← Row.add]
  exact Row.mono hp fun _ _=>splitPoint hn hh _

theorem low_numeric {β : Type*} {R : Row β Pair}
    (hb : R.eval (chargeCut gap 168 (2^36) last broad)≤(116280870:ℝ)/10^12)
    (hr : R.eval (chargeCut gap 168 (2^36) first reflect)≤(460402824:ℝ)/10^12)
    (hpb : R.eval (partner gap 168 last first broad)≤1707.375)
    (hpr : R.eval (partner gap 168 first last reflect)≤2153.625) :
    R.eval lowFee≤(138704:ℝ)/100000 := by
  rw [lowFee,Row.smul,Row.add,Row.add,Row.add,Row.smul,Row.smul,Row.smul,Row.smul]
  norm_num at *
  linarith only [hb,hr,hpb,hpr]

theorem retain_event {β : Type*} {v : Ultrafilter ℕ} {R : ℕ→Row β Pair}
    (hp : ∀ᶠ i in (v:Filter ℕ),(R i).Pos)
    (hs : Tendsto (fun i=>(R i).eval blend) v (𝓝 (5/2)))
    (hsmall : ∀ᶠ i in (v:Filter ℕ),(R i).eval small≤(601:ℝ)/1000+1/16)
    (hlow : ∀ᶠ i in (v:Filter ℕ),(R i).eval lowFee≤(138704:ℝ)/100000)
    {hi : Pair→ℝ} (hn : ∀ w,0≤hi w)
    (hc : ∀ w, gap≤Limit.inner w → (168<(first w).length ∨ 168<(last w).length) → |blend w|≤hi w)
    (hh : ∀ᶠ i in (v:Filter ℕ),(R i).eval hi≤1/128) :
    ∀ᶠ i in (v:Filter ℕ),5/16≤(trim gap (R i)).eval blend := by
  have ht := hs.eventually (lt_mem_nhds (by norm_num : (5/2:ℝ)-1/128<5/2))
  filter_upwards [hp,hsmall,hlow,hh,ht] with i hpos hsm hl hhi hsig
  have h := splitRow hpos hn hc
  linarith only [h,hsm,hl,hhi,show (5/2:ℝ)-1/128 < (R i).eval blend from hsig]

#print axioms low_cover
#print axioms retain_event
end EHReflect.Resolution.K497
