import EHReflect.K91FaceRow
noncomputable section
namespace EHReflect.Resolution.K91Hybrid
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
theorem face_eventual91 {a : Parts→ℝ} {F : ℝ→ℝ} {b C d t ε : ℝ}
    (h : Realizes u (fun i=>coarseColumn91 (R i) F b) 2 a) (ha : AllTests a)
    (hC : 0≤C) (hbound : ∀ᵐ l ∂simplex 2 1,a l≤C)
    (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos) (hunit : unitRows u R first)
    (hd : 0<d) (hu : 2*d<1) (ht : 0≤t)
    (hsmall : t<d*(1-2*d)^2/18) (hε : 0<ε) :
    ∀ᶠ i in (u:Filter ι),(R i).eval ((orientedFace d t).indicator (coarsePayload F b))≤
      3*C*t/(1-2*d)+ε := by
  let s : ℝ := 1-2*d
  have hs : 0<s := sub_pos.mpr hu
  let e : ℝ := min (s/2) (ε*s^2/(12*(C*t+1)))
  have hCt : 0≤C*t := mul_nonneg hC ht
  have hpos : 0<C*t+1 := by linarith
  have he : 0<e := lt_min (by positivity) (by positivity)
  have he2 : e≤s/2 := min_le_left _ _
  have hesp : e≤ε*s^2/(12*(C*t+1)) := min_le_right _ _
  have hse : 0<s-e := sub_pos.mpr (he2.trans_lt (half_lt_self hs))
  have hse2 : s/2≤s-e := by
    calc
      s/2=s-s/2 := by ring
      _≤s-e := sub_le_sub_left he2 s
  have hhsmall : t<d*(2/9)*(s-e)^2 := by
    have hm := pow_le_pow_left₀ (by positivity : 0≤s/2) hse2 2
    have hm' := mul_le_mul_of_nonneg_left hm (by positivity : 0≤d*(2/9))
    calc
      t < d*s^2/18 := hsmall
      _ = d*(2/9)*(s/2)^2 := by ring
      _ ≤ d*(2/9)*(s-e)^2 := hm'
  let r : ℝ :=3*t/(2*d*(s-e))
  have hr : 0≤r := by unfold r;positivity
  have hfee : 2*C*d*r≤3*C*t/s+ε/2 := by
    have hidentity : 2*C*d*r-3*C*t/s=3*C*t*e/(s*(s-e)) := by
      unfold r
      field_simp [hd.ne',hs.ne',hse.ne']
      <;> ring
    have h1 : 3*C*t*e/(s*(s-e))≤6*C*t*e/s^2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have h := mul_le_mul_of_nonneg_left hse2 (show 0≤6*C*t*e*s by positivity)
      calc
        3*C*t*e*s^2 = (6*C*t*e*s)*(s/2) := by ring
        _ ≤ (6*C*t*e*s)*(s-e) := h
        _ = 6*C*t*e*(s*(s-e)) := by ring
    have h2 : 6*C*t*e/s^2≤ε/2 := by
      have hh := mul_le_mul_of_nonneg_left hesp (show 0≤6*C*t by positivity)
      have hcap : 6*C*t*e≤(ε/2)*s^2 := by
        calc
          6*C*t*e≤6*C*t*(ε*s^2/(12*(C*t+1))) := hh
          _ = (C*t/(C*t+1))*((ε/2)*s^2) := by field_simp [hpos.ne'];ring
          _ ≤ (ε/2)*s^2 := mul_le_of_le_one_left (by positivity)
            ((div_le_one hpos).mpr (by linarith))
      exact (div_le_iff₀ (by positivity)).mpr hcap
    linarith only [hidentity,h1,h2]
  have h' := face_eventual_fixed91 (ε:=ε/2) h ha hC hbound hp hunit hd hu.le ht he hr hse hhsmall
    (show 3*t/(2*d*(1-2*d-e))≤r from le_rfl) (half_pos hε)
  filter_upwards [h'] with i hi
  exact hi.trans (by linarith only [hfee])

theorem oriented_tiny_le91 {β : Type*} {R : Row β Pair} (hR : R.Pos)
    (F : ℝ→ℝ) (b d t tau : ℝ) :
    R.eval ((orientedTiny d t tau).indicator (coarsePayload F b))≤
      R.eval ((tinySlab d t tau).indicator (coarsePayload F b)) := by
  apply Row.mono hR
  intro j hj
  let w := R.point j
  by_cases hw : w∈orientedTiny d t tau
  · have hb : firstVal (first w)∈Ioc d (2*d) := hw.1.2
    have hv : firstVal (first w)∈first w := by
      obtain ⟨x,y,z,hl⟩ := List.length_eq_three.mp hw.1.1
      simp [firstVal,hl]
    have hbig : w∈tinySlab d t tau :=
      ⟨⟨hw.1.1,firstVal (first w),hv,hb.1.le,hb.2⟩,hw.2.1,hw.2.2⟩
    rw [indicator_of_mem hw,indicator_of_mem hbig]
  · rw [indicator_of_not_mem hw]
    exact indicator_nonneg (fun w _=>coarsePayload_nn F b w) _
#print axioms face_eventual91
#print axioms oriented_tiny_le91
end EHReflect.Resolution.K91Hybrid
