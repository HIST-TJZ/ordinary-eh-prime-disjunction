import EHReflect.QuarticMargin91
noncomputable section
namespace EHReflect.Arithmetic.Quartic91
open Short Limit Filter Topology MeasureTheory Moments Finset
open DirectMark224

theorem margin {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ} {b : ℝ}
    (he : EHAt (stride224 b)) (hb : 0<b) (hb' : b≤1/4) (s : Bool) (k : ℕ) {g : Parts→ℝ}
    (hc : Continuous g) (hn : ∀ t,0≤g t) (hs : ∀ t,firstVal t≤(92/10)*b → g t=0)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i))
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u : Filter ι),
      |(Mode.direct s).charge (S i) k (truePay (S i) b g)-dual k (mainPower 4 (common224 u S b)) g|≤
        1510*(3*b)^3/b*(∫ t,g t ∂simplex k 1)+eps := by
  let o := Mode.direct s
  let h := 3*b
  have hh : 0<h := by unfold h;positivity
  have ho : o.Allowed := trivial
  have hL : 0<L := by norm_num [L,c,a,ell]
  have hLh : L*h≤1 := by unfold L c a ell h;linarith
  have hspan : 2*b+o.loss+b≤h := by simp [o,Mode.loss,h];linarith
  obtain ⟨e,B,he0,he',hclip,hsm,hcost,hends,hsupp,hE1,hE2⟩ := physical_exists hh hLh
  have hgs : ∀ t,firstVal t≤L*h → g t=0 := by
    intro t ht
    apply hs
    apply ht.trans
    unfold L c a ell h;linarith
  obtain ⟨D,p⟩ := WidePower224.domain_exists hL ho hb (by linarith) hb hh hspan k hc hn hgs
  have hroom : ∀ x : Parts,x.length=k → inBox x → (g∘topUp) x≠0 →
      x.sum+(w h+2*(L*h))+2*b≤1-o.loss-b := by
    intro x _ _ hx
    have hgt := lt_of_not_ge (mt (hs (topUp x)) hx)
    rw [top_first] at hgt
    unfold w L c a ell h o Mode.loss
    linarith
  have hclamp : ∀ x,(g∘topUp) x≠0 → 2*h<1-x.sum := by
    intro x hx
    have hgt := lt_of_not_ge (mt (hs (topUp x)) hx)
    rw [top_first] at hgt
    unfold h;linarith
  let P := ∫ t,g t ∂simplex k 1
  have hPn : 0≤P := integral_nonneg hn
  let C := dual k (mainPower 4 (common224 u S b)) g
  have hP := (top_limit_at_level he k hc p.face).comp hS
  let T := 1510/h/b*P+eps/(3*h^4)
  have hT : rate (w h) lam0 (lam1 h) (246/h) (97300000/h^3)*((27/20)/b*P)<T := by
    have h₁ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (rate_bound hh).le hb.le) hPn
    have h₂ : 0<eps/(3*h^4) := by positivity
    unfold T
    linarith only [h₁,h₂,show rate (w h) lam0 (lam1 h) (246/h) (97300000/h^3)*(27/20/b*P)=
        (27/20*rate (w h) lam0 (lam1 h) (246/h) (97300000/h^3))/b*P by ring]
  have hmove := moving_limit_upper he ho hb hsm hcost hends hsupp hE1 hE2
    (mul_pos hL hh) (wpos hh) (by unfold w L c a ell;linarith)
    (by unfold w h;linarith) hb (by linarith) lam0pos (lam1pos hh) p.bounded hroom hS hX hP hT
  have hsig := p.signed_limit_at_level hclip actual_profile he hS hX 4
  change Tendsto (fun i=>(WidePower224.test (clip e) Resolution.Even224.profile 4 h b g).observed o (S i) k {1}) u (𝓝 C) at hsig
  have hgap := (log_gap_zero.comp hS).eventually (gt_mem_nhds hh)
  have hdrift : Tendsto (fun i=>drift4 h (S i)*|C|) u (𝓝 0) := by
    have ht := (((log_gap_zero.comp hS).div_const h).const_mul 14).mul_const |C|
    simpa only [zero_div,mul_zero,zero_mul] using ht
  have hsig' := (hsig.sub_const C).abs
  rw [sub_self,abs_zero] at hsig'
  filter_upwards [hmove,hS.eventually window_eventual,hgap,
    hsig'.eventually (gt_mem_nhds (show 0<eps/3 by positivity)),
    hdrift.eventually (gt_mem_nhds (show 0<eps/3 by positivity))]
    with i hm hw hg hsig' hd
  have hcl := clamp_row (k:=k) (b:=b) ho hh hn hclamp hw.log_pos hg.le
  have hdist := hcl.distance (show 0≤drift4 h (S i) by unfold drift4;positivity) C
  have herr := error_row (X:=S i) (k:=k) (b:=b) (g:=g) ho hh he0 he' hn
  have hM := mul_le_mul_of_nonneg_left hm (pow_nonneg hh.le 4)
  have hM' : h^4*T=1510*h^3/b*P+eps/3 := by
    unfold T
    field_simp [hh.ne',hb.ne']
    <;> ring
  rw [hM'] at hM
  have htri := abs_sub_le (o.charge (S i) k (idealPay (S i) b g))
    ((WidePower224.test (clip e) Resolution.Even224.profile 4 h b g).observed o (S i) k {1}) C
  change |o.charge (S i) k (truePay (S i) b g)-C|≤1510*h^3/b*P+eps
  linarith only [hdist,htri,herr,hM,hsig',hd]

#print axioms margin
end EHReflect.Arithmetic.Quartic91
