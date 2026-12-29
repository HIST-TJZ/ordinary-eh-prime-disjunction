import EHReflect.K91UniformAbs
import EHReflect.K91PFMass
import EHReflect.MirrorTail
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology Four
open DirectMark224
open Resolution.Sharp (aux_guard224)

theorem roughPair_event91 {ι : Type*} {u : Filter ι} {S : ι→ℕ} {o : Mode}
    {δ rho eps : ℝ} (he : EHAt (stride224 δ)) (ho : o.Allowed) (hδ : 0<δ)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u,GoodBase (S i))
    (hr : 0<rho) (hr' : rho≤1) (hroom : 4*rho≤1-o.loss-δ) (heps : 0<eps) :
    ∀ᶠ i in u,o.count (board (S i)) (fun Y Z=>(auxLane rho).actual (Real.log (S i)) Y*
      (auxLane rho).actual (Real.log (S i)) Z)≤((101/100)/rho)^2+eps := by
  have H := Frozen91.roughPair_two_event91 (A:=rho) (R:=rho) he ho hδ hS hX hr hr' hr hr'
    (by linarith only [hroom]) heps
  simpa only [pow_two] using H

-- A uniform finite bound is enough to pay the near-unit displacement.
theorem uniform_abs_event91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ} {o : Mode}
    {r w v B D : ℝ} {G : ℝ→ℝ} (F : ℝ→ℝ→ℝ)
    (he : EHAt (stride r)) (he' : EHAt (stride224 r)) (ho : o.Allowed)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i))
    (hr : 0<r) (hr' : r<1)
    (hF : ∀ t,|t|≤r→ShortProfile B 1 w (F t)) (hG : ShortProfile D 1 v G)
    (hvn : 0≤v) (hroom1 : 2*w+3*r≤1-o.loss-r) (hroom2 : 2*v+3*r≤1-o.loss-r) :
    ∃ C : ℝ, ∀ᶠ i in (u:Filter ι),∀ t,|t|≤r→
      (o.row (board (S i))).eval (fun z=>|Q (F t) (o.a z)*Q G (o.c z)|)≤C := by
  let rho := r/4
  let N := ⌈1/rho⌉₊
  have hR : 0<rho := by dsimp [rho];positivity
  have hR' : rho≤1 := by dsimp [rho];linarith only [hr']
  have hN : 1≤rho*N := by
    rw [mul_comm]
    exact (div_le_iff₀ hR).mp (Nat.le_ceil (1/rho))
  let c := Resolution.explicitCosts
  let C := 8*(pairBudget B c.cap r+pairBudget D c.cap r)+
    ((2:ℝ)^(2*N)*B*D)*(((101/100)/rho)^2+1)
  refine ⟨C,?_⟩
  have hroom : 4*rho≤1-o.loss-r := by
    dsimp [rho]
    linarith only [hroom2,hvn,hr]
  filter_upwards [hX,hS.eventually (PairRoom.eventual_at_level he ho hr hr'),
    roughPair_event91 he' ho hr hS hX hR hR' hroom one_pos] with i hi hs hpair
  intro t ht
  have hf := hF t ht
  have hTail := (hs hi).total c.hcap hf hG hroom1 hroom2 0
  have hTail' : o.count (board (S i)) (pairTail (S i) rho (F t) G)≤8*(pairBudget B c.cap r+pairBudget D c.cap r) := by
    simpa [rho,bandTop,dy] using hTail
  have hBn := hf.small.nn
  have hDn := hG.small.nn
  rw [Mode.count_sym (o:=o) ho _ (fun x y=>|Q (F t) x*Q G y|)
    (fun _ _ _ _ h h'=>by dsimp; rw [Q_perm h,Q_perm h']),board_L]
  have hL := ho.count_mono (X:=S i) (fun Y Z hY hZ=>absPair_rough91 hY hZ hR hR' hN hf.small.bound hG.small.bound)
  refine hL.trans ?_
  rw [Mode.count_add,Mode.count_mul]
  exact add_le_add hTail' (mul_le_mul_of_nonneg_left hpair (by positivity))

#print axioms roughPair_event91
#print axioms uniform_abs_event91
end EHReflect.Arithmetic
