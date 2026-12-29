import EHReflect.K91BatchEvent
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology
namespace Batch

theorem single_ready_pair91 {J K : Batch} {X : ℕ} {M N W V E F δ : ℝ} {o : Mode}
    (hr : Stage224 o X δ) (hJ : J.Ready X M W E) (hK : K.Ready X N V F)
    (h1 : J.K={1}) (hp : 0≤J.pay 1) (hnorm : 0≤Test.norm X (J.slot 1))
    (hroom : W+V≤1-o.loss-δ) :
    o.count (board X) (fun Y Z=>J.read (Real.log X) Y*K.read (Real.log X) Z)≤
      o.ratio X*(E*F)+M*N*Test.totalError224 δ 0 X := by
  have hm : (1:ℕ)∈J.K := by rw [h1];simp
  obtain ⟨A,a,hA,hAprice,hAroom⟩ := hJ.local_ctrl 1 hm
  have ha : a≤W := by simpa [coord,part] using hAroom
  have hM : J.pay 1*A≤M := by simpa only [abs_of_nonneg hp] using hAprice
  have hE : J.pay 1*Test.norm X (J.slot 1)≤E := by simpa [amount,h1] using hJ.upper
  have h := both_single91 hr hK hp hA hnorm hE (by linarith only [ha,hroom])
  have hf : ∀ Y,J.read (Real.log X) Y=J.pay 1*(J.slot 1).actual (Real.log X) Y := by
    intro Y;simp [read,h1]
  simp_rw [hf]
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hM hK.nn) (Test.totalError224_nn _ _ _)) _)

variable {ι : Type*} {u : Filter ι} {S : ι→ℕ} {o : Mode}
theorem batch_pair_event91 {J K : ℕ→Batch} {M N W V E F δ eps : ℝ}
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hd : 0<δ)
    (hS : Tendsto S u atTop) (hgood : ∀ᶠ i in u,GoodBase (S i))
    (hJ : ∀ᶠ X in atTop,(J X).Ready X M W E)
    (hK : ∀ᶠ X in atTop,(K X).Ready X N V F)
    (hm : ∀ᶠ X in atTop,(J X).K⊆primes X ∨ ((J X).K={1} ∧ 0≤(J X).pay 1 ∧ 0≤Test.norm X ((J X).slot 1)))
    (hroom : W+V≤1-o.loss-δ) (heps : 0<eps)
    (hMN : 0≤M*N) :
    ∀ᶠ i in u,o.count (board (S i)) (fun Y Z=>(J (S i)).read (Real.log (S i)) Y*
      (K (S i)).read (Real.log (S i)) Z)≤E*F+eps := by
  have hErr1 := (((Slow.constant (M*N)).mul Slow.log).times (Test.totalRapid224_at_level he 1)).to_zero.comp hS
  have hErr0 := ((Test.totalRapid224_at_level he 0).to_zero.comp hS).const_mul (M*N)
  rw [mul_zero] at hErr0
  have hmain := ((ho.ratio_limit_at_level he).comp hS).mul_const (E*F)
  rw [one_mul] at hmain
  have htotal := (hmain.add hErr0).add hErr1
  rw [add_zero,add_zero] at htotal
  filter_upwards [hS.eventually hJ,hS.eventually hK,hS.eventually hm,hgood,hS.eventually (ho.stage224 hd),
    htotal.eventually (gt_mem_nhds (lt_add_of_pos_right _ heps))] with i hi hj hm0 hg hs ht
  dsimp only [Function.comp_def] at ht
  have hz0 := mul_nonneg hMN (Test.totalError224_nn δ 0 (S i))
  have hz1 := mul_nonneg (mul_nonneg hMN (logOne_pos (S i)).le) (Test.totalError224_nn δ 1 (S i))
  rcases hm0 with h|⟨h1,hp,hn⟩
  · exact (both_marked91 (hs hg) hi hj h hroom).trans (by linarith only [ht.le,hz0])
  · exact (single_ready_pair91 (hs hg) hi hj h1 hp hn hroom).trans (by linarith only [ht.le,hz1])

#print axioms batch_pair_event91
end Batch
end EHReflect.Arithmetic
