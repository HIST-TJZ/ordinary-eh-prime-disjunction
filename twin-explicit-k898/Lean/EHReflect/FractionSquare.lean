import EHReflect.FractionFinite
import EHReflect.FractionStable

/-! Tilted square theorem for a continuously differentiable profile. First fix the positive cutoff and rank, then remove the approximation error. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

theorem remove {a b C M : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ b + C*loss M ε) :
    a ≤ b := by
  have hc : Continuous (fun x : ℝ => b+C*loss M x) := by
    unfold loss
    fun_prop
  have ht : Tendsto (fun x : ℝ => b+C*loss M x) (𝓝[>] (0:ℝ)) (𝓝 (b+C*loss M 0)) :=
    hc.continuousAt.continuousWithinAt
  have hv := ge_of_tendsto ht (eventually_mem_nhdsWithin.mono (fun x hx => h x hx))
  simpa only [loss,zero_mul,mul_zero,add_zero] using hv

theorem square {u s M : ℝ} {F g : ℝ → ℝ} (hu : 0 < u) (hs : 0 < s) (hu' : s ≤ 1)
    (hF : ProfileTest F) (hd : ∀ x, HasDerivAt F (g x) x) (hg : Continuous g)
    (hM : 0 ≤ M) (hb : ∀ x ∈ Icc 0 s, |g x| ≤ M) (m : ℕ) :
    total m u s F ≤ form s g g := by
  apply remove (M:=M) (C:=1+5^m)
  intro ε hε
  obtain ⟨n,p,hp,he⟩ := approximate hg hε s
  have h : Close s M ε p g := ⟨hM,hε.le,hb,he⟩
  have h₁ := finite hu hs hu' hF hd hg hp h m
  have h₂ := h.stable hs hu' hp.cont hg
  linarith only [h₁,h₂]

#print axioms remove
#print axioms square
end EHReflect.Fractional
