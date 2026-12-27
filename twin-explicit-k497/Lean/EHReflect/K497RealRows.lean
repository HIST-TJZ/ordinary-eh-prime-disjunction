import EHReflect.K497Schedule
noncomputable section
namespace EHReflect.Resolution.K497Integration
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
variable {v : Ultrafilter ℕ} {S : ℕ → ℕ}
/-- Exact physical width data; no required order between b and d. -/
structure FrontAt (v : Ultrafilter ℕ) (S : ℕ → ℕ) (s : Bool)
    (b A : ℝ) (a : Parts → ℝ) : Prop where
  family : Family v (samples (fun i => (board (S i)).front s) first last b b) (A/b) a
  done : Completion a (common v S b) b 0 A
  missing : a [1]=0

theorem frontAt (hS : Tendsto S v atTop) (bad : ∀ i, Bad (S i)) (s : Bool)
    {b A : ℝ} (hb : 0<b)
    (h : Fixed v (fun i => (board (S i)).front s) first last b 0 (common v S b) A) :
    ∃ a, FrontAt v S s b A a := by
  have hp := Board.front_basic (E:=fun i => board (S i)) hS s
  obtain ⟨a,hf,ha⟩ := fixed_density (show 0<b+0 by simpa using hb) h.main
    forwardFacing hp.pos hp.unit hp.ordered h.upper h.poly
  rw [add_zero] at hf
  exact ⟨a,hf,ha,hf.noFirst (Eventually.of_forall fun i => Board.absent (bad i) s)⟩

structure RearAt (v : Ultrafilter ℕ) (S : ℕ → ℕ) (s : Bool)
    (b d A : ℝ) (c : Parts → ℝ) : Prop where
  family : Family v (samples (fun i => (board (S i)).switched d) (choice s) (choice (!s))
    b (b+2*d)) (A/b) c
  done : Completion c (common v S b) b (2*d) A
  link : ∀ a, FrontAt v S s b A a → c [1]*switchWindow d = switchMoment a d

theorem rearAt (hS : Tendsto S v atTop) (s : Bool)
    {b d A : ℝ} (hb : 0<b) (hd : 0<d) (hd' : d≤1/12)
    (hsmall : 50*(b+2*d)*Four.rankFactor 0≤1)
    (hbsmall : 50*b*Four.rankFactor 1≤1)
    (h : Fixed v (fun i => (board (S i)).switched d) (choice s) (choice (!s))
      b (2*d) (common v S b) A) :
    ∃ c, RearAt v S s b d A c := by
  have hp := Board.switch_basic (E:=fun i => board (S i)) hS s hd hd'
  have hj : 0<b+2*d := by positivity
  obtain ⟨c,hf,hc⟩ := fixed_density hj h.main (choice_facing s) hp.pos hp.unit
    hp.ordered h.upper h.poly
  refine ⟨c,hf,hc,?_⟩
  intro a ha
  have hy := Board.front_basic (E:=fun i => board (S i)) hS s
  exact ha.family.link hf hy.unit hp.unit hy.pos hb hbsmall hd hd' hj hsmall
    (Eventually.of_forall fun i => (board (S i)).exact_link s b hd hd')

#print axioms frontAt
#print axioms rearAt
end EHReflect.Resolution.K497Integration
