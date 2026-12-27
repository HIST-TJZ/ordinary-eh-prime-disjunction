import EHReflect.RankUpper

/-! A sum of square weights, optionally marking one prime in its
own column. The opposite column remains a separate lane. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit

structure Batch where
  K : Finset ℕ
  pay : ℕ → ℝ
  slot : ℕ → Lane

namespace Batch

def amount (J : Batch) (X : ℕ) :=
  ∑ p ∈ J.K, (1/(p:ℝ))*J.pay p * Test.norm X (J.slot p)

def read (J : Batch) (L : ℝ) (T : ℕ) :=
  ∑ p ∈ J.K, if p ∣ T then J.pay p * (J.slot p).actual L (T/p) else 0

structure Ready (J : Batch) (X : ℕ) (M w E : ℝ) : Prop where
  pts : J.K ⊆ insert 1 (primes X)
  nn : 0 ≤ M
  local_ctrl : ∀ p ∈ J.K, ∃ B a, (J.slot p).Controls B a ∧
    |J.pay p| * B ≤ M ∧ coord X p+a ≤ w
  lower : 0 ≤ J.amount X
  upper : J.amount X ≤ E

def simple (b : ℝ) : Batch where
  K := {1}
  pay := fun _ => 1
  slot := fun _ => shield b

theorem simple_read (b L : ℝ) (Y : ℕ) :
    (simple b).read L Y = (shield b).actual L Y := by simp [simple,read]

theorem simple_ready {X : ℕ} {C b : ℝ} (hC : ShieldBound C) (hw : Window X (pre X))
    (hb : Sized X b) : (simple b).Ready X 1 (2*b) (C/b) := by
  have he : (simple b).amount X = Test.norm X (shield b) := by simp [simple,amount]
  refine ⟨singleton_subset_iff.mpr (mem_insert_self _ _),zero_le_one,?_,
    (hC.bound hw hb).1.trans he.ge,he.le.trans (hC.bound hw hb).2⟩
  intro p hp
  have hp' : p = 1 := mem_singleton.mp hp
  subst p
  exact ⟨1,2*b,shield_ctrl hb.pos,by simp [simple],by simp [coord]⟩

variable {J : Batch} {X : ℕ} {M w E : ℝ}

theorem Ready.widen (h : J.Ready X M w E) {w' E' : ℝ} (hw : w ≤ w') (he : E ≤ E') :
    J.Ready X M w' E' := by
  refine ⟨h.pts,h.nn,?_,h.lower,h.upper.trans he⟩
  intro p hp
  obtain ⟨A,a,ha,hb,hc⟩ := h.local_ctrl p hp
  exact ⟨A,a,ha,hb,hc.trans hw⟩

#print axioms simple_ready
end Batch
end EHReflect.Arithmetic
