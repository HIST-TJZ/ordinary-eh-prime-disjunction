import EHReflect.QuantChoices

/-! A closed resolution formula in terms of fixed regularity constants.
In particular no search over row systems or arithmetic tables remains. -/
noncomputable section
namespace EHReflect.Resolution
open Path Limit Four

def secondIndex (r : Rates) (M : ℝ) := payIndex (200*r.A) M 1
def firstIndex (r : Rates) (M H : ℝ) := payIndex (200*r.A) M H
def tailIndex (r : Rates) (j k : ℕ) := binary (64*r.pairCost j k)
def roughness (r : Rates) (j k : ℕ) := gap j k (tailIndex r j k)

def needed (r : Rates) (ρ : ℝ) :=
  let m := primary r.A ρ
  let X := allocation ρ m
  precision m (fine r m X)

def formula (r : Rates) (M H : ℝ) :=
  needed r (roughness r (firstIndex r M H) (secondIndex r M))

theorem formula_refutes (r : Rates) {M H : ℝ} (hM : GainCost M)
    (hH : FourthTest (Q (approximant (secondIndex r M))) H)
    (β : Type*) (u : Ultrafilter ℕ) :
    Refutes β u r (formula r M H) := by
  let k := secondIndex r M
  let j := firstIndex r M H
  let J := tailIndex r j k
  let ρ := gap j k J
  let m := primary r.A ρ
  let X := allocation ρ m
  let p := fine r m X
  let t := faceCut r m X
  let τ := factorCut r m (deeper r m X)
  have hr : RanksBudget r ρ m p t τ :=
    explicit_ranks r (gap_range j k J).1 (gap_range j k J).2
  obtain ⟨hn,h₁,h₂⟩ := precision_bound hr.m_ge hr.p_ge
  have h : Certificate r (precision m p) M H j k J m p t τ :=
    ⟨hr,hn,h₁,h₂,hM,hH,payIndex_bound _ _ _,payIndex_bound _ _ _,tailIndex_bound _⟩
  exact h.refutes β u

#print axioms formula_refutes
end EHReflect.Resolution
