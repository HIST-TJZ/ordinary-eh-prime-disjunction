import EHReflect.ABudgetInterval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! A rational interval DAG. Each gate is checked as a finite rational
comparison; soundness reuses the real four-corner lemmas. -/
namespace EHReflect.Resolution.ABudget.Interval

structure Box where
  lo : ℚ
  hi : ℚ
deriving DecidableEq

def zeroBox : Box := ⟨0,0⟩
def Box.ok (b : Box) (x : ℝ) : Prop := Holds (b.lo:ℝ) (b.hi:ℝ) x

inductive Op where
  | input (i : ℕ)
  | const (r : ℚ)
  | add (i j : ℕ)
  | neg (i : ℕ)
  | mul (i j : ℕ)
  | inv (i : ℕ)
  | expNegScaled (i : ℕ)
deriving DecidableEq

structure Line where
  op : Op
  bound : Box
deriving DecidableEq

noncomputable def gateVal (input state : List ℝ) : Op → ℝ
  | .input i => input.getD i 0
  | .const r => (r:ℝ)
  | .add i j => state.getD i 0 + state.getD j 0
  | .neg i => -(state.getD i 0)
  | .mul i j => state.getD i 0 * state.getD j 0
  | .inv i => (state.getD i 0)⁻¹
  | .expNegScaled i => Real.exp (-(state.getD i 0)/128)

def enclosed (l h : ℚ) (b : Box) : Bool :=
  decide (b.lo ≤ l ∧ h ≤ b.hi)

open Finset in
def taylor (z : ℚ) : ℚ := ∑ m ∈ range 13, (-z)^m/m.factorial

def remainder (z : ℚ) : ℚ := z^13*14/((13:ℕ).factorial*13)

theorem expPoint (z : ℚ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Holds ((taylor z - remainder z:ℚ):ℝ) ((taylor z+remainder z:ℚ):ℝ) (Real.exp (-(z:ℝ))) := by
  have hh := expTaylor13 (z:=(z:ℝ)) (by exact_mod_cast hz0) (by exact_mod_cast hz1)
  have he := abs_le.mp hh
  unfold Holds taylor remainder
  push_cast
  exact ⟨by linarith only [he.1],by linarith only [he.2]⟩

def gateCheck (input state : List Box) (line : Line) : Bool :=
  let b := line.bound
  let get := fun i => state.getD i zeroBox
  match line.op with
  | .input i => enclosed (input.getD i zeroBox).lo (input.getD i zeroBox).hi b
  | .const r => enclosed r r b
  | .add i j => enclosed ((get i).lo+(get j).lo) ((get i).hi+(get j).hi) b
  | .neg i => enclosed (-(get i).hi) (-(get i).lo) b
  | .mul i j =>
    let x := get i; let y := get j
    decide (b.lo ≤ x.lo*y.lo ∧ b.lo ≤ x.lo*y.hi ∧
      b.lo ≤ x.hi*y.lo ∧ b.lo ≤ x.hi*y.hi ∧
      x.lo*y.lo ≤ b.hi ∧ x.lo*y.hi ≤ b.hi ∧
      x.hi*y.lo ≤ b.hi ∧ x.hi*y.hi ≤ b.hi)
  | .inv i =>
    let x := get i
    decide (0 < x.lo ∧ b.lo*x.hi ≤ 1 ∧ 1 ≤ b.hi*x.lo)
  | .expNegScaled i =>
    let x := get i
    decide (0 ≤ x.lo ∧ x.lo ≤ x.hi ∧ x.hi ≤ 128 ∧
      b.lo ≤ taylor (x.hi/128)-remainder (x.hi/128) ∧
      taylor (x.lo/128)+remainder (x.lo/128) ≤ b.hi)

theorem getD_ok {bs : List Box} {xs : List ℝ} (h : List.Forall₂ Box.ok bs xs) (i : ℕ) :
    (bs.getD i zeroBox).ok (xs.getD i 0) := by
  induction h generalizing i with
  | nil => simp [List.getD,zeroBox,Box.ok,Holds]
  | cons hb _ ih =>
    cases i with
    | zero => exact hb
    | succ i => exact ih i

theorem enlarged {l u : ℚ} {b : Box} {x : ℝ} (hx : Holds (l:ℝ) (u:ℝ) x)
    (hc : enclosed l u b = true) : b.ok x := by
  have hh : b.lo ≤ l ∧ u ≤ b.hi := of_decide_eq_true hc
  exact ⟨(by exact_mod_cast hh.1 : (b.lo:ℝ) ≤ l).trans hx.1,
    hx.2.trans (by exact_mod_cast hh.2 : (u:ℝ) ≤ b.hi)⟩

theorem gateSound {ib sb : List Box} {iv sv : List ℝ}
    (hi : List.Forall₂ Box.ok ib iv) (hs : List.Forall₂ Box.ok sb sv)
    {g : Line} (hc : gateCheck ib sb g = true) : g.bound.ok (gateVal iv sv g.op) := by
  rcases g with ⟨g,b⟩
  cases g with
  | input i => exact enlarged (getD_ok hi i) hc
  | const r => exact enlarged ⟨le_rfl,le_rfl⟩ hc
  | add i j =>
    let u := sb.getD i zeroBox
    let v := sb.getD j zeroBox
    have h0 := getD_ok hs i
    have h1 := getD_ok hs j
    have hx : b.lo ≤ u.lo+v.lo ∧ u.hi+v.hi ≤ b.hi := of_decide_eq_true hc
    exact add h0 h1 (by push_cast at *; exact_mod_cast hx.1) (by push_cast at *; exact_mod_cast hx.2)
  | neg i =>
    let u := sb.getD i zeroBox
    have h0 := getD_ok hs i
    have hx : b.lo ≤ -u.hi ∧ -u.lo ≤ b.hi := of_decide_eq_true hc
    exact neg h0 (by exact_mod_cast hx.1) (by exact_mod_cast hx.2)
  | mul i j =>
    let u := sb.getD i zeroBox
    let v := sb.getD j zeroBox
    have h0 := getD_ok hs i
    have h1 := getD_ok hs j
    have hx : b.lo ≤ u.lo*v.lo ∧ b.lo ≤ u.lo*v.hi ∧
      b.lo ≤ u.hi*v.lo ∧ b.lo ≤ u.hi*v.hi ∧
      u.lo*v.lo ≤ b.hi ∧ u.lo*v.hi ≤ b.hi ∧
      u.hi*v.lo ≤ b.hi ∧ u.hi*v.hi ≤ b.hi := of_decide_eq_true hc
    rcases hx with ⟨h2,h3,h4,h5,h6,h7,h8,h9⟩
    exact mul h0 h1 (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4)
      (by exact_mod_cast h5) (by exact_mod_cast h6) (by exact_mod_cast h7)
      (by exact_mod_cast h8) (by exact_mod_cast h9)
  | inv i =>
    let u := sb.getD i zeroBox
    have h0 := getD_ok hs i
    have hx : 0 < u.lo ∧ b.lo*u.hi ≤ 1 ∧ 1 ≤ b.hi*u.lo := of_decide_eq_true hc
    exact inv h0 (by exact_mod_cast hx.1) (by exact_mod_cast hx.2.1) (by exact_mod_cast hx.2.2)
  | expNegScaled i =>
    let u := sb.getD i zeroBox
    have h0 := getD_ok hs i
    have hx : 0 ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ 128 ∧
      b.lo ≤ taylor (u.hi/128)-remainder (u.hi/128) ∧
      taylor (u.lo/128)+remainder (u.lo/128) ≤ b.hi := of_decide_eq_true hc
    have hl := expPoint (u.hi/128) (by linarith only [hx.1,hx.2.1])
      (by linarith only [hx.2.2.1])
    have hu := expPoint (u.lo/128) (by linarith only [hx.1])
      (by linarith only [hx.2.1,hx.2.2.1])
    change Holds (b.lo:ℝ) (b.hi:ℝ) (Real.exp (-(sv.getD i 0)/128))
    push_cast at hl hu
    have hlow : (b.lo:ℝ) ≤ (taylor (u.hi/128):ℝ)-(remainder (u.hi/128):ℝ) := by
      exact_mod_cast hx.2.2.2.1
    have hhigh : (taylor (u.lo/128):ℝ)+(remainder (u.lo/128):ℝ) ≤ (b.hi:ℝ) := by
      exact_mod_cast hx.2.2.2.2
    constructor
    · exact hlow.trans (hl.1.trans (Real.exp_le_exp.mpr (by
          have hh := h0.2
          linarith)))
    · exact (Real.exp_le_exp.mpr (by
          have hh := h0.1
          linarith)).trans (hu.2.trans hhigh)

def checks (input : List Box) : List Line → List Box → Bool
  | [], _ => true
  | g::gs, state => gateCheck input state g && checks input gs (g.bound::state)

noncomputable def execute (input : List ℝ) : List Line → List ℝ → List ℝ
  | [], state => state
  | g::gs, state => execute input gs (gateVal input state g.op :: state)

def results : List Line → List Box → List Box
  | [], state => state
  | g::gs, state => results gs (g.bound::state)

theorem sound {ib : List Box} {iv : List ℝ} (hi : List.Forall₂ Box.ok ib iv)
    (prog : List Line) {sb : List Box} {sv : List ℝ} (hs : List.Forall₂ Box.ok sb sv)
    (hc : checks ib prog sb = true) :
    List.Forall₂ Box.ok (results prog sb) (execute iv prog sv) := by
  induction prog generalizing sb sv with
  | nil => exact hs
  | cons g gs ih =>
    have hh : gateCheck ib sb g = true ∧ checks ib gs (g.bound::sb) = true := by simpa only [checks,Bool.and_eq_true] using hc
    exact ih (List.Forall₂.cons (gateSound hi hs hh.1) hs) hh.2

/-- The interval endpoints do not enter the value semantics. -/
noncomputable def executeOps (input : List ℝ) : List Op → List ℝ → List ℝ
  | [], state => state
  | op::ops, state => executeOps input ops (gateVal input state op :: state)

theorem execute_eq_ops (input : List ℝ) (prog : List Line) (state : List ℝ) :
    execute input prog state = executeOps input (prog.map Line.op) state := by
  induction prog generalizing state with
  | nil => rfl
  | cons g gs ih => exact ih _

theorem same_ops {p q : List Line} (h : p.map Line.op = q.map Line.op)
    (input state : List ℝ) : execute input p state = execute input q state := by
  rw [execute_eq_ops,execute_eq_ops,h]

#print axioms same_ops
#print axioms gateSound
#print axioms sound
end EHReflect.Resolution.ABudget.Interval
