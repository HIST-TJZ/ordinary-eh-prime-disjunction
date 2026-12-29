import EHReflect.ABudgetAtomSem
import EHReflect.ABudgetQuotSem
noncomputable section
namespace EHReflect.Resolution.ABudget.Interval

def coeffs : ℕ → List ℚ
  | 0 => [1]
  | 1 => [0,0,1]
  | 2 => [0,0,0,-2,1]
  | 3 => [0,0,0,0,6,-6,1]
  | 4 => [0,0,0,0,0,-24,36,-12,1]
  | 5 => [0,0,0,0,0,0,120,-240,120,-20,1]
  | _ => []

def atomForm (k : ℕ) (t : ℝ) : ℝ := horner (coeffs k) t * Real.exp (-t)

def atomOutputBoxes (prog : List Line) : List Box :=
  [115,104,87,64,35,0].map fun i => (results prog []).getD i zeroBox

def six (f : ℕ → ℝ) : List ℝ := [f 0,f 1,f 2,f 3,f 4,f 5]

def qForm (k : ℕ) (a b : ℕ → ℝ) : ℝ :=
  match k with
  | 0 => q0 a b
  | 1 => q1 a b
  | 2 => q2 a b
  | 3 => q3 a b
  | 4 => q4 a b
  | 5 => q5 a b
  | _ => 0

def qidx : ℕ → ℕ
  | 0 => 85
  | 1 => 76
  | 2 => 63
  | 3 => 46
  | 4 => 25
  | _ => 0

theorem atomBounds {input : Box} {t : ℝ} (ht : input.ok t)
    (prog : List Line) (hc : checks [input] prog [] = true)
    (hop : prog.map Line.op = atomProg.map Line.op) :
    List.Forall₂ Box.ok (atomOutputBoxes prog) (six (fun k => atomForm k t)) := by
  have hs := sound (List.Forall₂.cons ht List.Forall₂.nil) prog List.Forall₂.nil hc
  have hsem := same_ops hop [t] []
  rw [hsem] at hs
  have h0 := getD_ok hs 115
  have h1 := getD_ok hs 104
  have h2 := getD_ok hs 87
  have h3 := getD_ok hs 64
  have h4 := getD_ok hs 35
  have h5 := getD_ok hs 0
  rw [atomSem0,expSquare] at h0
  rw [atomSem1,expSquare] at h1
  rw [atomSem2,expSquare] at h2
  rw [atomSem3,expSquare] at h3
  rw [atomSem4,expSquare] at h4
  rw [atomSem5,expSquare] at h5
  exact .cons h0 (.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil)))))

theorem quotBounds {ab bb : List Box} {a b : ℕ → ℝ}
    (ha : List.Forall₂ Box.ok ab (six a))
    (hb : List.Forall₂ Box.ok bb (six b))
    (prog : List Line) (hc : checks (ab++bb) prog [] = true)
    (hop : prog.map Line.op = quotProg.map Line.op)
    (k : ℕ) (hk : k ≤ 5)
    (hlo : -(2^20:ℚ) ≤ ((results prog []).getD (qidx k) zeroBox).lo)
    (hhi : ((results prog []).getD (qidx k) zeroBox).hi ≤ (2^20:ℚ)) :
    |qForm k a b| ≤ 2^20 := by
  have hin : List.Forall₂ Box.ok (ab++bb) (atomInputs a b) := by
    exact List.rel_append ha hb
  have hs := sound hin prog List.Forall₂.nil hc
  rw [same_ops hop (atomInputs a b) []] at hs
  have hh := getD_ok hs (qidx k)
  have hsem : (execute (atomInputs a b) quotProg []).getD (qidx k) 0 = qForm k a b := by
    interval_cases k
    · exact quotSem0 a b
    · exact quotSem1 a b
    · exact quotSem2 a b
    · exact quotSem3 a b
    · exact quotSem4 a b
    · exact quotSem5 a b
  rw [hsem] at hh
  exact abs_le.mpr ⟨(by exact_mod_cast hlo :
    -(2^20:ℝ) ≤ (((results prog []).getD (qidx k) zeroBox).lo:ℝ)).trans hh.1,
    hh.2.trans (by exact_mod_cast hhi)⟩

#print axioms atomBounds
#print axioms quotBounds
end EHReflect.Resolution.ABudget.Interval
