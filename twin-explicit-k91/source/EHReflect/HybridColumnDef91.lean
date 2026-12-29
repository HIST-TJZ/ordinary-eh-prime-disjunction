import EHReflect.HybridRank91
set_option maxHeartbeats 10000
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit Filter Topology MeasureTheory Set

def columnGeneric {β : Type*} (a c : Pair→Parts) (F : ℝ→ℝ) (b τ : ℝ) (k : ℕ) (r : Row β Pair) : Row β Parts :=
  {tab := r.tab, w := fun j => r.w j * markedGeneric a c F b k (Limit.cap τ) (r.point j), point := fun j => a (r.point j)}

def columnFullGeneric {β : Type*} (a c : Pair→Parts) (F : ℝ→ℝ) (b : ℝ) (k : ℕ) (r : Row β Pair) : Row β Parts :=
  {tab := r.tab, w := fun j => r.w j * markedGeneric a c F b k (fun _ => 1) (r.point j), point := fun j => a (r.point j)}


end EHReflect.Arithmetic
