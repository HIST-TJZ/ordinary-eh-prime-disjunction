import EHReflect.FractionSymbol

/-! The two translated terms are exact factorial convolutions. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

def delta (n : ℕ) (h x y : ℝ) :=
  ∑ k ∈ range n, term (n-k) h * symbol k x y

theorem deltaCont {α : Type*} [TopologicalSpace α] {h f g : α → ℝ}
    (n : ℕ) (hh : Continuous h) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => delta n (h a) (f a) (g a)) := by
  unfold delta
  exact continuous_finset_sum _ fun _ _ =>
    ((termCont _).comp hh).mul (symbolCont _ hf hg)

theorem fold_int (k : ℕ) (s : ℝ) (f : ℕ → ℕ → ℝ → ℝ)
    (hf : ∀ i j, Continuous (f i j)) :
    (∫ h in (0:ℝ)..s, fold k (fun i j => f i j h)) =
      fold k (fun i j => ∫ h in (0:ℝ)..s, f i j h) := by
  unfold fold
  exact intervalIntegral.integral_finset_sum (f:=fun i => f i (k-i)) (fun _ _ => (hf _ _).intervalIntegrable _ _)

theorem xSlice {n k : ℕ} (hk : k < n) (x y : ℝ) :
    (∫ h in (0:ℝ)..x, term (n-k) h * symbol k (x-h) y) =
      fold k (fun i j => b i j * term (n+1-j) x * term j y) := by
  have he := fold_int k x (fun i j h =>
    term (n-k) h * (b i j * term i (x-h) * term j y)) (fun i j =>
      (termCont _).mul ((continuous_const.mul ((termCont _).comp
        (continuous_const.sub continuous_id'))).mul continuous_const))
  simp only [symbol,fold_mul]
  rw [he]
  apply fold_congr
  intro i j hij
  simp only [show ∀ h, term (n-k) h * (b i j * term i (x-h) * term j y) =
    b i j * (term (n-k) h * term i (x-h)) * term j y from fun h => by ring]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,convolution,
    show n-k+i+1=n+1-j by omega]

theorem ySlice {n k : ℕ} (hk : k < n) (x y : ℝ) :
    (∫ h in (0:ℝ)..y, term (n-k) h * symbol k x (y-h)) =
      fold k (fun i j => b i j * term i x * term (n+1-i) y) := by
  have he := fold_int k y (fun i j h =>
    term (n-k) h * (b i j * term i x * term j (y-h))) (fun i j =>
      (termCont _).mul (continuous_const.mul ((termCont _).comp
        (continuous_const.sub continuous_id'))))
  simp only [symbol,fold_mul]
  rw [he]
  apply fold_congr
  intro i j hij
  simp only [show ∀ h, term (n-k) h * (b i j * term i x * term j (y-h)) =
    b i j * term i x * (term (n-k) h * term j (y-h)) from fun h => by ring]
  rw [intervalIntegral.integral_const_mul,convolution,show n-k+j+1=n+1-i by omega]

theorem xInt (n : ℕ) (x y : ℝ) :
    (∫ h in (0:ℝ)..x, delta n h (x-h) y) = xSum n x y := by
  have hi (k : ℕ) (_ : k ∈ range n) : IntervalIntegrable
      (fun h => term (n-k) h * symbol k (x-h) y) volume 0 x :=
    ((termCont _).mul (symbolCont _ (continuous_const.sub continuous_id')
      continuous_const)).intervalIntegrable _ _
  unfold delta
  rw [intervalIntegral.integral_finset_sum hi]
  have he := sum_congr (rfl : range n=range n) fun k hk =>
    xSlice (mem_range.mp hk) x y
  rw [he,rowX,xSum]
  apply fold_congr
  intro i j hij
  rw [show n+1-j=i by omega,sum_mul,sum_mul]

theorem yInt (n : ℕ) (x y : ℝ) :
    (∫ h in (0:ℝ)..y, delta n h x (y-h)) = ySum n x y := by
  have hi (k : ℕ) (_ : k ∈ range n) : IntervalIntegrable
      (fun h => term (n-k) h * symbol k x (y-h)) volume 0 y :=
    ((termCont _).mul (symbolCont _ continuous_const
      (continuous_const.sub continuous_id'))).intervalIntegrable _ _
  unfold delta
  rw [intervalIntegral.integral_finset_sum hi]
  have he := sum_congr (rfl : range n=range n) fun k hk =>
    ySlice (mem_range.mp hk) x y
  rw [he,rowY,ySum]
  apply fold_congr
  intro i j hij
  rw [show n+1-i=j by omega,sum_mul,sum_mul]

#print axioms deltaCont
#print axioms xSlice
#print axioms ySlice
#print axioms xInt
#print axioms yInt
end EHReflect.Fractional
