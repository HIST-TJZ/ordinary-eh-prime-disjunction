import EHReflect.RadiusJet13

/-! Exact affine chain and product derivative; high derivatives of the
actual turn live on its compact transition, giving physical width^(1-n). -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology Set Finset Moments Grid Four Mirror Leibniz

theorem D_affineComp {f : ℝ → ℝ} (hf : HasTower f) (a b : ℝ) (n : ℕ) :
    D n (fun x => f (a*x+b)) = fun x => a^n*D n f (a*x+b) := by
  induction n with
  | zero => funext x;simp [D]
  | succ n ih =>
    rw [D,ih]
    funext x
    have h := ((hf n (a*x+b)).comp x (((hasDerivAt_id' x).const_mul a).add_const b)).const_mul (a^n)
    convert h.deriv using 1
    rw [pow_succ]
    ring

theorem affineCompTower {f : ℝ → ℝ} (hf : HasTower f) (a b : ℝ) :
    HasTower (fun x => f (a*x+b)) := by
  intro n x
  rw [D_affineComp hf,D_affineComp hf]
  have h := ((hf n (a*x+b)).comp x (((hasDerivAt_id' x).const_mul a).add_const b)).const_mul (a^n)
  convert h using 1
  rw [pow_succ]
  ring

theorem D_mulIdSucc {f : ℝ → ℝ} (hf : HasTower f) (n : ℕ) :
    D (n+1) (fun x => x*f x) = fun x => x*D (n+1) f x + ((n:ℝ)+1)*D n f x := by
  induction n with
  | zero =>
    funext x
    have h := ((hasDerivAt_id' x).mul (hf 0 x)).deriv
    simpa [D,add_comm] using h
  | succ n ih =>
    rw [D,ih]
    funext x
    have h := (((hasDerivAt_id' x).mul (hf (n+1) x)).add ((hf n x).const_mul ((n:ℝ)+1))).deriv
    rw [h,Nat.cast_succ]
    ring

theorem mulIdTower {f : ℝ → ℝ} (hf : HasTower f) : HasTower (fun x => x*f x) := by
  intro n x
  cases n with
  | zero =>
    rw [D_mulIdSucc hf 0]
    simpa only [D,Nat.cast_zero,zero_add,one_mul,add_comm] using ((hasDerivAt_id' x).mul (hf 0 x))
  | succ n =>
    rw [D_mulIdSucc hf n,D_mulIdSucc hf (n+1)]
    have h := ((hasDerivAt_id' x).mul (hf (n+1) x)).add ((hf n x).const_mul ((n:ℝ)+1))
    convert h using 1
    push_cast
    ring

theorem D_scaleLeft {f : ℝ → ℝ} (hf : HasTower f) (c : ℝ) (n : ℕ) :
    D n (fun x => c*f x) = fun x => c*D n f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [D,ih]
    funext x
    exact ((hf n x).const_mul c).deriv

theorem scaleLeftTower {f : ℝ → ℝ} (hf : HasTower f) (c : ℝ) :
    HasTower (fun x => c*f x) := by
  intro n x
  rw [D_scaleLeft hf,D_scaleLeft hf]
  exact (hf n x).const_mul c

theorem transition_flatL (n : ℕ) (x : ℝ) (hx : x<0) :
    D (n+1) Real.smoothTransition x=0 := by
  induction n generalizing x with
  | zero =>
    change deriv Real.smoothTransition x=0
    have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [he.deriv_eq,deriv_const]
  | succ n ih =>
    change deriv (D (n+1) Real.smoothTransition) x=0
    have he : D (n+1) Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact ih y hy
    rw [he.deriv_eq,deriv_const]

theorem transition_flatR (n : ℕ) (x : ℝ) (hx : 1<x) :
    D (n+1) Real.smoothTransition x=0 := by
  induction n generalizing x with
  | zero =>
    change deriv Real.smoothTransition x=0
    have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [he.deriv_eq,deriv_const]
  | succ n ih =>
    change deriv (D (n+1) Real.smoothTransition) x=0
    have he : D (n+1) Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact ih y hy
    rw [he.deriv_eq,deriv_const]

theorem turnTower : HasTower turn := by
  unfold turn
  change HasTower (fun t => t*Real.smoothTransition (t-1/2))
  have he : (fun t : ℝ => Real.smoothTransition (t-1/2)) =
      fun t => Real.smoothTransition (1*t+(-1/2)) := by funext t;congr 1;ring
  change HasTower (fun t => t*(fun t : ℝ => Real.smoothTransition (t-1/2)) t)
  rw [he]
  exact mulIdTower (affineCompTower smoothTower 1 (-1/2))

theorem turnDerivative (n : ℕ) (x : ℝ) :
    D (n+1) turn x =
      x*D (n+1) Real.smoothTransition (x-1/2) +
      ((n:ℝ)+1)*D n Real.smoothTransition (x-1/2) := by
  have he : turn = fun t => t*Real.smoothTransition (1*t+(-1/2)) := by
    funext t;unfold turn;congr 2;ring
  rw [he,D_mulIdSucc (affineCompTower smoothTower 1 (-1/2)),D_affineComp smoothTower,D_affineComp smoothTower]
  simp only [one_pow,one_mul,add_comm]
  ring_nf

theorem turnHigherBound (n : ℕ) (hn : 1≤n) (hi : n+1≤13) (x : ℝ) :
    |D (n+1) turn x| ≤ (3/2:ℝ)*caps13 (n+1) + ((n:ℝ)+1)*caps13 n := by
  have h0 := transition13_derivative n (by omega) (x-1/2)
  have h1 := transition13_derivative (n+1) hi (x-1/2)
  rw [turnDerivative]
  rcases lt_or_ge x (1/2) with hl|hl
  · have hL := transition_flatL n (x-1/2) (by linarith)
    have hL' := transition_flatL (n-1) (x-1/2) (by linarith)
    rw [show n-1+1=n by omega] at hL'
    rw [hL,hL',mul_zero,mul_zero,add_zero,abs_zero]
    exact add_nonneg (mul_nonneg (by norm_num) ( (abs_nonneg _).trans h1)) (mul_nonneg (by positivity) ((abs_nonneg _).trans h0))
  rcases le_or_gt x (3/2) with hu|hu
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤(n:ℝ)+1)]
    exact add_le_add (mul_le_mul (by rw [abs_of_nonneg (by linarith)];exact hu) h1
      (abs_nonneg _) (by norm_num)) (mul_le_mul_of_nonneg_left h0 (by positivity))
  · have hR := transition_flatR n (x-1/2) (by linarith)
    have hR' := transition_flatR (n-1) (x-1/2) (by linarith)
    rw [show n-1+1=n by omega] at hR'
    rw [hR,hR',mul_zero,mul_zero,add_zero,abs_zero]
    exact add_nonneg (mul_nonneg (by norm_num) ( (abs_nonneg _).trans h1)) (mul_nonneg (by positivity) ((abs_nonneg _).trans h0))

#print axioms D_affineComp
#print axioms turnDerivative
#print axioms turnHigherBound
end EHReflect.Resolution.Radius
