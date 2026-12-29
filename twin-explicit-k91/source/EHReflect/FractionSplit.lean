import EHReflect.FractionKernel

/-! Compute the numerator on a product term before summing the diagonal. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

def piece (x y : ℝ) (i j : ℕ) (r t : ℝ) :=
  pay x y r t * (term i (x*U r)*term j (y*V t))

theorem pieceCont (x y : ℝ) (i j : ℕ) :
    Continuous (Function.uncurry (piece x y i j)) :=
  ((continuous_const.mul (Ucont.comp continuous_fst)).add
    (continuous_const.mul (Ucont.comp continuous_snd))).mul
    (((termCont i).comp (continuous_const.mul (Ucont.comp continuous_fst))).mul
      ((termCont j).comp (continuous_const.mul (Vcont.comp continuous_snd))))

theorem scaleTerm (n : ℕ) (c x : ℝ) : term n (x*c) = term n x*c^n := by
  unfold term
  rw [mul_pow]
  ring

theorem pieceMean (x y : ℝ) (i j : ℕ) :
    joint (piece x y i j) = x*term i x*u (i+1)*(term j y*v j) +
      term i x*u i*(y*term j y*(v j-v (j+1))) := by
  let F := fun r t => (x*term i x*U r^(i+1)) * (term j y*V t^j)
  let G := fun r t => (term i x*U r^i) * (y*term j y*(V t^j-V t^(j+1)))
  have hf : Continuous (Function.uncurry F) :=
    (continuous_const.mul ((Ucont.comp continuous_fst).pow _)).mul
      (continuous_const.mul ((Vcont.comp continuous_snd).pow _))
  have hg : Continuous (Function.uncurry G) :=
    (continuous_const.mul ((Ucont.comp continuous_fst).pow _)).mul
      (continuous_const.mul (((Vcont.comp continuous_snd).pow _).sub
        ((Vcont.comp continuous_snd).pow _)))
  have he : piece x y i j = fun r t => F r t+G r t := by
    funext r t
    unfold piece F G pay
    rw [scaleTerm,scaleTerm j (V t),pow_succ,pow_succ]
    ring
  rw [he,joint_add hf hg]
  unfold F G
  rw [joint_product (fun r => x*term i x*U r^(i+1)) (fun t => term j y*V t^j),
    joint_product (fun r => term i x*U r^i) (fun t => y*term j y*(V t^j-V t^(j+1)))]
  simp only [mean_mul,um,vm,mean_sub (Vcont.pow j) (Vcont.pow (j+1))]

theorem pieceStep (x y : ℝ) (i j : ℕ) :
    joint (piece x y i j) =
      ((i:ℝ)+1)*u (i+1)*v j*term (i+1) x*term j y +
      tilt*u i*pre (j+1)*term i x*term (j+1) y := by
  rw [pieceMean,term_succ,term_succ,pre]
  linear_combination -(term i x*u i*term (j+1) y)*vn j

theorem numerator (x y : ℝ) (n : ℕ) :
    joint (integrand (term n) x y) = fold n (fun i j => joint (piece x y i j)) := by
  rw [← joint_fold n _ (pieceCont x y)]
  congr 1
  funext r t
  rw [integrand,mix,term_add,mul_sum]
  rfl

#print axioms pieceCont
#print axioms scaleTerm
#print axioms pieceMean
#print axioms pieceStep
#print axioms numerator
end EHReflect.Fractional
