import EHReflect.K91SizeBias
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Grid

def partitionWeight91 (w : Word) : ℝ := (w.map (fun i => q91 i / i)).prod

def rankLaw91 (F : Word → ℝ) (l : Word) (n k : ℕ) : ℝ :=
  (∑ w ∈ counts n k, partitionWeight91 w * F (l++w.map (fun i => i-1))) / n.factorial

theorem partitionWeight_perm91 {w v : Word} (hp : w.Perm v) :
    partitionWeight91 w = partitionWeight91 v := (hp.map _).prod_eq

theorem q91_zero : q91 0=0 := by norm_num [q91]
theorem q91_one : q91 1=0 := by norm_num [q91]

theorem rankLaw91_step (F : Word → ℝ) (hs : ∀ w v, w.Perm v → F w=F v)
    (l : Word) (n k : ℕ) :
    (k:ℝ)*rankLaw91 F l (n+1) k =
      ∑ i ∈ range (k+1), q91 i * rankLaw91 F (l++[i-1]) n (k-i) := by
  unfold rankLaw91
  have hb := sizeBias91 (n+1) k
    (fun w => partitionWeight91 w * F (l++w.map (fun i => i-1)))
    (fun w v hp => by dsimp only; rw [partitionWeight_perm91 hp,hs _ _ ((hp.map _).append_left l)])
  rw [sum_counts] at hb
  simp only [List.getD_cons_zero] at hb
  have hterm (i : ℕ) (w : Word) :
      (i:ℝ)*(partitionWeight91 (i::w)*F (l++(i::w).map (fun j => j-1))) =
        q91 i*(partitionWeight91 w * F ((l++[i-1])++w.map (fun j => j-1))) := by
    unfold partitionWeight91
    simp only [List.map_cons,List.prod_cons,List.append_assoc,List.singleton_append]
    by_cases hi : i=0
    · subst i; simp [q91_zero]
    · have h : (i:ℝ)≠0 := by exact_mod_cast hi
      field_simp
      ring
  simp only [hterm,← mul_sum] at hb
  have hp : (n.factorial:ℝ) ≠ 0 := by positivity
  have hn : ((n:ℝ)+1) ≠ 0 := by positivity
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,← mul_div_assoc,← sum_div] 
  field_simp
  push_cast at hb
  simp only [List.append_assoc,List.singleton_append] at hb
  rw [← mul_assoc]
  rw [hb.symm]
  ring

#print axioms rankLaw91_step
end EHReflect.Moments.Coupled
