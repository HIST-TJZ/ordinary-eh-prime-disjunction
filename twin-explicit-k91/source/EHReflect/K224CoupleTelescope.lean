import EHReflect.K224CoupleTriple
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset MeasureTheory

theorem telescope_tight {F : Word→ℝ} {N : ℕ} {T : ℝ}
    (ha : Anchor F) (hT : 0≤T)
    (hs : ∀ z a b, grade (node [] z (a+b+1))≤N → |span F [] z a b|≤T)
    (w : Word) (hl : 0<w.length) (hg : grade w≤N) :
    |F w-F [0]|≤(w.length-1:ℕ)*T := by
  have aux (n : ℕ) : ∀ w : Word, w.length=n → 0<w.length → grade w≤N →
      |F w-F [0]|≤(w.length-1:ℕ)*T := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro (_|⟨a,(_|⟨b,z⟩)⟩) hn hl hg
      · simp at hl
      · simp [ha a]
      · let t := node [] z (a+b+1)
        have he : (a::b::z).length=t.length+1 := pair_len [] z a b
        have hgt : grade t≤N := by rw [←pair_grade]; exact hg
        have ht := ih t.length (by omega) t rfl (by simp [t,node]) hgt
        have hu := hs z a b hgt
        rw [span,abs_sub_comm] at hu
        refine (abs_sub_le (F (a::b::z)) (F t) (F [0])).trans ?_
        rw [he,Nat.add_sub_cancel]
        have ht' : (t.length:ℝ)=(t.length-1:ℕ)+1 := by
          exact_mod_cast (by simp [t,node] : t.length=(t.length-1)+1)
        rw [ht',add_mul,one_mul]
        change |F (a::b::z)-F t|≤T at hu
        exact (add_le_add hu ht).trans_eq (by ring)
  exact aux _ w rfl hl hg

theorem first_tight {F : Word→ℝ} {A : ℝ} {N : ℕ} (ha : Anchor F)
    (h : Bounded F N A 0) (hA : 0≤A) (w : Word) (hl : 0<w.length) (hg : grade w≤N) :
    |F w-F [0]|≤(w.length-1:ℕ)*(3*A) := by
  refine telescope_tight ha (by positivity) ?_ w hl hg
  intro z a b hg
  simpa only [price,zero_mul,add_zero] using compare h le_rfl [] z a b hg

theorem telescope_ranks {F : Word→ℝ} {N : ℕ} {B L : ℝ}
    (ha : Anchor F) (hB : 0≤B) (hL : 0≤L)
    (hs : ∀ z a b, grade (node [] z (a+b+1))≤N →
      |span F [] z a b|≤B*((node [] z (a+b+1)).length+1+4*L))
    (w : Word) (hl : 0<w.length) (hg : grade w≤N) :
    |F w-F [0]|≤B*((w.length:ℝ)-1)*(w.length/2+1+4*L) := by
  have aux (n : ℕ) : ∀ w : Word, w.length=n → 0<w.length → grade w≤N →
      |F w-F [0]|≤B*((w.length:ℝ)-1)*(w.length/2+1+4*L) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro (_|⟨a,(_|⟨b,z⟩)⟩) hn hl hg
      · simp at hl
      · simp [ha a]
      · let t := node [] z (a+b+1)
        have he : (a::b::z).length=t.length+1 := pair_len [] z a b
        have hgt : grade t≤N := by rw [←pair_grade]; exact hg
        have ht := ih t.length (by omega) t rfl (by simp [t,node]) hgt
        have hu := hs z a b hgt
        rw [span,abs_sub_comm] at hu
        refine (abs_sub_le (F (a::b::z)) (F t) (F [0])).trans ?_
        change |F (a::b::z) - F t| + |F t - F [0]| ≤ _
        rw [he,Nat.cast_succ]
        change |F (a::b::z)-F t|≤B*(t.length+1+4*L) at hu
        exact (add_le_add hu ht).trans_eq (by ring)
  exact aux _ w rfl hl hg

#print axioms first_tight
#print axioms telescope_ranks
end EHReflect.Moments.Coupled
