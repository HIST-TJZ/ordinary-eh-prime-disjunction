import EHReflect.K91NearPoly
import EHReflect.K91RowDecompose
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Set Finset Moments
open DirectMark224

theorem list_four91 {α : Type*} {l : List α} (h : l.length=4) : ∃ a b c d,l=[a,b,c,d] := by
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩⟩ <;> simp at h
  exact ⟨a,b,c,d,by simp [h]⟩

theorem symMixed_near_error91 (l : Parts) :
    |Q symMixed91 l-Q symP91 l|≤
      2*|Q symE91 l|+|diff l symE91 (1-l.sum)-Q symE91 l| := by
  have hh := diff_reflect l symE91 1 0
  simp only [sub_zero] at hh
  rw [show symMixed91=(fun t=>symP91 t-symE91 t-symE91 (1-t)) from rfl]
  simp only [Q,diff_sub]
  rw [hh]
  have h : |(-1:ℝ)^l.length|=1 := by rw [abs_pow,abs_neg,abs_one,one_pow]
  have H := abs_add_le (diff l symE91 0) ((-1:ℝ)^l.length*diff l symE91 (1-l.sum))
  rw [abs_mul,h,one_mul] at H
  have h' := abs_add_le (diff l symE91 (1-l.sum)-diff l symE91 0) (diff l symE91 0)
  rw [sub_add_cancel] at h'
  convert (H.trans (add_le_add_left h' _)) using 1
  · rw [show diff l symP91 0-diff l symE91 0-(-1:ℝ)^l.length*diff l symE91 (1-l.sum)-diff l symP91 0=
      -(diff l symE91 0+(-1:ℝ)^l.length*diff l symE91 (1-l.sum)) by ring,abs_neg]
  · ring

theorem symMixed_single_near91 {u : ℝ} (hu : 99/100≤u) : Q symMixed91 [u]=1/2 := by
  rw [Q_single,symMixed_affine91 (by norm_num [symLo91] : (0:ℝ)≤symLo91),symMixed_zero91 (by norm_num [symLo91];linarith only [hu])]
  ring

theorem polyFull_nn91 (r : ℕ) {gamma : ℝ} (hg : 0≤gamma) (w : Pair) : 0≤polyFull91 r gamma w := by
  unfold polyFull91
  split
  · exact mul_nonneg (mul_nonneg hg (pos_product w.1.2).le) (abs_nonneg _)
  · exact le_rfl

theorem symLocal_abs91 (w : Pair) {e : ℝ} (he : 0<e) (he' : e≤1/100)
    (hunit : |(first w).sum-1|≤e) :
    |Q symMixed91 (first w)*Q broadMixed91 (last w)|≤
      2*|Q symE91 (first w)*Q broadMixed91 (last w)|+errShift91 w+
      polyFull91 2 (4/3) w+polyFull91 4 (1578/100) w+
      polyFull91 3 (8*e) w+(1/2)*primeAbs91 broadMixed91 (first w) (last w) := by
  have hLo : (99/100:ℝ)≤(first w).sum := by linarith only [(abs_le.mp hunit).1,he']
  have hHi : (first w).sum≤101/100 := by linarith only [(abs_le.mp hunit).2,he']
  have hPos : posList (first w) := w.1.property
  have hExtra : 0≤2*|Q symE91 (first w)*Q broadMixed91 (last w)|+errShift91 w :=
    add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have he2 := polyFull_nn91 2 (show (0:ℝ)≤4/3 by norm_num) w
  have he4 := polyFull_nn91 4 (show (0:ℝ)≤1578/100 by norm_num) w
  have he3 := polyFull_nn91 3 (show (0:ℝ)≤8*e by positivity) w
  by_cases h1 : (first w).length=1
  · obtain ⟨u,hu⟩ := List.length_eq_one.mp h1
    have hu' : 99/100≤u := by simpa [hu] using hLo
    rw [show Q symMixed91 (first w)=1/2 from by rw [hu];exact symMixed_single_near91 hu',
      abs_mul,abs_of_nonneg (show (0:ℝ)≤1/2 by norm_num),primeAbs91,if_pos h1]
    linarith only [hExtra,he2,he3,he4]
  have hPrime : primeAbs91 broadMixed91 (first w) (last w)=0 := if_neg h1
  rw [hPrime,mul_zero,add_zero]
  have hErr := symMixed_near_error91 (first w)
  have hb := abs_sub (Q symMixed91 (first w)-Q symP91 (first w)) (-Q symP91 (first w))
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg] at hb
  have hb' := hb.trans (add_le_add_right hErr _)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right hb' (abs_nonneg _)).trans ?_
  have hPoly : |Q symP91 (first w)| * |Q broadMixed91 (last w)|≤
      polyFull91 2 (4/3) w+polyFull91 4 (1578/100) w+polyFull91 3 (8*e) w := by
    by_cases hr2 : (first w).length=2
    · obtain ⟨a,b,hab⟩ := List.length_eq_two.mp hr2
      have ha : 0≤a := (hPos a (by simp [hab])).le
      have hb : 0≤b := (hPos b (by simp [hab])).le
      have H := QsymP_two_near_bound91 ha hb (by simpa [hab] using hLo) (by simpa [hab] using hHi)
      have H' := mul_le_mul_of_nonneg_right H (abs_nonneg (Q broadMixed91 (last w)))
      have H'' : |Q symP91 (first w)| * |Q broadMixed91 (last w)|≤polyFull91 2 (4/3) w := by
        rw [polyFull91,if_pos hr2,hab]
        exact H'.trans_eq (by simp only [List.prod_cons,List.prod_nil,mul_one];ring)
      exact H''.trans ((le_add_of_nonneg_right he4).trans (le_add_of_nonneg_right he3))
    · by_cases hr4 : (first w).length=4
      · obtain ⟨a,b,c,d,hab⟩ := list_four91 hr4
        have ha : 0≤a := (hPos a (by simp [hab])).le
        have hb : 0≤b := (hPos b (by simp [hab])).le
        have hc : 0≤c := (hPos c (by simp [hab])).le
        have hd : 0≤d := (hPos d (by simp [hab])).le
        have H := mul_le_mul_of_nonneg_right (QsymP_four_bound91 ha hb hc hd) (abs_nonneg (Q broadMixed91 (last w)))
        have H' : |Q symP91 (first w)| * |Q broadMixed91 (last w)|≤polyFull91 4 (1578/100) w := by
          rw [polyFull91,if_pos hr4,hab]
          exact H.trans_eq (by simp only [List.prod_cons,List.prod_nil,mul_one];ring)
        exact H'.trans ((le_add_of_nonneg_left he2).trans (le_add_of_nonneg_right he3))
      · by_cases hr3 : (first w).length=3
        · obtain ⟨a,b,c,hab⟩ := List.length_eq_three.mp hr3
          have ha : 0≤a := (hPos a (by simp [hab])).le
          have hb : 0≤b := (hPos b (by simp [hab])).le
          have hc : 0≤c := (hPos c (by simp [hab])).le
          have H := mul_le_mul_of_nonneg_right (QsymP_three_near_bound91 ha hb hc (by simpa [hab,add_assoc] using hunit))
            (abs_nonneg (Q broadMixed91 (last w)))
          have H' : |Q symP91 (first w)| * |Q broadMixed91 (last w)|≤polyFull91 3 (8*e) w := by
            rw [polyFull91,if_pos hr3,hab]
            exact H.trans_eq (by simp only [List.prod_cons,List.prod_nil,mul_one];ring)
          exact H'.trans (le_add_of_nonneg_left (add_nonneg he2 he4))
        · have h5 : 5≤(first w).length := by
            have h0 : (first w).length≠0 := by
              intro h;have h' := List.length_eq_zero_iff.mp h;rw [h'] at hLo;norm_num at hLo
            omega
          have hzero (l : Parts) (hl : 5≤l.length) : Q symP91 l=0 := by
            rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨q,l⟩⟩⟩⟩⟩ <;> simp at hl
            exact symP_diff_zero91 l a b c d q 0
          have hz := hzero (first w) h5
          rw [hz,abs_zero,zero_mul]
          positivity
  simp only [abs_mul]
  unfold errShift91
  nlinarith only [hPoly]
#print axioms symLocal_abs91
end EHReflect.Arithmetic.Frozen91
