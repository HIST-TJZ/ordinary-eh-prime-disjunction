import EHReflect.PowerDomain224
noncomputable section
namespace EHReflect
theorem quartic_zero (l : List ℝ) (a b c d e S x : ℝ) :
    diff (a::b::c::d::e::l) (complete 4 S) x=0 := by
  induction l generalizing a b c d e x with
  | nil => simp only [diff_cons,diff_nil,complete]; ring
  | cons f l ih => rw [diff_cons,ih,ih,sub_self]

theorem Q_quartic (l : List ℝ) :
    Q (complete 4 l.sum) l =
      match l with
      | [] => 0
      | [a] => a^4
      | [a,b] => 2*a*b*(2*(a+b)^2-a*b)
      | [a,b,c] => 12*a*b*c*(a+b+c)
      | [a,b,c,d] => 24*a*b*c*d
      | _ => 0 := by
  match l with
  | [] => simp [Q,complete]
  | [a] => simp [Q,diff_cons,complete]
  | [a,b] => simp only [Q,diff_cons,diff_nil,complete,List.sum_cons,List.sum_nil];ring
  | [a,b,c] => simp only [Q,diff_cons,diff_nil,complete,List.sum_cons,List.sum_nil];ring
  | [a,b,c,d] => simp only [Q,diff_cons,diff_nil,complete,List.sum_cons,List.sum_nil];ring
  | a::b::c::d::e::l => exact quartic_zero l a b c d e _ 0

namespace Arithmetic
open Short Limit Filter Topology
theorem quartic_one {a t e : ℝ} (ha : 0≤a) (ht : 0≤t) (he : 0≤e)
    (hel : e≤t) (hle : e≤a*t) :
    Clamped (14*a) (t^4) ((t+e)^4-e^4) := by
  have h1 := mul_le_mul_of_nonneg_left hle (show 0≤t^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hel (show 0≤t^2*e by positivity)
  have h3 := mul_le_mul_of_nonneg_left hel (show 0≤t*e^2 by positivity)
  constructor
  · nlinarith only [mul_nonneg (show 0≤t^3 by positivity) he,
      mul_nonneg (sq_nonneg t) (sq_nonneg e),mul_nonneg ht (show 0≤e^3 by positivity)]
  · nlinarith only [h1,h2,h3]

theorem quartic_two {a x y e : ℝ} (ha : 0≤a) (hx : 0≤x) (hy : 0≤y) (he : 0≤e)
    (hel : e≤x+y) (hle : e≤a*(x+y)) :
    Clamped (14*a) (2*x*y*(2*(x+y)^2-x*y))
      (2*x*y*(2*(x+y)^2-x*y)+12*e*x*y*(e+x+y)) := by
  have hxy := mul_nonneg hx hy
  have hpos : 0≤2*(x+y)^2-x*y := by nlinarith only [sq_nonneg x,sq_nonneg y,hxy]
  have ht : x*y≤(x+y)^2 := by nlinarith only [sq_nonneg x,sq_nonneg y,hxy]
  have h0 : 0≤12*e*x*y*(e+x+y) := by positivity
  have h1 : 12*e*(e+x+y)≤24*a*(x+y)^2 := by
    calc
      _ ≤ 12*e*(2*(x+y)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 12*(a*(x+y))*(2*(x+y)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) (by positivity)
      _ = _ := by ring
  have h2 : 24*a*(x+y)^2≤28*a*(2*(x+y)^2-x*y) := by
    have := mul_le_mul_of_nonneg_left ht ha
    nlinarith only [this,mul_nonneg ha (sq_nonneg (x+y))]
  constructor
  · linarith only [h0]
  · have hh := mul_le_mul_of_nonneg_right (h1.trans h2) hxy
    nlinarith only [hh]

theorem quartic_three {a x y z e : ℝ} (ha : 0≤a) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (he : 0≤e) (hle : e≤a*(x+y+z)) :
    Clamped (14*a) (12*x*y*z*(x+y+z)) (12*x*y*z*(2*e+x+y+z)) := by
  have hh : 0≤12*x*y*z := by positivity
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) hh
  · calc
      _ ≤ (12*x*y*z)*(2*(a*(x+y+z))+x+y+z) := mul_le_mul_of_nonneg_left (by linarith) hh
      _ ≤ (12*x*y*z)*((1+14*a)*(x+y+z)) := mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg ha (show 0≤x+y+z by positivity)]) hh
      _ = _ := by ring

theorem comparison_quartic {l : Parts} {a e : ℝ} (hp : posList l) (ha : 0≤a)
    (he : 0≤e) (hle : e≤a*l.sum) (ht : 0<l.sum) (hel : e≤l.sum) :
    Clamped (14*a) (Q (complete 4 l.sum) l) (Q (complete 4 (l.sum+e)) l) := by
  rw [Q_quartic]
  rcases l with _|⟨x,_|⟨y,_|⟨z,_|⟨w,_|⟨v,l⟩⟩⟩⟩⟩
  · simp at ht
  · simp only [List.sum_cons,List.sum_nil,add_zero] at hle ht hel
    convert quartic_one ha ht.le he hel hle using 1
    simp only [Q,diff_cons,diff_nil,complete,List.sum_cons,List.sum_nil];ring
  · simp only [List.sum_cons,List.sum_nil,add_zero] at hle hel
    convert quartic_two ha (hp x (by simp)).le (hp y (by simp)).le he hel hle using 1
    simp only [Q,diff_cons,diff_nil,complete,List.sum_cons,List.sum_nil];ring
  · simp only [List.sum_cons,List.sum_nil,add_zero] at hle
    convert quartic_three ha (hp x (by simp)).le (hp y (by simp)).le (hp z (by simp)).le he (by simpa [add_assoc] using hle) using 1
    simp only [Q,diff_cons,diff_nil,complete,List.sum_cons,List.sum_nil];ring
  · have hn : 0≤24*x*y*z*w := by
      have hx := (hp x (by simp)).le
      have hy := (hp y (by simp)).le
      have hz := (hp z (by simp)).le
      have hw := (hp w (by simp)).le
      positivity
    have hs : Clamped (14*a) (24*x*y*z*w) (24*x*y*z*w) :=
      ⟨le_rfl,le_mul_of_one_le_left hn (by linarith)⟩
    convert hs using 1
    simp only [Q,diff_cons,diff_nil,complete,List.sum_cons,List.sum_nil];ring
  · rw [Q,quartic_zero]
    exact ⟨le_rfl,by simp⟩

#print axioms comparison_quartic
end Arithmetic
end EHReflect
