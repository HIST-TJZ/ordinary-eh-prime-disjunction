import EHReflect.H4Decorated91
noncomputable section
namespace EHReflect.H4Color91
open MeasureTheory Set Filter
set_option maxHeartbeats 350000

theorem pick_add91 (G H : ℝ→Parts→ℝ) (l : Parts) :
    pick (fun x t=>G x t+H x t) l=pick G l+pick H l := by
  induction l generalizing G H with
  | nil=>simp [pick]
  | cons x l ih=>simp only [pick,ih];ring

theorem pick_smul91 (c : ℝ) (G : ℝ→Parts→ℝ) (l : Parts) :
    pick (fun x t=>c*G x t) l=c*pick G l := by
  induction l generalizing G with
  | nil=>simp [pick]
  | cons x l ih=>simp only [pick,ih];ring

theorem pick_wordSum91 (g : ℝ→ℝ) (l : Parts) :
    pick (fun x _=>g x) l=wordSum g l := by
  induction l with
  | nil=>simp [pick,wordSum]
  | cons x l ih=>simp only [pick,wordSum_cons,ih]

def markedProd : List (ℝ→ℝ)→Parts→ℝ
  | [], _=>1
  | g::gs,l=>pick (fun x t=>g x*markedProd gs t) l

theorem markedProd_nil (l : Parts) : markedProd [] l=1 := rfl

theorem markedProd_cons (g : ℝ→ℝ) (gs : List (ℝ→ℝ)) (l : Parts) :
    markedProd (g::gs) l=pick (fun x t=>g x*markedProd gs t) l := rfl

theorem markedProd_single (g : ℝ→ℝ) (l : Parts) : markedProd [g] l=wordSum g l := by
  simp only [markedProd_cons,markedProd_nil,mul_one,pick_wordSum91]

theorem markedProd_zero (g : ℝ→ℝ) (gs : List (ℝ→ℝ)) : markedProd (g::gs) []=0 := rfl

theorem markedProd_two_cons (g h : ℝ→ℝ) (x : ℝ) (l : Parts) :
    markedProd [g,h] (x::l)=markedProd [g,h] l+g x*wordSum h l+h x*wordSum g l := by
  simp only [markedProd_cons,markedProd_nil,mul_one,pick_wordSum91,pick,wordSum_cons]
  simp_rw [mul_add,pick_add91]
  rw [show (fun (y:ℝ) (_:Parts)=>g y*h x)=(fun y _=>h x*g y) from by funext y t;ring,
    pick_smul91,pick_wordSum91]
  ring

theorem markedProd_three_cons (g h j : ℝ→ℝ) (x : ℝ) (l : Parts) :
    markedProd [g,h,j] (x::l)=markedProd [g,h,j] l+g x*markedProd [h,j] l+
      h x*markedProd [g,j] l+j x*markedProd [g,h] l := by
  simp only [markedProd_cons] -- expose one marked coordinate, then use exact two-mark recurrence
  change g x*markedProd [h,j] l+pick (fun y t=>g y*markedProd [h,j] (x::t)) l=_
  rw [show (fun y t=>g y*markedProd [h,j] (x::t))=(fun y t=>g y*markedProd [h,j] t+h x*(g y*wordSum j t)+j x*(g y*wordSum h t)) from by
    funext y t;rw [markedProd_two_cons];ring]
  rw [pick_add91,pick_add91,pick_smul91,pick_smul91]
  simp only [←markedProd_single,←markedProd_cons]
  ring

theorem markedProd_four_cons (g h j k : ℝ→ℝ) (x : ℝ) (l : Parts) :
    markedProd [g,h,j,k] (x::l)=markedProd [g,h,j,k] l+g x*markedProd [h,j,k] l+
      h x*markedProd [g,j,k] l+j x*markedProd [g,h,k] l+k x*markedProd [g,h,j] l := by
  change g x*markedProd [h,j,k] l+pick (fun y t=>g y*markedProd [h,j,k] (x::t)) l=_
  rw [show (fun y t=>g y*markedProd [h,j,k] (x::t))=(fun y t=>g y*markedProd [h,j,k] t+h x*(g y*markedProd [j,k] t)+j x*(g y*markedProd [h,k] t)+k x*(g y*markedProd [h,j] t)) from by
    funext y t;rw [markedProd_three_cons];ring]
  rw [pick_add91,pick_add91,pick_add91,pick_smul91,pick_smul91,pick_smul91]
  simp only [←markedProd_cons]
  ring

def weightPow (g : ℝ→ℝ) (j : ℕ) (x : ℝ) := (g x)^j

theorem square_patterns (g : ℝ→ℝ) (l : Parts) : (wordSum g l)^2=
    wordSum (weightPow g 2) l+markedProd [g,g] l := by
  induction l with
  | nil=>simp [wordSum,markedProd_zero]
  | cons x l ih=>rw [wordSum_cons,wordSum_cons,markedProd_two_cons,weightPow];nlinarith only [ih]

theorem cube_patterns (g : ℝ→ℝ) (l : Parts) : (wordSum g l)^3=
    wordSum (weightPow g 3) l+3*markedProd [weightPow g 2,g] l+markedProd [g,g,g] l := by
  induction l with
  | nil=>simp [wordSum,markedProd_zero]
  | cons x l ih=>
    rw [wordSum_cons,wordSum_cons,markedProd_two_cons,markedProd_three_cons]
    simp only [weightPow]
    have h2:=square_patterns g l
    nlinarith only [ih,congrArg (fun y=>g x*y) h2]

theorem W4_patterns (g : ℝ→ℝ) (l : Parts) : (wordSum g l)^4=
    wordSum (weightPow g 4) l+4*markedProd [weightPow g 3,g] l+
      3*markedProd [weightPow g 2,weightPow g 2] l+6*markedProd [weightPow g 2,g,g] l+markedProd [g,g,g,g] l := by
  induction l with
  | nil=>simp [wordSum,markedProd_zero]
  | cons x l ih=>
    rw [wordSum_cons,wordSum_cons,markedProd_two_cons,markedProd_two_cons,markedProd_three_cons,markedProd_four_cons]
    simp only [markedProd_single,weightPow]
    have h2:=square_patterns g l
    have h3:=cube_patterns g l
    -- The 4+3+6+1 coefficients are exactly the 15 partitions of four labels.
    nlinarith only [ih,congrArg (fun y=>(g x)^2*y) h2,congrArg (fun y=>g x*y) h3]

#print axioms W4_patterns
end EHReflect.H4Color91
