import EHReflect.K91DPBlock0
import EHReflect.K91DPBlock20
import EHReflect.K91DPBlock40
import EHReflect.K91DPBlock60
import EHReflect.K91DPBlock80
import EHReflect.K91DPBlock100
import EHReflect.K91DPBlock120
import EHReflect.K91DPBlock140
import EHReflect.K91DPBlock160
import EHReflect.K91DPSmall180
import EHReflect.K91HarmonicTable
namespace EHReflect.Moments.Coupled
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem treeRowAll91 (k : ℕ) (hk : k≤184) (p : Bool) :
    checkIntRow91 treeH91 treeI91 treeA91 treeC91 k p := by
  by_cases h0 : k<20
  · have H := dpBlock0 (⟨k-0,by omega⟩ : Fin 20) p
    change checkIntRow91 treeH91 treeI91 treeA91 treeC91 (k-0+0) p at H
    rw [show k-0+0=k by omega] at H
    exact H
  by_cases h20 : k<40
  · have H := dpBlock20 (⟨k-20,by omega⟩ : Fin 20) p
    change checkIntRow91 treeH91 treeI91 treeA91 treeC91 (k-20+20) p at H
    rw [show k-20+20=k by omega] at H
    exact H
  by_cases h40 : k<60
  · have H := dpBlock40 (⟨k-40,by omega⟩ : Fin 20) p
    change checkIntRow91 treeH91 treeI91 treeA91 treeC91 (k-40+40) p at H
    rw [show k-40+40=k by omega] at H
    exact H
  by_cases h60 : k<80
  · have H := dpBlock60 (⟨k-60,by omega⟩ : Fin 20) p
    change checkIntRow91 treeH91 treeI91 treeA91 treeC91 (k-60+60) p at H
    rw [show k-60+60=k by omega] at H
    exact H
  by_cases h80 : k<100
  · have H := dpBlock80 (⟨k-80,by omega⟩ : Fin 20) p
    change checkIntRow91 treeH91 treeI91 treeA91 treeC91 (k-80+80) p at H
    rw [show k-80+80=k by omega] at H
    exact H
  by_cases h100 : k<120
  · have H := dpBlock100 (⟨k-100,by omega⟩ : Fin 20) p
    change checkIntRow91 treeH91 treeI91 treeA91 treeC91 (k-100+100) p at H
    rw [show k-100+100=k by omega] at H
    exact H
  by_cases h120 : k<140
  · have H := dpBlock120 (⟨k-120,by omega⟩ : Fin 20) p
    change checkIntRow91 treeH91 treeI91 treeA91 treeC91 (k-120+120) p at H
    rw [show k-120+120=k by omega] at H
    exact H
  by_cases h140 : k<160
  · have H := dpBlock140 (⟨k-140,by omega⟩ : Fin 20) p
    change checkIntRow91 treeH91 treeI91 treeA91 treeC91 (k-140+140) p at H
    rw [show k-140+140=k by omega] at H
    exact H
  by_cases h160 : k<180
  · have H := dpBlock160 (⟨k-160,by omega⟩ : Fin 20) p
    change checkIntRow91 treeH91 treeI91 treeA91 treeC91 (k-160+160) p at H
    rw [show k-160+160=k by omega] at H
    exact H
  have H := dpSmall180 (⟨k-180,by omega⟩ : Fin 5) p
  change checkIntRow91 treeH91 treeI91 treeA91 treeC91 (k-180+180) p at H
  rw [show k-180+180=k by omega] at H
  exact H

theorem treeCert91 : AffineCert91
    (fun k p=>(alphaNum91 treeI91 k p:ℝ))
    (fun k p=>(fromScaled91 treeA91 k p:ℝ))
    (fun k p=>(fromScaled91 treeC91 k p:ℝ)) 184 := by
  apply cert_of_Q91
  intro k hk p
  exact intRowSound91 treeH91 treeI91 treeA91 treeC91 k p
    (fun n hn=>harmonicH91 n (by omega)) (treeRowAll91 k hk p)

#print axioms treeCert91
end EHReflect.Moments.Coupled
