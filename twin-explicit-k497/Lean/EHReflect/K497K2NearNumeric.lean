import EHReflect.K497K2NearB0
import EHReflect.K497K2NearB80
import EHReflect.K497K2NearB160
import EHReflect.K497K2NearB240
import EHReflect.K497K2NearB320
import EHReflect.K497K2NearR0
import EHReflect.K497K2NearR80
import EHReflect.K497K2NearR160
import EHReflect.K497K2NearR240
import EHReflect.K497K2NearR320
import EHReflect.K497K2NearR400
import EHReflect.K497K2NearR480
import EHReflect.K497K2NearR560
import EHReflect.K497K2NearR640
import EHReflect.K497K2NearR720
import EHReflect.K497K2NearR800
import EHReflect.K497K2NearR880
import EHReflect.K497K2NearR960
import EHReflect.K497K2NearR1040
import EHReflect.K497K2NearR1120
import EHReflect.K497K2NearR1200
import EHReflect.K497K2NearR1280
import EHReflect.K497K2NearR1360
import EHReflect.K497K2NearR1440
import EHReflect.K497K2NearR1520
namespace EHReflect.Resolution.K497
set_option maxRecDepth 2000
set_option maxHeartbeats 0
theorem sumNR_append_eq' (f : ℕ→ℕ) (a b n : ℕ) (h : n=a+b) :
    sumNR n f=sumNR a f+sumNR b (fun i=>f (a+i)) := by
  subst n
  exact sumNR_append f a b
theorem sumNR_combine' (f : ℕ→ℕ) (a b n x y z : ℕ) (h : n=a+b)
    (hx : sumNR a f=x) (hy : sumNR b (fun i=>f (a+i))=y) (hz : x+y=z) :
    sumNR n f=z := by
  rw [sumNR_append_eq' f a b n h,hx,hy,hz]
theorem sumNR_start' (f : ℕ→ℕ) (n x : ℕ) (hx : sumNR n (fun i=>f (0+i))=x) :
    sumNR n f=x := by
  have h : (fun i=>f (0+i))=f := by funext i;rw [Nat.zero_add]
  rw [h] at hx
  exact hx
theorem nearPrefixB80 : sumNR 80 (nearRow false)=204276683959669859652337 := sumNR_start' (nearRow false) 80 204276683959669859652337 nearGroupB0
theorem nearPrefixB160 : sumNR 160 (nearRow false)=204342584222182898117941 := by
  exact sumNR_combine' (nearRow false) 80 80 160 204276683959669859652337 65900262513038465604 204342584222182898117941 (by rfl) nearPrefixB80 nearGroupB80 (by rfl)
theorem nearPrefixB240 : sumNR 240 (nearRow false)=204342584222182898117941 := by
  exact sumNR_combine' (nearRow false) 160 80 240 204342584222182898117941 0 204342584222182898117941 (by rfl) nearPrefixB160 nearGroupB160 (by rfl)
theorem nearPrefixB320 : sumNR 320 (nearRow false)=204705411430688026292093 := by
  exact sumNR_combine' (nearRow false) 240 80 320 204342584222182898117941 362827208505128174152 204705411430688026292093 (by rfl) nearPrefixB240 nearGroupB240 (by rfl)
theorem nearPrefixB400 : sumNR 400 (nearRow false)=409171927264303182096575 := by
  exact sumNR_combine' (nearRow false) 320 80 400 204705411430688026292093 204466515833615155804482 409171927264303182096575 (by rfl) nearPrefixB320 nearGroupB320 (by rfl)
theorem nearTotalB : nearBill false=409171927264303182096575 := by exact nearPrefixB400
#print axioms nearTotalB
theorem nearPrefixR80 : sumNR 80 (nearRow true)=0 := sumNR_start' (nearRow true) 80 0 nearGroupR0
theorem nearPrefixR160 : sumNR 160 (nearRow true)=0 := by
  exact sumNR_combine' (nearRow true) 80 80 160 0 0 0 (by rfl) nearPrefixR80 nearGroupR80 (by rfl)
theorem nearPrefixR240 : sumNR 240 (nearRow true)=0 := by
  exact sumNR_combine' (nearRow true) 160 80 240 0 0 0 (by rfl) nearPrefixR160 nearGroupR160 (by rfl)
theorem nearPrefixR320 : sumNR 320 (nearRow true)=0 := by
  exact sumNR_combine' (nearRow true) 240 80 320 0 0 0 (by rfl) nearPrefixR240 nearGroupR240 (by rfl)
theorem nearPrefixR400 : sumNR 400 (nearRow true)=0 := by
  exact sumNR_combine' (nearRow true) 320 80 400 0 0 0 (by rfl) nearPrefixR320 nearGroupR320 (by rfl)
theorem nearPrefixR480 : sumNR 480 (nearRow true)=0 := by
  exact sumNR_combine' (nearRow true) 400 80 480 0 0 0 (by rfl) nearPrefixR400 nearGroupR400 (by rfl)
theorem nearPrefixR560 : sumNR 560 (nearRow true)=217451745203104202663111 := by
  exact sumNR_combine' (nearRow true) 480 80 560 0 217451745203104202663111 217451745203104202663111 (by rfl) nearPrefixR480 nearGroupR480 (by rfl)
theorem nearPrefixR640 : sumNR 640 (nearRow true)=334253797963473986067468 := by
  exact sumNR_combine' (nearRow true) 560 80 640 217451745203104202663111 116802052760369783404357 334253797963473986067468 (by rfl) nearPrefixR560 nearGroupR560 (by rfl)
theorem nearPrefixR720 : sumNR 720 (nearRow true)=448152043578321367922350 := by
  exact sumNR_combine' (nearRow true) 640 80 720 334253797963473986067468 113898245614847381854882 448152043578321367922350 (by rfl) nearPrefixR640 nearGroupR640 (by rfl)
theorem nearPrefixR800 : sumNR 800 (nearRow true)=448152043578321367922350 := by
  exact sumNR_combine' (nearRow true) 720 80 800 448152043578321367922350 0 448152043578321367922350 (by rfl) nearPrefixR720 nearGroupR720 (by rfl)
theorem nearPrefixR880 : sumNR 880 (nearRow true)=448152043578321367922350 := by
  exact sumNR_combine' (nearRow true) 800 80 880 448152043578321367922350 0 448152043578321367922350 (by rfl) nearPrefixR800 nearGroupR800 (by rfl)
theorem nearPrefixR960 : sumNR 960 (nearRow true)=574974174613846536930011 := by
  exact sumNR_combine' (nearRow true) 880 80 960 448152043578321367922350 126822131035525169007661 574974174613846536930011 (by rfl) nearPrefixR880 nearGroupR880 (by rfl)
theorem nearPrefixR1040 : sumNR 1040 (nearRow true)=685860647913810895171231 := by
  exact sumNR_combine' (nearRow true) 960 80 1040 574974174613846536930011 110886473299964358241220 685860647913810895171231 (by rfl) nearPrefixR960 nearGroupR960 (by rfl)
theorem nearPrefixR1120 : sumNR 1120 (nearRow true)=896890545800020919114986 := by
  exact sumNR_combine' (nearRow true) 1040 80 1120 685860647913810895171231 211029897886210023943755 896890545800020919114986 (by rfl) nearPrefixR1040 nearGroupR1040 (by rfl)
theorem nearPrefixR1200 : sumNR 1200 (nearRow true)=896890545800020919114986 := by
  exact sumNR_combine' (nearRow true) 1120 80 1200 896890545800020919114986 0 896890545800020919114986 (by rfl) nearPrefixR1120 nearGroupR1120 (by rfl)
theorem nearPrefixR1280 : sumNR 1280 (nearRow true)=896890545800020919114986 := by
  exact sumNR_combine' (nearRow true) 1200 80 1280 896890545800020919114986 0 896890545800020919114986 (by rfl) nearPrefixR1200 nearGroupR1200 (by rfl)
theorem nearPrefixR1360 : sumNR 1360 (nearRow true)=896890545800020919114986 := by
  exact sumNR_combine' (nearRow true) 1280 80 1360 896890545800020919114986 0 896890545800020919114986 (by rfl) nearPrefixR1280 nearGroupR1280 (by rfl)
theorem nearPrefixR1440 : sumNR 1440 (nearRow true)=896890545800020919114986 := by
  exact sumNR_combine' (nearRow true) 1360 80 1440 896890545800020919114986 0 896890545800020919114986 (by rfl) nearPrefixR1360 nearGroupR1360 (by rfl)
theorem nearPrefixR1520 : sumNR 1520 (nearRow true)=896890545800020919114986 := by
  exact sumNR_combine' (nearRow true) 1440 80 1520 896890545800020919114986 0 896890545800020919114986 (by rfl) nearPrefixR1440 nearGroupR1440 (by rfl)
theorem nearPrefixR1600 : sumNR 1600 (nearRow true)=896890545800020919114986 := by
  exact sumNR_combine' (nearRow true) 1520 80 1600 896890545800020919114986 0 896890545800020919114986 (by rfl) nearPrefixR1520 nearGroupR1520 (by rfl)
theorem nearTotalR : nearBill true=896890545800020919114986 := by exact nearPrefixR1600
#print axioms nearTotalR
end EHReflect.Resolution.K497
