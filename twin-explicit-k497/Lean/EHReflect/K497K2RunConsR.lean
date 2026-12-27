import EHReflect.K497K2FastPrefix2
namespace EHReflect.Resolution.K497
theorem blockBill_consR (Q : ℕ→ℕ) (x : K2Block) (xs : List K2Block) (m n p : ℕ)
    (h1 : (x.lo-x.hi).natAbs^2*Q x.len+blockRow Q x 0 xs=m)
    (h2 : blockBill Q xs=n) (h3 : m+n=p) :
    blockBill Q (x::xs)=p := by
  change (x.lo-x.hi).natAbs^2*Q x.len+blockRow Q x 0 xs+blockBill Q xs=p
  rw [h1,h2,h3]
theorem ok_consR (r : Bool) (a a' : ℕ) (x : K2Block) (xs : List K2Block)
    (h : a'=a+x.len) (hx : blockOK r a x) (hy : blocksOK r a' xs) : blocksOK r a (x::xs) := by
  change blockOK r a x ∧ blocksOK r (a+x.len) xs
  rw [←h]
  exact ⟨hx,hy⟩
end EHReflect.Resolution.K497
