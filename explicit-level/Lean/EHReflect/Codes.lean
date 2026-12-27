import EHReflect.Fibre

/-! A code over the divisors of n gives the required representation
bound. The same words are used for ordered prime prefixes. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset

def letters (z : ℕ × List ℕ) := z.1 :: z.2

theorem letters_inj : Function.Injective letters := by
  rintro ⟨p,l⟩ ⟨q,r⟩ h
  simpa [letters] using h

def words (D : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => (D ×ˢ words D k).image letters

variable {l : List ℕ} {D : Finset ℕ} {k : ℕ}

theorem words_mem : l ∈ words D k ↔ l.length = k ∧ ∀ p ∈ l, p ∈ D := by
  induction k generalizing l with
  | zero => cases l <;> simp [words]
  | succ k ih =>
    cases l with
    | nil => simp [words,letters]
    | cons p l =>
      simp only [words,mem_image,Prod.exists,mem_product,letters,List.cons.injEq,
        exists_eq_right,ih,List.length_cons,Nat.succ.injEq,List.forall_mem_cons]
      aesop

theorem words_card (D : Finset ℕ) (k : ℕ) : (words D k).card = D.card ^ k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words,card_image_of_injective _ letters_inj,card_product,ih,pow_succ']

theorem words_sum (D : Finset ℕ) (k : ℕ) (f : List ℕ → ℝ) :
    ∑ l ∈ words D (k+1), f l = ∑ p ∈ D, ∑ l ∈ words D k, f (p::l) := by
  rw [words,sum_image letters_inj.injOn,sum_product]
  rfl

variable {α : Type*} {I : Finset α} {q : α → ℕ} {tag : α → List ℕ}

theorem Fibre.of_code (hi : Set.InjOn tag I) (hl : ∀ i ∈ I, (tag i).length = k)
    (hd : ∀ i ∈ I, ∀ d ∈ tag i, d ∣ q i) : Fibre I q k := by
  intro n hn
  have he : (I.filter (fun i => q i = n)).card ≤ (words n.divisors k).card := by
    apply card_le_card_of_injOn tag _ (hi.mono (filter_subset _ _))
    intro i hu
    obtain ⟨ha,hb⟩ := mem_filter.mp hu
    exact words_mem.mpr ⟨hl i ha,fun d he => Nat.mem_divisors.mpr
      ⟨hb ▸ hd i ha d he,hn.ne'⟩⟩
  rw [words_card] at he
  unfold tau
  exact_mod_cast he

#print axioms words_sum
#print axioms Fibre.of_code
end EHReflect.Arithmetic
