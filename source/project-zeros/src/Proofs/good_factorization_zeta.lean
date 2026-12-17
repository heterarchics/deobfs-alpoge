import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property

namespace invariant_function_structure.hecke_characters_and_lseries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

open scoped Classical in
def has_good_factorization {K : Type} [Field K] [NumberField K] (c : HeckeCharacter K) (M : Type) [Field M]
    [NumberField M] : Prop :=
  ∃ f E g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ E ∧ Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.is_trivial then s - 1 else 1) * c.LSeries_2 s) ∧
    (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → f s * g s = E s * ((s - 1) * dedekindZeta M s)

end

end invariant_function_structure.hecke_characters_and_lseries
