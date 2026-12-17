module

public import Proofs.hecke_character_lseries_2

@[expose] public section

namespace spectral_character_approximation

open NumberField

namespace HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
def has_rh_like_property (c : HeckeCharacter K) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.is_trivial then s - 1 else 1) * c.LSeries_2 s) ∧
    ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2

def modulus_is_n_th_power_root_of_unity (c : HeckeCharacter K) (n : ℕ) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1

end HeckeCharacter

def universal_rh_like_property : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : HeckeCharacter K), c.has_rh_like_property

namespace artin_l_frobenius.dense_subfield_structure_def

def is_bounded_euler_product (E : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℂ) (b : Fin n → ℕ) (e : Fin n → ℤ), (∀ i, ‖a i‖ ≤ 1 ∧ 2 ≤ b i) ∧
    ∀ s : ℂ, E s = ∏ i, (1 - a i * (b i : ℂ) ^ (-s)) ^ e i

end artin_l_frobenius.dense_subfield_structure_def

end spectral_character_approximation
