import Mathlib
import Proofs.tensor_product_norm_map

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

def to_with_zero_multiplicative_neg (j : ℤ) : WithZero (Multiplicative ℤ) :=
  ((Multiplicative.ofAdd (-j) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))

noncomputable def energy_vector (α : M) (j : ℤ) : AddSubgroup (v.adicCompletion K ⊗[K] M) :=
  AddSubgroup.closure {x | ∃ (c : v.adicCompletion K) (τ : Gal(M/K)), Valued.v c ≤ to_with_zero_multiplicative_neg j ∧
    x = c ⊗ₜ[K] τ α}

noncomputable def adic_principal_congruence_subgroup (α : M) (j : ℤ) : Subgroup (v.adicCompletion K ⊗[K] M)ˣ :=
  Subgroup.closure {u | (u : v.adicCompletion K ⊗[K] M) - 1 ∈ energy_vector K M v α j}

noncomputable def adic_unit_subgroup_from_completion [FiniteDimensional K M] : Subgroup (v.adicCompletion K)ˣ :=
  Subgroup.closure {x | ∃ u : (v.adicCompletion K ⊗[K] M)ˣ,
    algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x =
      norm_from_origin K M (v.adicCompletion K) u}

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
