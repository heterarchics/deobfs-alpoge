import Mathlib
import Proofs.congruence_norm_subgroups

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

open NumberField

variable (K : Type) [Field K] [NumberField K]

noncomputable def principal_congruence_subgroup_galois_adic_cohomology (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ) : Subgroup (v.adicCompletion K)ˣ :=
  Subgroup.closure {u | Valued.v (u : v.adicCompletion K) = 1 ∧
    Valued.v ((u : v.adicCompletion K) - 1) ≤
      ((Multiplicative.ofAdd (-(k : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))}

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
