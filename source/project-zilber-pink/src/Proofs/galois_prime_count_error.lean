import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.galois_error_prime_ideal_bound
import Proofs.fractional_exponent_artin_bound
import Proofs.zeta_zero_counting

namespace invariant_function_structure

open NumberField IsDedekindDomain

theorem galois_prime_count_error_bound_for_two (H : lie_submodule_congruence_data) : galois_prime_count_error_bound 2 := by
  have h := zeta_zero_counting_bounds.main_result_zeta_zero_counting_bounds (le_refl (3 / 2 : ℝ))
    (zeta_zero_counting_bounds.fractional_exponent_bound H.dedekind_functional_equation_from_hecke H.is_dedekind_domain H.image_set_under_morphism H.order H.artin_from_hecke)
  norm_num at h
  exact h

end invariant_function_structure
