import Proofs.artin_l_function_rh
import Proofs.spectral_character_approx_3
import Proofs.hecke_character_transfer
import Proofs.galois_representation_height
import Proofs.field_arithmetic_degree_rh

namespace spectral_character_approximation.dedekind_zeta_artin_l_function

open NumberField IsDedekindDomain

theorem dedekind_zeta_rh_from_hypotheses : dedekind_zeta_rh :=
  corollary_from_main_hypotheses invariant_function_structure.weighted_family.target_structure_instance_1 additive_combinatorics_sieve.generalized_rh_nonvanishing_at_half

theorem artin_l_function_conjecture_full_dedekind_zeta_artin_l_function : artin_l_function_conjecture_full_spectral_character_approximation :=
  main_result_composite_spectral_character_approximation holds_spectral_character_approximation_2 invariant_function_structure.weighted_family.target_structure_instance_2 invariant_function_structure.weighted_family.target_structure_instance_1 invariant_function_structure.weighted_family.target_structure_instance_3
    additive_combinatorics_sieve.generalized_rh_nonvanishing_at_half

theorem galois_artin_l_factorization (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) :
    ∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, local_factor_frobenius_data ρ v P :=
  fun v => galois_l_function.galois_representation_height_one_spectrum ρ v

end spectral_character_approximation.dedekind_zeta_artin_l_function
