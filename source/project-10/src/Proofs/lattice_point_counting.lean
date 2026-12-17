module

public import Proofs.abc_diophantine_approximation
public import Proofs.abc_growth_bound
public import Proofs.abc_quality_triple
public import Proofs.large_prime_factor_product
public import Proofs.norm_counting_bound
public import Proofs.computable_bound_functions
public import Proofs.power_exponent_splitting
public import Proofs.discriminant_volume_bound_2
public import Proofs.discriminant_volume_bound
public import Proofs.bounded_cardinality_finite
public import Proofs.discriminant_divisibility_bounds
public import Proofs.integer_discriminant_finiteness
public import Proofs.discriminant_gcd_factorization
public import Proofs.cubic_discriminant_coprime
public import Proofs.discriminant_height_norm_bound
public import Proofs.abc_discriminant_gcd
public import Proofs.cube_cardinality_bound
public import Proofs.mobius_zeta_series
public import Proofs.prime_factor_power_bound
public import Proofs.discriminant_abc_bounds
public import Proofs.prime_discriminant_abc
public import Proofs.moebius_abc_discriminant
public import Proofs.abc_counting_bound
public import Proofs.fiber_count_volume_approx
public import Proofs.cubic_root_volume_bounds_2
public import Proofs.weierstrass_zeta_discriminant
public import Proofs.coprime_abc_growth_bound
public import Proofs.abc_discriminant_gcd_bounds

public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

open diophantine_approximation_height_bounds

theorem card_bound_from_kc_conditions : card_bound_derived_from_k_and_c :=
  conjunction_implies abc_quality_triple_properties_main abc_quality_triple_implies_nat_bound_main
    abc_triple_implies_real_bound_abc_discriminant_gcd_3 abc_growth_bound_for_all_K main_theorem_14 prime_power_of_two_subexponential_abc_discriminant_gcd_2
    main_result_50 main_result_8

theorem nonzero_bound_from_kc_conditions : nonzero_bound_derived_from_k_and_c :=
  implies_2 card_bound_from_kc_conditions prime_power_of_two_subexponential_abc_discriminant_gcd_2 main_theorem_prime_power_implies_lattice_point_bound
    norm_counting_bound_exponent_5_6_abc_discriminant_gcd_3 main_result_25

theorem nonzero_z_bound_from_kc_conditions : nonzero_z_bound_from_kc :=
  implies_x card_bound_from_kc_conditions nonzero_bound_from_kc_conditions
    height_norm_inequality_result secondary_theorem_combined_conditions

theorem composite_diophantine_approximation_property_abc_discriminant_gcd_2 : composite_diophantine_approximation_property_abc_discriminant_gcd_3 :=
  implies_3 card_bound_from_kc_conditions volume_asymptotic_formula_holds
    tail_volume_bound_abc_discriminant_gcd_2 fiber_count_approximation_conclusion sum_approximates_volume_main integer_discriminant_set_finiteness
    first_implication_chain_result main_result_22 zeta_partial_sum_convergence_abc_discriminant_gcd_3
    second_implication_chain_abc_discriminant_gcd_3 bound_transfer_abc_discriminant_gcd_2 alias_finite_bounded

theorem epsilon_bound_implication_z : epsilon_bound_implication_z_version :=
  implies_card_bound_from_kc card_bound_from_kc_conditions

theorem epsilon_bound_implication_nonzero : epsilon_bound_implication_nonzero_version :=
  implies_nonzero_bound_from_kc nonzero_bound_from_kc_conditions

theorem epsilon_bound_implication_nonzero_z_abc_discriminant_gcd_2 : epsilon_bound_implication_nonzero_z_abc_discriminant_gcd_3 := nonzero_z_bound_from_epsilon_implication nonzero_z_bound_from_kc_conditions

theorem implies_counting_lattice_points_abc_discriminant_gcd_2 : implies_counting_lattice_points_abc_discriminant_gcd_3 := diophantine_approximation_implies_lattice_counting composite_diophantine_approximation_property_abc_discriminant_gcd_2

theorem computability_of_derived_sequences_abc_discriminant_gcd_3 : computability_of_derived_sequences_abc_discriminant_gcd_2 := computability_of_derived_sequences_main

theorem four_existence_results (hA : effective_abc_conjecture)
    (hC : ∃ C : ℕ → ℕ, Computable C ∧ counting_bound_C C) :
    (∃ D, Computable D ∧ cardinality_bound_with_z_parameter D) ∧ (∃ D, Computable D ∧ cardinality_bound_nonzero_norm_exponent D) ∧
      (∃ D, Computable D ∧ card_bound_nonzero_with_z D) ∧ (∃ D, Computable D ∧ signed_card_asymptotic D) := by
  obtain ⟨K, hK, hK'⟩ := hA
  obtain ⟨C, hC, hC'⟩ := hC
  obtain ⟨h₁, h₂, h₃, h₄⟩ := computability_of_derived_sequences_abc_discriminant_gcd_3 K C hK hC
  exact ⟨⟨_, h₁, card_bound_from_kc_conditions K C hK' hC'⟩,
    ⟨_, h₂, nonzero_bound_from_kc_conditions K C hK' hC'⟩, ⟨_, h₃, nonzero_z_bound_from_kc_conditions K C hK' hC'⟩,
    ⟨_, h₄, composite_diophantine_approximation_property_abc_discriminant_gcd_2 K C hK' hC'⟩⟩

theorem card_bound_epsilon_z_implies_abc_conjecture (h : card_bound_epsilon_z) : abc_conjecture := fun ε hε =>
  let ⟨_, hC⟩ := h ε hε
  ⟨_, counting_bound_implies_property hε hC⟩

theorem max_with_two_preserves_property (C : ℕ → ℕ) (h : cardinality_bound_with_z_parameter C) :
    approximation_property_K fun n => max (C n) 2 := fun n => by
  simpa using counting_bound_implies_property (by positivity) (h n)

theorem card_bound_epsilon_nonzero_z_implies_abc_conjecture (h : card_bound_epsilon_nonzero_z) : abc_conjecture := fun ε hε =>
  let ⟨_, hC⟩ := h ε hε
  ⟨_, restricted_counting_bound_implies_property hC⟩

theorem equivalence_under (hC : counting_bound_arbitrary_exponent) : card_bound_epsilon_z ↔ abc_conjecture :=
  ⟨card_bound_epsilon_z_implies_abc_conjecture, fun hA => epsilon_bound_implication_z hA hC⟩

theorem equivalence2_under (hC : counting_bound_arbitrary_exponent) : card_bound_epsilon_nonzero_z ↔ abc_conjecture :=
  ⟨card_bound_epsilon_nonzero_z_implies_abc_conjecture, fun hA => epsilon_bound_implication_nonzero_z_abc_discriminant_gcd_2 hA hC⟩

theorem sign_one_bounds_function {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    0 < unit_discriminant_volume σ ∧ unit_discriminant_volume σ ≤ 1 :=
  ⟨(volume_asymptotic_formula_holds σ hσ).2.1, (volume_asymptotic_formula_holds σ hσ).2.2.1⟩

theorem coprime_count_asymptotic_abc_discriminant_gcd_2 : coprime_count_asymptotic_abc_discriminant_gcd_3 :=
  second_implication_chain_abc_discriminant_gcd_3 volume_asymptotic_formula_holds tail_volume_bound_abc_discriminant_gcd_2
    (first_implication_chain_result fiber_count_approximation_conclusion sum_approximates_volume_main integer_discriminant_set_finiteness)
    integer_discriminant_set_finiteness main_result_22 zeta_partial_sum_convergence_abc_discriminant_gcd_3

theorem lattice_point_count_bound_result : lattice_point_count_bound_abc_discriminant_gcd := main_theorem_prime_power_implies_lattice_point_bound prime_power_of_two_subexponential_abc_discriminant_gcd_2

end valuation_height_bounds_4.abc_discriminant_gcd
