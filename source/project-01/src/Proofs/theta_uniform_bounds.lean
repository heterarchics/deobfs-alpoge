module
public import Proofs.galois_degree_discriminant_bound
public import Proofs.gaussian_theta_transform_3
public import Proofs.jacobian_vanishing_ideal
public import Proofs.symplectic_theta_conjecture
public import Proofs.gaussian_theta_transitivity
public import Proofs.theta_series_nonvanishing_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

open MvPolynomial Matrix

variable {g M : ℕ}

def closure_membership_criterion_height_discriminant_degree_bounds (g M : ℕ) : Prop :=
  ∀ x ∈ closure (parametric_solution_set g M),
    (∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧
      eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) ≠ 0) →
    (∃ c : derivation_rank_kernel_structure g M, x (Sum.inr c) ≠ 0) → x ∈ parametric_solution_set g M

def nonvanishing_theta_solution_existence (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ →
    ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → derivation_rank_kernel_structure g M, extended_jacobian_determinant M τ z I ≠ 0

def uniform_bound_and_exponential_decay (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ →
      (∃ c' : derivation_rank_kernel_structure g M, δ ≤ ‖theta_series_zero_linear_term M τ c'‖) ∧
      (∀ c' : derivation_rank_kernel_structure g M, ‖theta_series_zero_linear_term M τ c'‖ ≤ C) ∧
      ∀ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T →
        ‖eval (eval_tau_at_c M τ) (product_of_variables_gaussian_theta_transformations T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def quadratic_relation_preservation (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → symmetric_positive_definite_complex_matrix τ' →
    (∀ p q, theta_proportional_gaussian_theta_transformations_3 2 τ τ' (combined_index_map τ M p q) (combined_index_map τ' M p q)) →
      ∀ z, ∃ z', theta_proportional_gaussian_theta_transformations_3 2 τ τ' z z'

def symplectic_equivalence_implies_matrix_transform (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → symmetric_positive_definite_complex_matrix τ' → theta_proportional_gaussian_theta_transformations_2 M τ τ' →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      congruent_identity_mod_n (M * 2) γ ∧ τ' = numerator_block γ τ

def level_M_relation_preservation (g M : ℕ) : Prop :=
  ∀ τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ₁ → symmetric_positive_definite_complex_matrix τ₂ → theta_proportional_gaussian_theta_transformations_2 M τ₁ τ₂ →
    ∀ z, ∃ z', theta_proportional_gaussian_theta_transformations_3 M τ₁ τ₂ z z'

def homogeneous_vanishing_implies_proportionality (k : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < k g ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ y : derivation_rank_kernel_structure g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (derivation_rank_kernel_structure g 2) ℂ, G.IsHomogeneous (k g) →
        (∀ z, eval (theta_function_gaussian_theta_transformations_3 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • theta_function_gaussian_theta_transformations_3 2 τ z

def uniform_vanishing_bound_height_discriminant_degree_bounds (m : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → 0 < m g N k ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (derivation_rank_kernel_structure g N) ℂ), symmetric_positive_definite_complex_matrix τ →
      G.IsHomogeneous k →
      (∀ p q, eval (theta_function_gaussian_theta_transformations_3 N τ (combined_index_map τ (m g N k) p q)) G = 0) →
        ∀ z, eval (theta_function_gaussian_theta_transformations_3 N τ z) G = 0

def symplectic_factorization_with_scalar (K : ℕ → ℕ → ℕ) : Prop :=
  ∀ g N : ℕ, 2 ≤ N → 0 < K g N ∧ ∀ M : ℕ, 0 < M → K g N ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      congruent_identity_mod_n (M * N) γ → ∃ ε : derivation_rank_kernel_structure g M → ℂ,
        (∀ c c', congruent_mod_M_over_N M N c c' → ε c = ε c') ∧
        ∀ τ, symmetric_positive_definite_complex_matrix τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) (A *ᵥ z) c = h z * ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c

def level_function_implies_zero_locus_membership (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → zero_locus_membership_height_discriminant_degree_bounds g M

def implies_height_discriminant_degree_bounds_2 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → level_M_relation_preservation g M

def level_function_implies_twisted_period_equivalence (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → twisted_period_equivalence g M hM

def composite_bound_formula_height_discriminant_degree_bounds (L B B' : ℕ → ℕ) (g : ℕ) : ℕ :=
  L g * (2 * max (B g) 1) * (4 * max (B' g) 1)

def lcm_bound_expression (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ) (g : ℕ) : ℕ :=
  Nat.lcm (2 * m g 2 (k g)) (K g 2)

def double_lcm_bound (L L' : ℕ → ℕ) (g : ℕ) : ℕ :=
  2 * Nat.lcm 4 (Nat.lcm (L g) (L' g))

def is_doubling_map_symplectic_property : Prop :=
  symplectic_factorization_with_scalar fun _ N => 2 * N

def main_divisibility_implication : Prop :=
  theta_modular_transformation_gaussian_theta_transformations_3 → theta_nonvanishing_gaussian_theta_transformations_5 → theta_equiv_is_affine →
    two_congruence_implies_lattice_membership → theta_equiv_implies_symplectic → nonvanishing_theta_coefficient →
    ∀ (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ), homogeneous_vanishing_implies_proportionality k →
      uniform_vanishing_bound_height_discriminant_degree_bounds m → symplectic_factorization_with_scalar K →
      ∀ g M : ℕ, 0 < M → 2 * m g 2 (k g) ∣ M → K g 2 ∣ M → level_M_relation_preservation g M

def eventual_divisibility_by_2max : Prop :=
  symplectic_action_well_definedness → theta_transform_conjecture → local_smoothness_prop →
    ∀ (g : ℕ) (c : ℝ) (B : ℕ), 0 < c → symplectic_reduction_property g c →
      (∀ M : ℕ, B ≤ M → nonvanishing_theta_solution_existence g c M) →
      ∀ M : ℕ, 0 < M → 2 * max B 1 ∣ M → index_map_existence g M

def eventual_divisibility_by_4max : Prop :=
  symplectic_action_well_definedness → theta_transform_conjecture → local_smoothness_prop →
    level_two_nonvanishing_gaussian_theta_transformations →
    ∀ (g : ℕ) (c : ℝ) (B : ℕ), 0 < c → symplectic_reduction_property g c →
      (∀ M : ℕ, B ≤ M → uniform_bound_and_exponential_decay g c M) →
      ∀ M : ℕ, 0 < M → 4 * max B 1 ∣ M → closure_membership_criterion_height_discriminant_degree_bounds g M

def combined_properties_implication_height_discriminant_degree_bounds : Prop :=
  ideal_primality_prop → ideal_generation_prop → theta_local_analyticity → local_smoothness_prop →
    generic_smoothness_property → zero_locus_density_property → covering_space_connected →
    local_parametrization_property_gaussian_theta_transformations →
    ∀ g M : ℕ, 0 < M → frame_existence_height_discriminant_degree_bounds g M → index_map_existence g M →
      closure_membership_criterion_height_discriminant_degree_bounds g M → zero_locus_membership_height_discriminant_degree_bounds g M

def four_div_implies_target : Prop :=
  nonvanishing_on_divisible_level → finset_preservation_under_sigma → theta_nonvanishing_gaussian_theta_transformations_5 → norm_and_identity_conditions →
    ∀ (g M : ℕ) (hM : 0 < M), 4 ∣ M → zero_locus_membership_height_discriminant_degree_bounds g M → level_M_relation_preservation g M →
      vanishing_of_twisted_eval g M hM → proportional_twist_relation g M hM

def triple_bound_convergence : Prop :=
  eventual_divisibility_by_2max → eventual_divisibility_by_4max → combined_properties_implication_height_discriminant_degree_bounds →
  ideal_generation_prop →
    ∀ (L B B' : ℕ → ℕ) (c : ℕ → ℝ),
      (∀ g, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → frame_existence_height_discriminant_degree_bounds g M) →
      positive_sequence_with_symplectic_property_height_discriminant_degree_bounds c →
      (∀ g M : ℕ, B g ≤ M → nonvanishing_theta_solution_existence g (c g) M) →
      (∀ g M : ℕ, B' g ≤ M → uniform_bound_and_exponential_decay g (c g) M) →
      level_function_implies_zero_locus_membership (composite_bound_formula_height_discriminant_degree_bounds L B B')

def lcm_bound_satisfies_property_height_discriminant_degree_bounds : Prop :=
  four_div_implies_target → prime_ideal_condition → transcendence_degree_exact → theta_nonvanishing_gaussian_theta_transformations_5 →
    ∀ L L' : ℕ → ℕ, level_function_implies_zero_locus_membership L → implies_height_discriminant_degree_bounds_2 L' →
      level_function_implies_twisted_period_equivalence (double_lcm_bound L L')

end bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds
