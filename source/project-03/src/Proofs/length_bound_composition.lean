module
public import Proofs.height_bound_primitive_root
public import Proofs.main_height_bound
public import Proofs.discriminant_bound_error_term
public import Proofs.discriminant_log_bound
public import Proofs.height_bound_main_2
public import Proofs.abelian_surface_theta
public import Proofs.cone_property_theta_transforms
public import Proofs.galois_descent_chain

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.height_discriminant_degree_bounds

open NumberField Module

def good_sequence_condition_height_discriminant_degree_bounds (L : ℕ → ℕ) (δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < b g M ∧ lower_bound_on_supremum g M (b g M) ∧ algebraic_independence_rank_property g M hM (δ g M) ∧
      injectivity_property_holds g M hM

theorem mult_matrix_compose_with_length {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {C₂ : ℕ → ℕ → ℕ → ℝ} (h₁ : height_bound_with_constants M₁ C₁) (h₂ : height_bound_property_height_discriminant_degree_bounds L C₂) :
    height_bound_with_primitive_root_gaussian_theta_transformations_3 (fun g n => M₁ g n * L g) (fun g n M d => C₁ g n M d + ⌈C₂ g M d⌉₊) := by
  intro g n
  obtain ⟨hp₁, h₁'⟩ := h₁ g n
  obtain ⟨hp₂, h₂'⟩ := h₂ g
  refine ⟨Nat.mul_pos hp₁ hp₂, fun M hM hdvd d τ hτ K _ _ i y hd hy hζ h_ih_result_5 F _ _ ρ hρ m hm => ?_⟩
  have a₁ := h₁' M hM ((dvd_mul_right _ _).trans hdvd) d τ hτ K i y hd hy
  have a₂ := h₂' M hM ((dvd_mul_left _ _).trans hdvd) d τ hτ K i y hd hy hζ h_ih_result_5 F ρ hρ m hm
  refine a₂.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hc := Nat.le_ceil (C₂ g M d)
  push_cast
  linarith

theorem product_length_bound_property {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hP : level_function_existence L₁ N) (hT : good_sequence_condition_height_discriminant_degree_bounds L₂ δ b) (hR : ∀ g, 0 < R g)
    (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → range_membership_from_ae_constancy g M hM) :
    level_function_with_bounds (fun g => L₁ g * L₂ g * R g) N δ b := by
  intro g
  obtain ⟨hp₁, h₁⟩ := hP g
  obtain ⟨hp₂, h₂⟩ := hT g
  refine ⟨Nat.mul_pos (Nat.mul_pos hp₁ hp₂) (hR g), fun M hM hdvd => ?_⟩
  have d₁ : L₁ g ∣ M := (Dvd.intro (L₂ g * R g) (by ring)).trans hdvd
  have d₂ : L₂ g ∣ M := (Dvd.intro (L₁ g * R g) (by ring)).trans hdvd
  have d₃ : R g ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  obtain ⟨hN, h_remainder_19⟩ := h₁ M hM d₁
  obtain ⟨hb, h_last_component_9, algebraic_input, h_last_5⟩ := h₂ M hM d₂
  exact ⟨hN, hb, h_remainder_19, h_last_component_9, hC g M hM d₃, algebraic_input, h_last_5⟩


theorem square_length_satisfies_bound {L : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hIn : level_function_with_bounds L N δ b) :
    height_bound_property_height_discriminant_degree_bounds (fun g => L g * L g) (counting_error_term N δ b) :=
  combined_height_bound_main_result L L N δ b hIn (fun g => (hIn g).1) fun g M hM hd =>
    modular_inverse_implies_coprime_gaussian_theta_transformations_3 g M hM ((hIn g).2 M hM hd).2.2.2.2.1

theorem matrix_times_squared_length_bound {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hθ : height_bound_with_constants M₁ C₁) (hIn : level_function_with_bounds L N δ b) :
    height_bound_with_primitive_root_gaussian_theta_transformations_3 (fun g n => M₁ g n * (L g * L g))
      (fun g n M d => C₁ g n M d + ⌈counting_error_term N δ b g M d⌉₊) :=
  mult_matrix_compose_with_length hθ (square_length_satisfies_bound hIn)

theorem main_composition_with_divisor {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ} (hθ : height_bound_with_constants M₁ C₁)
    (hIn : level_function_with_bounds L N δ b) (hD : galois_extension_degree_bound D) (hb : theta_ratio_linear_combination_property)
    (hgen : homogeneous_rational_function_property_gaussian_theta_transformations_2) (homog_vanishing : dense_preimage_property) :
    height_bound_with_density (explicit_height_constant_height_discriminant_degree_bounds (fun g n => M₁ g n * (L g * L g))
      (fun g n M d => C₁ g n M d + ⌈counting_error_term N δ b g M d⌉₊) D discriminant_error_term) := by
  have h₅ : integrality_range_property := integrality_range_property_theorem
  have mem_v_all := degree_trivialization_implies_linear_independence tensor_product_is_domain_alias
    (domain_degree_implies_base_changed_transcendence_bound tensor_product_is_domain_alias main_krull_dim_trdeg_theorem)
    (main_implication_chain_holds_gaussian_theta_transformations differentiable_implies_strict_fderiv_gaussian_theta_transformations_2
      nonvanishing_fderiv_on_affine_open_gaussian_theta_transformations_3)
  have boolean_component_weight := global_analytic_independence_property_gaussian_theta_transformations_3 homog_vanishing density_implies_approximation_gaussian_theta_transformations_3
    (density_implies_uniqueness_instance homog_vanishing)
    (function_independence_implies_coefficient_independence_gaussian_theta_transformations_3 (linear_independence_implies_function_independence mem_v_all))
  exact main_height_bound_theorem _ _ _ _ (matrix_times_squared_length_bound hθ hIn) hD
    (main_result_82 differentiability_of_periodic_function_holds evaluation_ideal_is_prime_gaussian_theta_transformations_4
      zero_monomial_not_in_ideal_gaussian_theta_transformations_3 boolean_component_weight hb hgen h₅)
    (height_lower_bound_from_lifting_and_scaling height_lower_bound_main_result_gaussian_theta_transformations main_result_gaussian_theta_transformations_25
      embedding_sum_scaling_holds
      (height_bound_under_morphism_from_scaling local_factor_scaling_theorem height_one_spectrum_fundamental_identity_gaussian_theta_transformations))
    discriminant_bound_with_explicit_error_gaussian_theta_transformations h₅
    (main_implication_chain_two_gaussian_theta_transformations_2 differentiability_of_periodic_function_holds homogeneous_components_belong_to_ideal boolean_component_weight
      hb h₅)

theorem main_composition_triple_product {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L₁ L₂ R : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ} (hθ : height_bound_with_constants M₁ C₁)
    (hP : level_function_existence L₁ N) (hT : good_sequence_condition_height_discriminant_degree_bounds L₂ δ b) (hR : ∀ g, 0 < R g)
    (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → range_membership_from_ae_constancy g M hM)
    (hD : galois_extension_degree_bound D) (hb : theta_ratio_linear_combination_property) (hgen : homogeneous_rational_function_property_gaussian_theta_transformations_2)
    (homog_vanishing : dense_preimage_property) :
    height_bound_with_density (explicit_height_constant_height_discriminant_degree_bounds
      (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈counting_error_term N δ b g M d⌉₊) D discriminant_error_term) :=
  main_composition_with_divisor hθ (product_length_bound_property hP hT hR hC) hD hb hgen homog_vanishing

theorem scaled_matrix_bound_property {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {D : ℕ → ℕ → ℕ → ℕ} (hθ : height_bound_with_constants M₁ C₁) (hA : field_extension_existence_property D) :
    log_height_bound_property_height_discriminant_degree_bounds (fun g n => 8 * M₁ (8 * g) n) D
      (explicit_height_bound_formula_height_discriminant_degree_bounds C₁ D fun D _ => two_log_factorial D) :=
  main_height_bound_theorem_height_discriminant_degree_bounds_3 height_bound_implication_main log_factorial_discriminant_bound_main hθ hA

def full_bound_property (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  height_bound_with_density C ∧ existence_of_bounded_height_element ∧ uniqueness_of_height_for_abelian_variety

theorem full_bound_property_triple_product {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ}
    (hθ : height_bound_with_constants M₁ C₁) (hP : level_function_existence L₁ N) (hT : good_sequence_condition_height_discriminant_degree_bounds L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → range_membership_from_ae_constancy g M hM)
    (hD : galois_extension_degree_bound D) (hb : theta_ratio_linear_combination_property) (hgen : homogeneous_rational_function_property_gaussian_theta_transformations_2)
    (homog_vanishing : dense_preimage_property) (theta_spanning : existence_of_bounded_height_element) (abelian_variety_unique : uniqueness_of_height_for_abelian_variety) :
    full_bound_property (explicit_height_constant_height_discriminant_degree_bounds
      (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈counting_error_term N δ b g M d⌉₊) D discriminant_error_term) :=
  ⟨main_composition_triple_product hθ hP hT hR hC hD hb hgen homog_vanishing, theta_spanning, abelian_variety_unique⟩

end bounded_height_framework.gaussian_theta_transformations.height_discriminant_degree_bounds
