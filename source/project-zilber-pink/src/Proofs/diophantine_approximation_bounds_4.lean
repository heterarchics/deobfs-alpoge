import Proofs.level_bound_cardinality
import Proofs.rational_matrix_clearable
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open matrix_quadratic_form_bounds
def hypothesis_structure_nonzero_weights (g M : ℕ) : Prop := ∃ c 𝒯, theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c 𝒯
def polynomial_set_condition : Prop := ∀ g R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ c : ℝ, c⁻¹ ≤ approximation_growth_bounds.E 1 R₀ ∧ 0 < c ∧
  ∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ)
end theta_series_lie_algebra.derivation_eval_structure
section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def derivation_eval_structure.linear_systems_statement : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
end theta_series_lie_algebra
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex NumberField
open bilinear_form_shift_operator (exp_decay_factor alternating_bilinear_form_siegel_parabolic_covering norm_sq_of_bounded_degree evaluate_over_D apply_group_element_at_index structure_morphism_data section_retraction_structure smooth_decay_condition four_theta_identity_degree_g unit_factor_two extremal_vector_structure Dual)
def height_function_statement : Prop := ∃ e : ℕ, e ≤ 6 ∧ ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), bounded_by_s_class j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
end
section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField matrix_quadratic_form_bounds
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence definable_x lie_subalgebra_construction automorphic_data_structure_automorphic_equivariance_bounds bounded_degree_universal_property equal_rank_and_conjugation quotient_ker_one_minus_sigma_mod_range lie_algebra_padic_definitions height_bound_implications definable_lattice_transfer)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain (monotone_predicate_le bounded_growth_embeddings reduction_data_lie_adjugation_intertwining)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def transcendence_measure_statement : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ e : ℕ, e ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ r M, 4 ∣ M → 0 < M → ∀ T ∈ extended_siegel_domain g r, ∀ c₀, rational_theta_series M (delta_i T) c₀ ≠ 0 →
  ∀ (N n : ℕ) (x : fin_g_coproduct g → ℤ) (m : Fin r → ℤ), 0 < N → ∑ j, |m j| ≤ n → Le (e * (n ^ 2 + 1))
    ![smul_linear_map T (bilinear_form_shift_operator.apply_group_element_at_index N x) m / rational_theta_series M (delta_i T) c₀] ((fun p : Fin 2 × _ => ![1, 1 / 2] p.1 * scaling_factor_existence (co M T) p.2) ^ (e * (n ^ 2 + 1)))
def field_extension_statement : Prop := ∀ g r M, 0 < M → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] (N : ℕ) (𝓜 : Finset (Fin r → ℤ)),
  0 < N → (∀ σ, symplectic_structure k σ → ∃ u, compatible_isomorphism_structure σ T T u) → ∃ k' : vector_field_and_frame_conditions, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧
    ∀ c₀ x, ∀ m ∈ 𝓜, smul_linear_map T (bilinear_form_shift_operator.apply_group_element_at_index N x) m / rational_theta_series M (delta_i T) c₀ ∈ k'
def trace_field_statement : Prop := ∀ g, ∀ M, derivation_eval_structure.hypothesis_structure_nonzero_weights g M → ∀ r, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 3 R₀ ∧
  ∀ (T : triplet_structure (g + r)) k (X : ℝ) (Y q : ℕ) v₀ U, good_field_condition M T k X →
  0 < q → q ≤ Y → bounded_rational_submodule U Y → (∀ w ∈ U, cast_to_complex (delta_i T) * map_to_real_x w ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U) → abs_ev T + map_to_real_x (scale_integer_matrix q v₀) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U → ∃ n : ℕ, 0 < n ∧ n ≤ (Y + 2) ^ c ∧
  ∀ χ : neighborhood_structure r ℤ, is_orthogonal_family χ U → (∀ i j, |χ i j| ≤ Y) → let β := ex (n * (χ.map Int.cast * Q_a_le_J T (scale_integer_matrix q v₀)).trace)
  ∃ k' : vector_field_and_frame_conditions, FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ β ∈ k' ∧
    minimal_height_height_bounds_and_theta_series_approximation ![1, β] ≤ (Y + 2) ^ c * (minimal_height_height_bounds_and_theta_series_approximation (scaling_factor_existence (co M T)) + 1)
end theta_series_lie_algebra.lie_algebra_height_and_submodule
end
section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property bounded_by_X descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
def symplectic_idempotent_statement : Prop := ∀ g, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (X : ℕ) (ε : matrix_over g ℚ), theta_function_properties_trace_identities_and_valuation_bounds X ε → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε →
  ∃ k ≤ g, ∃ α ∈ symplecticGroup (Fin g) ℚ, theta_function_properties_trace_identities_and_valuation_bounds ((X + 2) ^ c) α ∧
    α * ε = diagonal (fun i : fin_g_coproduct g => if k ≤ ((Sum.elim id id i : Fin g) : ℕ) then 1 else 0) * α
def symplectic_decomposition_statement : Prop := ∀ g r, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 5 R₀ ∧
  ∀ (α : matrix_over (g + r) ℚ) D, stabilizes_low_vectors α → is_clearable_by_scaling D α → ∃ γ, fixes_low_vectors γ ∧ theta_function_properties_trace_identities_and_valuation_bounds ((D + 2) ^ c) (omega_is_good γ.1 * α)
def symplectic_equivalence_statement : Prop := ∀ g r, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 7 R₀ ∧
  ∀ (α α' : matrix_over (g + r) ℚ) (D : ℕ) (𝔲 : Sub r) (Y : ℝ) T T', stabilizes_low_vectors α → stabilizes_low_vectors α' → is_clearable_by_scaling D α →
  is_clearable_by_scaling D α' → automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → lie_algebra_approximation_property 𝔲 Y T T' → lie_algebra_approximation_property 𝔲 ((D + Y + 2) ^ c) (mobius_transform_matrix_quadratic_form_bounds α T) (mobius_transform_matrix_quadratic_form_bounds α' T')
def symmetric_matrix_trace_ideal_bound : Prop := ∀ r, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 4 R₀ ∧
  ∀ (L : Sub r) (Y : ℕ), automorphic_data_structure_automorphic_equivariance_bounds L → bounded_rational_submodule L Y → ∃ (D : ℕ) (χ : Fin r → Fin r → neighborhood_structure r ℤ), 0 < D ∧
  D ≤ (Y + 2) ^ c ∧ (∀ i j, (χ i j).IsSymm ∧ χ i j = χ j i ∧ (∀ a b, |χ i j a b| ≤ (Y + 2) ^ c) ∧
    ∀ S ∈ L, ((χ i j).map (Int.cast : ℤ → ℚ) * S).trace = 0) ∧ ∀ (K : Type) [Field K] [CharZero K] (s : neighborhood_structure r K), s.IsSymm →
      (D : K) • s - (of fun i j => ((χ i j).map (Int.cast : ℤ → K) * s).trace) ∈ extend_scalars_submodule_theta_series_lie_algebra K L
def submodule_diophantine_approximation_bound : Prop := ∀ g r, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ τ ∈ symm_implies g, ∀ (B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) (Y : ℕ), bounded_rational_submodule B Y →
  (∀ w ∈ B, cast_to_complex τ * map_to_real_x w ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B) → ∃ D P, D ≤ (Y + 2) ^ c ∧ trace_equality_condition τ D P ∧ ∀ w, w ∈ B ↔ symplectic_structure D P w
def lie_algebra_submodule_approximation_bound : Prop := ∀ g r, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 11 R₀ ∧
  ∀ τ ∈ symm_implies g, ∀ D (P : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ), trace_equality_condition τ D P →
  ∃ (γ : multiplicative_submultiplicative g) (𝔨 : Lie g) (B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)), matrix_quadratic_form_bounds.good_sequence_properties 𝔨 (multiplicative_action_instance γ.1 τ) ∧ (∀ a ∈ 𝔨, ∀ w ∈ B, a * w ∈ B) ∧
    bounded_rational_submodule 𝔨.toSubmodule ((D + 2) ^ c) ∧ bounded_rational_submodule B ((D + 2) ^ c) ∧ ∀ w : theta_series_lie_algebra.is_product_function g r ℚ, omega_is_good γ.1 * w ∈ B ↔ symplectic_structure D P w
def automorphic_triple_product_bound : Prop := ∀ g r, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 12 R₀ ∧
  ∀ σ (T T' : triplet_structure (g + r)) u (Y : ℕ) 𝔨 B L, compatible_isomorphism_structure σ T T' u → bounded_lie_submodule_condition Y 𝔨 B L →
  theta_series_lie_algebra.good_sequence_properties (mk true 𝔨 B L) T → ∃ β D h_finite_sub B', stabilizes_low_vectors β ∧ is_clearable_by_scaling D β ∧ D ≤ (Y + 2) ^ c ∧ bounded_lie_submodule_condition ((Y + 2) ^ c) h_finite_sub B' L ∧
    theta_series_lie_algebra.good_sequence_properties (mk true h_finite_sub B' L) (mobius_transform_matrix_quadratic_form_bounds β T')
def existence_of_generator : Prop := ∀ g r, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 2 R₀ ∧
  ∀ X : ℝ, ∀ T ∈ extended_siegel_domain g r, bounded_by_X X T → ∃ (g₀ g₁ Y : ℕ) (h : g = g₀ + g₁), 0 < g₁ ∧
  (Y : ℝ) ≤ (X + 2) ^ c ∧ decomposition_existence_structure_compatibility_and_submodule_decomposition Y (h ▸ T : triplet_structure ((g₀ + g₁) + r))
def maa_point_existence : Prop := ∀ g, ∀ M, derivation_eval_structure.hypothesis_structure_nonzero_weights g M → ∀ r (T : triplet_structure (g + r)) k σ, minimal_idempotent_structure M T k → lie_algebra_height_and_submodule.symplectic_structure k σ → ∃ u, compatible_isomorphism_structure σ T T u
def cohomological_dimension_growth_bound : Prop := ∀ g, ∀ M, derivation_eval_structure.hypothesis_structure_nonzero_weights g M → ∀ r, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 3 R₀ ∧
  ∀ (T : triplet_structure (g + r)) k α D, minimal_idempotent_structure M T k → stabilizes_low_vectors α → is_clearable_by_scaling D α → ∃ k', k ≤ k' ∧
  Module.finrank ℚ k' ≤ Module.finrank ℚ k * (D + 2) ^ c ∧ minimal_idempotent_structure M (mobius_transform_matrix_quadratic_form_bounds α T) k' ∧
    minimal_height_height_bounds_and_theta_series_approximation (co M (mobius_transform_matrix_quadratic_form_bounds α T)) ≤ (D + 2) ^ c * (minimal_height_height_bounds_and_theta_series_approximation (co M T) + 1)
def shifted_cohomological_bound : Prop := ∀ g₁, ∀ M, derivation_eval_structure.hypothesis_structure_nonzero_weights g₁ M → ∀ g₀ r, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g₀ ≤ R₀ → g₁ ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 5 R₀ ∧
  ∀ T₀ ∈ extended_siegel_domain g₀ r, ∀ T₁ ∈ extended_siegel_domain g₁ r, ∀ k (Y : ℕ) 𝔨 B L,
  minimal_idempotent_structure M (combine_tori T₀ T₁) k → bounded_lie_submodule_condition Y 𝔨 B L → matrix_quadratic_form_bounds.good_sequence_properties 𝔨 (delta_i T₁) → abs_ev T₁ ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B → ∃ (S : triplet_structure r) (k' : vector_field_and_frame_conditions), S.IsSymm ∧
    at_5 T₁ - S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ minimal_idempotent_structure M (T₀ + corner_pair g₀ S) k' ∧
    minimal_height_height_bounds_and_theta_series_approximation (co M (T₀ + corner_pair g₀ S)) ≤ (Y + 2) ^ c * (minimal_height_height_bounds_and_theta_series_approximation (co M (combine_tori T₀ T₁)) + 1)
end theta_series_lie_algebra.derivation_eval_structure
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds NumberField Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t bounded_rational_point fraction_ring_embedding lift_zmod_equidistribution_approximation filter_add_step compatible_family_truncated_gauge_approximation sub_module_closure_inductive bounded_prime_ideal analytic_function_algebraic_dependence exponential_growth_rate integrated)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}
def inductive_height_descent_bound : Prop := ∀ g, ∀ M, (∀ a ≤ g, derivation_eval_structure.hypothesis_structure_nonzero_weights a M) → ∀ r, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 14 R₀ ∧
  ∀ (X : ℝ) (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y, 2 ≤ X →
  family_of_points M T k y → bounded_by_X X T → ∃ g₀ < g, ∃ (T₀ : triplet_structure (g₀ + r)) (theta_series_sub : Sub r) (k₀ : vector_field_and_frame_conditions) (_ : NumberField k₀) (y₀ : _ → k₀), k ≤ k₀ ∧
    (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c * Module.finrank ℚ k ∧ family_of_points M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c * (ht y + 1) ∧ automorphic_data_structure_automorphic_equivariance_bounds theta_series_sub ∧
    ∀ (σ : ℂ ≃+* ℂ) T' union_finset 𝔲 (Y : ℝ), automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → σ (height_bounds_and_theta_series_approximation.epsilon_M M) = height_bounds_and_theta_series_approximation.epsilon_M M → F.filtered_module_data (extended_siegel_domain g r) (theta_series_lie_algebra.co M) σ T T' →
      F.filtered_module_data (extended_siegel_domain g₀ r) (theta_series_lie_algebra.co M) σ T₀ union_finset → lie_algebra_approximation_property (𝔲 ⊔ theta_series_sub) Y union_finset T₀ → lie_algebra_approximation_property 𝔲 ((X + Y) ^ c) T' T
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
end
