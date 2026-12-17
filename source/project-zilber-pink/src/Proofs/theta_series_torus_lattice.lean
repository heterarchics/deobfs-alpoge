import Proofs.ultrametric_height_axioms
import Proofs.lie_subalgebra_bounded_degree
import Proofs.frame_prop_axioms

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField matrix_quadratic_form_bounds
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence definable_x lie_subalgebra_construction automorphic_data_structure_automorphic_equivariance_bounds bounded_degree_universal_property equal_rank_and_conjugation quotient_ker_one_minus_sigma_mod_range lie_algebra_padic_definitions height_bound_implications definable_lattice_transfer)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain (monotone_predicate_le bounded_growth_embeddings reduction_data_lie_adjugation_intertwining)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def good_field_condition (M : ℕ) (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) (X : ℝ) : Prop := T ∈ extended_siegel_domain g r ∧ FiniteDimensional ℚ k ∧ height_bounds_and_theta_series_approximation.epsilon_M M ∈ k ∧
  triangular_group_structure k (co M T) ∧ Module.finrank ℚ k ≤ X ∧ minimal_height_height_bounds_and_theta_series_approximation (scaling_factor_existence (co M T)) ≤ X
def smul_linear_map (T : triplet_structure (g + r)) (x : fin_g_coproduct g → ℝ) (m : Fin r → ℤ) : ℂ :=
  lower_tail_sup (delta_i T) x (abs_ev T *ᵥ bilinear_form_shift_operator.evaluate_over_D m) * ex (((fun j => (m j : ℂ)) ⬝ᵥ at_5 T *ᵥ fun j => (m j : ℂ)) / 2)
def scale_integer_matrix {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : Matrix m n ℚ := (q : ℚ)⁻¹ • z.map Int.cast
def Q_a_le_J (T : triplet_structure (g + r)) (v₀ : theta_series_lie_algebra.is_product_function g r ℚ) : triplet_structure r := at_5 T + real_cast_bound_at_level ((2 : ℝ)⁻¹ • make_tuple (map_to_real_x v₀) (abs_ev T))
def is_orthogonal_family (χ : neighborhood_structure r ℤ) (U : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) : Prop :=
  χ.IsSymm ∧ ∀ w ∈ U, ∀ w' ∈ U, (χ.map Int.cast * make_tuple w w').trace = 0
def stable_subspace_condition (τ : triplet_structure g) (v : theta_series_lie_algebra.is_product_function g r ℝ) (v₀ : theta_series_lie_algebra.is_product_function g r ℚ) (U : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) : Prop :=
  (∀ a ∈ matrix_quadratic_form_bounds.minimal_sub_object τ, ∀ w ∈ U, a * w ∈ U) ∧ v + map_to_real_x v₀ ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U ∧ ∀ φ : Fin r → matrix_over g ℚ, (∀ j, φ j ∈ bilinear_form_shift_operator.commutant_of_J (-cast_to_complex τ)) →
    (∃ b : fin_g_coproduct g → ℚ, ∑ j, toR (φ j) *ᵥ vᵀ j = fun i => (b i : ℝ)) → ∀ w ∈ U, ∑ j, φ j *ᵥ wᵀ j = 0
def lattice_symmetry_condition (s : triplet_structure r) (U : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) (s₀ : neighborhood_structure r ℚ) (L : Sub r) : Prop := s₀.IsSymm ∧ automorphic_data_structure_automorphic_equivariance_bounds L ∧
  (∀ w ∈ U, ∀ w' ∈ U, make_tuple w w' ∈ L) ∧ s + real_cast_bound_at_level (map_to_real_x s₀) ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L ∧ ∀ χ, is_orthogonal_family χ U →
    (∃ b : ℚ, (χ.map (Int.cast : ℤ → ℂ) * s).trace = (b : ℂ)) → ∀ S ∈ L, (χ.map Int.cast * S).trace = 0

def bounded_coefficient_existence_lie_algebra_height_and_submodule : Prop := ∀ g (c : ℝ), 0 < c → chain_threshold_structure fun M => ∃ e : ℕ, ∀ (τ : triplet_structure g) k η, hermite_reduction_conditions c τ → monotone_predicate_le M k τ → bounded_growth_embeddings M k τ η →
  let P := (Module.finrank ℚ k + η + 2) ^ e
  (∀ i j, |cast_to_complex τ i j| ≤ P) ∧ sum_of_diagonal_imaginary_parts τ ≤ P ∧ bilinear_form_shift_operator.choice_admissibility (bilinear_form_shift_operator.commutant_of_J (-cast_to_complex τ)) P ∧ ∃ 𝔩, reduction_data_lie_adjugation_intertwining 𝔩 τ ∧ bilinear_form_shift_operator.choice_admissibility (gaussian_sum_period_domain.approx_star 𝔩) P
def gl_n_over_l : Prop := ∀ g, chain_threshold_structure fun M => ∃ C : ℕ, ∀ (τ : triplet_structure g) k, monotone_predicate_le M k τ → ∃ k₁ : vector_field_and_frame_conditions, FiniteDimensional ℚ k₁ ∧ k ≤ k₁ ∧
  Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k ^ 2 ∧ ∀ r (v : theta_series_lie_algebra.is_product_function g r ℝ) k', k₁ ≤ k' →
    (∀ j, triangular_group_structure k' (definable_x (-J (Fin g) ℤ) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) M (vᵀ j))) → galois_solvability_via_matrix (-J (Fin g) ℤ) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) k' v
def prime_ideal_divisibility_tools : Prop := ∀ g, ∃ e : ℕ, ∀ r M, 4 ∣ M → 0 < M → ∀ T ∈ extended_siegel_domain g r, ∀ c₀, rational_theta_series M (delta_i T) c₀ ≠ 0 →
  ∀ (N n : ℕ) (x : fin_g_coproduct g → ℤ) (m : Fin r → ℤ), 0 < N → ∑ j, |m j| ≤ n → Le (e * (n ^ 2 + 1))
    ![smul_linear_map T (bilinear_form_shift_operator.apply_group_element_at_index N x) m / rational_theta_series M (delta_i T) c₀] ((fun p : Fin 2 × _ => ![1, 1 / 2] p.1 * scaling_factor_existence (co M T) p.2) ^ (e * (n ^ 2 + 1)))
def eigenvalue_existence_lie_algebra_height_and_submodule : Prop := ∀ g, chain_threshold_structure fun M => ∀ r, 0 < r → ∀ T ∈ extended_siegel_domain g r, ∀ (k : vector_field_and_frame_conditions) σ, height_bounds_and_theta_series_approximation.epsilon_M M ∈ k → triangular_group_structure k (co M T) → symplectic_structure k σ →
  ∃ u, compatible_isomorphism_structure σ T T u
def theta_value_rationality_bound : Prop := ∀ g r M, 0 < M → ∃ c : ℕ, ∀ (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] (N : ℕ) (𝓜 : Finset (Fin r → ℤ)),
  0 < N → (∀ σ, symplectic_structure k σ → ∃ u, compatible_isomorphism_structure σ T T u) → ∃ k' : vector_field_and_frame_conditions, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧
    ∀ c₀ x, ∀ m ∈ 𝓜, smul_linear_map T (bilinear_form_shift_operator.apply_group_element_at_index N x) m / rational_theta_series M (delta_i T) c₀ ∈ k'
def character_exponential_field_bound : Prop := ∀ g, chain_threshold_structure fun M => ∀ r, ∃ c : ℕ, ∀ (T : triplet_structure (g + r)) k (X : ℝ) (Y q : ℕ) v₀ U, good_field_condition M T k X →
  0 < q → q ≤ Y → bounded_rational_submodule U Y → (∀ w ∈ U, cast_to_complex (delta_i T) * map_to_real_x w ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U) → abs_ev T + map_to_real_x (scale_integer_matrix q v₀) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U → ∃ n : ℕ, 0 < n ∧ n ≤ (Y + 2) ^ c ∧
  ∀ χ : neighborhood_structure r ℤ, is_orthogonal_family χ U → (∀ i j, |χ i j| ≤ Y) → let β := ex (n * (χ.map Int.cast * Q_a_le_J T (scale_integer_matrix q v₀)).trace)
  ∃ k' : vector_field_and_frame_conditions, FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ β ∈ k' ∧
    minimal_height_height_bounds_and_theta_series_approximation ![1, β] ≤ (Y + 2) ^ c * (minimal_height_height_bounds_and_theta_series_approximation (scaling_factor_existence (co M T)) + 1)
def zero_sum_existence : Prop := ∀ g r m, ∃ c : ℕ, ∀ τ ∈ symm_implies g, ∀ (v : theta_series_lie_algebra.is_product_function g r ℝ) (ψ : Fin m → matrix_over g ℤ) (D : Fin m → ℕ) (X : ℕ),
  (∀ i j, |v i j| ≤ 1) → (∀ l, 0 < D l ∧ D l ≤ X ∧ omega_is_good (ψ l) ∈ bilinear_form_shift_operator.commutant_of_J (-cast_to_complex τ) ∧ ∀ i j, |ψ l i j| ≤ X) →
  bilinear_form_shift_operator.commutant_of_J (-cast_to_complex τ) ⊆ Submodule.span ℚ (Set.range fun l => omega_is_good (ψ l)) →
  projection_pair_data (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (omega_is_good (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ X →
  ∃ (q : ℕ) (v₀ : theta_series_lie_algebra.is_product_function g r ℤ) (U : _), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ c) ∧ bounded_rational_submodule U ((X + 2) ^ c) ∧
    stable_subspace_condition τ v (scale_integer_matrix q v₀) U
def main_rank_bound : Prop := ∀ g r, ∃ c : ℕ, ∀ (U : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) (X : ℕ), bounded_rational_submodule U X → ∃ χ : Fin (r * r) → neighborhood_structure r ℤ,
  (∀ l, is_orthogonal_family (χ l) U ∧ ∀ i j, |χ l i j| ≤ (X + 2) ^ c) ∧ ∀ (s : triplet_structure r) (Y n : ℕ), 0 < n → n ≤ Y → s.IsSymm → X ≤ Y → (∀ i j, |(s i j).re| ≤ Y) →
    projection_pair_data (replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) Y → ∃ (q : ℕ) (s₀ : neighborhood_structure r ℤ) (L : _), 0 < q ∧
      q ≤ (Y + 2) ^ c ∧ (∀ i j, |s₀ i j| ≤ (Y + 2) ^ c) ∧ bounded_rational_submodule L ((Y + 2) ^ c) ∧ lattice_symmetry_condition s U (scale_integer_matrix q s₀) L
def normalizer_membership_condition : Prop := ∀ g r, ∀ T ∈ extended_siegel_domain g r, ∀ v₀ U s₀ L, stable_subspace_condition (delta_i T) (abs_ev T) v₀ U → lattice_symmetry_condition (Q_a_le_J T v₀) U s₀ L →
  compatible_data (six_zero_instance 1 v₀ s₀) (theta_series_lie_algebra.minimal_sub_object T) (mk true (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) U L)
def normalizer_intersection_characterization : Prop := ∀ g r (τ : triplet_structure g) 𝔩 (U : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) L, reduction_data_lie_adjugation_intertwining 𝔩 τ → principal_element_conditions (matrix_quadratic_form_bounds.minimal_sub_object τ) U L → ∀ A,
  A ∈ (mk true (matrix_quadratic_form_bounds.minimal_sub_object τ) U L).normalizer ⊓ LieSubalgebra.lieSpan ℚ _ {A | is_block_upper_triangular A} ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L,
    A = submodule_of_sub c a v S ∧ anti_commutes_with_J a ∧ (∃ b ∈ 𝔩, a - b ∈ bilinear_form_shift_operator.commutant_of_J (-cast_to_complex τ)) ∧ ∀ w ∈ U, a * w ∈ U
def lie_submodule_bound : Prop := ∀ g r, ∃ c : ℕ, ∀ (𝔩 𝔢 : Submodule ℚ (matrix_over g ℚ)) (U : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) (L : Sub r) (X q q' : ℕ)
  (v₀ : theta_series_lie_algebra.is_product_function g r ℤ) (s₀ : neighborhood_structure r ℤ) (𝔥 : Lie (g + r)), bounded_rational_submodule 𝔩 X → bounded_rational_submodule 𝔢 X → bounded_rational_submodule U X → bounded_rational_submodule L X → 0 < q → q ≤ X → 0 < q' → q' ≤ X → (∀ i j, |v₀ i j| ≤ X) →
  (∀ i j, |s₀ i j| ≤ X) → s₀.IsSymm → (∀ A, A ∈ 𝔥 ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L, six_zero_instance 1 (scale_integer_matrix q v₀) (scale_integer_matrix q' s₀) * A *
    (six_zero_instance 1 (scale_integer_matrix q v₀) (scale_integer_matrix q' s₀))⁻¹ = submodule_of_sub c a v S ∧ anti_commutes_with_J a ∧ (∃ b ∈ 𝔩, a - b ∈ 𝔢) ∧ ∀ w ∈ U, a * w ∈ U) →
  bounded_rational_submodule 𝔥.toSubmodule ((X + 2) ^ c)
def lie_ideal_dimension_bounds : Prop := ∀ g (c : ℝ), 0 < c → chain_threshold_structure fun M => ∀ r, ∃ e : ℕ, ∀ (T : triplet_structure (g + r)) k (X : ℕ), bounded_element_condition c T → good_field_condition M T k X →
  ∃ (𝔩 : Lie g) (q : ℕ) (v₀ : theta_series_lie_algebra.is_product_function g r ℤ) (U : _), reduction_data_lie_adjugation_intertwining 𝔩 (delta_i T) ∧ bilinear_form_shift_operator.choice_admissibility (gaussian_sum_period_domain.approx_star 𝔩) ((X + 2) ^ e) ∧
    bilinear_form_shift_operator.choice_admissibility (bilinear_form_shift_operator.commutant_of_J (-cast_to_complex (delta_i T))) ((X + 2) ^ e) ∧ 0 < q ∧ q ≤ (X + 2) ^ e ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ e) ∧
    bounded_rational_submodule U ((X + 2) ^ e) ∧ stable_subspace_condition (delta_i T) (abs_ev T) (scale_integer_matrix q v₀) U

structure Ext : Prop where
  fr : gaussian_sum_period_domain.Frame
  l_fixes_vector_c : bilinear_form_shift_operator.uniform_scaling_bound
  iterate_ack_four_le_ack_six : bilinear_form_shift_operator.height_bound_thue_siegel
  weight_div_mul_left : seminorm_axioms ∧ symplectic_embedding_axioms ∧ orbit_decomposition_axioms ∧ complex_conjugation_axioms ∧ orbit_stabilizer_axioms ∧ symplectic_action_axioms_theta_series_lie_algebra ∧ stabilizer_classification_axioms
  bounded_integer_linear_systems_result : bounded_integer_linear_systems
  b : pushout_property ∧ germ_valuation_axioms ∧ lub_bound_property ∧ base_data_existence_prop ∧ measurable_bounded_measurable_bounded_integrability ∧ galois_equivariance_prop
  p_adic_main_theorem : approximation_extension_property_theta_series_lie_algebra ∧ relation_algebraic_properties_prop ∧ invariant_preservation_under_sigma
def ext_implies_lie_algebra_height_and_submodule_2 : Prop := Ext → bounded_coefficient_existence_lie_algebra_height_and_submodule
def ext_implies_lie_algebra_height_and_submodule_3 : Prop := Ext → gl_n_over_l
def hypotheses_implies_blowup_group_action_analytic_solution : Prop := Ext → lie_algebra_padic_definitions → reduced_theta_data → prime_ideal_divisibility_tools
def ext_implies_lie_algebra_height_and_submodule_5 : Prop := Ext → eigenvalue_existence_lie_algebra_height_and_submodule
def ext_implies_lie_algebra_height_and_submodule_6 : Prop := Ext → theta_value_rationality_bound
def ext_implies_character_exponential_bound_chain : Prop := Ext → quotient_ker_one_minus_sigma_mod_range → main_conjugation_result → universal_product_expansion_holds → submodule_matrix_factorization → prime_ideal_divisibility_tools → eigenvalue_existence_lie_algebra_height_and_submodule → theta_value_rationality_bound → character_exponential_field_bound
def ext_implies_lie_algebra_height_and_submodule_8 : Prop := Ext → quotient_ker_one_minus_sigma_mod_range → main_conjugation_result → height_bound_implications → universal_product_expansion_holds → product_structure_property → embedding_existence_property → height_transfer_under_map → basis_diagonalization → bounded_coefficient_existence_lie_algebra_height_and_submodule → gl_n_over_l → zero_sum_existence → lie_ideal_dimension_bounds
def ext_implies_lie_algebra_height_and_submodule_9 : Prop := Ext → quotient_ker_one_minus_sigma_mod_range → main_conjugation_result → replicate_row_bounded_scaling → character_exponential_field_bound → main_rank_bound → normalizer_membership_condition → normalizer_intersection_characterization → lie_submodule_bound → lie_ideal_dimension_bounds → bounded_degree_universal_property
def ext_implies_lie_algebra_height_and_submodule_10 : Prop := Ext → normalizer_intersection_characterization → equal_rank_and_conjugation

end theta_series_lie_algebra.lie_algebra_height_and_submodule
