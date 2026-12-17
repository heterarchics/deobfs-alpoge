import Proofs.bilinear_form_shift_operator
import Proofs.quadratic_form_bounds_7

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.gaussian_sum_period_domain
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev vector_field_and_frame_conditions := IntermediateField ℚ ℂ
abbrev approx_star (𝔩 : Lie g) : Set (matrix_over g ℚ) := (𝔩 : Set (matrix_over g ℚ))
def theta_series_sum_theta_series_lie_algebra (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def monotone_predicate_le (M : ℕ) (k : vector_field_and_frame_conditions) (τ : triplet_structure g) : Prop := τ ∈ symm_implies g ∧ FiniteDimensional ℚ k ∧
  ex (1 / (8 * M ^ 2)) ∈ k ∧ ∀ c₀ c, growth_factor_growth_sequence_moments M c₀ τ c ∈ k
def bounded_growth_embeddings (M : ℕ) (k : vector_field_and_frame_conditions) (τ : triplet_structure g) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * rational_theta_series M τ i ∈ k ∧ IsIntegral ℤ (s * rational_theta_series M τ i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * rational_theta_series M τ i)‖ ≤ Real.exp η
def stabilizer_of_coloring (k : vector_field_and_frame_conditions) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ k, σ a = a
def lie_subalgebra_closed_under_commutators (𝔥 : Lie g) (τ : triplet_structure g) : Prop := good_sequence_properties 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ minimal_sub_object τ
def bound_predicate (τ : triplet_structure g) (N : ℕ) : Prop := ∃ 𝔥, lie_subalgebra_closed_under_commutators 𝔥 τ ∧ valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔥) N
def reduction_data_lie_adjugation_intertwining (𝔩 : Lie g) (τ : triplet_structure g) : Prop := stewart_theorem_identity 𝔩 τ ∧ 𝔩 ≤ minimal_sub_object τ ∧ shifted_set 𝔩 τ = shifted_set (minimal_sub_object τ) τ
def root_data_structure (𝔫 : Lie g) (t : matrix_over g ℤ) (τ : triplet_structure g) : Prop := omega_is_good t ∈ 𝔫 ∧
  ∀ A ∈ 𝔫, A * omega_is_good t = omega_is_good t * A → cast_to_complex τ * toR A = toR A * cast_to_complex τ

def bounded_N_property : Prop := ∀ g, chain_threshold_structure fun M => ∃ c : ℕ, ∀ (τ : triplet_structure g) k η, monotone_predicate_le M k τ → bounded_growth_embeddings M k τ η →
  ∃ N, bound_predicate τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def subspace_reduction : Prop := ∀ g, chain_threshold_structure fun M => ∃ c : ℕ, ∀ (τ : triplet_structure g) k 𝔫 X, monotone_predicate_le M k τ → stewart_theorem_identity 𝔫 τ → 𝔫 ≤ minimal_sub_object τ → 𝔫 ≠ ⊥ →
  valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔫) X → ∃ (τ₁ : triplet_structure g) (k₁ : vector_field_and_frame_conditions), monotone_predicate_le M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (minimal_sub_object τ₁) < Module.finrank ℚ (minimal_sub_object τ) ∧ ∀ N₁, bound_predicate τ₁ N₁ → ∃ N, bound_predicate τ N ∧ N ≤ (X + N₁ + 2) ^ c
def number_theoretic_transfer : Prop := ∀ g, chain_threshold_structure fun M => ∃ c : ℕ, ∀ (τ : triplet_structure g) k N, monotone_predicate_le M k τ → bound_predicate τ N →
  bounded_growth_embeddings M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    bilinear_form_shift_operator.closed_under_commutators (approx_star 𝔫) ∧ 𝔫 ≤ minimal_sub_object τ ∧ compatible_tau_lie 𝔫 τ ∧ valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c

def D_one_le_D : Prop := ∀ g, ∀ τ ∈ symm_implies g, bilinear_form_shift_operator.smooth_decay_condition (-J (Fin g) ℤ) (-cast_to_complex τ) (theta_series_sum_theta_series_lie_algebra τ)
def standard_and_rational_evaluation : Prop := ∀ g, bilinear_form_shift_operator.Std (-J (Fin g) ℤ) ∧ ∀ τ ∈ symm_implies g, bilinear_form_shift_operator.section_retraction_structure (-J (Fin g) ℤ) (-cast_to_complex τ) (theta_series_sum_theta_series_lie_algebra τ) ∧
  ∀ y : fin_g_coproduct g → ℚ, theta_series_sum_theta_series_lie_algebra τ (fun i => (y i : ℝ)) = coefficient_true_branch τ y
def poly_g : Prop := ∀ g, ∀ τ ∈ symm_implies g, bilinear_form_shift_operator.four_theta_identity_degree_g g (-J (Fin g) ℤ) (theta_series_sum_theta_series_lie_algebra τ)
def h_main_conjunction : Prop := ∀ g, chain_threshold_structure fun M => ∀ (τ : triplet_structure g) k σ, monotone_predicate_le M k τ → stabilizer_of_coloring k σ →
  ∃ u, is_Galois_equivariant_pair σ τ τ u ∧ (approx_mod_integer 4 (u 4) 1 ∨ approx_mod_integer 4 (u 4) (-1))
def scaled_convexity_bound : Prop := ∀ g σ (τ : triplet_structure g) u, is_Galois_equivariant_pair σ τ τ u → (approx_mod_integer 4 (u 4) 1 ∨ approx_mod_integer 4 (u 4) (-1)) →
  ∀ N : ℕ, 0 < N → bilinear_form_shift_operator.commuting_intertwiner_property (-cast_to_complex τ) N (u N)
def ad_cubed_eq_ad : Prop := ∀ g σ (τ : triplet_structure g) u (N : ℕ), is_Galois_equivariant_pair σ τ τ u → 0 < N →
  bilinear_form_shift_operator.all_four_evals_vanish (-J (Fin g) ℤ) (theta_series_sum_theta_series_lie_algebra τ) N σ (u (2 * N ^ 2)) ∧ ∀ 𝔩, reduction_data_lie_adjugation_intertwining 𝔩 τ → bilinear_form_shift_operator.setwise_intertwiner_property (approx_star 𝔩) N (u N)
def form_preservation_diophantine : Prop := ∀ g (γ : multiplicative_submultiplicative g) (τ : triplet_structure g), (∀ N, bound_predicate τ N → bound_predicate (multiplicative_action_instance γ.1 τ) N) ∧ ∀ M c 𝒯 k, Base g M c 𝒯 → 0 < M →
  monotone_predicate_le M k τ → monotone_predicate_le M k (multiplicative_action_instance γ.1 τ) ∧ ∀ η, bounded_growth_embeddings M k τ η → bounded_growth_embeddings M k (multiplicative_action_instance γ.1 τ) η
def dvr_uniformizer_order : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < c → ∃ C : ℝ, ∀ (τ : triplet_structure g) k η, hermite_reduction_conditions c τ → monotone_predicate_le M k τ →
  bounded_growth_embeddings M k τ η → ∀ i j, |cast_to_complex τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1)
def polynomial_bound_lie_element : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ, compatible_tau_lie 𝔩 τ →
  (∀ N, hermite_reduction_conditions c τ → valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔩) N → bilinear_form_shift_operator.choice_admissibility (approx_star 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → bilinear_form_shift_operator.choice_admissibility (approx_star 𝔩) X → ∃ N : ℕ, valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def derivation_commutator_bounds : Prop := ∀ g, ∀ τ ∈ symm_implies g, (∃ N, bound_predicate τ N) ∧ (∀ 𝔥, lie_subalgebra_closed_under_commutators 𝔥 τ → product_height 𝔥 τ = sd τ) ∧ (∃ 𝔩, reduction_data_lie_adjugation_intertwining 𝔩 τ) ∧
  (∀ 𝔩, reduction_data_lie_adjugation_intertwining 𝔩 τ → ∀ A ∈ minimal_sub_object τ, ∃ B ∈ 𝔩, cast_to_complex τ * toR (A - B) = toR (A - B) * cast_to_complex τ) ∧
  ∀ 𝔫 : Lie g, bilinear_form_shift_operator.closed_under_commutators (approx_star 𝔫) → 𝔫 ≤ minimal_sub_object τ → compatible_tau_lie 𝔫 τ → stewart_theorem_identity 𝔫 τ
def divisor_count_cubed_bound : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), hermite_reduction_conditions c τ → reduction_data_lie_adjugation_intertwining 𝔩 τ →
  valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔩) N → N ≤ X → bilinear_form_shift_operator.choice_admissibility (bilinear_form_shift_operator.commutant_of_J (-cast_to_complex τ)) X → ∃ N', bound_predicate τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def conditional_main_property_a : Prop := divisibility_base_property → self_referential_property → symplectic_action_axiom → gram_matrix_determinant → field_descent_valuation → standard_and_rational_evaluation → poly_g → bilinear_form_shift_operator.zero_pos_def → bilinear_form_shift_operator.ring_hom_valuation_descend → bilinear_form_shift_operator.valuation_integrality_spectral →
  h_main_conjunction → scaled_convexity_bound → ad_cubed_eq_ad → form_preservation_diophantine → dvr_uniformizer_order → derivation_commutator_bounds → divisor_count_cubed_bound → bounded_N_property

def analytic_diophantine_approximation : Prop := ∀ g (𝔫 : Lie g) τ (X : ℕ) (t : matrix_over g ℤ), compatible_tau_lie 𝔫 τ → 0 < X → omega_is_good t ∈ 𝔫 →
  (∀ Y ∈ 𝔫, (((X : ℚ) • omega_is_good (J (Fin g) ℤ) - omega_is_good t) * Y).trace = 0) → ∃ τ₁ ∈ shifted_set 𝔫 τ, root_data_structure 𝔫 t τ₁
def adjoin_range_T : Prop := ∀ g (u u' : ℕ → matrix_over g ℤ) (𝔩 coset_elem : Lie g), (∀ N, 0 < N → approx_mod_integer N (u' N * u N) 1) →
  perm_agreeing_below u (approx_star 𝔩) (approx_star coset_elem) → Module.finrank ℚ coset_elem = Module.finrank ℚ 𝔩 →
  perm_agreeing_below u' (approx_star coset_elem) (approx_star 𝔩) ∧ ∀ X D, valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔩) X → valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star coset_elem) D → valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star coset_elem) X
def iterated_tower_bounds : Prop := ∀ g σ (τ τ₁ : triplet_structure g) u 𝔫 t X, is_Galois_equivariant_pair σ τ τ u → stewart_theorem_identity 𝔫 τ → valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔫) X → τ₁ ∈ shifted_set 𝔫 τ →
  root_data_structure 𝔫 t τ₁ → ∃ exponential_size_witness t' τ₁' u₁, stewart_theorem_identity exponential_size_witness τ ∧ valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star exponential_size_witness) X ∧ τ₁' ∈ shifted_set exponential_size_witness τ ∧ is_Galois_equivariant_pair σ τ₁ τ₁' u₁ ∧
    root_data_structure exponential_size_witness t' τ₁' ∧ (t' * t').trace = (t * t).trace
def countable_field_transcendence_bound : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : multiplicative_submultiplicative g) D v, hermite_reduction_conditions c τ → compatible_tau_lie 𝔫 τ →
  compatible_tau_lie 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ shifted_set 𝔫 τ → hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ') → projection_structure_step_filtration_projection 𝔷 D v →
  ∀ a b i j, |((γ.1 * primrec_fst_of_tuple v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def lie_element_determined_by_data : Prop := ∀ g (𝔫 : Lie g) t τ₁ τ₂, compatible_tau_lie 𝔫 τ₁ → τ₂ ∈ shifted_set 𝔫 τ₁ → root_data_structure 𝔫 t τ₁ → root_data_structure 𝔫 t τ₂ → τ₂ = τ₁
def irreducible_triple_structure : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (τ : triplet_structure g) (X Y : ℕ), hermite_reduction_conditions c τ → ∃ S : Finset (triplet_structure g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : multiplicative_submultiplicative g), stewart_theorem_identity 𝔫 τ → valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔫) X → τ' ∈ shifted_set 𝔫 τ → root_data_structure 𝔫 t τ' →
    |(t * t).trace| ≤ Y → hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ') → multiplicative_action_instance γ.1 τ' ∈ S
def diophantine_approximation_and_covering : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∃ C : ℕ, ∀ (τ : triplet_structure g) (k : vector_field_and_frame_conditions) (S : Finset (triplet_structure g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, stabilizer_of_coloring k σ → ∃ (τ' : triplet_structure g) (u : _) (γ : multiplicative_submultiplicative g), is_Galois_equivariant_pair σ τ τ' u ∧ multiplicative_action_instance γ.1 τ' ∈ S) →
  ∃ k₁, monotone_predicate_le M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def polynomial_pairing : Prop := ∀ g (𝔫 : Lie g) t τ τ₁, stewart_theorem_identity 𝔫 τ → 𝔫 ≤ minimal_sub_object τ → 𝔫 ≠ ⊥ → τ₁ ∈ shifted_set 𝔫 τ → root_data_structure 𝔫 t τ₁ → minimal_sub_object τ₁ < minimal_sub_object τ
def polynomial_nor_bound : Prop := ∀ g, ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, compatible_tau_lie 𝔫 τ → 𝔫 ≤ minimal_sub_object τ → τ₁ ∈ shifted_set 𝔫 τ → valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔫) X →
  bound_predicate τ₁ N₁ → ∃ N, bound_predicate τ N ∧ N ≤ (X + N₁ + 2) ^ κ
def conditional_main_property_b : Prop := divisibility_base_property → self_referential_property → symplectic_action_axiom → axiom_equivariance → def_integral_approximation_bound → h_main_conjunction → form_preservation_diophantine → analytic_diophantine_approximation → iterated_tower_bounds → irreducible_triple_structure → diophantine_approximation_and_covering → polynomial_pairing → polynomial_nor_bound → subspace_reduction
def degree_bound_and_log_growth : Prop := (∀ g M d (τ : triplet_structure g), 0 < M → τ ∈ symm_implies g → (bounded_field_degree ⊥ M d τ → 0 < d ∧ ∃ k, monotone_predicate_le M k τ ∧
    Module.finrank ℚ k ≤ 8 * M ^ 2 * d)) ∧
  ∀ a : ℕ, ∃ b : ℕ, ∀ d N : ℕ, (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a → N ≤ (d + 2) ^ b
def second_main_implication_statement : Prop := derivation_commutator_bounds → degree_bound_and_log_growth → bounded_N_property → subspace_reduction → number_theoretic_transfer → trivial_spectrum

end matrix_quadratic_form_bounds.gaussian_sum_period_domain
