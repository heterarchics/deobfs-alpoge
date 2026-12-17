import Proofs.bilinear_form_shift_operator
import Proofs.quadratic_form_bounds_8

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.matrix_bound_from_data
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev field_structure_def := IntermediateField ℚ ℂ
abbrev succ_from_bound (𝔩 : Lie g) : Set (real_matrix g ℚ) := (𝔩 : Set (real_matrix g ℚ))
def theta_series_sum_theta_series_lie_algebra (τ : valuation_ring_structure g) (y : fin_g_coproduct g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def closure_under_ops_analytic_closure_operations (M : ℕ) (k : field_structure_def) (τ : valuation_ring_structure g) : Prop := τ ∈ symm_implies g ∧ FiniteDimensional ℚ k ∧
  ex (1 / (8 * M ^ 2)) ∈ k ∧ ∀ c₀ c, boltzmann_factor M c₀ τ c ∈ k
def bounded_growth_embeddings (M : ℕ) (k : field_structure_def) (τ : valuation_ring_structure g) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * rational_theta_series M τ i ∈ k ∧ IsIntegral ℤ (s * rational_theta_series M τ i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * rational_theta_series M τ i)‖ ≤ Real.exp η
def stabilizer_of_fixed_point (k : field_structure_def) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ k, σ a = a
def lie_subalgebra_closed_under_commutators (𝔥 : Lie g) (τ : valuation_ring_structure g) : Prop := good_sequence_properties 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ minimal_sub_object τ
def low_rank_decomposition_circuit_complexity_encoding_3 (τ : valuation_ring_structure g) (N : ℕ) : Prop := ∃ 𝔥, lie_subalgebra_closed_under_commutators 𝔥 τ ∧ is_dense_orbit_condition (succ_from_bound 𝔥) N
def minkowski_lattice_approximation (𝔩 : Lie g) (τ : valuation_ring_structure g) : Prop := stewart_theorem_identity 𝔩 τ ∧ 𝔩 ≤ minimal_sub_object τ ∧ shifted_set 𝔩 τ = shifted_set (minimal_sub_object τ) τ
def root_data_structure (𝔫 : Lie g) (t : real_matrix g ℤ) (τ : valuation_ring_structure g) : Prop := int_to_rat_matrix t ∈ 𝔫 ∧
  ∀ A ∈ 𝔫, A * int_to_rat_matrix t = int_to_rat_matrix t * A → cast_to_complex τ * toR A = toR A * cast_to_complex τ

def bounded_N_property : Prop := ∀ g, chain_threshold_structure fun M => ∃ c : ℕ, ∀ (τ : valuation_ring_structure g) k η, closure_under_ops_analytic_closure_operations M k τ → bounded_growth_embeddings M k τ η →
  ∃ N, low_rank_decomposition_circuit_complexity_encoding_3 τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def subspace_reduction : Prop := ∀ g, chain_threshold_structure fun M => ∃ c : ℕ, ∀ (τ : valuation_ring_structure g) k 𝔫 X, closure_under_ops_analytic_closure_operations M k τ → stewart_theorem_identity 𝔫 τ → 𝔫 ≤ minimal_sub_object τ → 𝔫 ≠ ⊥ →
  is_dense_orbit_condition (succ_from_bound 𝔫) X → ∃ (τ₁ : valuation_ring_structure g) (k₁ : field_structure_def), closure_under_ops_analytic_closure_operations M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (minimal_sub_object τ₁) < Module.finrank ℚ (minimal_sub_object τ) ∧ ∀ N₁, low_rank_decomposition_circuit_complexity_encoding_3 τ₁ N₁ → ∃ N, low_rank_decomposition_circuit_complexity_encoding_3 τ N ∧ N ≤ (X + N₁ + 2) ^ c
def number_theoretic_transfer : Prop := ∀ g, chain_threshold_structure fun M => ∃ c : ℕ, ∀ (τ : valuation_ring_structure g) k N, closure_under_ops_analytic_closure_operations M k τ → low_rank_decomposition_circuit_complexity_encoding_3 τ N →
  bounded_growth_embeddings M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    bilinear_form_shift_operator.closed_under_commutators (succ_from_bound 𝔫) ∧ 𝔫 ≤ minimal_sub_object τ ∧ compatible_tau_lie 𝔫 τ ∧ is_dense_orbit_condition (succ_from_bound 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c

def D_at_least_one : Prop := ∀ g, ∀ τ ∈ symm_implies g, bilinear_form_shift_operator.structure_differentiable_at_zero (-J (Fin g) ℤ) (-cast_to_complex τ) (theta_series_sum_theta_series_lie_algebra τ)
def standard_and_rational_evaluation : Prop := ∀ g, bilinear_form_shift_operator.Std (-J (Fin g) ℤ) ∧ ∀ τ ∈ symm_implies g, bilinear_form_shift_operator.relation_data_fast_growing_bounds_algebraic (-J (Fin g) ℤ) (-cast_to_complex τ) (theta_series_sum_theta_series_lie_algebra τ) ∧
  ∀ y : fin_g_coproduct g → ℚ, theta_series_sum_theta_series_lie_algebra τ (fun i => (y i : ℝ)) = coefficient_true_branch τ y
def second_deriv_exists_at : Prop := ∀ g, ∀ τ ∈ symm_implies g, bilinear_form_shift_operator.four_theta_identity_degree_g g (-J (Fin g) ℤ) (theta_series_sum_theta_series_lie_algebra τ)
def ideal_dimension_formula : Prop := ∀ g, chain_threshold_structure fun M => ∀ (τ : valuation_ring_structure g) k σ, closure_under_ops_analytic_closure_operations M k τ → stabilizer_of_fixed_point k σ →
  ∃ u, is_Galois_equivariant_pair σ τ τ u ∧ (approx_mod_integer 4 (u 4) 1 ∨ approx_mod_integer 4 (u 4) (-1))
def scaled_convexity_bound : Prop := ∀ g σ (τ : valuation_ring_structure g) u, is_Galois_equivariant_pair σ τ τ u → (approx_mod_integer 4 (u 4) 1 ∨ approx_mod_integer 4 (u 4) (-1)) →
  ∀ N : ℕ, 0 < N → bilinear_form_shift_operator.commuting_intertwiner_property (-cast_to_complex τ) N (u N)
def field_torsion_bound : Prop := ∀ g σ (τ : valuation_ring_structure g) u (N : ℕ), is_Galois_equivariant_pair σ τ τ u → 0 < N →
  bilinear_form_shift_operator.all_four_evals_vanish (-J (Fin g) ℤ) (theta_series_sum_theta_series_lie_algebra τ) N σ (u (2 * N ^ 2)) ∧ ∀ 𝔩, minkowski_lattice_approximation 𝔩 τ → bilinear_form_shift_operator.setwise_intertwiner_property (succ_from_bound 𝔩) N (u N)
def form_preservation_diophantine : Prop := ∀ g (γ : multiplicative_submultiplicative g) (τ : valuation_ring_structure g), (∀ N, low_rank_decomposition_circuit_complexity_encoding_3 τ N → low_rank_decomposition_circuit_complexity_encoding_3 (H_det_one γ.1 τ) N) ∧ ∀ M c 𝒯 k, Base g M c 𝒯 → 0 < M →
  closure_under_ops_analytic_closure_operations M k τ → closure_under_ops_analytic_closure_operations M k (H_det_one γ.1 τ) ∧ ∀ η, bounded_growth_embeddings M k τ η → bounded_growth_embeddings M k (H_det_one γ.1 τ) η
def dvr_uniformizer_order : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < c → ∃ C : ℝ, ∀ (τ : valuation_ring_structure g) k η, hermite_reduction_conditions c τ → closure_under_ops_analytic_closure_operations M k τ →
  bounded_growth_embeddings M k τ η → ∀ i j, |cast_to_complex τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1)
def polynomial_bound_lie_element : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ, compatible_tau_lie 𝔩 τ →
  (∀ N, hermite_reduction_conditions c τ → is_dense_orbit_condition (succ_from_bound 𝔩) N → bilinear_form_shift_operator.choice_admissibility (succ_from_bound 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → bilinear_form_shift_operator.choice_admissibility (succ_from_bound 𝔩) X → ∃ N : ℕ, is_dense_orbit_condition (succ_from_bound 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def derivation_commutator_bounds : Prop := ∀ g, ∀ τ ∈ symm_implies g, (∃ N, low_rank_decomposition_circuit_complexity_encoding_3 τ N) ∧ (∀ 𝔥, lie_subalgebra_closed_under_commutators 𝔥 τ → ex_mem_degree_sum 𝔥 τ = sd τ) ∧ (∃ 𝔩, minkowski_lattice_approximation 𝔩 τ) ∧
  (∀ 𝔩, minkowski_lattice_approximation 𝔩 τ → ∀ A ∈ minimal_sub_object τ, ∃ B ∈ 𝔩, cast_to_complex τ * toR (A - B) = toR (A - B) * cast_to_complex τ) ∧
  ∀ 𝔫 : Lie g, bilinear_form_shift_operator.closed_under_commutators (succ_from_bound 𝔫) → 𝔫 ≤ minimal_sub_object τ → compatible_tau_lie 𝔫 τ → stewart_theorem_identity 𝔫 τ
def divisor_count_cubed_bound : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), hermite_reduction_conditions c τ → minkowski_lattice_approximation 𝔩 τ →
  is_dense_orbit_condition (succ_from_bound 𝔩) N → N ≤ X → bilinear_form_shift_operator.choice_admissibility (bilinear_form_shift_operator.has_injective_code (-cast_to_complex τ)) X → ∃ N', low_rank_decomposition_circuit_complexity_encoding_3 τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def main_theorem_hypotheses_gaussian_sum_period_domain : Prop := base_transfer_along_lift → torus_shift_covering → inductive_hypothesis → gram_matrix_determinant → field_descent_valuation → standard_and_rational_evaluation → second_deriv_exists_at → bilinear_form_shift_operator.norm_quotient_bound → bilinear_form_shift_operator.ring_hom_valuation_descend → bilinear_form_shift_operator.valuation_integrality_spectral →
  ideal_dimension_formula → scaled_convexity_bound → field_torsion_bound → form_preservation_diophantine → dvr_uniformizer_order → derivation_commutator_bounds → divisor_count_cubed_bound → bounded_N_property

def analytic_diophantine_approximation : Prop := ∀ g (𝔫 : Lie g) τ (X : ℕ) (t : real_matrix g ℤ), compatible_tau_lie 𝔫 τ → 0 < X → int_to_rat_matrix t ∈ 𝔫 →
  (∀ Y ∈ 𝔫, (((X : ℚ) • int_to_rat_matrix (J (Fin g) ℤ) - int_to_rat_matrix t) * Y).trace = 0) → ∃ τ₁ ∈ shifted_set 𝔫 τ, root_data_structure 𝔫 t τ₁
def threshold_at_least_one_diophantine_approximation : Prop := ∀ g (u u' : ℕ → real_matrix g ℤ) (𝔩 coset_elem : Lie g), (∀ N, 0 < N → approx_mod_integer N (u' N * u N) 1) →
  permutation_agreement_data u (succ_from_bound 𝔩) (succ_from_bound coset_elem) → Module.finrank ℚ coset_elem = Module.finrank ℚ 𝔩 →
  permutation_agreement_data u' (succ_from_bound coset_elem) (succ_from_bound 𝔩) ∧ ∀ X D, is_dense_orbit_condition (succ_from_bound 𝔩) X → is_dense_orbit_condition (succ_from_bound coset_elem) D → is_dense_orbit_condition (succ_from_bound coset_elem) X
def iterated_tower_bounds : Prop := ∀ g σ (τ τ₁ : valuation_ring_structure g) u 𝔫 t X, is_Galois_equivariant_pair σ τ τ u → stewart_theorem_identity 𝔫 τ → is_dense_orbit_condition (succ_from_bound 𝔫) X → τ₁ ∈ shifted_set 𝔫 τ →
  root_data_structure 𝔫 t τ₁ → ∃ exponential_size_witness t' τ₁' u₁, stewart_theorem_identity exponential_size_witness τ ∧ is_dense_orbit_condition (succ_from_bound exponential_size_witness) X ∧ τ₁' ∈ shifted_set exponential_size_witness τ ∧ is_Galois_equivariant_pair σ τ₁ τ₁' u₁ ∧
    root_data_structure exponential_size_witness t' τ₁' ∧ (t' * t').trace = (t * t).trace
def countable_field_transcendence_bound : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : multiplicative_submultiplicative g) D v, hermite_reduction_conditions c τ → compatible_tau_lie 𝔫 τ →
  compatible_tau_lie 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ shifted_set 𝔫 τ → hermite_reduction_conditions c (H_det_one γ.1 τ') → projection_structure_step_filtration_projection 𝔷 D v →
  ∀ a b i j, |((γ.1 * primrec_fst_of_tuple v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def lie_element_determined_by_data : Prop := ∀ g (𝔫 : Lie g) t τ₁ τ₂, compatible_tau_lie 𝔫 τ₁ → τ₂ ∈ shifted_set 𝔫 τ₁ → root_data_structure 𝔫 t τ₁ → root_data_structure 𝔫 t τ₂ → τ₂ = τ₁
def approximation_hypotheses_valuation_definitions : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (τ : valuation_ring_structure g) (X Y : ℕ), hermite_reduction_conditions c τ → ∃ S : Finset (valuation_ring_structure g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : multiplicative_submultiplicative g), stewart_theorem_identity 𝔫 τ → is_dense_orbit_condition (succ_from_bound 𝔫) X → τ' ∈ shifted_set 𝔫 τ → root_data_structure 𝔫 t τ' →
    |(t * t).trace| ≤ Y → hermite_reduction_conditions c (H_det_one γ.1 τ') → H_det_one γ.1 τ' ∈ S
def diophantine_approximation_and_covering : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∃ C : ℕ, ∀ (τ : valuation_ring_structure g) (k : field_structure_def) (S : Finset (valuation_ring_structure g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, stabilizer_of_fixed_point k σ → ∃ (τ' : valuation_ring_structure g) (u : _) (γ : multiplicative_submultiplicative g), is_Galois_equivariant_pair σ τ τ' u ∧ H_det_one γ.1 τ' ∈ S) →
  ∃ k₁, closure_under_ops_analytic_closure_operations M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def polynomial_pairing : Prop := ∀ g (𝔫 : Lie g) t τ τ₁, stewart_theorem_identity 𝔫 τ → 𝔫 ≤ minimal_sub_object τ → 𝔫 ≠ ⊥ → τ₁ ∈ shifted_set 𝔫 τ → root_data_structure 𝔫 t τ₁ → minimal_sub_object τ₁ < minimal_sub_object τ
def polynomial_nor_bound : Prop := ∀ g, ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, compatible_tau_lie 𝔫 τ → 𝔫 ≤ minimal_sub_object τ → τ₁ ∈ shifted_set 𝔫 τ → is_dense_orbit_condition (succ_from_bound 𝔫) X →
  low_rank_decomposition_circuit_complexity_encoding_3 τ₁ N₁ → ∃ N, low_rank_decomposition_circuit_complexity_encoding_3 τ N ∧ N ≤ (X + N₁ + 2) ^ κ
def main_conditional_theorem_transfer_structure_congruence : Prop := base_transfer_along_lift → torus_shift_covering → inductive_hypothesis → axiom_equivariance → def_integral_approximation_bound → ideal_dimension_formula → form_preservation_diophantine → analytic_diophantine_approximation → iterated_tower_bounds → approximation_hypotheses_valuation_definitions → diophantine_approximation_and_covering → polynomial_pairing → polynomial_nor_bound → subspace_reduction
def degree_bound_and_log_growth : Prop := (∀ g M d (τ : valuation_ring_structure g), 0 < M → τ ∈ symm_implies g → (bounded_degree_ultraproduct_valuation_measure ⊥ M d τ → 0 < d ∧ ∃ k, closure_under_ops_analytic_closure_operations M k τ ∧
    Module.finrank ℚ k ≤ 8 * M ^ 2 * d)) ∧
  ∀ a : ℕ, ∃ b : ℕ, ∀ d N : ℕ, (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a → N ≤ (d + 2) ^ b
def second_main_implication_statement : Prop := derivation_commutator_bounds → degree_bound_and_log_growth → bounded_N_property → subspace_reduction → number_theoretic_transfer → trivial_spectrum

end matrix_quadratic_form_bounds.matrix_bound_from_data
