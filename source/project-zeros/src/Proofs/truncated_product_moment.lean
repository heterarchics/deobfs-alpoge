module

public import Proofs.sieve_moment_construction
public import Proofs.recursive_approximation_shift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds.recursive_approximation_distance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {nat_matrix_to_real : ℕ} {B : ℝ}

def truncated_product_def (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (a : ℕ → bounded_measurable_function L) (option_elim_nat : ℕ → ℕ) [∀ j, NeZero (option_elim_nat j)]
    (v : ℕ → product_finite_type → 𝓞 L) (h : ℕ) : w.W.M.F :=
  span_of_finset_pairwise (Finset.range G.n) fun j =>
    if j < h then ℛ.sieve_map_definition (a (G.n - j)) (G.modulus_exponent_shifted j) (G.X j) else ℛ.sieve_map_definition (a (G.n - j)) (option_elim_nat j) fun o => basis_repr_to_zmod (w.basis_poly_term 1) (option_elim_nat j) (v j o)

def quotient_mod_v (w : main_construction_data_additive_combinatorics_sieve L) (c' : ℤ) {q : ℕ} (weakly_in_subalgebra : product_finite_type → vec_mod_q w.D q) : product_finite_type → 𝓞 L := fun o => (c' : 𝓞 L) * w.twisted_module_map 1 weakly_in_subalgebra o

def coefficient_extraction_recursive_approximation_distance (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) {g : Parameters} {n R : ℕ} {approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ}
    (C : sieve_data_structure_lattice_approximation_and_height_bounds g n R approximation_step_frobenius_approximation_convergence ϑ) (k : ℕ) : Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => C.weighted_step_function (G.n - G.option_sum_elim_to_nat k i.1) i.2

def sequence_def (w : main_construction_data_additive_combinatorics_sieve L) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (c' : ℤ) {q : ℕ} (weakly_in_subalgebra : product_finite_type → vec_mod_q w.D q) :
    ℕ → product_finite_type → 𝓞 L :=
  fun j => if j = G.n then w.twisted_module_map 1 weakly_in_subalgebra else G.small (quotient_mod_v w c' weakly_in_subalgebra) j

theorem truncated_product_at_zero (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (a : ℕ → bounded_measurable_function L) (option_elim_nat : ℕ → ℕ)
    [∀ j, NeZero (option_elim_nat j)] (v : ℕ → product_finite_type → 𝓞 L) :
    truncated_product_def ℛ G a option_elim_nat v 0 = span_of_finset_pairwise (Finset.range G.n) fun j =>
      ℛ.sieve_map_definition (a (G.n - j)) (option_elim_nat j) fun o => basis_repr_to_zmod (w.basis_poly_term 1) (option_elim_nat j) (v j o) := by
  simp only [truncated_product_def, Nat.not_lt_zero, if_false]

theorem truncated_product_special_case (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (a : ℕ → bounded_measurable_function L) :
    truncated_product_def ℛ G a G.M G.lambda_at_least_100 0 = build_moment_sequence_via_M ℛ G a := by
  rw [truncated_product_at_zero]
  rfl

theorem truncated_product_at_full (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (a : ℕ → bounded_measurable_function L) (option_elim_nat : ℕ → ℕ)
    [∀ j, NeZero (option_elim_nat j)] (v : ℕ → product_finite_type → 𝓞 L) : truncated_product_def ℛ G a option_elim_nat v G.n = build_moment_sequence_via_range ℛ G a := by
  unfold truncated_product_def build_moment_sequence_via_range span_of_finset_pairwise
  rw [List.map_congr_left fun j hj => if_pos (Finset.mem_range.mp (Finset.mem_toList.mp hj))]

theorem telescoping_distance_bound_recursive_approximation_distance_3 {cp : ext_group_action_structure w.toExt} {p₀ : place_type_measure_minkowski_constructions L} (S : dense_embedding_data w.tomasking_structure cp p₀) (β : ℝ≥0) (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B)
    (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (a : ℕ → bounded_measurable_function L) (option_elim_nat : ℕ → ℕ) [∀ j, NeZero (option_elim_nat j)] (v : ℕ → product_finite_type → 𝓞 L) (ε : ℝ)
    (reduce_polynomial_identity_to_S : ∀ k < G.n, dist (S.base_point (β • truncated_product_def ℛ G a option_elim_nat v (k + 1))) (S.base_point (β • truncated_product_def ℛ G a option_elim_nat v k)) ≤ ε) :
    dist (S.base_point (β • truncated_product_def ℛ G a option_elim_nat v 0)) (S.base_point (β • truncated_product_def ℛ G a option_elim_nat v G.n)) ≤ G.n * ε := by
  calc dist (S.base_point (β • truncated_product_def ℛ G a option_elim_nat v 0)) (S.base_point (β • truncated_product_def ℛ G a option_elim_nat v G.n))
      ≤ ∑ k ∈ Finset.range G.n, dist (S.base_point (β • truncated_product_def ℛ G a option_elim_nat v k)) (S.base_point (β • truncated_product_def ℛ G a option_elim_nat v (k + 1))) :=
        dist_le_range_sum_dist (fun k => S.base_point (β • truncated_product_def ℛ G a option_elim_nat v k)) G.n
    _ ≤ ∑ _k ∈ Finset.range G.n, ε :=
        Finset.sum_le_sum fun k hk => by rw [dist_comm]; exact reduce_polynomial_identity_to_S k (Finset.mem_range.mp hk)
    _ = G.n * ε := by simp

end spectral_character_approximation.lattice_approximation_and_height_bounds.recursive_approximation_distance
