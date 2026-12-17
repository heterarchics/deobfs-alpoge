module
public import Proofs.approximation_map_existence_3
public import Proofs.nonneg_cross_pairing

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.triangle_inequality_distance_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.sieve_data_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

theorem dist_bound_by_epsilon {X : Type*} [MetricSpace X] [normed_smul_metric_space X] {y y' z z' : X} {e N N' : ℝ}
    (h1 : dist y z ≤ e) (h2 : dist y' z' ≤ e) (hip : 0 ≤ inner_product_form z z') (hN : norm_from_origin y ≤ N) (hN' : norm_from_origin y' ≤ N') :
    dist y y' ≤ 2 * e + √((N + e) ^ 2 + (N' + e) ^ 2) := by
  have hz : norm_from_origin z ≤ N + e := by
    have := dist_triangle z y 0
    have norm_nonneg_z : norm_from_origin z = dist z 0 := rfl
    have hy0 : norm_from_origin y = dist y 0 := rfl
    rw [dist_comm] at h1
    linarith
  have hz' : norm_from_origin z' ≤ N' + e := by
    have := dist_triangle z' y' 0
    have norm_nonneg_z : norm_from_origin z' = dist z' 0 := rfl
    have hy0 : norm_from_origin y' = dist y' 0 := rfl
    rw [dist_comm] at h2
    linarith
  have z_decomposition : dist z z' ≤ √((N + e) ^ 2 + (N' + e) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_expansion_normed_cone_structure]
    have a1 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 z) hz 2
    have a2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 z') hz' 2
    linarith
  have ht := dist_triangle4 y z z' y'
  rw [dist_comm z' y'] at ht
  linarith

theorem omega_dist_bound_for_R_objects {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : bounded_measurable_function L} (hc : 1 ≤ c)
    (ha : chain_and_tails_property w sc c B m a) (ha' : chain_and_tails_property w sc c B m' a') (hq : is_admissible_packing w sc m q) (hq' : is_admissible_packing w sc m' q')
    {X : product_finite_type → vec_mod_q w.D q} {X' : product_finite_type → vec_mod_q w.D q'} (hX : uniform_random_variable X) (hX' : uniform_random_variable X') :
    sc.ω.weight_exception_sum_bound (1 / 5) fun P => dist (w.residual_map P (R.sieve_map_definition a q X)) (w.residual_map P (R.sieve_map_definition a' q' X')) ≤
      2 * sc.e + √((norm_from_origin (R.sieve_map_definition a q X) + sc.e) ^ 2 + (norm_from_origin (R.sieve_map_definition a' q' X') + sc.e) ^ 2) := by
  obtain ⟨-, hIn, hn⟩ := approximation_map_existence.std_consequences ha
  obtain ⟨-, -, hn'⟩ := approximation_map_existence.std_consequences ha'
  obtain ⟨-, -, g, -, -, h_main_implication_2⟩ := id ha
  obtain ⟨-, -, g', -, -, h_finite_mem⟩ := id ha'
  obtain ⟨-, -, hM1⟩ := approximation_map_existence.main_approximation_existence_approximation_map_existence_2 R ha hq hX
  obtain ⟨-, -, hM2⟩ := approximation_map_existence.main_approximation_existence_approximation_map_existence_2 R ha' hq' hX'
  rw [hn] at hM1
  rw [hn'] at hM2
  change sc.ω.weight_exception_sum_bound (1 / 10) _ at hM1 hM2
  have hτ : sc.τ / 4 ≤ sc.τ := by
    have := sc.tau_positive_2
    linarith
  refine prime_weight_structure.weight_exception_sum_bound.mono _ (prime_weight_structure.weight_exception_sum_bound.and_complexity _ hM1 hM2) (by norm_num) ?_
  rintro P hP ⟨h_q_plus_one_bound, card_lower_bound_5⟩
  obtain ⟨E, hE⟩ := approximation_map_existence.exists_error_correction hc ha hq hX P hP
  obtain ⟨E', h_k_exists_2⟩ := approximation_map_existence.exists_error_correction hc ha' hq' hX' P hP
  have hc1 := h_q_plus_one_bound E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩
  have norm_inv_two_complex_le_one := card_lower_bound_5 E' ⟨h_k_exists_2.1, fun α τ' => (h_k_exists_2.2 α τ').trans hτ⟩
  have hip := cross_pairing_nonnegativity.nonneg_cross_pairing w P (A := fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2)
    (A' := fun p : Unit × (L ≃ₐ[ℚ] L) => a' p.2) (fun i => (h_main_implication_2 i.2).1) (fun i => (h_finite_mem i.2).1) hE h_k_exists_2
  have hSp : P ∈ w.multiplicative_submultiplicative := hIn hP
  exact dist_bound_by_epsilon hc1 norm_inv_two_complex_le_one hip (le_of_eq (w.projection_preserves_norm_and_component hSp _).2) (le_of_eq (w.projection_preserves_norm_and_component hSp _).2)

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.triangle_inequality_distance_bounds
