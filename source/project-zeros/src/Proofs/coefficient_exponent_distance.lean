module

public import Proofs.approximation_map_existence_3
public import Proofs.cone_jacobian_bound
public import Proofs.power_bound_estimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.coefficient_exponent_and_energy_distance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.sieve_data_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

theorem nonzero_coefficient_exponent_range {m : ℕ} {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S) : ∀ τ k μ, a τ k μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := by
  obtain ⟨-, -, g, ⟨⟨-, ⟨-, hK, h_bound_122, hlo, -, hfl, h_height_bound_lin, -⟩⟩, -⟩, -, h_main_implication_2⟩ := ha
  have hT := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans h_bound_122
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have h_lo_le_p : sc.lo < ((P : ℕ) : ℝ) := by
    have h := (h_height_bound_lin P hP).1
    rw [hfl]
    exact_mod_cast h
  have hlt : g.β * sc.T < ((P : ℕ) : ℝ) :=
    lt_of_le_of_lt ((le_self_pow₀ beta_in_t (by omega)).trans hlo) h_lo_le_p
  exact fun τ => additive_combinatorics_sieve.power_and_inverse_bounds.nonzero_coeff_index_bounds_power_and_inverse_bounds (h_main_implication_2 τ).2.1 one_le_exp_beta hK hlt

theorem distance_bound_via_energy {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a)
    (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) (matrix_block_diagonal_support : partition_block) :
    sc.ω.weight_exception_sum_bound (1 / 10) fun P => dist (w.residual_map P (R.sieve_map_definition a q X)) (w.residual_map P (matrix_block_diagonal_support.tag_negate w.W)) ≤
      sc.e + √((norm_from_origin (R.sieve_map_definition a q X) + sc.e) ^ 2 + norm_from_origin (matrix_block_diagonal_support.tag_negate w.W) ^ 2 + 2 * automorphism_family_weight m a) := by
  classical
  obtain ⟨-, hIn, hn⟩ := approximation_map_existence.std_consequences ha
  have hst : ∀ τ, decreasing_truncated_sequence_prop m (a τ) := fun τ => by
    obtain ⟨-, -, g, -, -, h_main_implication_2⟩ := ha
    exact (h_main_implication_2 τ).1
  obtain ⟨-, -, hM⟩ := approximation_map_existence.main_approximation_existence_approximation_map_existence_2 R ha hq hX
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω hM le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hSp : P ∈ w.multiplicative_submultiplicative := hIn hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
  have homogeneous_submodule_as_span := nonzero_coefficient_exponent_range hc ha hP
  have h_e_eq_zero := approximation_map_existence.exists_error_correction hc ha hq hX P hP
  rw [← hn] at h_e_eq_zero
  obtain ⟨E, fourier_parity, implies_euclidean_plane⟩ := h_e_eq_zero
  set x := R.sieve_map_definition a q X with hx
  obtain ⟨c0, hc0⟩ : ∃ c0 : (w.A.res P).M.F,
      c0 = span_of_finset_pairwise Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P (sieve_parameter_context.depth sc m).n (a i.2) (E i) :=
    ⟨_, rfl⟩
  have h1 : dist (w.residual_map P x) c0 ≤ sc.e := by
    subst hc0
    exact hQ E ⟨fourier_parity, fun α τ' => (implies_euclidean_plane α τ').trans (by linarith [sc.tau_positive_2] : sc.τ / 4 ≤ sc.τ)⟩
  have h_main_bound_3 : w.residual_map P (matrix_block_diagonal_support.tag_negate w.W) = matrix_block_diagonal_support.tag_negate (w.A.res P) := by
    unfold partition_block.tag_negate
    rw [w.projection_is_module_homogeneous hSp, w.eval_sum_eq_sum_res hSp]
  have hnB : norm_from_origin (matrix_block_diagonal_support.tag_negate (w.A.res P)) = norm_from_origin (matrix_block_diagonal_support.tag_negate w.W) := by
    rw [← h_main_bound_3]; exact (w.projection_preserves_norm_and_component hSp _).2
  rw [h_main_bound_3]
  have trunc_error_bound : ∀ i, uniform_random_variable (E i) := fun i => ((indep_pi_iff (E := fun i o => E i o)).1 (by convert fourier_parity)).1 i
  have log_height_bound : ∀ i : Unit × (L ≃ₐ[ℚ] L),
      -single_weight_integral_sum m (a i.2) ≤ inner_product_form (matrix_block_diagonal_support.tag_negate (w.A.res P)) (w.omega_is_good.parallel_set P (sieve_parameter_context.depth sc m).n (a i.2) (E i)) := by
    intro i
    have decreasing_seq_prop_5 : decreasing_truncated_sequence_prop (sieve_parameter_context.depth sc m).n (a i.2) := by rw [hn]; exact hst i.2
    have h := w.omega_is_good.cone_lower_bound_field_galois_approximation P h7 decreasing_seq_prop_5 (trunc_error_bound i) matrix_block_diagonal_support
    have top_val_eq : additive_combinatorics_sieve.Cone.top_val P (sieve_parameter_context.depth sc m).n (a i.2) = single_weight_integral_sum m (a i.2) :=
      (additive_combinatorics_sieve.cone_integral_equals_full_integral w.rational_linear_map_integrality P decreasing_seq_prop_5.1 (homogeneous_submodule_as_span i.2) le_rfl).trans (by rw [hn])
    rw [top_val_eq] at h
    exact h.trans_eq (inner_symm_normed_cone_structure _ _)
  have hpos : -automorphism_family_weight m a ≤ inner_product_form c0 (matrix_block_diagonal_support.tag_negate (w.A.res P)) := by
    have hsum : ∑ i : Unit × (L ≃ₐ[ℚ] L), -single_weight_integral_sum m (a i.2) = -automorphism_family_weight m a := by
      rw [Finset.sum_neg_distrib, Fintype.sum_prod_type]
      simp [automorphism_family_weight]
    rw [← hsum]
    subst hc0
    exact ((Finset.sum_le_sum fun i _ => log_height_bound i).trans (pairing_finset_sum _ Finset.univ _)).trans_eq (inner_symm_normed_cone_structure _ _)
  have hnc : norm_from_origin c0 ≤ norm_from_origin x + sc.e := by
    have distance_triangle_ineq := dist_triangle c0 (w.residual_map P x) 0
    have h_coeff_eq_5 : dist c0 (w.residual_map P x) ≤ sc.e := (dist_comm _ _).trans_le h1
    have c0_nonneg : norm_from_origin c0 = dist c0 0 := rfl
    have hr0 : norm_from_origin (w.residual_map P x) = dist (w.residual_map P x) 0 := rfl
    have hr : norm_from_origin (w.residual_map P x) = norm_from_origin x := (w.projection_preserves_norm_and_component hSp _).2
    linarith
  have hdc : dist c0 (matrix_block_diagonal_support.tag_negate (w.A.res P)) ≤
      √((norm_from_origin x + sc.e) ^ 2 + norm_from_origin (matrix_block_diagonal_support.tag_negate w.W) ^ 2 + 2 * automorphism_family_weight m a) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_expansion_normed_cone_structure, hnB]
    have h0 := norm_nonneg_normed_cone_structure_3 c0
    nlinarith
  calc dist (w.residual_map P x) (matrix_block_diagonal_support.tag_negate (w.A.res P))
      ≤ dist (w.residual_map P x) c0 + dist c0 (matrix_block_diagonal_support.tag_negate (w.A.res P)) := dist_triangle _ _ _
    _ ≤ sc.e + √((norm_from_origin x + sc.e) ^ 2 + norm_from_origin (matrix_block_diagonal_support.tag_negate w.W) ^ 2 + 2 * automorphism_family_weight m a) := add_le_add h1 hdc

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.coefficient_exponent_and_energy_distance
