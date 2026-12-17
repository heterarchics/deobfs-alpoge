module
public import Proofs.restricted_function_eval
public import Proofs.indicator_bilinear_bounds
public import Proofs.diophantine_approximation_stability
public import Proofs.partial_sum_triangle_bound
public import Proofs.independent_sum_decompose
public import Proofs.reduction_distance_bounds
public import Proofs.operator_norm_and_concentration

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.energy_decay_and_main_inequality
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem energy_decay_bound_energy_decay_and_main_inequality (E : main_structure_spectral_character_approximation L) (K : ℕ) (hE : E.valid_encoding_structure_conditional_midpoint_protocol (K + 2)) : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ K)⁻¹ := by
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hcR : K + 2 ≤ E.nat_matrix_to_real := hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ jac_det_field (by omega)) hE.2.1
  have hsplit : E.sc.T ^ E.nat_matrix_to_real = E.sc.T ^ (E.nat_matrix_to_real - 2) * E.sc.T ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
    mul_le_mul_of_nonneg_right he (by positivity)
  rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h1
  refine h1.trans ((inv_anti₀ (by positivity) (pow_le_pow_right₀ hT (by omega : K ≤ E.nat_matrix_to_real - 2))).trans ?_)
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos jac_det_field) _) (pow_le_pow_left₀ (by linarith) hZT K)

theorem restriction_to_non_none (E : main_structure_spectral_character_approximation L) {ν : Type} [Fintype ν] [DecidableEq ν] {Q : ℕ} [NeZero Q]
    (W : Option ν → product_finite_type → vec_mod_q E.w.D Q) (h : E.family_independence W) : E.family_independence (fun j : ν => W (some j)) := by
  let f : (Option ν → vec_mod_q E.w.D Q) →+ (ν → vec_mod_q E.w.D Q) :=
    { toFun := fun x j => x (some j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y => ⟨fun i => i.elim 0 y, rfl⟩
  exact entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.comp h (f := fun x j => x (some j)) (entropy_decomposition_determinant.probabilistic_independence_bounds.surjective_add_hom_is_measurable f hf)

theorem componentwise (E : main_structure_spectral_character_approximation L) {ν : Type} [Fintype ν] [DecidableEq ν] {Q : ℕ} [NeZero Q]
    (W : ν → product_finite_type → vec_mod_q E.w.D Q) (h : E.family_independence W) (i : ν) : uniform_random_variable (W i) :=
  entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.comp h (f := fun x => x i)
    (entropy_decomposition_determinant.probabilistic_independence_bounds.surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ : ν => vec_mod_q E.w.D Q) i) (Function.surjective_eval i))

theorem Z_satisfies_relation (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ W : Option (Fin F.M) → product_finite_type → vec_mod_q E.w.D E.top, E.family_independence W →
    (∀ j, probability_x (fun ω => E.lift_to_power (2 * F.r) (E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions j)) ω ≠ E.lift_to_power (2 * F.r) (W (some j)) ω) ≤
      E.sc.τ / 8) →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 →
      dist (E.S.residual_map (F.idempotent_decomposition_properties w))
        (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c1, h1⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.approximation_by_weighted_sums hH κ (k + 2)
  obtain ⟨c2, h2⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.approximation_of_sum_by_average (L := L) κ (k + 2)
  obtain ⟨matrix_divisibility_implies_subspace_preservation, h3⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.existence_of_constants (L := L)
  obtain ⟨four_element_fin_vector, h4⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.inverse_power_approximation_diophantine_approximation_main_10 hH (k + κ + 2)
  refine ⟨c1 + c2 + matrix_divisibility_implies_subspace_preservation + four_element_fin_vector + k + κ + 4, ?_⟩
  intro E hE F hM W hW hres w hw
  haveI : NeZero F.q := F.hq
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : E.Z ≠ 0 := by positivity
  have h_one_le_entry : 1 ≤ E.nat_matrix_to_real := by have := hE.1; omega
  obtain ⟨h_good_regime, depth_bound_hypothesis, -, -⟩ := h3 E (hE.mono (by omega)) F
  have hct : E.parameter_size_constraints_complexity_degree_bounds F.m F.c E.top := h_good_regime F.c (by simp) E.top (by simp)
  have w_nonzero : ∀ j, w j ≤ 1 := fun j => hw j
  have h_param_size : ∀ j, E.parameter_size_constraints_complexity_degree_bounds F.m (w j • F.c) E.top := fun j =>
    ⟨hct.1, hct.2.1, hct.2.2.1, spectral_character_approximation.main_structure_spectral_character_approximation.scaling_preservation_diophantine_approximation_main_10 hct.2.2.2.1 (w_nonzero j), hct.2.2.2.2⟩
  have h_param_constraints_10 : E.parameter_size_constraints_complexity_degree_bounds F.m 0 E.top := by
    have h0 : (0 : bounded_measurable_function L) = (0 : ℝ≥0) • F.c := (zero_smul _ _).symm
    rw [h0]
    exact ⟨hct.1, hct.2.1, hct.2.2.1, spectral_character_approximation.main_structure_spectral_character_approximation.scaling_preservation_diophantine_approximation_main_10 hct.2.2.2.1 zero_le_one, hct.2.2.2.2⟩
  have h_cong_lift : ∀ {a : bounded_measurable_function L} {q : ℕ}, E.parameter_size_constraints_complexity_degree_bounds F.m a q → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h.2.2.2.1⟩
  set a : Option (Fin F.M) → bounded_measurable_function L := fun i => i.elim 0 fun j => w j • F.c with ha
  have degree_bounds : ∀ i, E.parameter_size_constraints_complexity_degree_bounds F.m (a i) E.top := by
    intro i
    cases i with
    | none => exact h_param_constraints_10
    | some j => exact h_param_size j
  have h_surj_4 : ∀ i, uniform_random_variable (W i) := componentwise E W hW
  have hsplit : E.product_construction_diophantine_approximation_main_10 a (fun _ => E.top) W =
      E.product_construction_diophantine_approximation_main_10 (fun j => w j • F.c) (fun _ => E.top) (fun j => W (some j)) := by
    have hb := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.option_indexed_sum_decomposition (w := E.w) (X := W) hW (fun i => E.ℛ.sieve_map_definition (a i) E.top (W i))
      (fun i => E.ℛ.apply_satisfies (W i) (h_cong_lift (degree_bounds i)) (degree_bounds i).2.2.2.2 (h_surj_4 i))
      (fun i => E.ℛ.fix (W i) (h_cong_lift (degree_bounds i)) (degree_bounds i).2.2.2.2 (h_surj_4 i))
    have hz : E.ℛ.sieve_map_definition (a none) E.top (W none) = 0 := E.ℛ.zero E.top (W none)
    show span_of_finset_pairwise Finset.univ (fun i => E.ℛ.sieve_map_definition (a i) E.top (W i)) = _
    rw [hb, hz, normed_smul_metric_space.midpoint_zero_left]
    rfl
  have hR := h2 E (hE.mono (by omega)) F.m (fun j => w j • F.c) (fun _ => E.top) (fun j => W (some j))
    (by simpa using hM) (fun j => h_param_size j) (restriction_to_non_none E W hW)
  have hG := h1 E (hE.mono (by omega)) F hM w hw
  set δ : ℝ := (E.Z ^ (k + κ + 2))⁻¹ with hδ
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ δ := energy_decay_bound_energy_decay_and_main_inequality E (k + κ + 2) (hE.mono (by omega))
  have chi_exists := (h4 E (hE.mono (by omega)) F).1
  have log_height_bound : ∀ j, dist (w j • E.S.residual_map (F.indexed_c j)) (E.eval_S (w j • F.c) E.top (W (some j))) ≤ δ + δ := by
    intro j
    have moller_column_decomposition : dist (E.eval_S F.c F.q (E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions j))) (E.eval_S F.c E.top (W (some j))) ≤ δ :=
      chi_exists F.q E.top (E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions j)) (W (some j)) (depth_bound_hypothesis F.q (by simp)) (depth_bound_hypothesis E.top (by simp))
        ((spectral_character_approximation.main_structure_spectral_character_approximation.vector_properties F).2.2.1 j) (h_surj_4 (some j)) (hres j)
    have modular_difference_expression_derivative : dist (E.S.residual_map (E.ℛ.sieve_map_definition (w j • F.c) E.top (W (some j))))
        (E.S.residual_map (w j • E.ℛ.sieve_map_definition F.c E.top (W (some j)))) ≤ E.sc.e * E.sc.T ^ 2 :=
      (spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_nonexpansive E.S _ _).trans
        (spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_scalar_mult_bound E.ℛ (w_nonzero j) h_one_le_entry (h_cong_lift hct) (h_cong_lift (h_param_size j)) hct.2.2.2.2 (h_surj_4 (some j)))
    have hwr : ((w j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast w_nonzero j
    calc dist (w j • E.S.residual_map (F.indexed_c j)) (E.eval_S (w j • F.c) E.top (W (some j)))
        ≤ dist (w j • E.S.residual_map (F.indexed_c j)) (E.S.residual_map (w j • E.ℛ.sieve_map_definition F.c E.top (W (some j)))) +
          dist (E.S.residual_map (w j • E.ℛ.sieve_map_definition F.c E.top (W (some j)))) (E.eval_S (w j • F.c) E.top (W (some j))) :=
          dist_triangle _ _ _
      _ ≤ δ + δ := by
        refine add_le_add ?_ ?_
        · rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_homogeneity, normed_smul_metric_space.dist_smul_eq_mul_dist_v2]
          exact (mul_le_of_le_one_left dist_nonneg hwr).trans moller_column_decomposition
        · rw [dist_comm]
          exact modular_difference_expression_derivative.trans h_ramification_tower
  have hmid : dist (span_of_finset_pairwise Finset.univ fun j => w j • E.S.residual_map (F.indexed_c j))
      (span_of_finset_pairwise Finset.univ fun j => E.eval_S (w j • F.c) E.top (W (some j))) ≤ 2 * (E.Z ^ (k + 2))⁻¹ := by
    refine (spectral_character_approximation.main_structure_spectral_character_approximation.decays_at_infinity_with_integrable_weight.product_metric_triangle _ _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => log_height_bound j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_delta_prime_bound : E.Z ^ (k + κ + 2) = E.Z ^ (k + 2) * E.Z ^ κ := by ring
    calc (F.M : ℝ) * (δ + δ) ≤ E.Z ^ κ * (δ + δ) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 * (E.Z ^ (k + 2))⁻¹ := by rw [hδ, h_delta_prime_bound]; field_simp; ring
  have hfin : 4 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZ2 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have homogeneous_submodule_as_span : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹ := by rw [pow_add, mul_inv]
    have h_kronecker_le_one : 4 * (E.Z ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hZ2
    have transition_matrix_existence : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
    calc 4 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 2)⁻¹) := by rw [homogeneous_submodule_as_span]; ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left h_kronecker_le_one transition_matrix_existence
      _ = (E.Z ^ k)⁻¹ := mul_one _
  rw [hsplit]
  calc dist (E.S.residual_map (F.idempotent_decomposition_properties w)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun j => w j • F.c) (fun _ => E.top) fun j => W (some j)))
      ≤ dist (E.S.residual_map (F.idempotent_decomposition_properties w)) (span_of_finset_pairwise Finset.univ fun j => w j • E.S.residual_map (F.indexed_c j)) +
        dist (span_of_finset_pairwise Finset.univ fun j => w j • E.S.residual_map (F.indexed_c j))
          (span_of_finset_pairwise Finset.univ fun j => E.eval_S (w j • F.c) E.top (W (some j))) +
        dist (span_of_finset_pairwise Finset.univ fun j => E.eval_S (w j • F.c) E.top (W (some j)))
          (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun j => w j • F.c) (fun _ => E.top) fun j => W (some j))) :=
        dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k + 2))⁻¹ + 2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ := by
        refine add_le_add (add_le_add hG hmid) ?_
        rw [dist_comm]; exact hR
    _ = 4 * (E.Z ^ (k + 2))⁻¹ := by ring
    _ ≤ (E.Z ^ k)⁻¹ := hfin

end spectral_character_approximation.main_structure_spectral_character_approximation.energy_decay_and_main_inequality

end
