module
public import Proofs.iterate_lift_matching
public import Proofs.height_distance_bounds
public import Proofs.lattice_approximation_bounds
public import Proofs.scaled_vertex_map_bounds
public import Proofs.height_displacement_bound
public import Proofs.residual_geodesic_bound
public import Proofs.lattice_pairing_reduction
public import Proofs.swap_inequality_bound
public import Proofs.quadratic_form_increment


@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace energy_decay_error_bounds

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p}

def sign_at_real_places (Q : main_construction_data_lattice_approximation_and_height_bounds w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S) : ℝ :=
  Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)

def energy_decay_factor (Q : main_construction_data_lattice_approximation_and_height_bounds w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S) : ℝ :=
  (1 - Real.exp (-g.η)) * (((p.1.P : ℕ) : ℝ) ^ Q.b * g.β)

def scaled_count_bound (Q : main_construction_data_lattice_approximation_and_height_bounds w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S) : ℝ :=
  (norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)

def composite_error_term_energy_decay_error_bounds (Q : main_construction_data_lattice_approximation_and_height_bounds w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S) : ℝ :=
  ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.o + Q.D.lo * Q.lattice_height_bound + g.β * (norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ))

def extended_error_bound (Q : main_construction_data_lattice_approximation_and_height_bounds w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S) : ℝ :=
  composite_error_term_energy_decay_error_bounds Q + sign_at_real_places Q * norm_from_origin (S.field_access Q.D.theta_automorphic_forms.X) * Q.D.tolerance_epsilon

def spectral_radius_estimate (Q : main_construction_data_lattice_approximation_and_height_bounds w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S) : ℝ :=
  Q.E.tolerance_epsilon + √(2 * Q.E.residual_bound_expression Q.lattice_height_bound / Q.E.cur.k) / Q.E.theta_automorphic_forms.scaled_power_matrix

theorem scale_zero_id (P : Nat.Primes) (j : ℕ) :
    (prime_field_construction P).up j ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := additive_combinatorics_sieve.Field.main_existence_theorem.frobenius_up_frobenius_power (K := algebraic_closure_zmod P) (p := (P : ℕ)) j (0 : algebraic_closure_zmod P)
  rw [zero_pow (pow_ne_zero _ P.2.ne_zero)] at h
  exact h

theorem up_map_fixes_infinity (P : Nat.Primes) (j : ℕ) : (prime_field_construction P).up j OnePoint.infty = OnePoint.infty := rfl

theorem evaluation_commutes_with_up_map (Q : main_construction_data_lattice_approximation_and_height_bounds w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S) (s : OnePoint (algebraic_closure_zmod p.1.P)) :
    Q.iterate_D_from_D.support_pair s = Q.D.def_height_bounds_and_constructions_2.support_pair ((prime_field_construction p.1.P).up Q.b s) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  exact additive_combinatorics_sieve.Field.main_existence_theorem.pull_map_point (K := algebraic_closure_zmod p.1.P) (p := (p.1.P : ℕ)) Q.b Q.D.def_height_bounds_and_constructions_2 s

theorem evaluation_commutes_with_up_map_prime (Q : main_construction_data_lattice_approximation_and_height_bounds w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S) (s : OnePoint (algebraic_closure_zmod p.1.P)) :
    Q.iterate_E_from_E.support_pair s = Q.E.def_height_bounds_and_constructions_2.support_pair ((prime_field_construction p.1.P).up Q.b' s) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  exact additive_combinatorics_sieve.Field.main_existence_theorem.pull_map_point (K := algebraic_closure_zmod p.1.P) (p := (p.1.P : ℕ)) Q.b' Q.E.def_height_bounds_and_constructions_2 s

theorem beta_at_least_one (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S) : 1 ≤ g.β :=
  (one_le_pow₀ (by linarith [sc.sc_T_lower_bound] : (1 : ℝ) ≤ sc.T)).trans D.beta_T_bounds.1.2.2.2.1

theorem negative_power_bound_energy_decay_error_bounds {T : ℝ} (hT : 1 ≤ T) {k : ℤ} (hk : 1 ≤ k) : T ^ (-k) ≤ T⁻¹ := by
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ hT (by omega)

theorem quadratic_times_negative_power_bound {T : ℝ} (hT : 1 ≤ T) : T ^ 2 * T ^ (-8 : ℤ) ≤ T⁻¹ := by
  have valuation_subring_integral : T ≠ 0 := (by linarith : (0 : ℝ) < T).ne'
  have h : T ^ 2 * T ^ (-8 : ℤ) = T ^ (-6 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ valuation_subring_integral]
    norm_num
  rw [h]
  exact negative_power_bound_energy_decay_error_bounds hT (by norm_num)

theorem sqrt_monotone_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem pair_evaluation_lower_bound_one_step (Q : main_construction_data_lattice_approximation_and_height_bounds w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S)
    (hb : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)) :
    energy_decay_factor Q * inner_product_form Q.iterate_D_from_D Q.iterate_E_from_E ≤ energy_decay_factor Q * inner_product_form (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map Q.u') +
      (sign_at_real_places Q * Q.lattice_height_bound + ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.o) +
      spectral_radius_estimate Q * (sign_at_real_places Q * norm_from_origin (S.field_access Q.D.theta_automorphic_forms.X) + energy_decay_factor Q * norm_from_origin (S.residual_map (Q.xs Q.D.c₀))) +
      norm_from_origin Q.iterate_E_from_E * √(energy_decay_factor Q ^ 2 * scaled_count_bound Q + 2 * energy_decay_factor Q * extended_error_bound Q) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have one_le_exp_beta : 1 ≤ g.β := beta_at_least_one Q.D
  have h_cc_nonzero : 0 < g.η := g.h_eta_pos_4
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hPb : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := one_le_pow₀ hP1
  have h_bound_59 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := one_le_pow₀ hP1
  have hlo : g.β ≤ Q.D.lo := Q.D.lower_endpoint_bound
  have h_lo_nonneg_2 : 0 < Q.D.lo := by linarith
  have cast_expansion_eq : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  have d_def_2 : 0 ≤ Q.D.o := by
    unfold lattice_search_data.o
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (zpow_nonneg (by linarith) _)
  obtain ⟨θ, h_continuous_theta⟩ : ∃ t : ℝ≥0, (t : ℝ) = Real.exp (-g.η) := ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
  obtain ⟨lower_bound_exists, h_nnreal_lo⟩ : ∃ t : ℝ≥0, (t : ℝ) = Q.D.lo := ⟨⟨_, h_lo_nonneg_2.le⟩, rfl⟩
  obtain ⟨ball_norm_equivalence, number_field_height_bound_main⟩ : ∃ t : ℝ≥0, (t : ℝ) = g.β := ⟨⟨_, by linarith⟩, rfl⟩
  obtain ⟨fixed_point_automorphism, h_find_spec⟩ : ∃ t : ℝ≥0, t = (((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0) := ⟨_, rfl⟩
  obtain ⟨h_t_exists, h_sigma_tau⟩ : ∃ t : ℝ≥0, t = (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) := ⟨_, rfl⟩
  have h_bounded_comm : (fixed_point_automorphism : ℝ) = ((p.1.P : ℕ) : ℝ) ^ Q.b := by rw [h_find_spec]; norm_cast
  have h_real_eq_pow : (h_t_exists : ℝ) = ((p.1.P : ℕ) : ℝ) ^ Q.b' := by rw [h_sigma_tau]; norm_cast
  have h_siegel_exists : 0 < θ := by rw [← NNReal.coe_pos, h_continuous_theta]; exact Real.exp_pos _
  have h_theta_le_bound_2 : θ < 1 := by
    rw [← NNReal.coe_lt_coe, h_continuous_theta, NNReal.coe_one]; have h := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith); rwa [Real.exp_zero] at h
  have theta_ne_zero_2 : (θ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr h_siegel_exists).ne'
  have commuting_prod_ne_zero : 0 < fixed_point_automorphism := by rw [← NNReal.coe_pos, h_bounded_comm]; linarith
  have h_pos_3 : 0 < h_t_exists := by rw [← NNReal.coe_pos, h_real_eq_pow]; linarith
  have h_ball_norm_pos : 0 < ball_norm_equivalence := by rw [← NNReal.coe_pos, number_field_height_bound_main]; linarith
  obtain ⟨s, hs⟩ : ∃ t : ℝ≥0, t = θ * (fixed_point_automorphism * lower_bound_exists) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ t : ℝ≥0, t = (1 - θ) * (fixed_point_automorphism * ball_norm_equivalence) := ⟨_, rfl⟩
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (s : ℝ) = sign_at_real_places Q := by
    unfold sign_at_real_places; rw [hs, NNReal.coe_mul, NNReal.coe_mul, h_continuous_theta, h_bounded_comm, h_nnreal_lo]
  have h_epsilon_bound : (ε : ℝ) = energy_decay_factor Q := by
    unfold energy_decay_factor
    rw [hε, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub h_theta_le_bound_2.le, NNReal.coe_one, h_continuous_theta, h_bounded_comm, number_field_height_bound_main]
  have hε0 : 0 < ε := by rw [hε]; exact mul_pos (tsub_pos_of_lt h_theta_le_bound_2) (mul_pos commuting_prod_ne_zero h_ball_norm_pos)
  have h_height_bound_15 : Q.D.def_height_bounds_and_constructions_3 Q.D.c₀ = ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) := by
    unfold lattice_search_data.def_height_bounds_and_constructions_3; rw [Q.D.ul_c0_eq_zero, _root_.smul_zero, map_zero]
  have hh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [Q.D.ul_c0_eq_zero, h0, add_zero, Real.log_one]; positivity
  obtain ⟨V₀, v_bound_2, hpr, hx⟩ := Q.witt_congruence_2 Q.D.c₀
  have orthogonal_pair_2 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.field_access Q.D.theta_automorphic_forms.X) (S.residual_map Q.w_field_2) := spectral_character_approximation.dense_embedding_data.map_preserves_pairing_lattice_pairing_reduction S Q.field_surj_onto_4 Q.h_surj_onto Q.orthogonality
  have hkx := spectral_character_approximation.dense_embedding_data.map_preserves_kernel_and_addition S Q.field_surj_onto_4 Q.h_surj_onto Q.orthogonality Q.is_orthogonal_all
  have hku := spectral_character_approximation.dense_embedding_data.map_preserves_kernel_and_addition S Q.field_surj_onto_4 Q.h_surj_onto Q.orthogonality Q.is_orthogonal
  have h1 : (s : ℝ) * (Q.D.base_sum_none + Q.lattice_height_bound) / θ - composite_error_term_energy_decay_error_bounds Q ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (θ⁻¹ • (s • S.field_access Q.D.theta_automorphic_forms.X)) Q.iterate_D_from_D := by
    have he : θ⁻¹ • (s • S.field_access Q.D.theta_automorphic_forms.X) = fixed_point_automorphism • (lower_bound_exists • S.field_access Q.D.theta_automorphic_forms.X) := by
      rw [smul_smul, smul_smul, hs, ← mul_assoc, inv_mul_cancel₀ h_siegel_exists.ne', one_mul]
    rw [he, h_find_spec, (Q.beta_pull_scaling _ _).1, scale_zero_id]
    have hc : (lower_bound_exists : ℝ) * Q.D.base_sum_none - Q.D.o ≤
        martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (lower_bound_exists • S.field_access Q.D.theta_automorphic_forms.X) Q.D.def_height_bounds_and_constructions_2 :=
      Q.D.ergodic_avg_zero lower_bound_exists (by rw [h_nnreal_lo])
    have h_bound_cond : (s : ℝ) * (Q.D.base_sum_none + Q.lattice_height_bound) / θ = ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.lo * (Q.D.base_sum_none + Q.lattice_height_bound)) := by
      rw [div_eq_iff theta_ne_zero_2, hs, NNReal.coe_mul, NNReal.coe_mul, h_bounded_comm, h_nnreal_lo]; ring
    rw [h_bound_cond]
    rw [h_nnreal_lo] at hc
    have h5 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b)
    have reduction_coordinate_height_dichotomy : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * (g.β * (norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) :=
      mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) (by linarith [norm_nonneg_normed_cone_structure_3 (S.residual_map (Q.xs Q.D.c₀))])) cast_expansion_eq)
    unfold composite_error_term_energy_decay_error_bounds
    linarith
  have e2_intertwining : ε / (1 - θ) = fixed_point_automorphism * ball_norm_equivalence := by
    rw [hε]; exact mul_div_cancel_left₀ _ (tsub_pos_of_lt h_theta_le_bound_2).ne'
  have h2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) ^ 2 - composite_error_term_energy_decay_error_bounds Q ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) ((ε / (1 - θ)) • S.residual_map (Q.xs Q.D.c₀)) Q.iterate_D_from_D := by
    rw [e2_intertwining, NNReal.coe_mul, h_bounded_comm, number_field_height_bound_main, mul_smul, h_find_spec, (Q.beta_pull_scaling _ _).1, scale_zero_id]
    have hc := Q.D.height_inequality_scaled (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh Q.D.c₀ rfl V₀ v_bound_2 hpr (Q.xs Q.D.c₀) hx ball_norm_equivalence
      (by rw [number_field_height_bound_main]; exact Q.D.theta_automorphic_forms.beta_le_complexity)
    rw [h_height_bound_15, number_field_height_bound_main] at hc
    have h5 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b)
    have reduction_coordinate_height_dichotomy : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.o + Q.D.lo * Q.lattice_height_bound) :=
      mul_nonneg (by linarith) (add_nonneg d_def_2 (mul_nonneg h_lo_nonneg_2.le Q.nonneg_7))
    unfold composite_error_term_energy_decay_error_bounds
    linarith
  have h3 : inner_product_form (s • S.field_access Q.D.theta_automorphic_forms.X) (S.residual_map (Q.xs Q.D.c₀)) ≤ (s : ℝ) * (Q.D.base_sum_none + Q.lattice_height_bound) := by
    rw [inner_smul_left_nnreal, inner_symm_normed_cone_structure, hkx.2.1]
    exact mul_le_mul_of_nonneg_left Q.field_height_bound s.2
  have h4 : dist (Q.iterate_D_from_D.support_pair ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P))) (S.residual_map (Q.xs Q.D.c₀)) ≤ Q.D.tolerance_epsilon := by
    rw [evaluation_commutes_with_up_map, scale_zero_id, ← h_height_bound_15]
    exact Q.D.distance_bound_via_v (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh Q.D.c₀ rfl V₀ v_bound_2 hpr _ hx
  have cl_plus_aj_bound := additive_combinatorics_sieve.Field.main_existence_theorem.defect_term (p.1.P : ℕ) ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) θ ε h_siegel_exists h_theta_le_bound_2 hε0
    h1 h2 h3 h4
  have h_height_lift : (ε : ℝ) * norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) ^ 2 - extended_error_bound Q ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (s • S.field_access Q.D.theta_automorphic_forms.X ⊞₂ ε • S.residual_map (Q.xs Q.D.c₀)) Q.iterate_D_from_D -
        martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (s • S.field_access Q.D.theta_automorphic_forms.X) Q.iterate_D_from_D := by
    have hle : (ε : ℝ) * norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) ^ 2 - extended_error_bound Q ≤
        (ε : ℝ) * norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) ^ 2 - composite_error_term_energy_decay_error_bounds Q - norm_from_origin (s • S.field_access Q.D.theta_automorphic_forms.X) * Q.D.tolerance_epsilon := by
      rw [norm_smul_nnreal]
      unfold extended_error_bound
      rw [← eval2_homogeneous_scaling_compatible_embedding_lifting]
      linarith
    exact hle.trans cl_plus_aj_bound
  have hζ : norm_from_origin Q.iterate_D_from_D ^ 2 ≤ norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) ^ 2 + scaled_count_bound Q := by
    rw [(Q.iterate_preserves_invariants (S.residual_map Q.u')).1]
    unfold scaled_count_bound
    exact Q.D.height_squared_inequality (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh V₀ v_bound_2 hpr _ hx
  obtain ⟨t, ht⟩ : ∃ u : ℝ≥0, u = s / h_t_exists := ⟨_, rfl⟩
  have hst : s = h_t_exists * t := by rw [ht, mul_div_assoc', eq_div_iff h_pos_3.ne', mul_comm]
  have htc : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (t : ℝ) = (s : ℝ) := by rw [hst, NNReal.coe_mul, h_real_eq_pow]
  have integrality_under_hasse_derivative_property : (s : ℝ) = Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo) := eval2_homogeneous_scaling_compatible_embedding_lifting
  have h_upper_bound_12 : Q.E.hi ≤ t := by
    have h := hb
    rw [← integrality_under_hasse_derivative_property, ← htc] at h
    exact le_of_mul_le_mul_left h (by linarith)
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := le_trans (one_le_exp_beta.trans (Q.E.lower_endpoint_bound.trans Q.E.lo_le)) h_upper_bound_12
  have height_one_spectrum_of_maximal : (t : ℝ) ≤ s := by
    rw [← htc]; exact le_mul_of_one_le_left t.2 h_bound_59
  have evaluation_property : (s : ℝ) ≤ g.β * Q.combined_structural_conditions_analytic_coordinate_subalgebra := by
    rw [integrality_under_hasse_derivative_property]
    have h_theta_le : Real.exp (-g.η) ≤ 1 := by
      have h := Real.exp_le_exp.mpr (show -g.η ≤ 0 by linarith); rwa [Real.exp_zero] at h
    have ha : ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.hi :=
      mul_le_mul_of_nonneg_left Q.D.lo_le (by linarith)
    have hc : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo := mul_nonneg (by linarith) h_lo_nonneg_2.le
    have hd := mul_le_of_le_one_left hc h_theta_le
    linarith [Q.height_product_bound_2.1]
  have hZT : Q.combined_structural_conditions_analytic_coordinate_subalgebra ≤ sc.T ^ 2 := by
    have h := Q.h_sc_le_threshold
    have h' : sc.T ^ ((1 : ℝ) / 10) ≤ sc.T ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_two] at h'
    linarith
  have htT : (t : ℝ) ≤ g.β * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left hZT (by linarith : (0 : ℝ) ≤ g.β)
    linarith
  have hcz : (t : ℝ) * Q.E.def_height_bounds_and_constructions_5 - Q.E.o ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (t • S.field_access Q.D.theta_automorphic_forms.X) Q.E.def_height_bounds_and_constructions_2 - Q.E.def_height_bounds_and_constructions_2.sup_value := by
    have h := Q.E.height_upper_bound_zero t (by exact_mod_cast height_eq_one_when_in_ring) h_upper_bound_12 htT
    rw [Q.X_eq] at h
    exact h
  have h_graded_ring_cond : ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.def_height_bounds_and_constructions_5 - Q.E.o) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) (s • S.field_access Q.D.theta_automorphic_forms.X) Q.iterate_E_from_E - Q.iterate_E_from_E.sup_value := by
    rw [hst, mul_smul, h_sigma_tau, (Q.beta_pull_scaling _ _).2, scale_zero_id, Q.pull_ratio_invariant.2]
    have := mul_le_mul_of_nonneg_left hcz (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b')
    linarith
  obtain ⟨V₁, hV₁, combined_to_right_projection, hx₁⟩ := Q.witt_congruence_pair Q.v₁
  have h_witt_index := combined_to_right_projection
  rw [← Q.term_yvutsn] at h_witt_index
  have last_component_7 : dist (Q.iterate_E_from_E.support_pair OnePoint.infty) (S.residual_map Q.u') ≤ spectral_radius_estimate Q := by
    rw [evaluation_commutes_with_up_map_prime, up_map_fixes_infinity]
    exact Q.E.dist_bound_with_sqrt_error (fun q hq => Q.E.bounded_by_error_expr Q.v₁ V₁ hV₁ h_witt_index (Q.us Q.v₁) hx₁ Q.lattice_height_bound
      Q.nonneg_7 Q.h_inner_product_bound q hq) Q.u' Q.swapped_valuation_cond
  have hβ' : -((s : ℝ) * (Q.E.def_height_bounds_and_constructions_5 + Q.lattice_height_bound)) ≤ inner_product_form (S.residual_map Q.u') (s • S.residual_map Q.w_field_2) := by
    have hsum := (orthogonal_pair_2.step_partition_characterization (S.residual_map Q.u')).1 hku.1
    have hip : inner_product_form (S.residual_map Q.u') (S.field_access Q.D.theta_automorphic_forms.X) ≤ Q.E.def_height_bounds_and_constructions_5 + Q.lattice_height_bound := by rw [hku.2.1]; exact Q.inner_product_bound_9
    have h7 : inner_product_form (S.residual_map Q.u') (S.residual_map Q.w_field_2) = -inner_product_form (S.residual_map Q.u') (S.field_access Q.D.theta_automorphic_forms.X) :=
      eq_neg_of_add_eq_zero_right hsum
    rw [inner_smul_right_normed_cone_structure, h7, mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hip s.2
  have theta_series_eq := additive_combinatorics_sieve.Field.main_existence_theorem.swap (p.1.P : ℕ) ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) OnePoint.infty ε
    (orthogonal_pair_2.smul s) (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_smul_pair orthogonal_pair_2 hkx.1 s) h_height_lift hζ Q.both_iterates_satisfy_property.2 h_graded_ring_cond last_component_7 hβ'
  have key : (ε : ℝ) * inner_product_form Q.iterate_D_from_D Q.iterate_E_from_E ≤ (ε : ℝ) * inner_product_form (S.residual_map Q.u') (S.residual_map (Q.xs Q.D.c₀)) +
      (s : ℝ) * (Q.E.def_height_bounds_and_constructions_5 + Q.lattice_height_bound) - ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.def_height_bounds_and_constructions_5 - Q.E.o) +
      spectral_radius_estimate Q * (norm_from_origin (s • S.field_access Q.D.theta_automorphic_forms.X) + (ε : ℝ) * norm_from_origin (S.residual_map (Q.xs Q.D.c₀))) +
      norm_from_origin Q.iterate_E_from_E * √((ε : ℝ) ^ 2 * scaled_count_bound Q + 2 * (ε : ℝ) * extended_error_bound Q) := theta_series_eq
  rw [norm_smul_nnreal, inner_symm_normed_cone_structure (S.residual_map Q.u')] at key
  rw [← h_epsilon_bound, ← eval2_homogeneous_scaling_compatible_embedding_lifting]
  have map_witt_vector_eq : (s : ℝ) * Q.E.def_height_bounds_and_constructions_5 = ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.def_height_bounds_and_constructions_5) := by rw [← htc]; ring
  linarith

end energy_decay_error_bounds

end spectral_character_approximation.lattice_approximation_and_height_bounds
