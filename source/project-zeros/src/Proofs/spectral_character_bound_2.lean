module

public import Proofs.spectral_frame_parameters
public import Proofs.weighted_sum_lower_bound_2
public import Proofs.riemann_sum_threshold
public import Proofs.simple_function_partition
public import Proofs.entropy_partition_bounds
public import Proofs.entropy_error_term_bound
public import Proofs.vanishing_norm_bounds
public import Proofs.power_sum_inequalities
public import Proofs.bilinear_form_lipschitz_bounds
public import Proofs.coboundary_entropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space entropy_partition_approximation power_sum_inequalities

set_option maxHeartbeats 800000 in
theorem main_inequality_bound_spectral_character_approximation (hH : uniform_nonempty_property) : ∃ c₂ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (A : Finset σ) (Ps : Finset Nat.Primes),
      (∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T) →
    ∀ X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1), uniform_random_variable (fun ω k => X k ω) →
      -(2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β * S ^ c₂) -
          (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 3 ≤
        ∑ P ∈ Ps, Real.log P * (w.apply_pl_b_to_v P (w.build_mf_from_j_x N J X) (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω P A X) -
          N * ∑ α ∈ A, (sum_of_integrals sc.n (a α) - g.β / z ^ 2)) := by
  obtain ⟨frame_lower_bound, c₀, hG⟩ := frame_sum_lower_bound hH
  obtain ⟨h_entropy_bound_9, cN, h_c0_le_n⟩ := main_construction_bound_entropy_partition_approximation hH 10
  obtain ⟨vec_to_int, left_kernel_of_one_minus_eps⟩ := frame_approximation_theorem hH c₀ cN
  refine ⟨frame_lower_bound + 2 * h_entropy_bound_9 + 33, vec_to_int + c₀ + cN + 1, ?_⟩
  intro c' hc' w hiso sc g S z hM σ _ _ N a q Ω _ hF J A Ps hPs X hX
  have h_height_bound_6 : (100 : ℝ) ≤ S := hM.h_z_lower_bound.trans hM.kappa_z_bound
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_bound_122 : sc.T ^ c' ≤ g.β := hM.beta_T_bounds.2.2.2.1
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ (by linarith)) h_bound_122
  have h_log_nonneg_31 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have h_sum_log_nonneg : 0 ≤ ∑ P ∈ Ps, Real.log P := Finset.sum_nonneg fun P _ => h_log_nonneg_31 P
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    subst hA
    have hc : Fintype.card σ = 0 := Fintype.card_eq_zero
    have h0 : ∀ P : Nat.Primes, w.apply_pl_b_to_v P (w.build_mf_from_j_x N J X) (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω P ∅ X) = 0 := by
      intro P
      rw [empty_index_construction_is_zero w N J X]
      exact prime_pl_coeff_zero w P _
    simp [h0, hc]
  obtain ⟨α₀⟩ := hσ
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hF.n_at_least_eight
  have sum_support_prod : 1 ≤ N := by exact_mod_cast hN1
  have h_meet_step : (N : ℝ) ≤ sc.T := hF.lattice_norm_exp_bound.trans (by
    calc sc.T ^ (1 / 10 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_card_eq_degree : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨α₀⟩
  set M : ℝ := ((Fintype.card σ * N : ℕ) : ℝ) with matrix_def_proof
  have combined_geometry_hyp : M = (Fintype.card σ : ℝ) * N := by rw [matrix_def_proof]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ M := by rw [combined_geometry_hyp]; nlinarith
  have hNM : (N : ℝ) ≤ M := by rw [combined_geometry_hyp]; nlinarith
  have h_extra_21 : (A.card : ℝ) * N ≤ M := by
    rw [combined_geometry_hyp]
    have : (A.card : ℝ) ≤ Fintype.card σ := by exact_mod_cast Finset.card_le_univ A
    nlinarith
  have h_log_abs_norm : Real.log sc.T ≤ z := by
    have witt_map_in_graded_ideal : (1 : ℝ) ≤ Ω α₀ := by
      have kernel_nonzero_2 : Ω α₀ ≠ 0 := fun h => by
        have hd := hF.h_dvd_q α₀
        rw [h, zero_dvd_iff] at hd
        exact NeZero.ne (q α₀) hd
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr kernel_nonzero_2
    have h_witness_7 : sc.T ≤ q α₀ := calc
      sc.T = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ c' := pow_le_pow_right₀ (by linarith) (by omega)
      _ = sc.T ^ c' * 1 := (mul_one _).symm
      _ ≤ sc.T ^ c' * Ω α₀ := by gcongr
      _ ≤ q α₀ := hF.frame_bound_2 α₀
    exact (Real.log_le_log (by linarith) h_witness_7).trans (hF.log_q_le_t α₀)
  have h_witness_3 : z ≤ S := hM.kappa_z_bound
  have h_z_lower : (100 : ℝ) ≤ z := hM.h_z_lower_bound
  have hnz : (sc.n : ℝ) ≤ z := hM.n_le_two_en
  have h_exp_bound_9 : Real.exp (g.K * g.η) ≤ 2 := hM.exp_neg_keta_le_three_pow
  have h_fourth_component_4 : g.η ≤ (z ^ 3)⁻¹ := hM.eta_bound_7
  set L : ℕ := ⌈S ^ 7⌉₊ with hessian_def
  have complexification_tensor_lift : S ^ 7 ≤ L := Nat.le_ceil _
  have c6_norm_bound : (1 : ℝ) ≤ S ^ 7 := one_le_pow₀ hS1
  have hL2 : (L : ℝ) ≤ 2 * S ^ 7 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 7 by positivity)
    linarith
  have block_decomp_2 : S ^ 6 ≤ (L : ℝ) := (pow_le_pow_right₀ hS1 (by norm_num)).trans complexification_tensor_lift
  have lattice_membership : (1 : ℝ) ≤ L := c6_norm_bound.trans complexification_tensor_lift
  have h_pow_pos_7 : (0 : ℝ) < L := by linarith
  have h_one_le_l : 1 ≤ L := by exact_mod_cast lattice_membership
  obtain ⟨sc', hn', hT', hY', omega1_relation, hMN, h_j_in_adjoin, box_extension_bound⟩ := left_kernel_of_one_minus_eps c' (by omega) w sc g S z hM σ N a q Ω hF J L complexification_tensor_lift hL2
  set t := scaling_factor_spectral_character_approximation sc g with t_def
  have height_of_finite_family_nonneg : 0 ≤ t := by
    simp only [t_def, scaling_factor_spectral_character_approximation]
    have := g.beta_pos_x
    positivity
  have height_of_pair_u_one : t ≤ 2 * z * g.β := by
    simp only [t_def, scaling_factor_spectral_character_approximation]
    have := g.beta_pos_x
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 := by gcongr
      _ = 2 * z * g.β := by ring
  have hθ : ∀ l : Fin L, (0 : ℝ) ≤ (((l : ℕ) : ℝ) + 1) / L := fun l => by positivity
  have h_pos_zero_two : ∀ (l : Fin L) α, decreasing_truncated_sequence_prop sc.n (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join ∧
      g.consistent_weighting (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join ∧
      ∀ m μ, (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join m μ ≤ 1 :=
    fun l α => threshold_properties (J α).iterative_join (hF.tiles α) (hθ l)
  have hqc : ∀ k : ℕ, k ≤ c' → ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ q α := by
    intro k hk α
    have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
    have house_pow_le_pow_house : (g.β * sc.T) ^ k ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ beta_in_t hk
    rcases le_or_gt 0 (sc.Y ^ sc.n) with log_height_nonneg | log_height_nonneg
    · exact le_trans (mul_le_mul_of_nonneg_left house_pow_le_pow_house log_height_nonneg) (hF.prime_power_norm_lower_bound α)
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg log_height_nonneg.le (by positivity)
      exact this.trans (Nat.cast_nonneg _)
  have h_eval_factor : ∀ l : Fin L,
      Frame c' sc' g S z N (fun α => (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join) q Ω :=
    fun l => ⟨hF.card_le, hF.n_at_least_eight, by rw [hT']; exact hF.lattice_norm_exp_bound, fun α => (h_pos_zero_two l α).2.1,
      by rw [hY', hn', hT']; exact hF.prime_power_norm_lower_bound, hF.log_q_le_t, hF.h_dvd_q, by rw [hT']; exact hF.frame_bound_2,
      by rw [hT']; exact hF.omega_bound_5⟩
  have htd : scaling_factor_spectral_character_approximation sc' g = t := by simp only [t_def, scaling_factor_spectral_character_approximation, hn']
  have boolean_weight_sum : ∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc'.T := by rw [hT']; exact hPs
  let ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data w.A := ⟨Ps, fun P => (w.A.pl P).base_point (w.build_mf_scaled_t N t Ω P A X),
    fun P => ((w.A.pl P).g_lipschitz_and_bilinear_bound (w.build_mf_scaled_t N t Ω P A X) (w.build_mf_scaled_t N t Ω P A X)).2.1⟩
  have hbs : ∀ y : w.A.M.F, field_element_sum ν y = ∑ P ∈ Ps, Real.log P * w.apply_pl_b_to_v P y (w.build_mf_scaled_t N t Ω P A X) :=
    fun y => rfl
  set log_sum := ∑ P ∈ Ps, Real.log P with h_log_sum_def
  have has_deriv_g : ∀ l : Fin L, -(2 * M * g.β * S ^ frame_lower_bound) - log_sum * M * g.β / S ^ 4 ≤
      field_element_sum ν (w.build_mf_from_j_x N (fun α => h_j_in_adjoin α l) X) -
        log_sum * (N * ∑ α ∈ A, (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weighted_sum_exp) := by
    intro l
    have h := hG c' (by omega) w hiso sc' g S z omega1_relation σ N
      (fun α => make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)) q Ω (h_eval_factor l) (fun α i => rfl)
      (fun α i => by rw [hn']; exact threshold_f_bounded_by_n _ _ _ _ _) (fun α => h_j_in_adjoin α l) A Ps boolean_weight_sum X hX
    rw [htd] at h
    have e : ∑ P ∈ Ps, Real.log P * (w.apply_pl_b_to_v P (w.build_mf_from_j_x N (fun α => h_j_in_adjoin α l) X) (w.build_mf_scaled_t N t Ω P A X) -
        N * ∑ α ∈ A, (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weighted_sum_exp) =
        field_element_sum ν (w.build_mf_from_j_x N (fun α => h_j_in_adjoin α l) X) -
          log_sum * (N * ∑ α ∈ A, (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weighted_sum_exp) := by
      rw [hbs, h_log_sum_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun P _ => by ring
    linarith
  have h_place_condition : ∀ l : Fin L, w.approximation_sequence (w.build_mf_from_j_x N (fun α => h_j_in_adjoin α l) X) (2 * N * S ^ h_entropy_bound_9)
      (2 * N * g.β * S ^ h_entropy_bound_9) (2 * Real.sqrt N * (S ^ 10)⁻¹) := by
    intro l
    exact h_c0_le_n w sc' g S z hMN σ hF.card_le _ (fun α => (h_pos_zero_two l α).2.1) q
      (by rw [hY', hn', hT']; exact hqc cN (by omega)) hF.log_q_le_t (fun α => h_j_in_adjoin α l) N sum_support_prod
      (by rw [hT']; exact h_meet_step) X hX
  have norm_nonneg_z : (0 : ℝ) < z := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have beta_ne_zero : (0 : ℝ) < g.β := g.beta_pos_x
  have h_subsolution : ∀ P ∈ Ps, (w.build_mf_scaled_t N t Ω P A X).step_mean = 0 ∧
      norm_from_origin (w.build_mf_scaled_t N t Ω P A X) ≤ 4 * S ^ 2 * g.β * Real.sqrt M := by
    intro P hP
    obtain ⟨h0, h1⟩ := constructed_object_vanishes_with_bound w N height_of_finite_family_nonneg Ω P A X hX hF.log_q_le_t
    refine ⟨h0, h1.trans ?_⟩
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
    have log_witness_bound : Real.log P ≤ z := (Real.log_le_log (by linarith) (hPs P hP).2).trans h_log_abs_norm
    have opaque_X_property_from_group_data : (N : ℝ) * A.card * (Real.log P + z) ≤ M * (2 * S) := by
      have h2 : Real.log P + z ≤ 2 * S := by linarith
      have h3 : 0 ≤ Real.log P + z := by linarith [h_log_nonneg_31 P]
      calc (N : ℝ) * A.card * (Real.log P + z) = (A.card * N) * (Real.log P + z) := by ring
        _ ≤ M * (2 * S) := mul_le_mul h_extra_21 h2 h3 (by linarith)
    have pfaffian_as_determinant_of_submatrix : Real.sqrt (2 * S) ≤ 2 * S := by
      calc Real.sqrt (2 * S) ≤ Real.sqrt ((2 * S) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * S := Real.sqrt_sq (by linarith)
    calc t * Real.sqrt (N * A.card * (Real.log P + z)) ≤ (2 * z * g.β) * Real.sqrt (M * (2 * S)) :=
          mul_le_mul height_of_pair_u_one (Real.sqrt_le_sqrt opaque_X_property_from_group_data) (Real.sqrt_nonneg _) (by positivity)
      _ = (2 * z * g.β) * (Real.sqrt M * Real.sqrt (2 * S)) := by rw [Real.sqrt_mul (by linarith)]
      _ ≤ (2 * S * g.β) * (Real.sqrt M * (2 * S)) :=
          mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_left pfaffian_as_determinant_of_submatrix (Real.sqrt_nonneg _))
            (by positivity) (by positivity)
      _ = 4 * S ^ 2 * g.β * Real.sqrt M := by ring
  have h_const_apply : weighted_log_distance ν ≤ log_sum * (4 * S ^ 2 * g.β * Real.sqrt M) := by
    have height_one_spectrum_of_maximal : weighted_log_distance ν = ∑ P ∈ Ps, Real.log P * dist ((w.A.pl P).base_point (w.build_mf_scaled_t N t Ω P A X)) filtration_data_field_galois_approximation.o := by
      simp only [weighted_log_distance, ν]
    rw [height_one_spectrum_of_maximal, h_log_sum_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun P hP => ?_
    have hd : dist ((w.A.pl P).base_point (w.build_mf_scaled_t N t Ω P A X)) filtration_data_field_galois_approximation.o = norm_from_origin (w.build_mf_scaled_t N t Ω P A X) := by
      rw [(w.A.pl P).dist_projection_to_origin_eq_norm, zero_coboundary_is_identity (h_subsolution P hP).1]
    rw [hd]
    exact mul_le_mul_of_nonneg_left (h_subsolution P hP).2 (h_log_nonneg_31 P)
  have h_comap_ne_zero : 0 ≤ weighted_log_distance ν := lipschitz_constant_nonneg ν
  have h_delta_nonneg_3 : (0 : ℝ) < (S ^ 10)⁻¹ := by positivity
  have hδ1 : (S ^ 10)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hR1 : (1 : ℝ) ≤ 2 * N * S ^ h_entropy_bound_9 := by
    have h1 : (1 : ℝ) ≤ N * S ^ h_entropy_bound_9 := one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hS1)
    linarith
  have hsplit := entropy_bound_with_error_terms w (Finset.univ : Finset (Fin L)) (N := L) (by simp)
    (fun l => w.build_mf_from_j_x N (fun α => h_j_in_adjoin α l) X) (fun l _ => constructed_object_vanishes w N _ X hX)
    (fun _ => 2 * N * g.β * S ^ h_entropy_bound_9) (fun _ => 2 * Real.sqrt N * (S ^ 10)⁻¹) (fun l _ => h_place_condition l)
    h_delta_nonneg_3 hδ1 hR1 ν
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsplit
  obtain ⟨Y', h_def_y⟩ : ∃ Y', Y' = span_of_finset_pairwise Finset.univ fun l : Fin L => (L : ℝ≥0)⁻¹ • w.build_mf_from_j_x N (fun α => h_j_in_adjoin α l) X :=
    ⟨_, rfl⟩
  obtain ⟨power_product_matrix, tower_eq_product⟩ : ∃ power_product_matrix, power_product_matrix = field_element_sum ν (span_of_finset_pairwise Finset.univ fun l : Fin L => w.build_mf_from_j_x N (fun α => h_j_in_adjoin α l) X) :=
    ⟨_, rfl⟩
  have h_product_d_eq : field_element_sum ν Y' = (L : ℝ)⁻¹ * power_product_matrix := by
    have h_y_prime_eq_box_sum : Y' = (L : ℝ≥0)⁻¹ • span_of_finset_pairwise Finset.univ (fun l : Fin L => w.build_mf_from_j_x N (fun α => h_j_in_adjoin α l) X) := by
      rw [h_def_y]; exact (additive_combinatorics_sieve.scalar_mul_sum_commutes _ _ _).symm
    rw [h_y_prime_eq_box_sum, tower_eq_product, hbs, hbs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have h := (w.A.pl P).b_scales_linearly ((L : ℝ≥0)⁻¹) 0
      (span_of_finset_pairwise Finset.univ (fun l : Fin L => w.build_mf_from_j_x N (fun α => h_j_in_adjoin α l) X)) ((w.A.pl P).base_point (w.build_mf_scaled_t N t Ω P A X))
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at h
    simp only [main_construction_data_additive_combinatorics_sieve.apply_pl_b_to_v]
    rw [h]
    push_cast
    ring
  have mul_le_mul_right_3 : (w.build_mf_from_j_x N J X).step_mean = 0 := constructed_object_vanishes w N J X hX
  have map_witt_vector_eq : Y'.step_mean = 0 := by
    rw [h_def_y]; exact scaled_sum_vanishes w _ _ _ (fun l _ => constructed_object_vanishes w N _ X hX)
  have hlip : field_element_sum ν Y' - field_element_sum ν (w.build_mf_from_j_x N J X) ≤ dist (w.build_mf_from_j_x N J X) Y' * weighted_log_distance ν := by
    rw [hbs, hbs, ← Finset.sum_sub_distrib]
    show _ ≤ _ * ∑ P ∈ Ps, Real.log P * dist ((w.A.pl P).base_point (w.build_mf_scaled_t N t Ω P A X)) filtration_data_field_galois_approximation.o
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun P _ => ?_
    have h := b_lipschitz_in_y_additive_combinatorics_sieve (w.A.pl P) mul_le_mul_right_3 map_witt_vector_eq (ν.lub_value P)
    have h' := (abs_le.mp h).1
    simp only [main_construction_data_additive_combinatorics_sieve.apply_pl_b_to_v]
    have hl := h_log_nonneg_31 P
    calc Real.log P * (w.A.pl P).b Y' ((w.A.pl P).base_point (w.build_mf_scaled_t N t Ω P A X)) -
          Real.log P * (w.A.pl P).b (w.build_mf_from_j_x N J X) ((w.A.pl P).base_point (w.build_mf_scaled_t N t Ω P A X)) =
          Real.log P * ((w.A.pl P).b Y' ((w.A.pl P).base_point (w.build_mf_scaled_t N t Ω P A X)) -
            (w.A.pl P).b (w.build_mf_from_j_x N J X) ((w.A.pl P).base_point (w.build_mf_scaled_t N t Ω P A X))) := by ring
      _ ≤ Real.log P * (dist (w.build_mf_from_j_x N J X) Y' * dist ((w.A.pl P).base_point (w.build_mf_scaled_t N t Ω P A X)) filtration_data_field_galois_approximation.o) :=
          mul_le_mul_of_nonneg_left (by rw [← neg_sub]; exact neg_le.mpr h') hl
      _ = dist (w.build_mf_from_j_x N J X) Y' * (Real.log P * dist ((w.A.pl P).base_point (w.build_mf_scaled_t N t Ω P A X)) filtration_data_field_galois_approximation.o) := by ring
  have hnr : dist (w.build_mf_from_j_x N J X) Y' ≤ Real.sqrt M / S ^ 6 := by
    have := box_extension_bound X hX
    rw [← h_def_y] at this
    rw [combined_geometry_hyp]
    exact this
  have h_cc_nonzero : 0 ≤ g.η := g.h_eta_pos_4.le
  have eta_le_one : 0 ≤ 1 - g.η := by linarith [g.eta_bound_7]
  have h_e_eq_zero : 0 ≤ Real.exp (g.K * g.η) - 1 := by
    have h1 := Real.add_one_le_exp (g.K * g.η)
    have h2 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) h_cc_nonzero
    linarith
  have cl_plus_aj_bound : ∀ α, (L : ℝ) * (sum_of_integrals sc.n (a α) - g.β / z ^ 2 - 2 * z * g.β / S ^ 6) ≤
      ∑ l : Fin L, (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weighted_sum_exp := by
    intro α
    have hd := riemann_lower_bound (g := g) (J α).iterative_join (hF.tiles α) (J α).le_one h_one_le_l
    have moller_column_decomposition := exponential_bound_entropy_partition_approximation (g := g) (J α).iterative_join (hF.tiles α) (J α).le_one
    rw [← Fin.sum_univ_eq_sum_range
      (fun l : ℕ => sum_of_integrals sc.n (make_threshold_structure g sc.n (a α) (((l : ℝ) + 1) / L)).iterative_join) L] at hd
    have hfg : (1 - g.η) * ∑ l : Fin L, sum_of_integrals sc.n (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join ≤
        ∑ l : Fin L, (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weighted_sum_exp := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => CoefficientData.eta_weighted_lower_bound _ _
    have h_final_2 : 0 ≤ g.β * Real.exp (g.K * g.η) := mul_nonneg beta_ne_zero.le (Real.exp_pos _).le
    have hε : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L ≤ 2 * z * g.β / S ^ 6 := by
      rw [div_le_div_iff₀ h_pow_pos_7 (pow_pos hS0 6)]
      have h1 : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) ≤ z * (g.β * 2) :=
        mul_le_mul hnz (mul_le_mul_of_nonneg_left h_exp_bound_9 beta_ne_zero.le) h_final_2 norm_nonneg_z.le
      calc (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) * S ^ 6 ≤ z * (g.β * 2) * S ^ 6 :=
            mul_le_mul_of_nonneg_right h1 (pow_pos hS0 6).le
        _ ≤ z * (g.β * 2) * L := mul_le_mul_of_nonneg_left block_decomp_2 (mul_nonneg norm_nonneg_z.le (by linarith))
        _ = 2 * z * g.β * L := by ring
    have h_obtain_mid : sum_of_integrals sc.n (a α) ≤ z * g.β := by
      have h1 : (sc.n : ℝ) * (g.β * (Real.exp (g.K * g.η) - 1)) ≤ z * (g.β * 1) :=
        mul_le_mul hnz (mul_le_mul_of_nonneg_left (by linarith) beta_ne_zero.le) (mul_nonneg beta_ne_zero.le h_e_eq_zero) norm_nonneg_z.le
      linarith
    have generic_point_support : g.η * sum_of_integrals sc.n (a α) ≤ g.β / z ^ 2 := by
      calc g.η * sum_of_integrals sc.n (a α) ≤ g.η * (z * g.β) := mul_le_mul_of_nonneg_left h_obtain_mid h_cc_nonzero
        _ ≤ (z ^ 3)⁻¹ * (z * g.β) := mul_le_mul_of_nonneg_right h_fourth_component_4 (mul_nonneg norm_nonneg_z.le beta_ne_zero.le)
        _ = g.β / z ^ 2 := by field_simp
    have hε0 : 0 ≤ (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) h_final_2) h_pow_pos_7.le
    set s := ∑ l : Fin L, sum_of_integrals sc.n (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join with hs
    set D := sum_of_integrals sc.n (a α) with hD
    set ε := (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L with set_eps
    have h_decomposition : (L : ℝ) * (D - ε) ≤ s := by
      have h1 := mul_le_mul_of_nonneg_left hd h_pow_pos_7.le
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h_pow_pos_7.ne', one_mul] at h1
      linarith
    have h2 : (1 - g.η) * ((L : ℝ) * (D - ε)) ≤ (1 - g.η) * s := mul_le_mul_of_nonneg_left h_decomposition eta_le_one
    have h4 : (L : ℝ) * (g.η * D) ≤ L * (g.β / z ^ 2) := mul_le_mul_of_nonneg_left generic_point_support h_pow_pos_7.le
    have h5 : (L : ℝ) * ε ≤ L * (2 * z * g.β / S ^ 6) := mul_le_mul_of_nonneg_left hε h_pow_pos_7.le
    have reduction_coordinate_height_dichotomy : 0 ≤ (L : ℝ) * (g.η * ε) := mul_nonneg h_pow_pos_7.le (mul_nonneg h_cc_nonzero hε0)
    linarith
  have h_in_span_2 : ∑ l : Fin L, log_sum * (N * ∑ α ∈ A, (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weighted_sum_exp) -
      L * (2 * M * g.β * S ^ frame_lower_bound + log_sum * M * g.β / S ^ 4) ≤ ∑ l : Fin L, field_element_sum ν (w.build_mf_from_j_x N (fun α => h_j_in_adjoin α l) X) := by
    have h := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin L))) => has_deriv_g l
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    linarith
  have hswap : ∑ l : Fin L, log_sum * (N * ∑ α ∈ A, (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weighted_sum_exp) =
      log_sum * (N * ∑ α ∈ A, ∑ l : Fin L, (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weighted_sum_exp) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  rw [hswap] at h_in_span_2
  have hA : (L : ℝ) * ∑ α ∈ A, (sum_of_integrals sc.n (a α) - g.β / z ^ 2) - L * (A.card * (2 * z * g.β / S ^ 6)) ≤
      ∑ α ∈ A, ∑ l : Fin L, (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weighted_sum_exp := by
    have h := Finset.sum_le_sum fun α (_ : α ∈ A) => cl_plus_aj_bound α
    have e : ∑ α ∈ A, (L : ℝ) * (sum_of_integrals sc.n (a α) - g.β / z ^ 2 - 2 * z * g.β / S ^ 6) =
        L * ∑ α ∈ A, (sum_of_integrals sc.n (a α) - g.β / z ^ 2) - L * (A.card * (2 * z * g.β / S ^ 6)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have division_alg_witness : 0 ≤ log_sum * N := mul_nonneg h_sum_log_nonneg (Nat.cast_nonneg N)
  have h_mul_bound_2 := mul_le_mul_of_nonneg_left hA division_alg_witness
  have h_eps_sum_bound : log_sum * N * (A.card * (2 * z * g.β / S ^ 6)) ≤ 2 * (log_sum * M * g.β / S ^ 5) := by
    calc log_sum * N * (A.card * (2 * z * g.β / S ^ 6)) = log_sum * (A.card * N) * (2 * z * g.β / S ^ 6) := by ring
      _ ≤ log_sum * M * (2 * S * g.β / S ^ 6) := by gcongr
      _ = 2 * (log_sum * M * g.β / S ^ 5) := by field_simp; try ring
  have h_mul_le_mul_7 := mul_le_mul_of_nonneg_left h_eps_sum_bound h_pow_pos_7.le
  have sqrt_card_le : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (by linarith)
  have sqrt_one_le_2 : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM1
  have step_bound_2 : Real.sqrt N ≤ Real.sqrt M := Real.sqrt_le_sqrt hNM
  have hdt : dist (w.build_mf_from_j_x N J X) Y' * weighted_log_distance ν ≤ 4 * (log_sum * M * g.β / S ^ 4) := by
    calc dist (w.build_mf_from_j_x N J X) Y' * weighted_log_distance ν ≤ (Real.sqrt M / S ^ 6) * (log_sum * (4 * S ^ 2 * g.β * Real.sqrt M)) :=
          mul_le_mul hnr h_const_apply h_comap_ne_zero (by positivity)
      _ = 4 * (log_sum * (Real.sqrt M * Real.sqrt M) * g.β / S ^ 4) := by field_simp; try ring
      _ = 4 * (log_sum * M * g.β / S ^ 4) := by rw [sqrt_card_le]
  have weighted_log_dist_bound : 2 * (L * (2 * Real.sqrt N * (S ^ 10)⁻¹) + 4 * L * (S ^ 10)⁻¹) * weighted_log_distance ν ≤
      L * (48 * (log_sum * M * g.β / S ^ 8)) := by
    have hk : 2 * Real.sqrt N + 4 ≤ 6 * Real.sqrt M := by linarith
    have hpre : 0 ≤ 2 * (L : ℝ) * (S ^ 10)⁻¹ := by positivity
    calc 2 * (L * (2 * Real.sqrt N * (S ^ 10)⁻¹) + 4 * L * (S ^ 10)⁻¹) * weighted_log_distance ν =
          (2 * L * (S ^ 10)⁻¹) * (2 * Real.sqrt N + 4) * weighted_log_distance ν := by ring
      _ ≤ (2 * L * (S ^ 10)⁻¹) * (6 * Real.sqrt M) * (log_sum * (4 * S ^ 2 * g.β * Real.sqrt M)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk hpre) h_const_apply h_comap_ne_zero (by positivity)
      _ = L * (48 * (log_sum * (Real.sqrt M * Real.sqrt M) * g.β / S ^ 8)) := by field_simp; try ring
      _ = L * (48 * (log_sum * M * g.β / S ^ 8)) := by rw [sqrt_card_le]
  have hk_node_component := mul_le_mul_of_nonneg_left (log_polynomial_inequality_power_sum_inequalities h_entropy_bound_9 h_height_bound_6 hN1 h_meet_step h_log_abs_norm h_witness_3 lattice_membership hL2) h_pow_pos_7.le
  have h_good_structure_bound : (L : ℝ) * field_element_sum ν Y' = power_product_matrix := by rw [h_product_d_eq, ← mul_assoc, mul_inv_cancel₀ h_pow_pos_7.ne', one_mul]
  rw [← tower_eq_product] at hsplit
  have h_height_2 := power_sum_inequality_power_sum_inequalities frame_lower_bound h_entropy_bound_9 h_height_bound_6 (Nat.cast_nonneg N) hNM one_le_exp_beta
  have intro_hypothesis_7 := inverse_power_decay_inequality (Λ := log_sum) (M := M) (β := g.β) h_height_bound_6 (by positivity)
  have h_sum_log_bound : ∑ P ∈ Ps, Real.log P * (w.apply_pl_b_to_v P (w.build_mf_from_j_x N J X) (w.build_mf_scaled_t N t Ω P A X) -
      N * ∑ α ∈ A, (sum_of_integrals sc.n (a α) - g.β / z ^ 2)) =
      field_element_sum ν (w.build_mf_from_j_x N J X) - log_sum * (N * ∑ α ∈ A, (sum_of_integrals sc.n (a α) - g.β / z ^ 2)) := by
    rw [hbs, h_log_sum_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  rw [h_sum_log_bound]
  have h_mul_le_11 := mul_le_mul_of_nonneg_left (hlip.trans hdt) h_pow_pos_7.le
  have commutator_in_r := mul_le_mul_of_nonneg_left (add_le_add h_height_2 intro_hypothesis_7) h_pow_pos_7.le
  have key : (L : ℝ) * (-(2 * M * g.β * S ^ (frame_lower_bound + 2 * h_entropy_bound_9 + 33)) - log_sum * M * g.β / S ^ 3) ≤
      L * (field_element_sum ν (w.build_mf_from_j_x N J X) - log_sum * (N * ∑ α ∈ A, (sum_of_integrals sc.n (a α) - g.β / z ^ 2))) := by
    linarith
  exact le_of_mul_le_mul_left key h_pow_pos_7

end spectral_character_approximation

end
