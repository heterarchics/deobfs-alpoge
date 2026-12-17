module

public import Proofs.sieve_cone_construction
public import Proofs.rational_approx_height_bound
public import Proofs.three_point_interpolation
public import Proofs.truncated_sequence_weights
public import Proofs.binomial_matrix_inverse
public import Proofs.prime_avoidance_embedding
public import Proofs.height_error_binomial_bound
public import Proofs.binomial_interpolation_bounds
public import Proofs.matrix_house_bound
public import Proofs.galois_valuation_combining
public import Proofs.jacobian_transfer_bounds
public import Proofs.rational_approximation_existence_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
set_option maxHeartbeats 800000 in
theorem to_multilinear_map (w₀ : main_construction_data_additive_combinatorics_sieve L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (extended_node_to_base : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : main_construction_data_additive_combinatorics_sieve L, w.tomasking_structure = w₀.tomasking_structure →
    ∀ {ω : prime_weight_structure} {S G : ℝ}, w.ultrafilter_growth_data ω S G → (∀ P ∈ ω.S, C ≤ (P : ℝ)) →
    ∀ {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0}, 0 < c₀ → c₀ ≤ 1 →
    (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S →
    (∀ P ∈ ω.S, r < (P : ℕ)) → ∀ {β₀ : ℝ}, parameter_conditions ω n k f β₀ h η → S ^ 12 ≤ h → h / c₀ ≤ G →
    ∀ {q₂ : ℕ} [NeZero q₂], valuation_and_integral_element_tools ω S n q₂ →
    w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) →
    ∀ {R B e δ ν : ℝ}, 1 ≤ R → R ≤ S ^ 5 → B ≤ G → 0 ≤ e → e ≤ 1 → 0 ≤ δ → δ ≤ S⁻¹ ^ 10 → 0 ≤ ν →
    (∀ P ∈ ω.S, ∀ (s : ZMod ((P : ℕ) ^ n))
      (E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)),
      uniform_random_variable (fun o i => E i o) → norm_from_origin (construct_modular_element w P n (fun β i => c₀ • quaternion_lie_algebra_lift (n := k) f h η r β i) (fun _ => s) E) ≤ ν) →
    (∀ v : ℤ, 1 ≤ v → v ≤ 3 →
      corner_distance_structure w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • quaternion_lie_algebra_lift (n := k) f h η r β i) (fun P _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n)))
        R B e δ) →
    ∀ τ : L ≃ₐ[ℚ] L,
      corner_distance_structure w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • combined_weight_element_with_hbar (n := k) f h η r h β i) (fun P _ => w.sieve_map_definition P n (τ • ϖ))
        (3 * R + 20) (B + C * (h / c₀ * (ν + 3 * e + 2) ^ 2 + R * Real.log (2 * h * R / c₀))) (e + 1 / S)
        (3 * δ + S⁻¹ ^ 11) := by
  obtain ⟨C₁, h_c1_nonneg, hC₁⟩ := binomial_matrix_interpolation_properties.prime_avoidance_bound_exists extended_node_to_base
  obtain ⟨lattice_reindexing_linear_maps, hHs⟩ := matrix_house_bound.house_uniform_bound_exists ϖ
  obtain ⟨C_normalized, h_c_nonneg, index_membership⟩ := evaluation_subspace_2.extend_apply_on_image w₀.tomasking_structure 3 3 lattice_reindexing_linear_maps
  have hCf : 4 * C_normalized + 1 ≤ max C₁ (4 * C_normalized + 1) := le_max_right _ _
  refine ⟨max C₁ (4 * C_normalized + 1) + 8, by linarith, ?_⟩
  intro w hw ω S G hreg h_intro_4 n N k M r f h η c₀ hc₀ h_c0_le_one hcard h_aeval_in_p_2 β₀ h_ball_bound_2 h_intro_59 h_maps_to_set q₂ _ h_det_norm_lower_bound h_good_regime R B e δ ν
    hR1 hRS h_bound_ge he0 he1 h_delta_nonneg_3 h_delta_le_s h_nonneg_12 hν box_extension_bound τ
  have h_height_bound_6 : (100 : ℝ) ≤ S := hreg.1.1
  have h_s_upper_bound : S ^ 50 ≤ G := hreg.1.2.1
  have h_pow_le_17 : G ^ 1000 ≤ ω.Λ := hreg.1.2.2.2
  have hIn : w.tendsto_to_zero_transverse_tendsto ω := hreg.2.1
  have supported_by_k_3 : w.supported_by_K_only ^ 10 ≤ S := hreg.2.2
  have h_supported_by_k_2 : (1 : ℝ) ≤ w.supported_by_K_only := le_trans (by norm_num) w.entropy_admissible.hundred
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_le_pow_3 : S ≤ S ^ 50 := le_self_pow₀ hS1 (by norm_num)
  have h_subset_5 : S ≤ G := h_le_pow_3.trans h_s_upper_bound
  have h_scale_lower : (100 : ℝ) ≤ G := h_height_bound_6.trans h_subset_5
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G := by linarith
  have h_support_bound_5 : w.supported_by_K_only ≤ S := (le_self_pow₀ h_supported_by_k_2 (by norm_num)).trans supported_by_k_3
  have h_iterate_bound_6 : (1 : ℝ) ≤ S ^ 12 := one_le_pow₀ hS1
  have norm_le_one_2 : (1 : ℝ) ≤ h := h_ball_bound_2.2.2.2.2.2.2.1
  have h_nonneg_7 : 0 < h := by linarith
  have hn1 : 1 ≤ n := h_ball_bound_2.2.2.1
  have c_positive : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have c0_le_one : (c₀ : ℝ) ≤ 1 := by exact_mod_cast h_c0_le_one
  have hδ1 : δ ≤ 1 / 2 := by
    have h1 : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) h_height_bound_6
    have h2 : S⁻¹ ^ 10 ≤ S⁻¹ := pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)
    linarith [show (100 : ℝ)⁻¹ ≤ 1 / 2 by norm_num]
  set t : ℝ≥0 := ⟨h / c₀, div_nonneg h_nonneg_7.le c_positive.le⟩ with ht
  set t' : ℝ≥0 := ⟨c₀ / (3 * h), div_nonneg c_positive.le (by linarith)⟩ with ht'
  set a : ℝ≥0 := ⟨h, h_nonneg_7.le⟩ with ha
  have pred_trace : (t : ℝ) = h / c₀ := rfl
  have range_char_pow : (t' : ℝ) = c₀ / (3 * h) := rfl
  have ball_image_subset : (a : ℝ) = h := rfl
  have h_a_pos : 0 < a := NNReal.coe_pos.mp h_nonneg_7
  have h_t_c_eq_a : t * c₀ = a := NNReal.eq (by push_cast [pred_trace, ball_image_subset]; field_simp)
  have h_t_prime_eq : t' * (3 * a) = c₀ := NNReal.eq (by push_cast [range_char_pow, ball_image_subset]; field_simp)
  have htt' : (t' : ℝ) * t = 1 / 3 := by rw [pred_trace, range_char_pow]; field_simp; try ring
  have h_approx_bound_24 : h ≤ (t : ℝ) := by rw [pred_trace]; exact le_div_self h_nonneg_7.le c_positive c0_le_one
  have h_pow_lower_bound_4 : (100 : ℝ) ≤ S ^ 12 := le_trans h_height_bound_6 (le_self_pow₀ hS1 (by norm_num))
  have height_of_pair_u_one : (2 : ℝ) ≤ t := by linarith
  have g_le_t : (t : ℝ) ≤ G := h_maps_to_set
  have h_t_le_third : (t' : ℝ) ≤ 1 / 3 := by
    rw [range_char_pow, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  intro Z one_point_weighted_sum_probabilistic_independence_bounds
  have rat_exists : ∀ v : Fin 3, ∃ y : w.W.M.F, w.IsRat y R B ∧
      ∀ E : (P : Nat.Primes) → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
        (∀ P ∈ ω.S, w.evasion_condition_field_sieve_construction_2 P n (delta_i S) (E P) fun ν => w.twisted_module_map 1 (Z ν)) →
          approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y (fun P => construct_modular_element w P n (fun β i => c₀ • quaternion_lie_algebra_lift (n := k) f h η r β i)
            (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P)) e δ := fun v =>
    box_extension_bound ((v.val + 1 : ℕ) : ℤ) (by omega) (by have := v.isLt; omega) Z one_point_weighted_sum_probabilistic_independence_bounds
  choose y hyR h_c_exists using rat_exists
  have h_e_eq_zero : ∀ P ∈ ω.S, ∃ E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
      w.evasion_condition_field_sieve_construction_2 P n (delta_i S) E fun ν => w.twisted_module_map 1 (Z ν) := by
    intro P hP
    have hPs : P ∈ w.multiplicative_submultiplicative := hIn hP
    have h_b_ne_zero : ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q₂ := h_det_norm_lower_bound P hP
    have commuting_prod_ne_zero : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
    have h_pow_bound_34 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have pq_membership : ((P : ℕ) : ℝ) ^ n ≤ q₂ := le_trans (le_mul_of_one_le_right commuting_prod_ne_zero h_pow_bound_34) h_b_ne_zero
    have hPQ : (P : ℕ) ^ n ≤ q₂ := by exact_mod_cast pq_membership
    have hq : (0 : ℝ) < q₂ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q₂))
    have hd : (Fintype.card w.D : ℝ) ≤ S := w.card_D_le_bound.trans h_support_bound_5
    have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have h_sum_bound_3 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ delta_i S := by
      show _ ≤ S⁻¹ ^ 20
      rw [div_le_iff₀ hq]
      push_cast
      have s_pow_le_l : S ≤ S⁻¹ ^ 20 * S ^ 80 := by
        rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc S * S ^ 20 = S ^ 21 := by ring
          _ ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ n ≤ S * ((P : ℕ) : ℝ) ^ n := mul_le_mul_of_nonneg_right hd commuting_prod_ne_zero
        _ ≤ (S⁻¹ ^ 20 * S ^ 80) * ((P : ℕ) : ℝ) ^ n := mul_le_mul_of_nonneg_right s_pow_le_l commuting_prod_ne_zero
        _ = S⁻¹ ^ 20 * (((P : ℕ) : ℝ) ^ n * S ^ 80) := by ring
        _ ≤ S⁻¹ ^ 20 * q₂ := mul_le_mul_of_nonneg_left h_b_ne_zero (by positivity)
    obtain ⟨E, hE⟩ := w.existence_of_modular_bound hPs n (q := fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) q₂ hPQ
      (fun _ => le_rfl) Z (by convert one_point_weighted_sum_probabilistic_independence_bounds)
    exact ⟨E, by convert cone_decomposition_bounds.condition_monotone_in_epsilon w hE h_sum_bound_3⟩
  let E₀ : (P : Nat.Primes) → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n) :=
    fun P => if hP : P ∈ ω.S then (h_e_eq_zero P hP).choose else fun _ _ => 0
  have h_disjoint_surj_4 : ∀ P ∈ ω.S, w.evasion_condition_field_sieve_construction_2 P n (delta_i S) (E₀ P) fun ν => w.twisted_module_map 1 (Z ν) := fun P hP => by
    simp only [E₀, dif_pos hP]; exact (h_e_eq_zero P hP).choose_spec
  have h_red : ∀ v, norm_from_origin (y v) ≤ ν + 3 * e + δ := fun v =>
    binomial_matrix_interpolation_properties.height_bound_with_error_binomial_matrix_interpolation_properties w hIn (hyR v) (h_c_exists v E₀ h_disjoint_surj_4) hδ1 (fun P hP => hν P hP _ _ (by convert (h_disjoint_surj_4 P hP).1))
  let parameterized_level_map : Fin 3 → Matrix (Fin 2) (Fin 2) (𝓞 L) := matrix_house_bound.matrix_from_fin3
  have hoff : ∀ v, parameterized_level_map v 0 0 * (τ • ϖ) + parameterized_level_map v 0 1 ≠ 0 := matrix_house_bound.linear_combination_nonzero_matrix_house_bound (extended_node_to_base τ)
  have h_diag_result : evaluation_subspace_2.bounded_height_inequality_number_field w.tomasking_structure 3 3 lattice_reindexing_linear_maps C_normalized := by rw [hw]; exact index_membership
  have field_descent_to_valuation : (100 : ℝ) ≤ G ^ 3 := le_trans h_scale_lower (le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num))
  have h_smul_collinear : R ≤ G := le_trans hRS (le_trans (pow_le_pow_right₀ hS1 (by norm_num : 5 ≤ 50)) h_s_upper_bound)
  have log_bound_32 : (t : ℝ) * R ≤ G * G := mul_le_mul g_le_t h_smul_collinear (by linarith) (by linarith)
  have h_iso : 9 ≤ G * G := by nlinarith
  have term_dnwldc : 4 * (G * G) ≤ G ^ 3 := by
    have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ G by linarith) (mul_nonneg (by linarith : (0:ℝ) ≤ G) (by linarith : (0:ℝ) ≤ G))
    calc 4 * (G * G) ≤ G * (G * G) := this
      _ = G ^ 3 := by ring
  have hρ : ((3 : ℕ) : ℝ) * ((t : ℝ) * R + 3) ≤ G ^ 3 := by push_cast; linarith
  have h_teichmuller_zero : (t : ℝ) * B ≤ G * G :=
    le_trans (mul_le_mul_of_nonneg_left h_bound_ge t.2) (mul_le_mul_of_nonneg_right g_le_t (by linarith))
  have hBs : ∑ _v : Fin 3, (t : ℝ) * B ≤ G ^ 3 := by simp only [Fin.sum_univ_three]; linarith
  have h_lam_apply : (G ^ 3) ^ 20 ≤ ω.Λ := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)) h_pow_le_17
  have h_constants_bound : Real.log ((3 : ℕ) : ℝ) ≤ G ^ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((3 : ℕ) : ℝ) by norm_num)
    push_cast at this ⊢; linarith
  have supported_by_bound_2 : w.supported_by_K_only ≤ G ^ 3 := by linarith [le_self_pow₀ wronskian_valuation_bounds_2 (show 3 ≠ 0 by norm_num)]
  obtain ⟨x, hx, h_ae_nonsingular⟩ := binomial_matrix_interpolation_properties.rat_approximation_height_bound_binomial_matrix_interpolation_properties w ω (S := G ^ 3) (δ := (G ^ 3)⁻¹) (by linarith) hIn
    supported_by_bound_2 (by rw [one_div]) (inv_le_one_of_one_le₀ (by linarith)) parameterized_level_map matrix_house_bound.shear_matrix_det_one matrix_house_bound.matrix_entries_pairwise_independent matrix_house_bound.matrix_entry_house_bound_matrix_house_bound (by norm_num) h_constants_bound (τ • ϖ)
    (hHs τ) hoff h_c_nonneg h_diag_result (y := fun v => t • y v) (R := (t : ℝ) * R) (B := fun _ => (t : ℝ) * B)
    (fun v => IsRat.isRat_smul (hyR v) t) (by positivity) hρ hBs h_lam_apply
  refine ⟨t' • x, ?_, ?_⟩
  · have hx' := IsRat.isRat_smul hx t'
    refine submodule_measure_validity.mono hx' ?_ ?_
    · push_cast
      have e1 : (t' : ℝ) * (3 * ((t : ℝ) * R + 3) + 2 * 3) = 3 * ((t' : ℝ) * t) * R + 15 * t' := by ring
      rw [e1, htt']; linarith
    · set galois_orbit_finiteness_2 := max C₁ (4 * C_normalized + 1) + 8 with h_degree_height_tower
      have h_degree_bound_6 : C_normalized ≤ galois_orbit_finiteness_2 := by linarith
      have h_degree_bound_4 : 8 / 3 * C_normalized ≤ galois_orbit_finiteness_2 := by linarith
      have h_log_height_nonneg_4 : 0 ≤ (ν + 3 * e + 2) ^ 2 := sq_nonneg _
      have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ v, norm_from_origin (t • y v) = (t : ℝ) * norm_from_origin (y v) := fun v => by
        have h1 := binomial_matrix_interpolation_properties.dist_smul_same_inner_product_identities_2_3 (y v) 0 t
        first
          | rw [normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3] at h1
          | rw [_root_.smul_zero_eq_zero_normed_cone_structure_3] at h1
        exact h1
      have log_height_bound : ∀ v, (norm_from_origin (t • y v) + 2) ^ 2 ≤ ((t : ℝ) * (ν + 3 * e + 2)) ^ 2 := fun v => by
        rw [aeval_scaling_homogeneous_norm_and_integral_dependence]
        have h0 : 0 ≤ norm_from_origin (y v) := dist_nonneg
        have h1 := h_red v
        have h2 : (t : ℝ) * norm_from_origin (y v) ≤ t * (ν + 3 * e + δ) := mul_le_mul_of_nonneg_left h1 t.2
        have h3 : (t : ℝ) * δ ≤ t * (1 / 2) := mul_le_mul_of_nonneg_left hδ1 t.2
        have h4 : (0 : ℝ) ≤ t * norm_from_origin (y v) := mul_nonneg t.2 h0
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h_sum_eq_3 : ∑ v : Fin 3, (norm_from_origin ((fun v => t • y v) v) + 2) ^ 2 ≤ 3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2 := by
        simp only [Fin.sum_univ_three]; linarith [log_height_bound 0, log_height_bound 1, log_height_bound 2]
      have h_tr_bound : (2 : ℝ) ≤ t * R := by
        have := mul_le_mul height_of_pair_u_one hR1 (by norm_num) (by positivity : (0 : ℝ) ≤ t); linarith
      have nonvanishing_log_representation : Real.log (2 * ((t : ℝ) * R + 3)) ≤ 2 * Real.log (2 * t * R) := by
        have h1 := Real.log_pow (2 * (t : ℝ) * R) 2
        push_cast at h1
        rw [← h1]
        apply Real.log_le_log (by positivity)
        have hq := mul_le_mul_of_nonneg_right h_tr_bound (by linarith : (0 : ℝ) ≤ t * R)
        linarith
      have h_log_nonneg_59 : 0 ≤ Real.log (2 * ((t : ℝ) * R + 3)) := Real.log_nonneg (by linarith)
      have h_linear_map_2 : ((t : ℝ) * R + 3) * Real.log (2 * ((t : ℝ) * R + 3)) ≤ (4 * t * R) * (2 * Real.log (2 * t * R)) :=
        mul_le_mul (by linarith) nonvanishing_log_representation h_log_nonneg_59 (by positivity)
      have h_sum_mult_log : ∑ _v : Fin 3, (t : ℝ) * B = 3 * (t * B) := by simp only [Fin.sum_univ_three]; ring
      rw [h_sum_mult_log]
      have hA := mul_le_mul_of_nonneg_left h_sum_eq_3 h_c_nonneg
      have hA' := mul_le_mul_of_nonneg_left h_linear_map_2 h_c_nonneg
      have reduce_polynomial_identity_to_S : (t' : ℝ) * (3 * (t * B) + C_normalized * ∑ v : Fin 3, (norm_from_origin ((fun v => t • y v) v) + 2) ^ 2 +
          C_normalized * ((t : ℝ) * R + 3) * Real.log (2 * ((t : ℝ) * R + 3))) ≤
          (t' : ℝ) * (3 * (t * B) + C_normalized * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            C_normalized * ((4 * t * R) * (2 * Real.log (2 * t * R)))) := by
        apply mul_le_mul_of_nonneg_left _ t'.2
        linarith
      have heq : (t' : ℝ) * (3 * (t * B) + C_normalized * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            C_normalized * ((4 * t * R) * (2 * Real.log (2 * t * R)))) =
          B + C_normalized * (t * (ν + 3 * e + 2) ^ 2) + 8 / 3 * C_normalized * (R * Real.log (2 * t * R)) := by
        have e2 : (t' : ℝ) * (3 * (t * B) + C_normalized * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            C_normalized * ((4 * t * R) * (2 * Real.log (2 * t * R)))) = 3 * ((t' : ℝ) * t) * B +
            3 * ((t' : ℝ) * t) * (C_normalized * (t * (ν + 3 * e + 2) ^ 2)) + 8 * ((t' : ℝ) * t) * (C_normalized * (R * Real.log (2 * t * R))) := by
          ring
        rw [e2, htt']; ring
      have bounded_rational_projection_from_linear_map : 2 * h * R / c₀ = 2 * t * R := by rw [pred_trace]; ring
      rw [bounded_rational_projection_from_linear_map, ← pred_trace]
      have h_log_nonneg_26 : 0 ≤ Real.log (2 * (t : ℝ) * R) := Real.log_nonneg (by linarith)
      have hc1 := mul_le_mul_of_nonneg_right h_degree_bound_6 (mul_nonneg t.2 h_log_height_nonneg_4)
      have norm_inv_two_complex_le_one := mul_le_mul_of_nonneg_right h_degree_bound_4 (mul_nonneg (by linarith : (0 : ℝ) ≤ R) h_log_nonneg_26)
      beta_reduce at reduce_polynomial_identity_to_S
      have hfin : B + C_normalized * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) + 8 / 3 * C_normalized * (R * Real.log (2 * t * R)) ≤
          B + galois_orbit_finiteness_2 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2 + R * Real.log (2 * t * R)) := by
        have h_geom_decay_ne_zero : C_normalized * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) ≤ galois_orbit_finiteness_2 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) := hc1
        have h_c_sq_bound_2 : 8 / 3 * C_normalized * (R * Real.log (2 * (t : ℝ) * R)) ≤ galois_orbit_finiteness_2 * (R * Real.log (2 * (t : ℝ) * R)) := norm_inv_two_complex_le_one
        linarith only [h_geom_decay_ne_zero, h_c_sq_bound_2]
      exact (reduce_polynomial_identity_to_S.trans_eq heq).trans hfin
  · intro E hE
    choose g hg0 hgs hgm using fun v : Fin 3 => h_c_exists v E hE
    have hS0 : (0 : ℝ) < S := by linarith
    have h_lower_bound_13 : 100 * S ≤ h := by
      have : S ^ 2 ≤ S ^ 12 := pow_le_pow_right₀ hS1 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h_height_bound_6 hS0.le
      linarith
    have transfer_result : 7 * (t' : ℝ) ≤ 1 / S := by
      rw [range_char_pow]
      have imag_lower_bound := mul_le_mul_of_nonneg_right c0_le_one hS0.le
      calc 7 * (c₀ / (3 * h)) = 7 * c₀ / (3 * h) := by ring
        _ ≤ 1 / S := by
          rw [div_le_div_iff₀ (by positivity) hS0]; linarith
    have g_cubed_inv_le_s_inv : (G ^ 3)⁻¹ ≤ S⁻¹ ^ 11 := by
      rw [inv_pow]
      apply inv_anti₀ (by positivity)
      calc S ^ 11 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
        _ ≤ G := h_s_upper_bound
        _ ≤ G ^ 3 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
    have h_inv_g3_le_one : (G ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨fun P => (1 / 3) * (g 0 P + g 1 P + g 2 P) + 7 * (t' : ℝ), fun P =>
      add_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (hg0 0 P) (hg0 1 P)) (hg0 2 P)))
        (by positivity), ?_, ?_⟩
    · have hsplit : ∑ P ∈ ω.S, ω.w P * ((1 / 3) * (g 0 P + g 1 P + g 2 P) + 7 * (t' : ℝ)) =
          (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 0 P) + (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 1 P) +
          (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 2 P) + 7 * (t' : ℝ) * ∑ P ∈ ω.S, ω.w P := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun P _ => by ring
      refine (le_of_eq hsplit).trans ?_
      rw [ω.gaussian_sum_one_dim_bound]
      linarith [hgs 0, hgs 1, hgs 2]
    · refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.weight_exception_sum_bound.and_complexity ω (prime_weight_structure.weight_exception_sum_bound.and_complexity ω (prime_weight_structure.weight_exception_sum_bound.and_complexity ω h_ae_nonsingular (hgm 0))
        (hgm 1)) (hgm 2)) (by linarith) ?_
      rintro P hP ⟨⟨⟨hQ, h_log_height_nonneg_2⟩, h_q_plus_one_bound⟩, card_lower_bound_5⟩
      beta_reduce
      have hP' : P ∈ w.multiplicative_submultiplicative := hIn hP
      have h_cp_le_p := h_intro_4 P hP
      have h_deriv_on_ratfunc := le_max_right C₁ (4 * C_normalized + 1)
      have approx_closure_witness := le_max_left C₁ (4 * C_normalized + 1)
      have h_seven_le_p : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
      have h_card_bound_8 : 7 ≤ (P : ℕ) := by exact_mod_cast h_seven_le_p
      have c1_le_p_real : C₁ ≤ ((P : ℕ) : ℝ) := by linarith
      have hU : uniform_random_variable (fun o i => E P i o) := by convert (hE P hP).1
      have hrp := h_aeval_in_p_2 P hP
      have hb : ∀ β : Fin N × Fin k × Fin M, decreasing_truncated_sequence_prop n (weight_function_for_triple f h η β) := fun β => binomial_matrix_interpolation_properties.satisfies_property_binomial_matrix_interpolation_properties_2 h_ball_bound_2 β
      have hc : ∀ β : Fin N × Fin k × Fin M, decreasing_truncated_sequence_prop n (weight_function_sum_over_finite (n := k) f h η β.1) :=
        fun β => binomial_matrix_interpolation_properties.satisfies_property_binomial_matrix_interpolation_properties_3 h_ball_bound_2 β.1
      have hbs : ∀ (β : Fin N × Fin k × Fin M) j μ, weight_function_for_triple f h η β j μ ≠ 0 →
          μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * (a : ℝ) :=
        fun β j μ kernel_nonzero_2 => binomial_matrix_interpolation_properties.slice_nonzero_mu_bounds w.rational_linear_map_integrality h_ball_bound_2 hP β j μ kernel_nonzero_2
      have h_weight_range : ∀ (β : Fin N × Fin k × Fin M) j μ, weight_function_for_triple f h η β j μ ≠ 0 → 0 ≤ μ ∧ μ ≤ 2 * (a : ℝ) :=
        fun β j μ kernel_nonzero_2 => by
          obtain ⟨-, h1, h2⟩ := hbs β j μ kernel_nonzero_2
          rw [ball_image_subset] at h1 h2 ⊢
          exact ⟨by linarith, by linarith⟩
      let T : Fin 3 → (w.A.res P).M.F := fun v => construct_modular_element w P n (fun β i => c₀ • quaternion_lie_algebra_lift (n := k) f h η r β i)
        (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P)
      have hst : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)), decreasing_truncated_sequence_prop n (c₀ • quaternion_lie_algebra_lift (n := k) f h η r β i) :=
        fun β i => binomial_matrix_interpolation_properties.scalar_mult_preserves_condition_scalar_mult_equiv_constructions (binomial_matrix_interpolation_properties.interpolation_preserves_property_binomial_matrix_interpolation_properties (hb β) (hc β) i) c₀
      have h_bdd_coeff_cond : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)),
          decreasing_truncated_sequence_prop n ((a • weight_function_linear r (weight_function_for_triple f h η β) (weight_function_sum_over_finite (n := k) f h η β.1)) i) :=
        fun β i => binomial_matrix_interpolation_properties.scalar_mult_preserves_condition_scalar_mult_equiv_constructions (binomial_matrix_interpolation_properties.interpolation_preserves_property_binomial_matrix_interpolation_properties (hb β) (hc β) i) a
      have hT' : ∀ v : Fin 3, construct_modular_element w P n (fun β i => (a • weight_function_linear r (weight_function_for_triple f h η β) (weight_function_sum_over_finite (n := k) f h η β.1)) i)
          (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P) = t • T v := by
        intro v
        rw [show t • T v = construct_modular_element w P n (fun β i => t • (c₀ • quaternion_lie_algebra_lift (n := k) f h η r β i))
            (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P) from
          (binomial_matrix_interpolation_properties.smul_linear_binomial_matrix_interpolation_properties w P h_card_bound_8 n (fun β i => c₀ • quaternion_lie_algebra_lift (n := k) f h η r β i) hst t _ (E P) (by convert hU)).symm]
        congr 1
        funext β i
        rw [← h_t_c_eq_a, mul_smul]
        rfl
      let nd : Fin 3 → OnePoint (algebraic_closure_zmod P) := fun v => ((((v.val + 1 : ℕ) : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))
      have hnd : Function.Injective nd := matrix_house_bound.fin_to_rat_injective (P : ℕ) (by omega)
      have root_norm_bound : ∀ v, w.ι P hP' (parameterized_level_map v 0 0) * (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)).1 + w.ι P hP' (parameterized_level_map v 0 1) * (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)).2 = 0 := by
        intro v
        simp [parameterized_level_map, matrix_house_bound.matrix_from_fin3, nd, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3, map_intCast]
      let s : OnePoint (algebraic_closure_zmod P) := ((((w.sieve_map_definition P n (τ • ϖ)).val : ℕ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))
      have hs : s ∉ Set.range nd := by
        rintro ⟨v, boolean_component_weight⟩
        have h1 : (((v.val + 1 : ℕ) : ℤ) : algebraic_closure_zmod P) = (((w.sieve_map_definition P n (τ • ϖ)).val : ℕ) : algebraic_closure_zmod P) :=
          OnePoint.coe_injective boolean_component_weight
        rw [← binomial_matrix_interpolation_properties.embedding_composition_identity_binomial_matrix_interpolation_properties w hP' hn1] at h1
        have v_eval_ratio_eq := v.isLt
        exact hC₁ w P hP' c1_le_p_real τ ((v.val + 1 : ℕ) : ℤ) (by omega) (by omega) h1.symm
      have existence_special_eigenvector : (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).1 = (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).2 * w.ι P hP' (τ • ϖ) := by
        have e1 : matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s = ((((w.sieve_map_definition P n (τ • ϖ)).val : ℕ) : algebraic_closure_zmod P), 1) := by simp [s, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3]
        rw [e1, binomial_matrix_interpolation_properties.embedding_composition_identity_binomial_matrix_interpolation_properties w hP' hn1, one_mul]
      let z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun p =>
        if p = nd 0 then t • T 0 else if p = nd 1 then t • T 1 else t • T 2
      have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ∀ v, z (nd v) = t • T v := by
        intro v
        simp only [z]
        split_ifs with h0 h1
        · rw [hnd h0]
        · rw [hnd h1]
        · revert h0 h1
          fin_cases v
          exacts [fun h0 _ => (h0 rfl).elim, fun _ h1 => (h1 rfl).elim, fun _ _ => rfl]
      have h_shift_add := binomial_matrix_interpolation_properties.three_point_interpolation_identity w P h_card_bound_8 hn1 hrp (E P) (by convert hU) h_a_pos (fun β => weight_function_for_triple f h η β)
        (fun β => weight_function_sum_over_finite (n := k) f h η β.1) hb hc (fun β j μ => binomial_matrix_interpolation_properties.binary_valued_function_binomial_matrix_interpolation_properties f h η β j μ) hbs
        (fun β j μ => binomial_matrix_interpolation_properties.subadditivity_inequality_binomial_matrix_interpolation_properties h_ball_bound_2 β j μ) z (fun v => (evaluation_degree_bound_weighted_homogeneity_evaluation_integral v).trans (hT' v).symm)
        (w.sieve_map_definition P n (τ • ϖ))
      have hH : limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s = construct_modular_element w P n
          (fun β i => ((3 * a) • weight_function_adjusted r (a : ℝ) (weight_function_for_triple f h η β) (weight_function_sum_over_finite (n := k) f h η β.1)) i)
          (fun _ => w.sieve_map_definition P n (τ • ϖ)) (E P) := h_shift_add
      have h_iterate_stabilized : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)),
          decreasing_truncated_sequence_prop n (((3 * a) • weight_function_adjusted r (a : ℝ) (weight_function_for_triple f h η β) (weight_function_sum_over_finite (n := k) f h η β.1)) i) :=
        fun β i => binomial_matrix_interpolation_properties.scalar_mult_preserves_condition_scalar_mult_equiv_constructions (binomial_matrix_interpolation_properties.interpolation_preserves_condition h_nonneg_7 (hb β) (hc β) (h_weight_range β) i) (3 * a)
      have h_t_zero_beyond_m : construct_modular_element w P n (fun β i => c₀ • combined_weight_element_with_hbar (n := k) f h η r h β i) (fun _ => w.sieve_map_definition P n (τ • ϖ)) (E P) =
          t' • construct_modular_element w P n (fun β i => ((3 * a) • weight_function_adjusted r (a : ℝ) (weight_function_for_triple f h η β) (weight_function_sum_over_finite (n := k) f h η β.1)) i)
            (fun _ => w.sieve_map_definition P n (τ • ϖ)) (E P) := by
        rw [← binomial_matrix_interpolation_properties.smul_linear_binomial_matrix_interpolation_properties w P h_card_bound_8 n
          (fun β i => ((3 * a) • weight_function_adjusted r (a : ℝ) (weight_function_for_triple f h η β) (weight_function_sum_over_finite (n := k) f h η β.1)) i) h_iterate_stabilized t' _ (E P) (by convert hU)]
        congr 1
        funext β i
        rw [← h_t_prime_eq, mul_smul]
        rfl
      have hm : ∀ v, (z (nd v)).step_mean = 0 := fun v => by
        rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integral v, ← hT' v]
        exact binomial_matrix_interpolation_properties.vanishing_binomial_matrix_interpolation_properties w P h_card_bound_8 n _ h_bdd_coeff_cond _ (E P) (by convert hU)
      have h_forall_k_j : ∀ v, dist (w.residual_map P (t • y v)) (z (nd v)) = (t : ℝ) * dist (w.residual_map P (y v)) (T v) := fun v => by
        rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integral v, w.operator_homogeneity, binomial_matrix_interpolation_properties.dist_smul_same_inner_product_identities_2_3]
      have hQx := hQ hP' nd hnd root_norm_bound s hs existence_special_eigenvector z
      beta_reduce at hQx
      simp only [Fin.sum_univ_three, hm, add_zero, abs_zero, h_forall_k_j] at hQx
      have hD : dist (w.residual_map P x) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
          (t : ℝ) * (g 0 P + δ) + t * (g 1 P + δ) + t * (g 2 P + δ) + 6 + (G ^ 3)⁻¹ := by
        have e0 := mul_le_mul_of_nonneg_left h_log_height_nonneg_2 (NNReal.coe_nonneg t)
        have e1 := mul_le_mul_of_nonneg_left h_q_plus_one_bound (NNReal.coe_nonneg t)
        have e2 := mul_le_mul_of_nonneg_left card_lower_bound_5 (NNReal.coe_nonneg t)
        push_cast at hQx
        linarith
      rw [h_t_zero_beyond_m, w.operator_homogeneity, binomial_matrix_interpolation_properties.dist_smul_same_inner_product_identities_2_3, ← hH]
      have h1 := mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg t')
      have e : (t' : ℝ) * ((t : ℝ) * (g 0 P + δ) + t * (g 1 P + δ) + t * (g 2 P + δ) + 6 + (G ^ 3)⁻¹) =
          ((t' : ℝ) * t) * (g 0 P + g 1 P + g 2 P) + 3 * ((t' : ℝ) * t) * δ + 6 * t' + t' * (G ^ 3)⁻¹ := by ring
      rw [e, htt'] at h1
      have h2 : (t' : ℝ) * (G ^ 3)⁻¹ ≤ t' := mul_le_of_le_one_right (NNReal.coe_nonneg t') h_inv_g3_le_one
      have h3 : (0 : ℝ) ≤ S⁻¹ ^ 11 := by positivity
      linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
