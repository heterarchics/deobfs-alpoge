module
public import Proofs.bootstrap_iteration
public import Proofs.admissible_function_sieve
public import Proofs.log_poly_growth_bounds
public import Proofs.asymptotic_diophantine_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.sieve_bootstrap_existence
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

set_option maxHeartbeats 800000 in
theorem existence_of_parameters_under_constraints : ∀ (C₃ c₂ : ℝ) (cG cS : ℕ), bootstrap_condition (max C₃ 0) c₂ cG →
    ∀ (CP ϑ A' auxiliary_degree_bound_local_embedding_approximation h₀ : ℝ) (box_theta_transform : ℕ), 0 < ϑ → 12 ≤ auxiliary_degree_bound_local_embedding_approximation → 2 * A' + 60 ≤ h₀ →
    1000 * (⌈A'⌉₊ + ⌈auxiliary_degree_bound_local_embedding_approximation⌉₊ + cG + cS + 20) ≤ box_theta_transform → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h : ℝ), sc.n = n → x ^ box_theta_transform ≤ sc.T → 0 < Real.log sc.Y →
      Real.log sc.T ≤ Real.log sc.Y → Real.log sc.Y ≤ B * Real.log x → initial_construction_property w sc h η cS →
    ∀ (m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (f : Λ → ℤ → ℕ) (G e₀ side : ℕ),
      m ≤ n → parameter_conditions η f → (∀ ℓ k, f ℓ k ≤ m) → (Fintype.card Λ : ℝ) ≤ x ^ auxiliary_degree_bound_local_embedding_approximation →
      4 * c₂ / Real.log 2 * Real.log n ≤ G → (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 →
      (e₀ : ℝ) ≤ CP * n * Real.log n →
      (m + 1) * Real.log 5 + ((cG + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (n : ℝ) * Real.log x ^ 3 / Real.log 2 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 / Real.log 2 →
      filter_condition_structure cG ((n : ℝ) ^ 4) sc h η (Fintype.card Λ * (m + 1)) →
      existence_of_struct_with_lwe_rounding_property w sc h η m f (fun s => e₀ + (G + 1) * s) (CP * n ^ 2 * Real.log n) n (sc.T ^ (-(3 / 4 : ℝ)))
        ((n : ℝ) ^ (-(4 * c₂))) (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3) (x ^ (-(A' + 1))) →
      ∃ E ρ o ε U δ : ℝ, 0 ≤ E ∧ E ≤ max CP 0 * n ^ 2 * Real.log n + 1 ∧ E ≤ (n : ℝ) ^ 3 ∧ ρ ≤ x ^ auxiliary_degree_bound_local_embedding_approximation ∧
        sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U ∧ ε ≤ (n : ℝ) ^ (-C₃) ∧ o ≤ sc.T ^ (-(7 / 10 : ℝ)) ∧ δ ≤ x ^ (-A') ∧
        existence_of_struct_with_lwe_rounding_property w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ := by
  intro C₃ c₂ cG cS hG CP ϑ A' auxiliary_degree_bound_local_embedding_approximation h₀ box_theta_transform h_threshold_pos intertwining_structured_decomposition_partition_2 hh₀ mat_vec_eq_delta B
  obtain ⟨x₁, hx₁⟩ := asymptotic_diophantine_bound_2.asymptotic_diophantine_bound CP ϑ auxiliary_degree_bound_local_embedding_approximation A' h₀ B cG cS box_theta_transform h_threshold_pos intertwining_structured_decomposition_partition_2 hh₀ mat_vec_eq_delta
  obtain ⟨x₂, hx₂⟩ := log_power_growth_bounds.complex_bound_log_sq_dominates c₂ CP ϑ h_threshold_pos
  refine ⟨max x₁ x₂, ?_⟩
  intro x hx η hη h_nonvanishing_11 n hxn hnx w sc h hn hT log_height_nonneg hTY h_y_b hSup m Λ _ _ _ f G e₀ side hmn hW hfm hcard wronskian_valuation_bounds_2 term_pfijol he₀
    hz hs1 pfaffian_as_determinant_of_submatrix h_infimum_bound_2 term_kgdqez
  obtain ⟨hx1, rank_subset_le, hn1, h_dioph_approx_cond, h_sub_ne_zero, hb, hc, hB, hcs, valuation_subring_integral, h5, ho, he, extension_defect, threshold_bound_indexing_construction, h_cubic, hUT, hM, hρ, h_support_finite_8, hδ⟩ :=
    hx₁ x (le_trans (le_max_left _ _) hx) n hxn hnx sc.T hT
  have infimum_related_value := hx₂ x (le_trans (le_max_right _ _) hx) n hxn hnx m G e₀ hmn term_pfijol he₀
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := by linarith
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have log_two_le_one : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_u_exists : 0 ≤ Real.log sc.T := le_trans (Real.log_nonneg (by norm_num)) h5
  have h_norm_bound_22 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h_extra_bound_2 : 0 ≤ Real.log sc.Y := log_height_nonneg.le
  have h_log_nonneg_42 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h_finite_place_norm : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) h_dioph_approx_cond
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := le_trans (pow_nonneg valuation_subring_integral.le _) h_infimum_bound_2.t_upper_bound
  have n_log_sq_le_side : (n : ℝ) * Real.log x ^ 2 ≤ side := by
    refine le_trans ?_ hs1
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ quadratic_form_real_part_nonnegativity
    refine le_trans (pow_le_pow_right₀ rank_subset_le (by norm_num : 2 ≤ 3)) ?_
    exact le_div_self (by positivity) linear_le_tower log_two_le_one
  have h_r_lt_pow : ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ side := le_trans infimum_related_value n_log_sq_le_side
  have degree_bound : e₀ + (G + 1) * m ≤ side := by exact_mod_cast h_r_lt_pow
  have hsn : (side : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc (side : ℝ) ≤ 2 * n * Real.log x ^ 3 / Real.log 2 := pfaffian_as_determinant_of_submatrix
      _ = n * (2 * Real.log x ^ 3 / Real.log 2) := by ring
      _ ≤ n * n := mul_le_mul_of_nonneg_left hb quadratic_form_real_part_nonnegativity
      _ = (n : ℝ) ^ 2 := by ring
  have h_inv_t_le_one : ∀ s, ((if s = 0 then e₀ else side : ℕ) : ℝ) ≤ side := by
    intro s
    split_ifs
    · exact le_trans (by exact_mod_cast Nat.le_add_right e₀ ((G + 1) * m)) h_r_lt_pow
    · exact le_rfl
  obtain ⟨E₁, h_approx_condition⟩ : ∃ E₁ : ℝ, E₁ = max CP 0 * n ^ 2 * Real.log n := ⟨_, rfl⟩
  have h_e1_nonneg_2 : 0 ≤ E₁ := by rw [h_approx_condition]; exact mul_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _)) h_log_nonneg_42
  have hq : max CP 0 * Real.log n ≤ n - 1 := by
    have := mul_le_mul_of_nonneg_left h_finite_place_norm (le_max_right CP 0); linarith
  have h_sym : E₁ ≤ (n : ℝ) ^ 2 * (n - 1) := by
    rw [h_approx_condition]; have := mul_le_mul_of_nonneg_left hq (sq_nonneg (n : ℝ)); linarith
  have analytic_at_squared_norm : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn1 (by norm_num)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have h_n_ge_four : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos (by linarith) 4
  have hinv : 1 / (n : ℝ) ^ 4 ≤ 1 := by rw [div_le_one h_n_ge_four]; exact one_le_pow₀ hn1
  have hD : total_weight_bound_gap_condition_sieve_construction h η m f (fun s => e₀ + (G + 1) * s) (CP * n ^ 2 * Real.log n) ≤
      total_weight_bound_gap_condition_sieve_construction h η m f (fun s => e₀ + (G + 1) * s) E₁ := by
    have hE : CP * n ^ 2 * Real.log n ≤ E₁ := by
      rw [h_approx_condition]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) h_log_nonneg_42
    simp only [total_weight_bound_gap_condition_sieve_construction]
    have := mul_le_mul_of_nonneg_left hE (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions (Nat.cast_nonneg (Fintype.card (Λ × Fin (m + 1)))))
    linarith
  obtain ⟨S, hS⟩ := term_kgdqez
  obtain ⟨S₁, hS₁⟩ := approximation_data_admissible_function_sieve.mono hD le_rfl le_rfl le_rfl S
  have h_valuation_iff : zmod_equidistribution_main.lwe_rounding_error_bound sc (evaluate_weight_function h η m f) S₁.y (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3)
      (x ^ (-(A' + 1))) := by rw [hS₁]; exact hS
  have a1 : m ≤ sc.n := by rw [hn]; exact hmn
  have a_le_t_minus_invR_times_J_with_Q : ∀ s ≤ m, (fun s => e₀ + (G + 1) * s) s ≤ (fun s => if s = 0 then e₀ else side) s := by
    intro s hs
    dsimp only
    split_ifs with h0
    · subst h0; simp
    · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (G + 1) hs) e₀) degree_bound
  have ackermann_bound_by_A : (fun s => if s = 0 then e₀ else side) 0 = (fun s => e₀ + (G + 1) * s) 0 := by simp
  have iterate_ack_four_le_ack_six : ((n : ℝ) ^ 4) ^ c₂ ≤ (2 : ℝ) ^ G := by
    have hnpos : (0 : ℝ) < n := by linarith
    have h' : 4 * c₂ * Real.log n ≤ G * Real.log 2 := by
      rw [← div_le_iff₀ linear_le_tower, ← div_mul_eq_mul_div]; exact wronskian_valuation_bounds_2
    rw [← Real.rpow_natCast_mul quadratic_form_real_part_nonnegativity, ← Real.rpow_natCast (2 : ℝ) G, Real.rpow_def_of_pos hnpos,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have a7 : ∀ s < m, (fun s => e₀ + (G + 1) * s) s + G + 1 ≤ (fun s => e₀ + (G + 1) * s) (s + 1) := by
    intro s _
    exact le_of_eq (by ring)
  have iterated_ackermann_bound_galois_descent_iterated_bounds : ((m : ℝ) + 1) * Real.log 5 + cG * Real.log sc.T ≤
      ((((fun s => e₀ + (G + 1) * s) 0 : ℕ) : ℝ) - 1) * Real.log 2 := by
    dsimp only
    simp only [mul_zero, add_zero]
    push_cast at hz
    linarith [mul_nonneg (Nat.cast_nonneg cS : (0 : ℝ) ≤ cS) h_u_exists]
  have a_9_le_g_r : ∀ s ≤ m, (m : ℝ) ^ 2 * (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) ≤ (n : ℝ) ^ 4 := by
    intro s _
    calc (m : ℝ) ^ 2 * (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hmn' 2) ((h_inv_t_le_one s).trans hsn) (Nat.cast_nonneg _)
            (sq_nonneg _)
      _ = (n : ℝ) ^ 4 := by ring
  have h_ackermann_bound : (n : ℝ) ≤ (n : ℝ) ^ 4 := le_self_pow₀ hn1 (by norm_num)
  have h_pow_le_pow_3 : E₁ ≤ (n : ℝ) ^ 4 := by
    have := mul_le_mul_of_nonneg_left (show (n : ℝ) - 1 ≤ (n : ℝ) ^ 2 by linarith) (sq_nonneg (n : ℝ))
    linarith
  have h_iterate_bound : (n : ℝ) ^ (-(4 * c₂)) ≤ ((n : ℝ) ^ 4) ^ (-c₂) := by
    rw [← Real.rpow_natCast_mul quadratic_form_real_part_nonnegativity]; push_cast; exact le_of_eq (by congr 1; ring)
  have rpow_nonneg_4 : 0 ≤ sc.T ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  have h_log_bound_34 : ∀ s ≤ m, Real.log ((2 : ℝ) ^ (fun s => if s = 0 then e₀ else side) s) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    intro s _
    rw [Real.log_pow]
    calc (((fun s => if s = 0 then e₀ else side) s : ℕ) : ℝ) * Real.log 2 ≤ side * Real.log 2 :=
          mul_le_mul_of_nonneg_right (h_inv_t_le_one s) linear_le_tower.le
      _ ≤ 2 * n * Real.log x ^ 3 / Real.log 2 * Real.log 2 := mul_le_mul_of_nonneg_right pfaffian_as_determinant_of_submatrix linear_le_tower.le
      _ = 2 * n * Real.log x ^ 3 := div_mul_cancel₀ _ linear_le_tower.ne'
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := he
  have log_bound_33 : ∀ s ≤ m, (m : ℝ) * Real.log 5 + cS * Real.log sc.T + cG * Real.log sc.T + Real.log 2 ≤
      Real.log ((2 : ℝ) ^ (fun s => e₀ + (G + 1) * s) s) := by
    intro s _
    rw [Real.log_pow]
    have h1 : (e₀ : ℝ) ≤ (((fun s => e₀ + (G + 1) * s) s : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 linear_le_tower.le
    push_cast at hz
    linarith
  have h_log_inequality : 2 * sc.n * Real.log sc.Y + cG * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    rw [hn]
    have power_series_homogenized_eval : (cG : ℝ) ≤ n := by linarith [(Nat.cast_nonneg cS : (0 : ℝ) ≤ cS)]
    have := mul_le_mul power_series_homogenized_eval hTY h_u_exists quadratic_form_real_part_nonnegativity
    linarith
  have h_strict_witness : Real.log sc.Y ≤ (n : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith : (0 : ℝ) ≤ Real.log x)
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hn1 (by norm_num)
    linarith
  have h_log_bound_109 : 3 * sc.n * Real.log sc.Y ≤ 3 * (n : ℝ) ^ 4 := by
    rw [hn]
    have := mul_le_mul_of_nonneg_left h_strict_witness quadratic_form_real_part_nonnegativity
    have bounded_rational_projection_from_linear_map : (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 := by ring
    linarith
  have h_rpow_nonneg : 0 ≤ x ^ (-(A' + 1)) := Real.rpow_nonneg (by linarith) _
  have valuation_eq : 0 ≤ (m : ℝ) * Real.log 5 + cS * Real.log sc.T :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) h_norm_bound_22) (mul_nonneg (Nat.cast_nonneg _) h_u_exists)
  have h_power_le : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    rw [hn]
    have p1 : (m : ℝ) * Real.log 5 ≤ n * Real.log sc.Y := mul_le_mul hmn' (h5.trans hTY) h_norm_bound_22 quadratic_form_real_part_nonnegativity
    have p2 : (cS : ℝ) * Real.log sc.T ≤ n * Real.log sc.Y :=
      mul_le_mul (by linarith [(Nat.cast_nonneg cG : (0 : ℝ) ≤ cG)]) hTY h_u_exists quadratic_form_real_part_nonnegativity
    have two_pow_le_ack_three : 0 ≤ (n : ℝ) * Real.log sc.Y := mul_nonneg quadratic_form_real_part_nonnegativity h_extra_bound_2
    linarith
  have h_zeta_root_cond : zeta_root_condition w sc h η m 0 (log_threshold_exponent η) (3 * sc.n * Real.log sc.Y)
      (sc.T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log sc.T) ((m : ℝ) * Real.log 5 + cS * Real.log sc.T) := by
    refine hSup m a1 _ _ ?_ hUT
    rw [hn]
    have q_bracket_bound : (cS : ℝ) * Real.log sc.T ≤ cS * Real.log sc.Y := mul_le_mul_of_nonneg_left hTY (Nat.cast_nonneg _)
    have pm_identity : ((cS : ℝ) + 2) * Real.log sc.Y ≤ 2 * n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg cG : (0 : ℝ) ≤ cG)]) h_extra_bound_2
    linarith
  have h_card_bound_15 : (Fintype.card Λ * (m + 1) : ℝ) * (4 * (n : ℝ) ^ 4) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hM
    have hxa : 0 ≤ x ^ auxiliary_degree_bound_local_embedding_approximation := Real.rpow_nonneg (by linarith) _
    refine mul_le_mul_of_nonneg_right (mul_le_mul hcard (by linarith) (by positivity) hxa) (by positivity)
  have key := hG ((n : ℝ) ^ 4) h_sub_ne_zero w sc h η m Λ f (fun s => e₀ + (G + 1) * s) (fun s => if s = 0 then e₀ else side)
    G E₁ n (sc.T ^ (-(3 / 4 : ℝ))) ((n : ℝ) ^ (-(4 * c₂))) (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3)
    (x ^ (-(A' + 1))) ((m : ℝ) * Real.log 5 + cS * Real.log sc.T) a1 hW hfm a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds a_9_le_g_r h_ackermann_bound h_e1_nonneg_2 h_pow_le_pow_3 h_iterate_bound rpow_nonneg_4
    ho h_log_bound_34 log_bound_33 h_log_inequality h_log_bound_109 extension_defect h_rpow_nonneg threshold_bound_indexing_construction valuation_eq h_power_le h_zeta_root_cond h_infimum_bound_2 h_card_bound_15 S₁
  obtain ⟨S', hS'⟩ := key
  refine ⟨E₁ + 1 / (n : ℝ) ^ 4, ((n : ℝ) ^ 4) ^ 3, 2 * sc.T ^ (-(3 / 4 : ℝ)) + sc.T⁻¹, ((n : ℝ) ^ 4) ^ (-(max C₃ 0)),
    sc.T ^ (1 / 1000 : ℝ) / 3 - ((n : ℝ) ^ 4) ^ 3,
    2 * x ^ (-(A' + 1)) + ((n : ℝ) ^ 4) ^ 6 * (sc.T ^ (-(3 / 4 : ℝ)) + o₁ sc + Real.sqrt η),
    add_nonneg h_e1_nonneg_2 (by positivity), ?_, ?_, hρ, ?_, ?_, h_support_finite_8, hδ η hη h_nonvanishing_11, S', hS' h_valuation_iff⟩
  · rw [h_approx_condition] at h_e1_nonneg_2 ⊢; linarith
  · linarith
  · linarith
  · rw [← Real.rpow_natCast_mul quadratic_form_real_part_nonnegativity]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith [le_max_left C₃ 0, le_max_right C₃ 0])

theorem log_x_squared_upper_bound : ∀ (c₂ CP ϑ : ℝ), 0 < ϑ → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m G e₀ : ℕ, m ≤ n →
      (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 → (e₀ : ℝ) ≤ CP * n * Real.log n →
      ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ n * Real.log x ^ 2 :=
  fun c₂ CP ϑ h_threshold_pos => log_power_growth_bounds.complex_bound_log_sq_dominates c₂ CP ϑ h_threshold_pos

end spectral_character_approximation.sieve_bootstrap_existence
