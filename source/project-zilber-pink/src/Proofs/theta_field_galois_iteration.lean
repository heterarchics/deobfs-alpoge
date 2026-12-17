module
public import Proofs.field_sieve_galois_approximation
public import Proofs.rational_approx_bound_2
public import Proofs.rat_approximation_sieve
public import Proofs.large_sieve_local
public import Proofs.rational_approximation_bound_2
public import Proofs.projection_module_properties
public import Proofs.measurable_sequence_bounds
public import Proofs.step_function_norm_bounds
public import Proofs.bounded_path_discretization
public import Proofs.zeta_frobenius_convergence
public import Proofs.measurable_sequence_bounds_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
private lemma existence_of_good_theta_field_galois_approximation {Θ : Type} [Fintype Θ] [Nonempty Θ] (ω : prime_weight_structure) (good_function_structure_probabilistic_independence_bounds : Θ → Nat.Primes → Prop)
    (indicator_vec : Θ → Nat.Primes → ℝ) {o K : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ P ∈ ω.S, ((Finset.univ.filter fun θ => ¬ good_function_structure_probabilistic_independence_bounds θ P).card : ℝ) / Fintype.card Θ ≤ o)
    (h2 : ∀ P ∈ ω.S, (∑ θ, if good_function_structure_probabilistic_independence_bounds θ P then indicator_vec θ P else 0) / Fintype.card Θ ≤ o) :
    ∃ θ, ∑ P ∈ ω.S, ω.w P * (if good_function_structure_probabilistic_independence_bounds θ P then indicator_vec θ P else K) ≤ (1 + K) * o := by
  have h_pos_n : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hc : ∀ P ∈ ω.S, ∑ θ, (if good_function_structure_probabilistic_independence_bounds θ P then indicator_vec θ P else K) ≤ (Fintype.card Θ : ℝ) * ((1 + K) * o) := by
    intro P hP
    have e1 : ∀ θ, (if good_function_structure_probabilistic_independence_bounds θ P then indicator_vec θ P else K) =
        (if good_function_structure_probabilistic_independence_bounds θ P then indicator_vec θ P else 0) + (if ¬ good_function_structure_probabilistic_independence_bounds θ P then K else 0) := by
      intro θ
      by_cases h : good_function_structure_probabilistic_independence_bounds θ P <;> simp [h]
    have e2 : ∑ θ, (if ¬ good_function_structure_probabilistic_independence_bounds θ P then K else 0) =
        ((Finset.univ.filter fun θ => ¬ good_function_structure_probabilistic_independence_bounds θ P).card : ℝ) * K := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun θ _ => e1 θ), Finset.sum_add_distrib, e2]
    have a1 := h1 P hP
    have a2 := h2 P hP
    rw [div_le_iff₀ h_pos_n] at a1 a2
    have a3 := mul_le_mul_of_nonneg_right a1 hK
    nlinarith
  have hsum : ∑ θ, ∑ P ∈ ω.S, ω.w P * (if good_function_structure_probabilistic_independence_bounds θ P then indicator_vec θ P else K) ≤ ∑ h_embedding_2 : Θ, (1 + K) * o := by
    have g_inverse_lipschitz : ∑ h_embedding_2 : Θ, (1 + K) * o = (Fintype.card Θ : ℝ) * ((1 + K) * o) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [g_inverse_lipschitz, Finset.sum_comm]
    calc ∑ P ∈ ω.S, ∑ θ, ω.w P * (if good_function_structure_probabilistic_independence_bounds θ P then indicator_vec θ P else K)
        = ∑ P ∈ ω.S, ω.w P * ∑ θ, (if good_function_structure_probabilistic_independence_bounds θ P then indicator_vec θ P else K) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ P ∈ ω.S, ω.w P * ((Fintype.card Θ : ℝ) * ((1 + K) * o)) :=
          Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (hc P hP) (ω.nonneg P)
      _ = (Fintype.card Θ : ℝ) * ((1 + K) * o) := by rw [← Finset.sum_mul, ω.gaussian_sum_one_dim_bound, one_mul]
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨θ, hθ⟩

set_option maxHeartbeats 800000 in
theorem main_construction_data_additive_combinatorics_sieve.main_iteration_step_field_galois_approximation_3 (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {V : Fin 2 → saturation_set → 𝓞 L} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ} {o : ℝ} {Hn : ℕ} {t₀ lam σ : ℝ}
    (reduce_polynomial_identity_to_S : w.active_positive_weighted_pair ω S n V γ e i₀ o Hn t₀ lam σ) (ho : o ≤ S⁻¹ ^ 8) (ht₀ : S ^ 4 ≤ t₀) (h_t0_le_lam : t₀ ≤ lam)
    (is_homogeneous_2 : lam ≤ G)
    (hσ : 1 ≤ σ) (h_sigma_in_s : σ ≤ S) (term_cwfroh : Real.log Hn ≤ S) (h_card_sum_2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e)
    (he : e ≤ 1) (hi₀ : i₀ + 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : decreasing_truncated_sequence_prop i₀ om) (om_le_s_minus_one : ∀ i μ, (om i μ : ℝ) ≤ S - 1)
    (sieve_nonzero_cond : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0)
    (hlip : ∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|)
    (ht : w.chain_and_tails_property ω S n (fun _ => ![om, om]) V) {B e' : ℝ} (hB₀ : 0 ≤ B) (hB : B ≤ G) (coroot_commutes_with_other_e : e' ≤ 3 / 2)
    (h : w.approximation_with_fixed_radius ω S n (fun _ => ![om, om]) V B e') :
    w.approximation_with_fixed_radius ω S n (fun _ => ![additive_combinatorics_sieve.scaled_error_bound_gamma γ e om, additive_combinatorics_sieve.error_bound_no_gamma e om]) V
      (B + S ^ 30 + 4 * w.supported_by_K_only * lam * (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) ^ 2 * Real.log (2 * Hn))
      (e' + 2 / S) := by
  classical
  have hq := hreg.1
  obtain ⟨h_height_bound_10, h_s_upper_bound, h_log_nonneg_28, h_pow_le_13⟩ := hq
  have hω : w.monotone_predicate_le ω := hreg.2.1
  have imag_lower_bound : w.supported_by_K_only ≤ S := hreg.bound_le_S
  have hc0 : 0 ≤ w.supported_by_K_only := le_trans (Nat.cast_nonneg _) w.card_D_le_bound
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have wronskian_valuation_bounds : 1 ≤ G := by
    have : (1 : ℝ) ≤ S ^ 50 := one_le_pow₀ hS1
    linarith
  have h_min_spec : 0 < G := by linarith
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, h_f_property_2, hf⟩ := h
  set ρ₀ : ℝ := 40 * σ * (1 + Real.log (σ * G ^ 2)) + 4 with rho_def_3
  have log_nonneg_10 : 0 ≤ Real.log (σ * G ^ 2) := Real.log_nonneg (by nlinarith)
  have h_rho_lower : 4 ≤ ρ₀ := by nlinarith
  have rho_upper_bound : ρ₀ ≤ 200 * S ^ 2 := additive_combinatorics_sieve.parameter_log_power_bounds.log_bound_by_S_squared h_height_bound_10 wronskian_valuation_bounds h_log_nonneg_28 hσ h_sigma_in_s
  have ht' : w.chain_and_tails_property ω S n (fun _ => ![additive_combinatorics_sieve.scaled_error_bound_gamma γ e om, additive_combinatorics_sieve.error_bound_no_gamma e om]) V :=
    measurable_sequence_inequalities.transform_preservation w h_card_sum_2 hγ he₀ hi₀ hom om_le_s_minus_one ht
  obtain ⟨Θ, _, _, D, hD⟩ := reduce_polynomial_identity_to_S om hom (fun i μ => by linarith [om_le_s_minus_one i μ]) sieve_nonzero_cond hlip
  have h_poly_comb_prop : ∀ P ∈ ω.S, ∃ E : Fin 2 → saturation_set → ZMod ((P : ℕ) ^ n), w.valid_modular_assignment P n (delta_i S) E V ∧
      (∑ θ, if (D θ).good_function_structure_probabilistic_independence_bounds P then
          dist ((D θ).sieve_vector_construction P (w.A.res P) (w.omega_is_good.cone_module_from_family P n ![om, om] E))
            (w.omega_is_good.cone_module_from_family P n ![additive_combinatorics_sieve.scaled_error_bound_gamma γ e om, additive_combinatorics_sieve.error_bound_no_gamma e om] E)
        else 0) / Fintype.card Θ ≤ o := fun P hP => (hD P hP).2
  choose! schwarz_vanishing_approximation h_conjugation using h_poly_comb_prop
  set K : ℝ := S ^ 3 + ρ₀ + 5 + S ^ 2 with h_k_def_2
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨θ, hθ⟩ := existence_of_good_theta_field_galois_approximation ω (fun θ P => (D θ).good_function_structure_probabilistic_independence_bounds P)
    (fun θ P => dist ((D θ).sieve_vector_construction P (w.A.res P) (w.omega_is_good.cone_module_from_family P n ![om, om] (schwarz_vanishing_approximation P)))
      (w.omega_is_good.cone_module_from_family P n ![additive_combinatorics_sieve.scaled_error_bound_gamma γ e om, additive_combinatorics_sieve.error_bound_no_gamma e om] (schwarz_vanishing_approximation P))) hK0 (fun P hP => (hD P hP).1)
    (fun P hP => (h_conjugation P hP).2)
  set d_theta := D θ with d_theta_def
  have h_t0_ge_one : 1 ≤ t₀ := by
    have : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ hS1
    linarith
  have h_t0_ne_zero_2 : 0 < t₀ := by linarith
  have h_lam_nonneg : 0 < lam := by linarith
  have theorem_implies : (d_theta.k : ℝ) * t₀ = lam := d_theta.k_t_eq_lam
  have transition_matrix_existence : 0 < (d_theta.k : ℝ) := by
    by_contra hc
    have : (d_theta.k : ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
    rw [this, zero_mul] at theorem_implies
    linarith
  have from_membership : 1 ≤ d_theta.k := by exact_mod_cast transition_matrix_existence
  have h_alg_map_mem : (d_theta.k : ℝ) ≤ G := by
    have : (d_theta.k : ℝ) ≤ lam := by
      calc (d_theta.k : ℝ) = d_theta.k * 1 := by ring
        _ ≤ d_theta.k * t₀ := by gcongr
        _ = lam := theorem_implies
    linarith
  have hn_ge_one : 1 ≤ Hn := by
    have height_zero_one_bound_2 := d_theta.read ⟨0, from_membership⟩
    have hle := d_theta.abs_le_mul_height_one ⟨0, from_membership⟩ 0 1
    by_contra hc
    have h_alg_indep_apply : Hn = 0 := by omega
    have norm_close : (Hn : ℝ) = 0 := by exact_mod_cast h_alg_indep_apply
    have hz : NumberField.house ((d_theta.parameterized_level_map ⟨0, from_membership⟩ 0 1 : 𝓞 L) : L) = 0 :=
      le_antisymm (by linarith) (NumberField.house_nonneg _)
    have hz' : ((d_theta.parameterized_level_map ⟨0, from_membership⟩ 0 1 : 𝓞 L) : L) = 0 := by
      unfold NumberField.house at hz
      rw [norm_eq_zero] at hz
      exact (map_eq_zero_iff _ (NumberField.canonicalEmbedding_injective L)).mp hz
    exact height_zero_one_bound_2 (by exact_mod_cast hz')
  obtain ⟨y', hy', h_approx_bound_15⟩ := w.rational_approximation_with_distance_bound hreg h_alg_map_mem hσ h_sigma_in_s d_theta.ring_component_def d_theta.path_index d_theta.plus
    d_theta.ball_bounds hy le_rfl hB
  set B' : ℝ := B + 2 * w.supported_by_K_only * (σ + 1) + 40 * w.supported_by_K_only * (S ^ 3 + ρ₀ + 1) * Real.log G with abs_value_witness
  have h_covering_finset : ((t₀.toNNReal : ℝ≥0) : ℝ) = t₀ := Real.coe_toNNReal _ h_t0_ne_zero_2.le
  have h_t0_ne_zero : t₀.toNNReal ≠ 0 := by
    intro h0
    rw [h0] at h_covering_finset
    simp at h_covering_finset
    linarith
  set ℓ : Fin d_theta.k → w.W.M.F := fun v => t₀.toNNReal • y' v with h_lift_sum
  have hℓ : ∀ v, w.IsRat (ℓ v) (t₀ * (S ^ 3 + ρ₀)) (t₀ * B') := by
    intro v
    have := IsRat.isRat_smul (hy' v).1 t₀.toNNReal
    rw [h_covering_finset] at this
    exact this
  have step_bound : ∀ v a, y.step (a / t₀ + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3)) ≤ (ℓ v).step a ∧
      (ℓ v).step a ≤ y.step (a / t₀ - (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3)) := by
    intro v a
    have := (hy' v).2.smul_step_eq_apply h_t0_ne_zero a
    rw [h_covering_finset] at this
    exact this
  obtain ⟨field_descent_to_valuation, delta_eq_pderiv, hδ1, h_field_param, h_witte_coeff, -⟩ := additive_combinatorics_sieve.parameter_log_power_bounds.field_parameter_bounds h_height_bound_10 h_s_upper_bound h_log_nonneg_28 hσ h_sigma_in_s term_cwfroh transition_matrix_existence.le h_alg_map_mem
    h_t0_ge_one theorem_implies is_homogeneous_2 h_rho_lower rho_upper_bound hB₀ hB
  have h_remaining_28 : lam * B' ≤ G ^ 3 :=
    measurable_sequence_inequalities.lambda_bounded_inequality h_height_bound_10 h_s_upper_bound h_log_nonneg_28 hσ h_sigma_in_s hc0 imag_lower_bound h_lam_nonneg.le is_homogeneous_2 h_rho_lower rho_upper_bound hB₀ hB
  have rho_cont_diff : (1 : ℝ) ≤ 40 * σ * (1 + Real.log (σ * G ^ 2)) + 3 := by linarith
  have hb_cast_k : ∑ _v : Fin d_theta.k, t₀ * B' ≤ G ^ 3 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, theorem_implies]
    exact h_remaining_28
  have hΛ : (G ^ 3) ^ 20 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ wronskian_valuation_bounds (by norm_num)).trans h_pow_le_13
  have supported_by_k_le_g_cubed : w.supported_by_K_only ≤ G ^ 3 := by
    have : S ≤ G := le_trans (le_self_pow₀ hS1 (by norm_num)) h_s_upper_bound
    have : G ≤ G ^ 3 := le_self_pow₀ wronskian_valuation_bounds (by norm_num)
    linarith
  obtain ⟨w₁, hw₁, h_approximation_9⟩ := rat_approximation_main w ω field_descent_to_valuation hω supported_by_k_le_g_cubed delta_eq_pderiv hδ1 from_membership d_theta.parameterized_level_map d_theta.det_eq
    (fun v v' hvv' => sub_ne_zero.mpr (d_theta.reduced_matrix_construction hvv')) hn_ge_one d_theta.abs_le_mul_height_one h_field_param d_theta.read hy.fin hy.range h_t0_ge_one
    rho_cont_diff hℓ step_bound h_witte_coeff hb_cast_k hΛ
  have h_log_bound_45 : ((lam.toNNReal⁻¹ : ℝ≥0) : ℝ) = lam⁻¹ := by rw [NNReal.coe_inv, Real.coe_toNNReal _ h_lam_nonneg.le]
  have rho_eq : 40 * σ * (1 + Real.log (σ * G ^ 2)) + 3 + 1 = ρ₀ := by rw [rho_def_3]; ring
  have hk' : (d_theta.k : ℝ) = lam / t₀ := by rw [eq_div_iff h_t0_ne_zero_2.ne']; exact theorem_implies
  set w₂ : w.W.M.F := lam.toNNReal⁻¹ • w₁ with def_w2
  have hw₂ : w.IsRat w₂ (S ^ 3 + ρ₀ + 5)
      (B + S ^ 30 + 4 * w.supported_by_K_only * lam * ρ₀ ^ 2 * Real.log (2 * Hn)) := by
    have h2 := IsRat.isRat_smul hw₁ lam.toNNReal⁻¹
    rw [h_log_bound_45, rho_eq] at h2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hk'] at h2
    refine ⟨h2.fin, h2.mean, entropy_decomposition_determinant.probabilistic_independence_bounds.step_function_threshold_probabilistic_independence_bounds.shift_error_bound h2.range ?_, h2.ht.trans ?_⟩
    · have heq : lam⁻¹ * (lam / t₀ * (t₀ * (S ^ 3 + ρ₀) + 3) + 2 * (lam / t₀)) = S ^ 3 + ρ₀ + 5 / t₀ := by
        field_simp; ring
      rw [heq]
      have : 5 / t₀ ≤ 5 := div_le_self (by norm_num) h_t0_ge_one
      linarith
    · have heq : lam⁻¹ * (lam / t₀ * (t₀ * B') + 4 * w.supported_by_K_only * (lam / t₀ * t₀ * ρ₀) ^ 2 * Real.log (2 * Hn) +
          w.supported_by_K_only * (lam / t₀ * t₀) * (S ^ 3 + 8 * ρ₀) * Real.log (48 * (lam / t₀ * t₀) * ρ₀)) =
          B' + 4 * w.supported_by_K_only * lam * ρ₀ ^ 2 * Real.log (2 * Hn) +
            w.supported_by_K_only * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := by
        have : lam / t₀ * t₀ = lam := by field_simp
        rw [this]; field_simp
      rw [heq]
      have := measurable_sequence_inequalities.complex_log_bound_by_S_pow_30 h_height_bound_10 hc0 imag_lower_bound wronskian_valuation_bounds h_log_nonneg_28 hσ h_sigma_in_s (by linarith) is_homogeneous_2 h_rho_lower rho_upper_bound
      rw [abs_value_witness]
      linarith
  have g_nonzero_tau : 0 ≤ delta_i S := by unfold delta_i; positivity
  have weight_decomp_proximity : ∀ P ∈ ω.S, w.valid_modular_assignment P n (4 * delta_i S) (schwarz_vanishing_approximation P) V := fun P hP =>
    ⟨(h_conjugation P hP).1.1, fun α => ((h_conjugation P hP).1.2 α).trans (by linarith)⟩
  set c : Nat.Primes → ℝ := fun P => if d_theta.good_function_structure_probabilistic_independence_bounds P then
      dist (d_theta.sieve_vector_construction P (w.A.res P) (w.omega_is_good.cone_module_from_family P n ![om, om] (schwarz_vanishing_approximation P)))
        (w.omega_is_good.cone_module_from_family P n ![additive_combinatorics_sieve.scaled_error_bound_gamma γ e om, additive_combinatorics_sieve.error_bound_no_gamma e om] (schwarz_vanishing_approximation P))
    else K with h_c_def_4
  have hc0 : ∀ P, 0 ≤ c P := by
    intro P; simp only [h_c_def_4]; split_ifs
    · exact dist_nonneg
    · exact hK0
  obtain ⟨inverse_power_result, h_log_cubed_eq_3, h_j_bound_2, h_sum_bound_26⟩ := additive_combinatorics_sieve.parameter_log_power_bounds.inverse_power_bounds_parameter_log_power_bounds (k := (d_theta.k : ℝ)) h_height_bound_10 h_s_upper_bound ho ht₀ h_t0_le_lam transition_matrix_existence.le
    h_alg_map_mem h_rho_lower rho_upper_bound
  have top_val_eq : entropy_decomposition_determinant.lift_sum_formula (w.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact w.W.mass
  have h_norm_bound_32 : ∀ P ∈ ω.S, p_adic_norm_formula (w.truncated_composition_in_kernel P w₂) ≤ S ^ 3 + ρ₀ + 5 := fun P hP => by
    rw [(w.projection_preserves_norm_and_component (hω hP) w₂).2]
    exact lattice_element_bounds_and_evaluations.bound_implies_norm_leq top_val_eq (by positivity) hw₂.range
  have h_approx_bound_6 : ω.weight_exception_sum_bound (S⁻¹ ^ 9) fun P =>
      dist (w.truncated_composition_in_kernel P w₂) (w.omega_is_good.cone_module_from_family P n ![additive_combinatorics_sieve.scaled_error_bound_gamma γ e om, additive_combinatorics_sieve.error_bound_no_gamma e om] (schwarz_vanishing_approximation P)) ≤
        (f P + c P) + S⁻¹ ^ 2 := by
    refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod ω h_approx_bound_15 h_approximation_9) h_log_cubed_eq_3 ?_
    rintro P hP ⟨h1, h2⟩
    have hSp : P ∈ w.multiplicative_submultiplicative := hω hP
    by_cases cone_satisfaction : d_theta.good_function_structure_probabilistic_independence_bounds P
    · set nd := d_theta.negated_fin_embedding P with h_nd_def
      have hinj : Function.Injective nd := cone_satisfaction.1
      have reduce_mod_p_eq : ∀ a, w.reduce_mod_p_field_sieve_construction P a = w.ι P hSp a := fun a => by simp [main_construction_data_additive_combinatorics_sieve.reduce_mod_p_field_sieve_construction, hSp]
      have height_bound_bilinear : ∀ v, linear_form_apply_field_galois_approximation (w.ι P hSp) (d_theta.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0 := by
        intro v
        simp only [h_nd_def, matrix_data_structure_field_galois_approximation.negated_fin_embedding, reduce_mod_p_eq]
        split_ifs with h_val_bound_10
        · simp [linear_form_apply_field_galois_approximation, matrix_step_filtration_foundations.scaled_y0, h_val_bound_10]
        · simp [linear_form_apply_field_galois_approximation, matrix_step_filtration_foundations.scaled_y0]
          field_simp
          ring
      have hs : ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) ∉ Set.range nd := by
        rintro ⟨v, boolean_component_weight⟩
        exact cone_satisfaction.2 v boolean_component_weight
      have existence_special_eigenvector : (matrix_step_filtration_foundations.scaled_y0 ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))).1 = 0 := by simp [matrix_step_filtration_foundations.scaled_y0]
      have evaluation_degree_bound_weighted_homogeneity_evaluation_integrality : ∀ (morphism_data_spectral_diophantine_framework : Fin d_theta.k → (w.A.res P).M.F) v,
          (fun x => if h : ∃ v, nd v = x then morphism_data_spectral_diophantine_framework h.choose else 0) (nd v) = morphism_data_spectral_diophantine_framework v := by
        intro morphism_data_spectral_diophantine_framework v
        have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
        simp only [dif_pos hex]
        exact congrArg morphism_data_spectral_diophantine_framework (hinj hex.choose_spec)
      set mm := w.omega_is_good.cone_module_from_family P n ![om, om] (schwarz_vanishing_approximation P) with h_mm_def
      set L₁ : Fin d_theta.k → (w.A.res P).M.F := fun v => t₀.toNNReal •
        ((w.truncated_composition_in_kernel P y ⊞₂ (w.A.res P).F (d_theta.ring_component_def v)) ⊞₂ (w.A.res P).F (d_theta.path_index v)) with l1_def
      set L₂ : Fin d_theta.k → (w.A.res P).M.F := fun v => t₀.toNNReal •
        ((mm ⊞₂ (w.A.res P).F (d_theta.ring_component_def v)) ⊞₂ (w.A.res P).F (d_theta.path_index v)) with h_l2_def
      set z₁ : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F :=
        fun x => if h : ∃ v, nd v = x then L₁ h.choose else 0 with z_one_def
      set z₂ : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F :=
        fun x => if h : ∃ v, nd v = x then L₂ h.choose else 0 with z2_def
      have eval_degree_bound : ∀ v, z₁ (nd v) = L₁ v := evaluation_degree_bound_weighted_homogeneity_evaluation_integrality L₁
      have z2_nd_eq_l2 : ∀ v, z₂ (nd v) = L₂ v := evaluation_degree_bound_weighted_homogeneity_evaluation_integrality L₂
      have sieve_vector_eq : d_theta.sieve_vector_construction P (w.A.res P) mm =
          lam.toNNReal⁻¹ • limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z₂ ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) := rfl
      have last_component_5 := h2 hSp nd hinj height_bound_bilinear _ hs existence_special_eigenvector z₁
      have hA : ∑ v, dist (w.truncated_composition_in_kernel P (ℓ v)) (z₁ (nd v)) ≤ ∑ _v : Fin d_theta.k, t₀ * (4 * G⁻¹ ^ 2) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [eval_degree_bound v]
        simp only [h_lift_sum, l1_def, main_construction_data_additive_combinatorics_sieve.projection_is_homogeneous_nnreal, normed_smul_metric_space.dist_smul_nnreal, h_covering_finset]
        exact mul_le_mul_of_nonneg_left (h1 v) h_t0_ne_zero_2.le
      have hB0 : ∑ v, (z₁ (nd v)).step_mean = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [eval_degree_bound v]
        simp only [l1_def, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (w.projection_preserves_norm_and_component hSp y).1, hy.mean,
          (admissible_structure_entropy_decomposition_determinant.F_d_vanishes (w.A.res P) (d_theta.plus v).1).1, (admissible_structure_entropy_decomposition_determinant.F_d_vanishes (w.A.res P) (d_theta.plus v).2).1]
        simp
      have hC : dist (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z₁ ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
          (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z₂ ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ≤
          ∑ _v : Fin d_theta.k, t₀ * f P := by
        refine (sum_dist_le_sum_dist _ _ z₁ z₂ _).trans ?_
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [eval_degree_bound v, z2_nd_eq_l2 v]
        simp only [l1_def, h_l2_def]
        refine (normed_smul_metric_space.dist_smul_nnreal t₀.toNNReal _ _).le.trans ?_
        rw [h_covering_finset]
        refine mul_le_mul_of_nonneg_left ?_ h_t0_ne_zero_2.le
        refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        exact hf P hP (schwarz_vanishing_approximation P) (h_conjugation P hP).1
      have h_sum_bound_21 : ∑ _v : Fin d_theta.k, t₀ * (4 * G⁻¹ ^ 2) = lam * (4 * G⁻¹ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, theorem_implies]
      have h_sum_eq_2 : ∑ _v : Fin d_theta.k, t₀ * f P = lam * f P := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, theorem_implies]
      rw [hB0, abs_zero] at last_component_5
      have moller_column_decomposition : dist (w.truncated_composition_in_kernel P w₁)
          (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z₂ ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ≤
          lam * (4 * G⁻¹ ^ 2) + 2 * d_theta.k + S⁻¹ ^ 10 + lam * f P := by
        have := dist_triangle (w.truncated_composition_in_kernel P w₁)
          (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z₁ ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
          (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z₂ ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
        linarith
      have modular_difference_expression_derivative : dist (w.truncated_composition_in_kernel P w₂) (d_theta.sieve_vector_construction P (w.A.res P) mm) =
          lam⁻¹ * dist (w.truncated_composition_in_kernel P w₁)
            (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z₂ ((0 : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) := by
        rw [def_w2, main_construction_data_additive_combinatorics_sieve.projection_is_homogeneous_nnreal, sieve_vector_eq, normed_smul_metric_space.dist_smul_nnreal, h_log_bound_45]
      have h_poly_expr : lam⁻¹ * (lam * (4 * G⁻¹ ^ 2) + 2 * d_theta.k + S⁻¹ ^ 10 + lam * f P) =
          4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 + f P := by
        rw [hk']
        field_simp
      have term_mrdlpp : dist (w.truncated_composition_in_kernel P w₂) (d_theta.sieve_vector_construction P (w.A.res P) mm) ≤
          4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 + f P := by
        rw [modular_difference_expression_derivative, ← h_poly_expr]
        exact mul_le_mul_of_nonneg_left moller_column_decomposition (inv_nonneg.mpr h_lam_nonneg.le)
      have next_witness : c P = dist (d_theta.sieve_vector_construction P (w.A.res P) mm)
          (w.omega_is_good.cone_module_from_family P n ![additive_combinatorics_sieve.scaled_error_bound_gamma γ e om, additive_combinatorics_sieve.error_bound_no_gamma e om] (schwarz_vanishing_approximation P)) := by
        simp only [h_c_def_4]
        exact if_pos cone_satisfaction
      have := dist_triangle (w.truncated_composition_in_kernel P w₂) (d_theta.sieve_vector_construction P (w.A.res P) mm)
        (w.omega_is_good.cone_module_from_family P n ![additive_combinatorics_sieve.scaled_error_bound_gamma γ e om, additive_combinatorics_sieve.error_bound_no_gamma e om] (schwarz_vanishing_approximation P))
      rw [next_witness]
      linarith
    · have hm := w.fiber_size_bound ht' hP (h_conjugation P hP).1.1
      have hd : dist (w.truncated_composition_in_kernel P w₂) (w.omega_is_good.cone_module_from_family P n ![additive_combinatorics_sieve.scaled_error_bound_gamma γ e om, additive_combinatorics_sieve.error_bound_no_gamma e om] (schwarz_vanishing_approximation P)) ≤
          p_adic_norm_formula (w.truncated_composition_in_kernel P w₂) + p_adic_norm_formula (w.omega_is_good.cone_module_from_family P n ![additive_combinatorics_sieve.scaled_error_bound_gamma γ e om, additive_combinatorics_sieve.error_bound_no_gamma e om] (schwarz_vanishing_approximation P)) := by
        unfold p_adic_norm_formula
        exact (dist_triangle _ 0 _).trans (le_of_eq (by congr 1; exact dist_comm _ _))
      have next_witness : c P = K := by simp only [h_c_def_4, cone_satisfaction, if_false]
      have := h_norm_bound_32 P hP
      have := rational_in_zmultiples_implies_zero P
      have : (0 : ℝ) ≤ S⁻¹ ^ 2 := by positivity
      rw [next_witness, h_k_def_2]
      linarith
  have independent_on_Z : ∑ P ∈ ω.S, ω.w P * (f P + c P) ≤ e' + 1 / S := by
    have hsplit : ∑ P ∈ ω.S, ω.w P * (f P + c P) =
        ∑ P ∈ ω.S, ω.w P * f P + ∑ P ∈ ω.S, ω.w P * c P := by
      rw [← Finset.sum_add_distrib]; congr 1; ext P; ring
    rw [hsplit]
    have : ∑ P ∈ ω.S, ω.w P * c P ≤ (1 + K) * o := hθ
    have remainder_containment : (1 + K) * o ≤ 1 / S := by rw [h_k_def_2]; exact inverse_power_result
    linarith
  have h_bound_48 : e' + 1 / S ≤ S + 1 := by
    have : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
    linarith
  have hfin := w.main_counting_simplified hreg ht' hw₂ h_sum_bound_26 schwarz_vanishing_approximation weight_decomp_proximity (fun P => add_nonneg (rational_in_zmultiples_implies_zero P) (hc0 P)) h_bound_48 independent_on_Z h_approx_bound_6
  convert hfin using 1
  ring

end additive_combinatorics_sieve.Field.field_galois_approximation
