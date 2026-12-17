module

public import Proofs.automorphism_energy
public import Proofs.galois_valuation_combining
public import Proofs.combined_jacobian_construction
public import Proofs.density_parameter_bound
public import Proofs.covering_contraction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.approximation_distance_cardinality_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L}

theorem property_upward_closed {n n' : ℕ} {b : ℕ → ℝ → ℝ≥0} (h : decreasing_truncated_sequence_prop n b) (hn : n ≤ n') : decreasing_truncated_sequence_prop n' b :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk => h.2.2.2 k (le_trans hn hk)⟩

theorem card_q_auts_le_card_D : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card ≤ Fintype.card w.D := by
  rw [Finset.card_univ, w.card_D_eq_finrank, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]

theorem card_D_div_lo_le_tau {sc : sieve_parameter_context} {c : ℕ} {B : ℝ} {m : ℕ} {a : bounded_measurable_function L} (hc : 1 ≤ c)
    (ha : chain_and_tails_property w sc c B m a) : (Fintype.card w.D : ℝ) / sc.lo ≤ sc.τ := by
  obtain ⟨-, -, g, ⟨⟨⟨-, term_dkpmwk⟩, hW⟩, det_bound⟩, -, -⟩ := ha
  obtain ⟨-, -, h_bound_122, term_rcuemq, -⟩ := hW
  have hT := sc.sc_T_lower_bound
  have supported_by_k_3 : w.supported_by_K_only ^ 10 ≤ sc.T := det_bound.2.2
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have hc1 : (1 : ℝ) ≤ w.supported_by_K_only := moller_column_decomposition.trans hdc
  have hcc : w.supported_by_K_only ≤ w.supported_by_K_only ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_continuous_3 : sc.T ≤ sc.T ^ c := le_self_pow₀ analytic_approx (by omega)
  have hβ : sc.T ≤ g.β := h_continuous_3.trans h_bound_122
  have beta_ne_zero : 0 < g.β := by linarith
  have beta_in_t : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) analytic_approx
  have h_decay_bound_10 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ beta_in_t (by omega)
  have hlo : g.β * sc.T ≤ sc.lo := h_decay_bound_10.trans term_rcuemq
  have h_lo_nonneg_2 : 0 < sc.lo := by nlinarith
  rw [div_le_iff₀ h_lo_nonneg_2]
  have hinv : g.β⁻¹ * g.β = 1 := inv_mul_cancel₀ beta_ne_zero.ne'
  have g_nonzero_tau := sc.tau_positive_2
  have h1 : (Fintype.card w.D : ℝ) ≤ sc.T := by linarith
  have h2 : sc.T = g.β⁻¹ * (g.β * sc.T) := by rw [← mul_assoc, hinv, one_mul]
  have h3 : g.β⁻¹ * (g.β * sc.T) ≤ sc.τ * sc.lo :=
    mul_le_mul term_dkpmwk hlo (by positivity) g_nonzero_tau.le
  linarith


theorem one_le_lo {sc : sieve_parameter_context} {c : ℕ} {B : ℝ} {m : ℕ} {a : bounded_measurable_function L} (ha : chain_and_tails_property w sc c B m a) : 1 ≤ sc.lo := by
  obtain ⟨-, -, g, ⟨⟨-, hW⟩, -⟩, -, -⟩ := ha
  obtain ⟨-, -, h_bound_122, term_rcuemq, -⟩ := hW
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have hβ : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans h_bound_122
  exact (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ analytic_approx)).trans term_rcuemq

theorem approximation_distance_bound_approximation_distance_cardinality_bounds {sc : sieve_parameter_context} {c : ℕ} {B : ℝ} (R : sieve_data_structure_spectral_character_approximation w sc c B) {m q n : ℕ} [NeZero q]
    {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q) (hn : n ≤ m)
    {C_valuation_submodule_constructions_2 q_expansion_image_ball e₁ denominator_bound_bound_expression_positivity τ₁ ε₁ : ℝ} {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) (h_action_hypothesis : (L ≃ₐ[ℚ] L) → w.W.M.F)
    (h_sieve_weight_2 : ∀ τ, (h_action_hypothesis τ).step_mean = 0) (happ : ∀ τ, w.approximation_sequence (h_action_hypothesis τ) C_valuation_submodule_constructions_2 q_expansion_image_ball e₁)
    (hnm : ∀ τ, w.permutation_encoding_structure sc.ω n (a τ) τ X (h_action_hypothesis τ) denominator_bound_bound_expression_positivity τ₁ ε₁)
    (hst : ∀ τ, decreasing_truncated_sequence_prop n (a τ)) (hR1 : 1 ≤ C_valuation_submodule_constructions_2) (hB0 : 0 ≤ q_expansion_image_ball) (he₁ : 0 < e₁) (h_e1_le_one : e₁ ≤ 1)
    (heN : 0 ≤ denominator_bound_bound_expression_positivity) (hε0 : 0 ≤ ε₁) (hε : (Fintype.card w.D : ℝ) * ε₁ ≤ 1 / 20)
    (hτ : (Fintype.card w.D : ℝ) / sc.lo ≤ τ₁) {S₀ entropy_height_bounds S : ℝ}
    (h_regulator_bound : S₀ = (Fintype.card w.D : ℝ) * (C_valuation_submodule_constructions_2 + 2))
    (h_def_eq_2 : entropy_height_bounds = (Fintype.card w.D : ℝ) * q_expansion_image_ball +
      w.supported_by_K_only * (Fintype.card w.D : ℝ) * S₀ * Real.log (2 * S₀ / e₁))
    (hS : S = 2 * S₀ + sc.G + 2 * sc.e)
    (h_lambda1 : (Fintype.card w.D : ℝ) * (8 * S₀ * (Fintype.card w.D : ℝ) ^ 3 * entropy_height_bounds) / sc.e ^ 3 ≤ sc.ω.Λ)
    (def_x : (Fintype.card w.D : ℝ) * (entropy_height_bounds + sc.G + w.supported_by_K_only * S * (2 * S / sc.e)) /
      (sc.e ^ 2 / (8 * S) * sc.ω.Λ) ≤ 1 / 2) :
    dist (span_of_finset_pairwise Finset.univ fun τ => h_action_hypothesis τ) (R.sieve_map_definition a q X) ≤
      70 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * denominator_bound_bound_expression_positivity + 13 * sc.e := by
  classical
  have h_mid := card_D_div_lo_le_tau hc ha
  have h_lo_le_one := one_le_lo ha
  obtain ⟨g, parameter_constraints_main, -, -⟩ := ha.2.2
  have hω : w.tendsto_to_zero_transverse_tendsto sc.ω := parameter_constraints_main.2.2.1.omega_is_valid
  have hcard := card_q_auts_le_card_D (w := w)
  have hN : 1 ≤ Fintype.card w.D := w.card_D_at_least_one
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have he := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 / 100 := sc.linear_log_cubic_bound.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  rw [h_def_eq_2] at h_lambda1
  obtain ⟨lt_max_right, finite_prod_swap⟩ := w.approximate_linear_combination_bound Finset.univ hcard hN (fun τ => h_action_hypothesis τ) (fun _ => 1) sc.ω hω
    (fun τ _ => h_sieve_weight_2 τ) (fun τ _ => happ τ) (fun _ _ => le_rfl) hR1 hB0 he₁ h_e1_le_one he
    h_regulator_bound h_lambda1
  simp only [one_smul] at lt_max_right finite_prod_swap
  rw [← h_def_eq_2] at lt_max_right
  have h_matrix_eq_2 := prime_weight_structure.weight_condition_finset_sum (ω := sc.ω) (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun _ => ε₁)
    (fun τ P => ∀ E : product_finite_type → ZMod ((P : ℕ) ^ n), w.good_reduction_condition_field_sieve_construction P n τ₁ E (fun o => lift_vec_to_O (w.basis_poly_term τ) (X o)) →
      dist (w.residual_map P (h_action_hypothesis τ)) (w.omega_is_good.parallel_set P n (a τ) E) ≤ denominator_bound_bound_expression_positivity)
    fun τ _ => hnm τ
  simp only [Finset.sum_const, nsmul_eq_mul] at h_matrix_eq_2
  have pred_trace := R.h_main_bound_8 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1)
    (by simp only [Fintype.card_unit, Nat.cast_one]; linarith) (fun _ => ha) (fun _ => hq) (fun _ => hX)
    (fun _ => le_rfl)
  obtain ⟨-, -, h_symplectic_invariance⟩ := pred_trace
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_exception_sum_bound.and_complexity (ω := sc.ω) (prime_weight_structure.weight_exception_sum_bound.and_complexity (ω := sc.ω) h_matrix_eq_2 finite_prod_swap) h_symplectic_invariance
  have h_lt_m : (sieve_parameter_context.depth sc m).n = m := sieve_parameter_context.depth_n_equals_m ha.1 ha.2.1
  have hnn' : n ≤ (sieve_parameter_context.depth sc m).n := by rw [h_lt_m]; exact hn
  have h_card_bound_43 : ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).card : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hcard
  have key : sc.ω.weight_exception_sum_bound ((Fintype.card w.D : ℝ) * ε₁ + sc.e + 1 / 10) fun P =>
      dist (w.residual_map P (span_of_finset_pairwise Finset.univ fun τ => h_action_hypothesis τ)) (w.residual_map P (R.sieve_map_definition a q X)) ≤
        20 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * denominator_bound_bound_expression_positivity + 2 * sc.e := by
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω cubic_diophantine_bound_for_helper_fn ?_ ?_
    · have := mul_le_mul_of_nonneg_right h_card_bound_43 hε0
      linarith
    rintro P h_weighted_homog_sum ⟨⟨hN', hM'⟩, hT'⟩
    have hSp : P ∈ w.multiplicative_submultiplicative := hω h_weighted_homog_sum
    haveI : NeZero ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h_diag : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.scaled_component_has P h_weighted_homog_sum).2
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have h_find_spec : ((P : ℕ) : ℝ) ^ (sieve_parameter_context.depth sc m).n ≤ sc.Y ^ m := by
      rw [h_lt_m]; exact pow_le_pow_left₀ hP0.le h_diag m
    have pow_nonneg_y : 0 ≤ sc.Y ^ m := le_trans (pow_nonneg hP0.le _) h_find_spec
    have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have integral_valued_implies_bounded_denominator : sc.Y ^ m * sc.lo ≤ q := hq.1
    have h_pow_bound_8 : (P : ℕ) ^ (sieve_parameter_context.depth sc m).n ≤ q := by
      have : ((P : ℕ) : ℝ) ^ (sieve_parameter_context.depth sc m).n ≤ q := by nlinarith
      exact_mod_cast this
    have h_x_le_u : uniform_random_variable fun o (_ : Unit) => X o :=
      entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hX (Equiv.funUnique Unit _).symm
    obtain ⟨E, trunc_error_bound, h_trunc_error_bound⟩ := w.existence_of_modular_bound (ν := Unit) hSp (sieve_parameter_context.depth sc m).n (q := fun _ => q) q h_pow_bound_8
      (fun _ => le_rfl) (fun _ => X) h_x_le_u
    have h_transfer_witness : uniform_random_variable fun o (i : Unit × (L ≃ₐ[ℚ] L)) => E i o := by convert trunc_error_bound
    have h_sum_bound_3 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (sieve_parameter_context.depth sc m).n : ℕ) : ℝ) / q ≤
        (Fintype.card w.D : ℝ) / sc.lo := by
      rw [div_le_div_iff₀ zero_character_bounded_denominator (by linarith)]
      push_cast
      have h1 : ((P : ℕ) : ℝ) ^ (sieve_parameter_context.depth sc m).n * sc.lo ≤ q := by nlinarith
      have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      nlinarith
    have hy := hT' E ⟨trunc_error_bound, fun α τ' => (h_trunc_error_bound α τ').trans (h_sum_bound_3.trans h_mid)⟩
    simp only [one_smul, Finset.univ_unique, finprod_singleton] at hy
    have decreasing_sequence : ∀ α : Unit × (L ≃ₐ[ℚ] L), decreasing_truncated_sequence_prop (sieve_parameter_context.depth sc m).n (a α.2) :=
      fun α => property_upward_closed (hst α.2) hnn'
    have hci : (span_of_finset_pairwise Finset.univ fun τ => w.omega_is_good.parallel_set P (sieve_parameter_context.depth sc m).n (a τ) (E ((), τ))) =
        span_of_finset_pairwise Finset.univ fun α : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P (sieve_parameter_context.depth sc m).n (a α.2) (E α) :=
      w.sum_extension_by_zero_padding P _ (fun α : Unit × (L ≃ₐ[ℚ] L) => a α.2) decreasing_sequence E h_transfer_witness
        (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun τ => ((), τ)) (fun i _ j _ h => congrArg Prod.snd h)
        (fun α h => absurd rfl (h α.2 (Finset.mem_univ _)))
    have almost_every : ∀ τ : L ≃ₐ[ℚ] L,
        dist (w.residual_map P (h_action_hypothesis τ)) (w.omega_is_good.parallel_set P (sieve_parameter_context.depth sc m).n (a τ) (E ((), τ))) ≤ denominator_bound_bound_expression_positivity := by
      intro τ
      have root_field_bound : uniform_random_variable (E ((), τ)) := additive_combinatorics_sieve.fiberwise_independent h_transfer_witness ((), τ)
      have fourier_parity : uniform_random_variable (entropy_decomposition_determinant.probabilistic_independence_bounds.residual_map (P : ℕ) n ∘ E ((), τ)) :=
        root_field_bound.comp (reduction_injective_probabilistic_independence_bounds (p := (P : ℕ)) hnn')
      have h_main_bound_3 : ∀ o, E ((), τ) o = w.sieve_map_definition P (sieve_parameter_context.depth sc m).n (τ • w.twisted_module_map 1 X o) →
          (entropy_decomposition_determinant.probabilistic_independence_bounds.residual_map (P : ℕ) n ∘ E ((), τ)) o = w.sieve_map_definition P n (lift_vec_to_O (w.basis_poly_term τ) (X o)) := by
        intro o h
        have e : τ • w.twisted_module_map 1 X o = lift_vec_to_O (w.basis_poly_term τ) (X o) := (w.galois_action_equivariance τ X o).symm
        simp only [Function.comp_apply, h, e, entropy_decomposition_determinant.probabilistic_independence_bounds.residual_map]
        rw [ZMod.natCast_val, ← w.reduction_compatible_with_projection hSp hnn', ZMod.castHom_apply]
      have hpr : probability_x (fun o => (entropy_decomposition_determinant.probabilistic_independence_bounds.residual_map (P : ℕ) n ∘ E ((), τ)) o ≠ w.sieve_map_definition P n (lift_vec_to_O (w.basis_poly_term τ) (X o))) ≤
          probability_x (fun o => E ((), τ) o ≠ w.sieve_map_definition P (sieve_parameter_context.depth sc m).n (τ • w.twisted_module_map 1 X o)) :=
        MeasureTheory.measureReal_mono (fun o h h' => h (h_main_bound_3 o h')) (MeasureTheory.measure_ne_top _ _)
      have hcone : w.omega_is_good.parallel_set P (sieve_parameter_context.depth sc m).n (a τ) (E ((), τ)) =
          w.omega_is_good.parallel_set P n (a τ) (entropy_decomposition_determinant.probabilistic_independence_bounds.residual_map (P : ℕ) n ∘ E ((), τ)) := by
        unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set
        by_cases h7 : 7 ≤ (P : ℕ)
        · simp only [dif_pos h7]
          rw [(additive_combinatorics_sieve.Cone.cone_level_compatibility (w.omega_is_good.sys P h7) (hst τ) hnn' root_field_bound).2]
        · simp only [dif_neg h7]
      rw [hcone]
      exact hN' τ (Finset.mem_univ _) _ ⟨fourier_parity, hpr.trans ((h_trunc_error_bound () τ).trans (h_sum_bound_3.trans hτ))⟩
    have hsum : dist (span_of_finset_pairwise Finset.univ fun τ => w.residual_map P (h_action_hypothesis τ))
        (span_of_finset_pairwise Finset.univ fun τ => w.omega_is_good.parallel_set P (sieve_parameter_context.depth sc m).n (a τ) (E ((), τ))) ≤
          (Fintype.card w.D : ℝ) * denominator_bound_bound_expression_positivity := by
      refine (dist_weighted_avg_le_sum_dist _ _ _).trans ?_
      calc (∑ τ : L ≃ₐ[ℚ] L, dist (w.residual_map P (h_action_hypothesis τ))
            (w.omega_is_good.parallel_set P (sieve_parameter_context.depth sc m).n (a τ) (E ((), τ))))
          ≤ ∑ alg_hom : L ≃ₐ[ℚ] L, denominator_bound_bound_expression_positivity := Finset.sum_le_sum fun τ _ => almost_every τ
        _ ≤ (Fintype.card w.D : ℝ) * denominator_bound_bound_expression_positivity := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right h_card_bound_43 heN
    have hy' : dist (span_of_finset_pairwise Finset.univ fun τ => w.omega_is_good.parallel_set P (sieve_parameter_context.depth sc m).n (a τ) (E ((), τ)))
        (w.residual_map P (R.sieve_map_definition a q X)) ≤ sc.e := by
      rw [hci]
      exact (dist_comm _ _).trans_le hy
    have h4 := dist_triangle4 (w.residual_map P (span_of_finset_pairwise Finset.univ fun τ => h_action_hypothesis τ))
      (span_of_finset_pairwise Finset.univ fun τ => w.residual_map P (h_action_hypothesis τ))
      (span_of_finset_pairwise Finset.univ fun τ => w.omega_is_good.parallel_set P (sieve_parameter_context.depth sc m).n (a τ) (E ((), τ)))
      (w.residual_map P (R.sieve_map_definition a q X))
    refine h4.trans ?_
    have h5 := add_le_add (add_le_add hM' hsum) hy'
    refine h5.trans (le_of_eq ?_)
    ring
  have hy := R.approx X ha hq hX
  have hS0 : 0 ≤ S₀ := by rw [h_regulator_bound]; positivity
  have h_min_spec : 0 ≤ sc.G := by linarith
  have h_u_pos : 0 < S := by rw [hS]; positivity
  have hK : 0 < sc.e ^ 2 / (8 * S) := by positivity
  have hd' := w.dist_bound_via_covering (S := S) (K := sc.e ^ 2 / (8 * S)) (η := 20 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * denominator_bound_bound_expression_positivity + 2 * sc.e) (ε := (Fintype.card w.D : ℝ) * ε₁ + sc.e + 1 / 10) lt_max_right hy he (by rw [hS]; linarith) (by rw [hS]; linarith) hK sc.ω hω key
    (by linarith)
  have hsq : Real.sqrt (8 * S * (sc.e ^ 2 / (8 * S))) = sc.e := by
    rw [show 8 * S * (sc.e ^ 2 / (8 * S)) = sc.e ^ 2 by field_simp]
    exact Real.sqrt_sq he.le
  rw [hsq] at hd'
  have iterated_tower_bounds_2 : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  have hde : 0 ≤ (Fintype.card w.D : ℝ) * e₁ := by positivity
  linarith

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.approximation_distance_cardinality_bounds
