module
public import Proofs.local_approximation_property
public import Proofs.lattice_height_bounds
public import Proofs.galois_field_decomposition
public import Proofs.bounded_solution_family
public import Proofs.infimum_distance_bound
public import Proofs.field_discriminant_bound
public import Proofs.lattice_approximation_error
public import Proofs.field_sieve_approximation_3
public import Proofs.continuous_lub_embedding_2
public import Proofs.z_function_integrability

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace parameter_restriction_transfer
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {reindexed_Q : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (reindexed_Q γ)]

def restrict_parameters_to_smaller_exponent {c c₁ : ℕ} (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q) (hcc : c₁ ≤ c) (hY : 0 ≤ sc.Y)
    (beta_in_t : 1 ≤ g.β * sc.T) (hT : 1 ≤ sc.T) : structured_data w sc g c₁ σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q :=
  { theta_automorphic_forms with
    h_galois_bound_3 := fun γ => ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t hcc) (pow_nonneg hY _))
      (theta_automorphic_forms.h_galois_bound_3 γ).1, (theta_automorphic_forms.h_galois_bound_3 γ).2⟩
    h_galois_bound_4 := ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hcc) (Nat.cast_nonneg _)) theta_automorphic_forms.h_galois_bound_4.1,
      theta_automorphic_forms.h_galois_bound_4.2⟩ }

def forget_restriction {c c₁ : ℕ} {theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q} {hcc : c₁ ≤ c} {hY : 0 ≤ sc.Y}
    {beta_in_t : 1 ≤ g.β * sc.T} {hT : 1 ≤ sc.T} {F : Finset (𝓞 L)} (linear_recurrence_and_polynomial_bounds : main_construction_data_field_galois_approximation (restrict_parameters_to_smaller_exponent theta_automorphic_forms hcc hY beta_in_t hT) F) :
    main_construction_data_field_galois_approximation theta_automorphic_forms F :=
  { linear_recurrence_and_polynomial_bounds with }

end parameter_restriction_transfer

theorem bounded_count_existence (hH : uniform_nonempty_property L) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (cp : ext_group_action_structure w.toExt) (p : place_type_measure_minkowski_constructions L) (S : dense_embedding_data w.tomasking_structure cp p), local_approximation_property_lattice_approximation_and_height_bounds c w S := by
  classical
  obtain ⟨c₁, hc₁⟩ := existence_bounded_solution_family hH
  refine ⟨max c₁ 1000, ?_⟩
  intro w cp p S
  unfold local_approximation_property_lattice_approximation_and_height_bounds
  intro sc g sieve_card_bound hpT σ₀ σ₁ _ _ _ _ witt_vector_root_data hp_decomp _ _ _ _ N _ reindexed_Q _ theta_automorphic_forms lo hi term_rcuemq hlh h_hi_le_g_beta_t_sq h_ratio_in_oval h_ball_bound_2 u u' hu hu'
    log_height_bound_6 modular_diff_deriv V₀ V₀' v_bound_2 h_9 term_errhno h_deriv_arg_2 x x' hx hx'
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_beta_bound_12 : sc.T ^ (max c₁ 1000) ≤ g.β := sieve_card_bound.1.2.2.2.1
  have h_pow_bound_17 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ analytic_approx (by omega)) h_beta_bound_12
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans h_beta_bound_12
  have h_product_ge_one : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have log_height_nonneg : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := prime_weight_structure.weight_sum_equals_one sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.scaled_component_has P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  obtain ⟨h_galois_result⟩ := hc₁ w sc g (main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w (le_max_left _ _) sieve_card_bound) σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q
    (parameter_restriction_transfer.restrict_parameters_to_smaller_exponent theta_automorphic_forms (le_max_left _ _) log_height_nonneg h_product_ge_one analytic_approx) {theta_automorphic_forms.τ • u, theta_automorphic_forms.τ • u'} Finset.card_le_two
  let linear_recurrence_and_polynomial_bounds : main_construction_data_field_galois_approximation theta_automorphic_forms {theta_automorphic_forms.τ • u, theta_automorphic_forms.τ • u'} := parameter_restriction_transfer.forget_restriction h_galois_result
  clear hc₁ hH
  have t_pow_le_k : sc.T ^ 60 ≤ (linear_recurrence_and_polynomial_bounds.k : ℝ) := by rw [linear_recurrence_and_polynomial_bounds.hk]; exact Nat.le_ceil _
  have transfer_prop_a : 2 ≤ linear_recurrence_and_polynomial_bounds.k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ analytic_approx (by norm_num)
    have : (2 : ℝ) ≤ linear_recurrence_and_polynomial_bounds.k := by linarith
    exact_mod_cast this
  have h_bool_weight : ∀ v, theta_automorphic_forms.τ • u ≠ ((linear_recurrence_and_polynomial_bounds.cN v : ℤ) : 𝓞 L) := fun v h => linear_recurrence_and_polynomial_bounds.cn_not_in_f v (h ▸ by simp)
  have h_neq_forall : ∀ v, theta_automorphic_forms.τ • u' ≠ ((linear_recurrence_and_polynomial_bounds.cN v : ℤ) : 𝓞 L) := fun v h => linear_recurrence_and_polynomial_bounds.cn_not_in_f v (h ▸ by simp)
  have h_log_abs_norm : sc.T ≤ sc.T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
  have moller_column_decomposition := linear_recurrence_and_polynomial_bounds.h_house_bound_8 u h_bool_weight (log_height_bound_6.trans h_log_abs_norm) V₀ v_bound_2 term_errhno x hx
  have modular_difference_expression_derivative := linear_recurrence_and_polynomial_bounds.h_house_bound_8 u' h_neq_forall (modular_diff_deriv.trans h_log_abs_norm) V₀' h_9 h_deriv_arg_2 x' hx'
  have eval_linear_fiber_at_infinity : ∀ a : 𝓞 L, (∀ v, a ≠ ((linear_recurrence_and_polynomial_bounds.cN v : ℤ) : 𝓞 L)) → linear_recurrence_and_polynomial_bounds.D.twisted_all_steps_in_complement (algebraMap (𝓞 L) L a, 1) := by
    intro a ha
    refine ⟨by simp [Prod.ext_iff], fun v boolean_component_weight => ha v ?_⟩
    have h_val_bound_8 : linear_recurrence_and_polynomial_bounds.D.g v 0 0 = 1 := by rw [linear_recurrence_and_polynomial_bounds.hg]; simp [toF, upper_unipotent_matrix_field_valuation_galois]
    have height_zero_one_bound_2 : linear_recurrence_and_polynomial_bounds.D.g v 0 1 = -algebraMap (𝓞 L) L ((linear_recurrence_and_polynomial_bounds.cN v : ℤ) : 𝓞 L) := by rw [linear_recurrence_and_polynomial_bounds.hg]; simp [toF, upper_unipotent_matrix_field_valuation_galois]
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def] at boolean_component_weight
    rw [h_val_bound_8, height_zero_one_bound_2] at boolean_component_weight
    have h2 : algebraMap (𝓞 L) L a = algebraMap (𝓞 L) L ((linear_recurrence_and_polynomial_bounds.cN v : ℤ) : 𝓞 L) := by linear_combination boolean_component_weight
    exact FaithfulSMul.algebraMap_injective (𝓞 L) L h2
  have h_u_le_pow13 : theta_automorphic_forms.τ • u - theta_automorphic_forms.τ • u' ∈ p.1.ker_2 := by
    rw [Pair.ker_2, RingHom.mem_ker, map_sub, hu, hu', sub_zero]
  obtain ⟨weighted_matrix_sum, matrix_sum_def⟩ : ∃ weighted_matrix_sum : ℕ, weighted_matrix_sum = ⌈g.β / sc.T ^ 10⌉₊ := ⟨_, rfl⟩
  have h_beta_times_t_ge_ten : 1 ≤ g.β / sc.T ^ 10 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact le_trans (pow_le_pow_right₀ analytic_approx (by norm_num)) h_pow_bound_17
  have h_beta_over_t_pow : g.β / sc.T ^ 10 ≤ weighted_matrix_sum := matrix_sum_def ▸ Nat.le_ceil _
  have h_weighted_sum_le : (weighted_matrix_sum : ℝ) ≤ g.β / sc.T ^ 10 + 1 := matrix_sum_def ▸ (Nat.ceil_lt_add_one (by linarith only [h_beta_times_t_ge_ten])).le
  have h_fourth_component : 1 ≤ weighted_matrix_sum := by
    have : (1 : ℝ) ≤ weighted_matrix_sum := by linarith only [h_beta_over_t_pow, h_beta_times_t_ge_ten]
    exact_mod_cast this
  have bilinear_form_sub_left := field_bridge_data.dist_bound_congruent_points S.block_diagonal_matrix_house_bound_infrastructure S.res linear_recurrence_and_polynomial_bounds.D transfer_prop_a (R₀ := theta_automorphic_forms.R₀) (fun v => (linear_recurrence_and_polynomial_bounds.hR v).le) h_fourth_component h_u_le_pow13
    (eval_linear_fiber_at_infinity _ h_bool_weight) (eval_linear_fiber_at_infinity _ h_neq_forall)
  haveI : NeZero (p.1.P : ℕ) := ⟨p.1.P.prop.ne_zero⟩
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.prop⟩
  have h_tau_fixes_int : ∀ n : ℤ, theta_automorphic_forms.τ • (n : 𝓞 L) = n := fun n =>
    map_intCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) theta_automorphic_forms.τ) n
  have int_cast_preserved : ∀ n : ℤ, p.1.ι (n : 𝓞 L) = n := fun n => map_intCast _ _
  let ul : ZMod (p.1.P : ℕ) → 𝓞 L := fun v => (((v.val : ℕ) : ℤ) : 𝓞 L)
  have hul : Function.Injective fun v => p.1.ι (theta_automorphic_forms.τ • ul v) := by
    intro v v' h
    simp only [ul] at h
    rw [h_tau_fixes_int, h_tau_fixes_int, int_cast_preserved, int_cast_preserved] at h
    push_cast at h
    have h' : algebraMap (ZMod (p.1.P : ℕ)) (algebraic_closure_zmod p.1.P) v = algebraMap (ZMod (p.1.P : ℕ)) (algebraic_closure_zmod p.1.P) v' := by
      rw [← ZMod.natCast_zmod_val v, ← ZMod.natCast_zmod_val v', map_natCast, map_natCast]
      exact h
    exact (algebraMap (ZMod (p.1.P : ℕ)) (algebraic_closure_zmod p.1.P)).injective h'
  have h_tau_ne_cn : ∀ v v', theta_automorphic_forms.τ • ul v ≠ ((linear_recurrence_and_polynomial_bounds.cN v' : ℤ) : 𝓞 L) := by
    intro v v' h
    rw [h_tau_fixes_int] at h
    have h2 : (((v.val : ℕ) : ℤ) : L) = ((linear_recurrence_and_polynomial_bounds.cN v' : ℤ) : L) := by
      have := congrArg (algebraMap (𝓞 L) L) h
      rwa [map_intCast, map_intCast] at this
    have h3 : ((v.val : ℕ) : ℤ) = linear_recurrence_and_polynomial_bounds.cN v' := by exact_mod_cast h2
    have := (linear_recurrence_and_polynomial_bounds.h_cn_range v').2
    omega
  have house_bound_2 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
    intro v
    have h2 : (v.val : ℝ) ≤ sc.T := le_trans (by exact_mod_cast (ZMod.val_lt v).le) hpT
    have h3 : sc.T ≤ sc.T ^ 62 := le_self_pow₀ analytic_approx (by norm_num)
    show NumberField.house ((((v.val : ℕ) : ℤ) : 𝓞 L) : L) ≤ _
    generalize v.val = m at h2 ⊢
    rw [show ((((m : ℕ) : ℤ) : 𝓞 L) : L) = (((m : ℕ) : ℤ) : L) from map_intCast (algebraMap (𝓞 L) L) _,
      NumberField.house_intCast]
    calc _ = (m : ℝ) := by simp
      _ ≤ sc.T ^ 62 := h2.trans h3
  have h_discrepancy_bound : ∀ v, probability_x (fun o => w.twisted_module_map 1 (w.elementary_row_map 1 theta_automorphic_forms.X (fun o => ul v * w.twisted_module_map 1 (theta_automorphic_forms.U (.inr theta_automorphic_forms.j)) o)) o ≠
      w.twisted_module_map 1 theta_automorphic_forms.X o + ul v * w.twisted_module_map 1 (theta_automorphic_forms.U (.inr theta_automorphic_forms.j)) o) ≤ (sc.T ^ 901)⁻¹ :=
    fun v => cone_foldr_summability.lattice_point_approximation_bound theta_automorphic_forms (le_max_right _ _) hpT (ZMod.val_lt v).le
  have hC : (Fintype.card (ZMod (p.1.P : ℕ)) : ℝ) ≤ sc.T := by rw [ZMod.card]; exact hpT
  have h_ratio_in_o : hi / lo ≤ (Fintype.card (ZMod (p.1.P : ℕ)) : ℝ) * (1 - 1 / sc.T) := by
    rw [ZMod.card]; exact h_ratio_in_oval
  have witness_exists_2 := single_element_height_bound_lattice_approximation_and_height_bounds linear_recurrence_and_polynomial_bounds (le_max_right _ _) sieve_card_bound S hC ul hul h_tau_ne_cn house_bound_2 h_discrepancy_bound term_rcuemq hlh h_hi_le_g_beta_t_sq h_ball_bound_2 h_ratio_in_o 0 weighted_matrix_sum
  have existence_special_eigenvector : (p.1.ι (theta_automorphic_forms.τ • ul 0) : OnePoint (algebraic_closure_zmod p.1.P)) = (p.1.ι (theta_automorphic_forms.τ • u) : OnePoint (algebraic_closure_zmod p.1.P)) := by
    rw [hu]; simp [ul, h_tau_fixes_int, int_cast_preserved]
  rw [existence_special_eigenvector] at witness_exists_2
  have h_r0_upper_bound : (theta_automorphic_forms.R₀ : ℝ) ≤ 3 * g.β * sc.T ^ 6 := by
    have h_sup_nonneg : 0 ≤ theta_automorphic_forms.scaled_power_matrix := le_trans (by linarith) theta_automorphic_forms.beta_le_complexity
    have h0 : 0 ≤ 2 * theta_automorphic_forms.scaled_power_matrix * sc.T ^ 4 := by positivity
    have h1 : (theta_automorphic_forms.R₀ : ℝ) ≤ 2 * theta_automorphic_forms.scaled_power_matrix * sc.T ^ 4 + 5 := by
      unfold structured_data.R₀
      push_cast
      have := Nat.ceil_lt_add_one h0
      linarith
    have h2 : 2 * theta_automorphic_forms.scaled_power_matrix * sc.T ^ 4 ≤ 2 * (g.β * sc.T ^ 2) * sc.T ^ 4 := by
      gcongr
      exact theta_automorphic_forms.masking_complexity_bound
    have h3 : sc.T ≤ sc.T ^ 6 := le_self_pow₀ analytic_approx (by norm_num)
    have h4 : sc.T ^ 6 ≤ g.β * sc.T ^ 6 := le_mul_of_one_le_left (by positivity) one_le_exp_beta
    have h5 : 2 * (g.β * sc.T ^ 2) * sc.T ^ 4 = 2 * (g.β * sc.T ^ 6) := by ring
    linarith
  have hnum := cone_foldr_summability.field_discriminant_bound hT h_pow_bound_17 t_pow_le_k h_beta_over_t_pow h_weighted_sum_le (Nat.cast_nonneg _) h_r0_upper_bound
    (S.res.z_function_nonneg _ _ _) witness_exists_2
  have dist_scale_selection : dist (S.base_point ((linear_recurrence_and_polynomial_bounds.k : ℝ≥0)⁻¹ • (linear_recurrence_and_polynomial_bounds.D.mk_step_function_data.support_pair (((theta_automorphic_forms.τ • u : 𝓞 L) : L), 1)).is_rat_of))
      (S.base_point ((linear_recurrence_and_polynomial_bounds.k : ℝ≥0)⁻¹ • (linear_recurrence_and_polynomial_bounds.D.mk_step_function_data.support_pair (((theta_automorphic_forms.τ • u' : 𝓞 L) : L), 1)).is_rat_of)) ≤
      √(4 * (8 * weighted_matrix_sum * theta_automorphic_forms.R₀ + 4 * (theta_automorphic_forms.R₀ + 1) *
        S.res.integrated linear_recurrence_and_polynomial_bounds.D.mk_step_function_data (p.1.ι (theta_automorphic_forms.τ • u) : OnePoint (algebraic_closure_zmod p.1.P)) weighted_matrix_sum / (weighted_matrix_sum * linear_recurrence_and_polynomial_bounds.k) + 20 * (theta_automorphic_forms.R₀ + 1))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt bilinear_form_sub_left)
  have e1 : dist (S.base_point (theta_automorphic_forms.scaled_power_matrix.toNNReal • x))
      (S.base_point ((linear_recurrence_and_polynomial_bounds.k : ℝ≥0)⁻¹ • (linear_recurrence_and_polynomial_bounds.D.mk_step_function_data.support_pair (((theta_automorphic_forms.τ • u : 𝓞 L) : L), 1)).is_rat_of)) ≤ g.β / sc.T ^ 9 :=
    (entropy_decomposition_determinant.theory_with_continuous_lub.is_lipschitz_continuous_lub_embedding S.pair_equiv_fin_mul _ _).trans ((dist_comm _ _).le.trans moller_column_decomposition)
  have e2 : dist (S.base_point ((linear_recurrence_and_polynomial_bounds.k : ℝ≥0)⁻¹ • (linear_recurrence_and_polynomial_bounds.D.mk_step_function_data.support_pair (((theta_automorphic_forms.τ • u' : 𝓞 L) : L), 1)).is_rat_of))
      (S.base_point (theta_automorphic_forms.scaled_power_matrix.toNNReal • x')) ≤ g.β / sc.T ^ 9 :=
    (entropy_decomposition_determinant.theory_with_continuous_lub.is_lipschitz_continuous_lub_embedding S.pair_equiv_fin_mul _ _).trans modular_difference_expression_derivative
  calc dist (S.base_point (theta_automorphic_forms.scaled_power_matrix.toNNReal • x)) (S.base_point (theta_automorphic_forms.scaled_power_matrix.toNNReal • x'))
      ≤ dist (S.base_point (theta_automorphic_forms.scaled_power_matrix.toNNReal • x))
          (S.base_point ((linear_recurrence_and_polynomial_bounds.k : ℝ≥0)⁻¹ • (linear_recurrence_and_polynomial_bounds.D.mk_step_function_data.support_pair (((theta_automorphic_forms.τ • u : 𝓞 L) : L), 1)).is_rat_of)) +
        dist (S.base_point ((linear_recurrence_and_polynomial_bounds.k : ℝ≥0)⁻¹ • (linear_recurrence_and_polynomial_bounds.D.mk_step_function_data.support_pair (((theta_automorphic_forms.τ • u : 𝓞 L) : L), 1)).is_rat_of))
          (S.base_point ((linear_recurrence_and_polynomial_bounds.k : ℝ≥0)⁻¹ • (linear_recurrence_and_polynomial_bounds.D.mk_step_function_data.support_pair (((theta_automorphic_forms.τ • u' : 𝓞 L) : L), 1)).is_rat_of)) +
        dist (S.base_point ((linear_recurrence_and_polynomial_bounds.k : ℝ≥0)⁻¹ • (linear_recurrence_and_polynomial_bounds.D.mk_step_function_data.support_pair (((theta_automorphic_forms.τ • u' : 𝓞 L) : L), 1)).is_rat_of))
          (S.base_point (theta_automorphic_forms.scaled_power_matrix.toNNReal • x')) := dist_triangle4 _ _ _ _
    _ ≤ g.β / sc.T := by linarith

end spectral_character_approximation.lattice_approximation_and_height_bounds
