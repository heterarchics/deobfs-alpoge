module

public import Proofs.energy_estimate_sieve
public import Proofs.predicate_height_bounds
public import Proofs.admissible_parameters
public import Proofs.energy_bound_decay
public import Proofs.enlarged_moduli_existence
public import Proofs.bundle_section_lipschitz
public import Proofs.diophantine_existence_bound
public import Proofs.tower_enumeration_construction
public import Proofs.sieve_approximation_bounds_9
public import Proofs.box_packing_bound
public import Proofs.monotone_condition_reduction
public import Proofs.sieve_power_inequality
public import Proofs.empty_type_box_le_zero
public import Proofs.zmod_equidistribution
public import Proofs.bijective_action_lattice_bound
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem main_density_estimate_admissible_function_sieve : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R' : ℕ} {o' δ : ℝ}
    (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    filter_condition_structure c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → weight_nonvanishing_condition_admissible_function_sieve a ν Hn wi → (∀ α, Real.log (q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    ∀ y : approximation_data_field_sieve_construction w (Box q), (∀ v, approximable_by_ball (e.x_implies_M (ν v) y) (R' / t) o') →
      zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (step_indicator_matrix A f)) y lo U δ →
        zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (construct_energy_bound e h η lam A f)) (e.box_shift_injective_family hH.inj wi t R' hH.field_holds_lipschitz_homomorphism_fiber_function y) lo
          (U - Real.log Hn - 20 * Real.log sc.T) (δ + 100 * o' + 2 * o₁ sc + 100 / t + Θ * Real.sqrt η) := by
  obtain ⟨c₁, h_t_2⟩ := diophantine_existence_bound.main_existence_diophantine_bound
  obtain ⟨c₂, h_mem_filter⟩ := tower_construction.main_tower_bound
  refine ⟨2 * (c₁ + c₂) + 10, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_pl_type _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R' o' δ hH hE htc h_m_le_theta hS
    existence_special_eigenvector hqz h_m_le_z hlo hUT tail_in_u y almost_every hab
  classical
  haveI : Fintype h_pl_type := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  intro Q' _ hQ' h_ball_bound_2 J'
  rcases isEmpty_or_nonempty σ with h_sigma_6 | sigma_nonzero
  · have h0 := empty_index_triviality.empty_type_le_zero (w := w) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (e.box_shift_injective_family hH.inj wi t R' hH.field_holds_lipschitz_homomorphism_fiber_function y)
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    exact h0
  have hT : zmod_equidistribution_main.sieve_condition sc := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_le_submodule : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hE.size_le_t_pow
  have h_one_le_lo_cubed : (3 : ℝ) ≤ sc.lo := by
    have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans hE.t_upper_bound
    have h_mem_t : (3 : ℝ) ≤ h * sc.T := by nlinarith [sc.sc_T_lower_bound]
    exact h_mem_t.trans ((le_self_pow₀ (by linarith) (by omega)).trans hE.lower_endpoint_bound)
  obtain ⟨h_approx_condition, h_condition_reduction, -, -, -, -⟩ := monotone_condition_reduction.condition_reduction_to_smaller_exponent (c' := c₁) (by omega) hE htc hH.neighborhood_ordering_transitivity
  obtain ⟨-, -, def_x, he₂, ten_le_t, height_eq_one_when_in_ring⟩ := monotone_condition_reduction.condition_reduction_to_smaller_exponent (c' := c₂) (by omega) hE htc hH.neighborhood_ordering_transitivity
  have height_of_finite_family_nonneg : 0 < t := hH.good_regime_t_positive
  have transition_matrix_existence : 0 < k := by have := hH.cur_k_pow_60_le_T; omega
  have term_odirzr : 1 ≤ Hn := by
    have h1 := hH.nodes ⟨0, transition_matrix_existence⟩
    exact le_trans (by exact_mod_cast h1.1) h1.2
  obtain ⟨Q₀, h_q0_surjective, h_second_component_6, param_size_degree_bound, h_q0_prop, h_q0_exists, h_witness_23, h_eighth, h_distance_nonneg⟩ :=
    enlarged_moduli_existence.existence_of_enlarged_moduli_enlarged_moduli_existence hH.field_holds_lipschitz_homomorphism_fiber_function hH.a_prime_bound term_odirzr iterated_tower_bounds_2 tail_in_u Q' hQ' h_ball_bound_2
  have log_upper_bound_6 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [(h_q0_exists α).2]
  have h_log_bound_46 : ∀ α, Real.log (e.rescale_modulus a Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [(h_eighth α).2]
  have J₀ : ∀ α, w.field_sieve_data sc (Q₀ α) (approx_bound_fn h η (step_indicator_matrix A f) α) := fun α =>
    Classical.choice ((hS _ (hH.ok α)).1 (Q₀ α) (h_q0_exists α).1 (by linarith [(h_q0_exists α).2]))
  have J₀' : ∀ α, w.field_sieve_data sc (e.rescale_modulus a Q₀ α) (approx_bound_fn h η (construct_energy_bound e h η lam A f) α) := fun α =>
    Classical.choice ((hS _ (constructed_energy_bound_satisfies_parameter_constraints hH α)).1 (e.rescale_modulus a Q₀ α) (h_eighth α).1 (by linarith [(h_eighth α).2]))
  have h_approx_cond_12 : ∀ π, w.field_sieve_data sc (Q₀ (e.lo π)) (approx_bound_fn h η (construct_energy_bound e h η lam A f) (e.lo π)) := fun π =>
    Classical.choice ((hS _ (constructed_energy_bound_satisfies_parameter_constraints hH (e.lo π))).1 (Q₀ (e.lo π)) (h_q0_exists (e.lo π)).1
      (by linarith [(h_q0_exists (e.lo π)).2]))
  have h0 := hab Q₀ h_q0_prop h_q0_exists J₀
  have h_val_bound_10 : ∀ v π, ν v * (q (e.lo π) : ℤ) ≤ q (e.up π) := by
    intro v π
    have h1 := (hH.nodes v).2
    have h2 := hH.distance_p1X_2L π
    have h3 := hH.U36_one_plus_U_bound
    have zero_character_bounded_denominator : (0 : ℝ) ≤ q (e.lo π) := by positivity
    have h5 : (ν v : ℝ) * q (e.lo π) ≤ Hn * q (e.lo π) := mul_le_mul_of_nonneg_right h1 zero_character_bounded_denominator
    have reduction_coordinate_height_dichotomy : 0 ≤ Hn * q (e.lo π) * (J - 1) :=
      mul_nonneg (mul_nonneg (by linarith) zero_character_bounded_denominator) (by linarith)
    have h4 : (ν v : ℝ) * q (e.lo π) ≤ q (e.up π) := by linarith
    exact_mod_cast h4
  have h_nonneg_12 : ∀ v, 0 ≤ ν v := fun v => le_trans zero_le_one (hH.nodes v).1
  have h_lipschitz_bound_4 := fun v => box_coordinate_decomposition.box_covering_lipschitz_bound hT h_le_submodule (h_nonneg_12 v) (h_val_bound_10 v) h_q0_prop log_upper_bound_6 J₀ y h0 (e := e)
  have hcp : good_point_condition_predicate_height_bounds ν ((a : ℤ) * wi + 1, (a : ℤ)) :=
    ⟨Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩, fun v boolean_component_weight => existence_special_eigenvector.2.2 v (by
      have h5 : (a : ℤ) * wi + 1 - ν v * a = 0 := boolean_component_weight
      linear_combination h5)⟩
  set bounded_matrix_approximation_condition : ℕ := ⌈(Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4)⌉₊ with matrix_approx_cond
  have has_fderiv_proj : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ bounded_matrix_approximation_condition := Nat.le_ceil _
  have h_min_spec : 0 ≤ sc.G := by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]
  have h_card_bound_5 : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ bounded_matrix_approximation_condition := by
    refine le_trans ?_ has_fderiv_proj
    have t_ne_zero : (0 : ℝ) ≤ t := t.2
    have omega1_relation : (0 : ℝ) ≤ Fintype.card σ := by positivity
    apply mul_le_mul_of_nonneg_left _ omega1_relation
    nlinarith
  have h_separation_2 := lattice_distance_bound_predicate_height_bounds hH.inj hcp transition_matrix_existence height_of_finite_family_nonneg (R := bounded_matrix_approximation_condition) (R' := R') h_lipschitz_bound_4
    (fun v => fun X hX => (box_packing_bound.box_packing_covering_bound J₀ _ (e.box_translation_preserves_uniform_fiber_cardinality (ν v)) height_of_finite_family_nonneg h_card_bound_5 X hX).imp
      fun u hu => ⟨hu.1, hu.2.trans (le_max_right _ _)⟩)
    (fun v => fun X hX => (almost_every v X hX).imp fun u hu => ⟨hu.1, hu.2.trans (le_max_left o' _)⟩)
  have h_prop_6 : ∀ i, approx_bound_fn h η (construct_energy_bound e h η lam A f) (e (Sum.inr i)) =
      approx_bound_fn h η (step_indicator_matrix A f) (e (Sum.inr i)) := by
    intro i
    show (construct_energy_bound e h η lam A f (e (Sum.inr i))).iterative_join h η = (step_indicator_matrix A f (e (Sum.inr i))).iterative_join h η
    congr 1
    funext j k
    simp only [construct_energy_bound, root_continuity_and_factorization.conditional_perturbation, Equiv.symm_apply_apply]
  have box_extension_bound := h_mem_filter e param_size_degree_bound hH.a_prime_bound hT h_le_submodule hH.inj hH.cur_k_pow_60_le_T (hH.tail_span_le_full_span.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))) hH.nodes wi existence_special_eigenvector.1 existence_special_eigenvector.2.1 existence_special_eigenvector.2.2 hH.log_hn_bound_2
    h_distance_nonneg t height_eq_one_when_in_ring def_x bounded_matrix_approximation_condition has_fderiv_proj h_prop_6 J₀ J₀' h_approx_cond_12 (Θ * Real.sqrt η / 2)
    (h_t_2 hH h_approx_condition h_m_le_theta h_condition_reduction existence_special_eigenvector) he₂
  have group_morphism_eq_of_hom_eq := main_equidistribution_and_entropy_bounds.main_approximation_bound_main_equidistribution_and_entropy_bounds hH.field_holds_lipschitz_homomorphism_fiber_function param_size_degree_bound hH.a_prime_bound hT h_one_le_lo_cubed h_le_submodule existence_special_eigenvector.1 existence_special_eigenvector.2.1 term_odirzr hH.distance_p1X_2L hH.U36_one_plus_U_bound h_distance_nonneg h_q0_prop log_upper_bound_6 h_log_bound_46
    hH.inj height_eq_one_when_in_ring bounded_matrix_approximation_condition R' J₀ J₀' h_approx_cond_12 _ h_separation_2 box_extension_bound
  have m_pos_2 : (0 : ℝ) < Real.sqrt (Fintype.card σ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have h_le_monotone := le_monotone_in_delta group_morphism_eq_of_hom_eq (div_mul_cancel₀ _ m_pos_2.ne').ge
  have hq4 : ∀ α, (e.rescale_modulus a q α : ℝ) * sc.T ^ 4 ≤ Q' α := fun α => by
    have reduction_coordinate_height_dichotomy := hQ' α
    have h7 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
    have z_sub_x_ne_zero : (0 : ℝ) ≤ e.rescale_modulus a q α := by positivity
    nlinarith
  have hfin := zmod_equidistribution_main.action_transfer_le_property hT h_le_submodule (e.box_shift_injective_family hH.inj wi t R' hH.field_holds_lipschitz_homomorphism_fiber_function y) h_log_bound_46 J₀' h_le_monotone hq4 h_witness_23 J'
  have eq_inv_right : 2 * Fintype.card Pl ≤ Fintype.card σ := by
    have h_sub_ne_zero := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h_sub_ne_zero
    omega
  refine le_monotone_in_delta hfin (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hx : 0 ≤ Θ * Real.sqrt η := mul_nonneg (le_trans h_log_abs_norm hE.base_log_T_leq_log_hT) (Real.sqrt_nonneg _)
  have ho' : 0 ≤ o' := by
    obtain ⟨E, -, -, trunc_error_bound, -⟩ := exists_power_r_divisors (Box q) ∅
    obtain ⟨u, -, hu⟩ := almost_every ⟨0, transition_matrix_existence⟩ E trunc_error_bound
    exact le_trans dist_nonneg hu
  exact power_sieve_inequalities.sum_of_ratios_bound hT (Fintype.card_pos) eq_inv_right h_le_submodule ten_le_t ho' hx

end spectral_character_approximation.canonical_submodule_pair
