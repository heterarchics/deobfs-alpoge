module
public import Proofs.galois_field_decomposition
public import Proofs.galois_approximation_properties
public import Proofs.field_galois_filtration
public import Proofs.galois_valuation_combining
public import Proofs.sieve_density_frobenius
public import Proofs.basis_repr_zmod_quotient
public import Proofs.pairwise_map_surjectivity
public import Proofs.field_approx_distance
public import Proofs.recursive_lower_bound
public import Proofs.field_cone_weighted_bound
public import Proofs.galois_approximation_iteration
public import Proofs.galois_discrepancy_bound
public import Proofs.norm_triangle_sieve
public import Proofs.galois_sum_bounds
public import Proofs.field_sieve_approximation_3
public import Proofs.admissible_witness_existence
public import Proofs.zmod_approximation_lift

@[expose] public section

noncomputable section
open scoped NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem lift_fiber_construction (hH : uniform_nonempty_property L) (hR : local_uniqueness_property L) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters),
    w.full_approximation_property_field_sieve_construction c sc g →
    ∀ (p₀ : place_type_measure_minkowski_constructions L), ((p₀.1.P : ℕ) ∈ additive_combinatorics_sieve.totally_split_primes_set L) → ((p₀.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L), R ≤ sc.n + 1 →
    ∀ (C : filtration_data_field_galois_approximation g sc.n R τ₀ τ₁ (((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T))),
    ∀ (N₀ u : ℕ), 1 ≤ N₀ → Nat.Coprime N₀ (p₀.1.P : ℕ) →
      sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((N₀ * u : ℕ) : ℝ) ≤ sc.T →
    ∀ [NeZero (N₀ * u)] (J : w.valuation_lifting sc (N₀ * u) fun τ' => (C.S R τ').iterative_join) (X : product_finite_type → vec_mod_q w.D (N₀ * u)),
      uniform_random_variable X →
      inner_product_form (w.product_over_galois_family J X) (kernel_quotient_path_construction w.W fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 X o)) ≤ 1 / sc.T := by
  obtain ⟨combined_param, a_jl_decomposition⟩ := additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.field_cone_final_bound hR
  obtain ⟨cS, hS⟩ := main_iteration_step_field_galois_approximation_2 hH combined_param
  refine ⟨max cS 8, ?_⟩
  intro w sc g sieve_card_bound p₀ hp₀ mem_iunion_witness R τ₀ τ₁ h_integrally_closed C N₀ u hN₀ hcop hu hM nonvanishing_log_representation _ J X hX
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have he : sc.e ≤ (sc.T ^ 8)⁻¹ :=
    sieve_card_bound.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (le_max_right _ _)))
  have hq₀ : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) := by exact_mod_cast p₀.1.P.2.one_lt.le
  have house_pow_le_pow_house : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) :=
    Real.one_le_rpow hq₀ (by positivity)
  have h_pow_le_pow_56 : (100 : ℝ) ≤ (u : ℝ) := by
    have z_sub_x_ne_zero : sc.T ≤ sc.T ^ max cS 8 := le_self_pow₀ analytic_approx (by omega)
    nlinarith
  have h_one_le_rpow_2 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have n_zero_u_bound : (3 : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by push_cast; nlinarith
  have h_log_nonneg_16 : 1 ≤ Real.log ((N₀ * u : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans n_zero_u_bound
  have h_finrank_pos : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = (Fintype.card w.D : ℝ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.basis_poly_term 1)]
  have hd : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
    rw [h_finrank_pos]
    exact le_trans (le_mul_of_one_le_right (by positivity) h_log_nonneg_16) nonvanishing_log_representation
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 X o) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun x y h => congrArg (fun t => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (lift_vec_to_O (w.basis_poly_term 1) t)) (hI h)⟩
  haveI : NeZero N₀ := ⟨by omega⟩
  have log_bound_26 : (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) ≤ sc.T := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) ?_) (by positivity)) nonvanishing_log_representation
    have : (1 : ℝ) ≤ (u : ℝ) := by linarith
    push_cast; nlinarith
  have hcard : Real.log (Fintype.card (vec_mod_q w.D N₀)) ≤ sc.T := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    exact log_bound_26
  rcases Nat.eq_zero_or_pos R with r_nonneg | h_r_nonneg
  · subst r_nonneg
    have hz : ∀ τ', (C.S 0 τ').iterative_join = 0 := by
      intro τ'
      funext m μ
      simp [CoefficientData.iterative_join, C.nonzero_neq_implies_zero]
    exact norm_triangle_and_sieve_bound.large_sieve_main_bound_norm_triangle_and_sieve_bound w J hz hX _ one_point_weighted_sum_probabilistic_independence_bounds hcard he hd
  · have mono_full_approx : w.full_approximation_property_field_sieve_construction cS sc g := main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w (le_max_left _ _) sieve_card_bound
    have h_subset_6 : sc.T ^ cS * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ analytic_approx (le_max_left _ _)) (by positivity)) hu
    have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans sieve_card_bound.2.1.2.2.1
    have beta_in_t : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
    have log_height_nonneg : 0 ≤ sc.Y := by linarith [(additive_combinatorics_sieve.sieve_parameter_context.sieve_context_lower_bounds sc).1]
    have bounded_lie_approx : sc.Y ^ sc.n * (g.β * sc.T) ^ (cS * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t
        (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg log_height_nonneg _)) hM
    obtain ⟨sc', G, h_gap_strict, G₀, e₀, ε₀, κ, extended_configuration_data, lie_exp_nilpotent_decomposition, h_witt, hq, omega1_relation, level_dvd_m, hA, hT', hN1, hN2, hβ, coroot_commutes_with_other_e, h_nonneg_expression, hκ,
      h_sc_le, h_38, hω, hn, hlo, hY, h_indep_family_2, hee, h_iso, tau_in_coset, height_product_bound_height_invariance_and_dependence, hnorm, h_norm_bound_35, J', hJ'⟩ :=
      hS w sc g mono_full_approx p₀ hp₀ mem_iunion_witness R τ₀ τ₁ h_integrally_closed h_r_nonneg C N₀ u hN₀ hcop h_subset_6 bounded_lie_approx nonvanishing_log_representation
    have h_threshold_pos : ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) ≤ ((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T) := by
      rw [hq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 1 / sc'.T ≤ 1 / sc.T := one_div_le_one_div_of_le valuation_subring_integral h_indep_family_2
      linarith
    let C' : filtration_data_field_galois_approximation g sc'.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T)) :=
      { S := C.S
        l := C.l
        Lw := C.Lw
        phi_factorization := C.phi_factorization
        f_eval_valuation_le_one := by rw [hn]; exact C.f_eval_valuation_le_one
        nonzero_neq_implies_zero := C.nonzero_neq_implies_zero
        weight_formula_mid_range := by rw [h_gap_strict]; exact fun r hr => (C.weight_formula_mid_range r hr).trans h_threshold_pos
        pow_is_valid_configuration := by rw [h_gap_strict]; exact C.pow_is_valid_configuration
        frobenius_stability := by rw [h_gap_strict]; exact C.frobenius_stability }
    have h_is_coprime : Nat.Coprime N₀ (G.q₀ : ℕ) := by rw [hq]; exact hcop
    have g_pos_2 : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have m_pos_2 : (0 : ℝ) < ((N₀ * u : ℕ) : ℝ) := by linarith
    have log_nonneg_3 : (Fintype.card w.D : ℝ) * Real.log (G.M 0 : ℝ) ≤ sc.T :=
      le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log g_pos_2 (by exact_mod_cast omega1_relation)) (by positivity)) nonvanishing_log_representation
    have h_det_norm_lower_bound := G.proj_k (Nat.zero_le G.n)
    have h_log_height_nonneg_4 : uniform_random_variable fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.M 0) (G.lambda_at_least_100 0 o) := G.m_k_valid_for_k_le_n (Nat.zero_le G.n)
    have h_z_nonneg : Loc fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (G.lambda_at_least_100 0 o) := by
      obtain ⟨I, hI⟩ := h_log_height_nonneg_4.1
      refine ⟨I, fun x y h => ?_⟩
      have e := congrArg (lift_vec_to_O (w.basis_poly_term 1)) (hI h)
      have hx := congrFun h_det_norm_lower_bound x
      have hy := congrFun h_det_norm_lower_bound y
      beta_reduce at hx hy e
      rw [hx, hy] at e
      show basis_repr_to_zmod (w.basis_poly_term 1) N₀ (G.lambda_at_least_100 0 x) = basis_repr_to_zmod (w.basis_poly_term 1) N₀ (G.lambda_at_least_100 0 y)
      rw [e]
    have h_entropy_bound_13 : H (fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (G.lambda_at_least_100 0 o)) ≤ sc.T := (additive_combinatorics_sieve.entropy_upper_bound_log_card h_z_nonneg).trans hcard
    have h_diag_im_lower_bound : ∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
        -κ ≤ inner_product_form (kernel_quotient_path_construction w.W fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (G.lambda_at_least_100 0 o))
          ((lie_exp_nilpotent_decomposition (G.n - k) k τ').Y fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.M k) (G.lambda_at_least_100 k o)) :=
      fun k _ hk τ' => h_norm_bound_35 _ _ h_z_nonneg h_entropy_bound_13 _ _ _ _ (G.m_k_valid_for_k_le_n hk.le)
    have h_extra_19 := a_jl_decomposition w sc sc' g p₀ τ₀ τ₁ G C' G₀ e₀ ε₀ h_witt hT' hN1 hN2 hβ coroot_commutes_with_other_e (h_gap_strict ▸ h_r_nonneg) log_nonneg_3 extended_configuration_data lie_exp_nilpotent_decomposition hnorm
      N₀ h_is_coprime log_bound_26 hA κ h_nonneg_expression hκ h_diag_im_lower_bound
    have tau_nonneg_3 : 0 ≤ sc'.τ := sc'.tau_positive_2.le
    have valuation_bound_5 : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * ((N₀ * u : ℕ) : ℝ) :=
      height_product_bound_height_invariance_and_dependence.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast omega1_relation) tau_nonneg_3)
    choose J₁ hJ₁ using fun τ' => main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w (J τ') hω hn hlo hY h_indep_family_2 hee h_iso tau_in_coset valuation_bound_5
    obtain ⟨X', hX', hpr⟩ := exists_approx_restriction (w.basis_poly_term 1) omega1_relation X hX
    have hρ : probability_x (fun o => w.twisted_module_map 1 X o ≠ w.twisted_module_map 1 X' o) ≤ sc'.τ / 4 :=
      hpr.trans ((div_le_iff₀ m_pos_2).2 level_dvd_m)
    have hc : w.supported_by_K_only ≤ sc'.T := by
      have eval_sum_result := sieve_card_bound.2.2.2
      rcases le_or_gt w.supported_by_K_only 1 with h | h
      · linarith
      · have : w.supported_by_K_only ≤ w.supported_by_K_only ^ 10 := le_self_pow₀ h.le (by norm_num)
        linarith
    have pred_trace := counting_comparison_bound w J₁ J' hc omega1_relation hX hX' hρ le_rfl (fun t => basis_repr_to_zmod (w.basis_poly_term 1) N₀ t)
      (hcard.trans h_indep_family_2)
    have homogeneous_component_preserved_under_move := galois_sum_bounds.sum_independent_of_map w J' hX' h_log_height_nonneg_4 (fun x => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (lift_vec_to_O (w.basis_poly_term 1) x))
    have hF0 : kernel_quotient_path_construction w.W ((fun x => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (lift_vec_to_O (w.basis_poly_term 1) x)) ∘ fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.M 0) (G.lambda_at_least_100 0 o)) =
        kernel_quotient_path_construction w.W fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (G.lambda_at_least_100 0 o) := by
      congr 1
      funext o
      have hx := congrFun h_det_norm_lower_bound o
      beta_reduce at hx
      show basis_repr_to_zmod (w.basis_poly_term 1) N₀ (lift_vec_to_O (w.basis_poly_term 1) (basis_repr_to_zmod (w.basis_poly_term 1) (G.M 0) (G.lambda_at_least_100 0 o))) = _
      rw [hx]
    have cardinality_bound_6 : w.product_over_galois_family J' (fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.M 0) (G.lambda_at_least_100 0 o)) =
        span_of_finset_pairwise Finset.univ fun τ' => (lie_exp_nilpotent_decomposition G.n 0 τ').Y fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.M 0) (G.lambda_at_least_100 0 o) := by
      unfold main_construction_data_additive_combinatorics_sieve.product_over_galois_family
      simp only [hJ']
    have hm1 : w.product_over_galois_family J₁ X = w.product_over_galois_family J X := by
      unfold main_construction_data_additive_combinatorics_sieve.product_over_galois_family
      simp only [hJ₁]
    have h1 : inner_product_form (w.product_over_galois_family J' X') (kernel_quotient_path_construction w.W ((fun t => basis_repr_to_zmod (w.basis_poly_term 1) N₀ t) ∘ w.twisted_module_map 1 X')) ≤ 1 / (2 * sc.T) := by
      have e1 : inner_product_form (w.product_over_galois_family J' X') (kernel_quotient_path_construction w.W ((fun t => basis_repr_to_zmod (w.basis_poly_term 1) N₀ t) ∘ w.twisted_module_map 1 X')) =
          inner_product_form (w.product_over_galois_family J' X') (kernel_quotient_path_construction w.W ((fun x => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (lift_vec_to_O (w.basis_poly_term 1) x)) ∘ X')) := rfl
      rw [e1, homogeneous_component_preserved_under_move, hF0, cardinality_bound_6, inner_symm_normed_cone_structure]
      exact h_extra_19
    have moller_column_decomposition : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
      rw [← h_finrank_pos]
      exact_mod_cast Fintype.card_pos (α := L ≃ₐ[ℚ] L)
    have h2 : 40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T ≤ 1 / (4 * sc.T) := by
      have hx : 0 ≤ sc'.e * √sc'.T := mul_nonneg sc'.chain_edge_lengths_positive.le (Real.sqrt_nonneg _)
      have h_bound_86 : 40 * (Fintype.card w.D : ℝ) ≤ 100 * (Fintype.card w.D : ℝ) ^ 2 := by nlinarith only [moller_column_decomposition]
      calc 40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T = (40 * (Fintype.card w.D : ℝ)) * (sc'.e * √sc'.T) := by
            ring
        _ ≤ (100 * (Fintype.card w.D : ℝ) ^ 2) * (sc'.e * √sc'.T) := mul_le_mul_of_nonneg_right h_bound_86 hx
        _ = 100 * (Fintype.card w.D : ℝ) ^ 2 * sc'.e * √sc'.T := by ring
        _ ≤ 1 / (4 * sc.T) := h_sc_le
    have h_ramification_tower : 100 * sc.e * sc.T ≤ 1 := by
      have z_sub_x_ne_zero : sc.e * sc.T ^ 8 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 8)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have h7 : (100 : ℝ) ≤ sc.T ^ 7 := h_sc_lower_bound.trans (le_self_pow₀ analytic_approx (by norm_num))
      have := mul_le_mul_of_nonneg_left h7 (mul_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le)
      linarith only [z_sub_x_ne_zero, this]
    have h_et_bound : 100 * sc'.e * sc'.T ≤ 1 := by
      have h_z_power_bound : (100 : ℝ) ≤ sc'.T := sc'.sc_T_lower_bound
      have h2' : sc'.e * sc'.T ^ 2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right coroot_commutes_with_other_e (by positivity : (0 : ℝ) ≤ sc'.T ^ 2)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have := mul_le_mul_of_nonneg_left h_z_power_bound (mul_nonneg sc'.chain_edge_lengths_positive.le (by linarith : (0 : ℝ) ≤ sc'.T))
      linarith only [h2', this]
    have hn1 := galois_sum_bounds.sum_bound_by_card_times_sqrt w J hX
    have hn2 := galois_sum_bounds.sum_bound_uniform w J J' hX hX' hn h_ramification_tower h_et_bound
    have hsq : √sc.T ≤ sc.T :=
      (Real.sqrt_le_sqrt (by nlinarith only [analytic_approx] : sc.T ≤ sc.T ^ 2)).trans_eq (Real.sqrt_sq valuation_subring_integral.le)
    have squared_norm_bound_3 : norm_from_origin (w.product_over_galois_family J₁ X) + norm_from_origin (w.product_over_galois_family J' X') ≤ 5 * sc.T ^ 2 := by
      rw [hm1]
      have a1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (2 * √sc.T) ≤ sc.T * (2 * sc.T) :=
        mul_le_mul hd (by linarith) (by positivity) valuation_subring_integral.le
      have a2 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (3 * √sc.T) ≤ sc.T * (3 * sc.T) :=
        mul_le_mul hd (by linarith) (by positivity) valuation_subring_integral.le
      linarith only [hn1, hn2, a1, a2]
    have hf : additive_combinatorics_sieve.entropy_growth_bound (sc'.τ / 4) sc'.T ≤ 2 * (sc.T ^ 10)⁻¹ := by
      rw [hT']
      exact galois_sum_bounds.log_bound_for_small_x_at_T20 h_sc_lower_bound (by positivity) (by linarith)
    have h3 : 2 * additive_combinatorics_sieve.entropy_growth_bound (sc'.τ / 4) sc'.T * (norm_from_origin (w.product_over_galois_family J₁ X) + norm_from_origin (w.product_over_galois_family J' X')) ≤ 1 / (4 * sc.T) := by
      have rational_in_zmultiples_implies_zero : 0 ≤ additive_combinatorics_sieve.entropy_growth_bound (sc'.τ / 4) sc'.T := Real.sqrt_nonneg _
      have hs0 : 0 ≤ norm_from_origin (w.product_over_galois_family J₁ X) + norm_from_origin (w.product_over_galois_family J' X') := add_nonneg (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)
      have choice_2_aI1_n1_le_k0_2T : 2 * additive_combinatorics_sieve.entropy_growth_bound (sc'.τ / 4) sc'.T * (norm_from_origin (w.product_over_galois_family J₁ X) + norm_from_origin (w.product_over_galois_family J' X')) ≤
          2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) :=
        mul_le_mul (by linarith) squared_norm_bound_3 hs0 (by positivity)
      have h7 : (80 : ℝ) ≤ sc.T ^ 7 := by linarith [le_self_pow₀ analytic_approx (by norm_num : 7 ≠ 0)]
      have choice_a_n1_bound : 2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) ≤ 1 / (4 * sc.T) := by
        rw [show 2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) = 20 * sc.T ^ 2 / sc.T ^ 10 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left h7 (pow_pos valuation_subring_integral 3).le
        linarith only [this]
      exact choice_2_aI1_n1_le_k0_2T.trans choice_a_n1_bound
    have hsum : 1 / (2 * sc.T) + 1 / (4 * sc.T) + 1 / (4 * sc.T) = 1 / sc.T := by field_simp; ring
    rw [← hm1]
    have h_trace_eq_rank : inner_product_form (w.product_over_galois_family J₁ X) (kernel_quotient_path_construction w.W fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 X o)) ≤
        inner_product_form (w.product_over_galois_family J' X') (kernel_quotient_path_construction w.W ((fun t => basis_repr_to_zmod (w.basis_poly_term 1) N₀ t) ∘ w.twisted_module_map 1 X')) +
          40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T +
          2 * additive_combinatorics_sieve.entropy_growth_bound (sc'.τ / 4) sc'.T * (norm_from_origin (w.product_over_galois_family J₁ X) + norm_from_origin (w.product_over_galois_family J' X')) := pred_trace
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
