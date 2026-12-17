module
public import Proofs.multidimensional_sieve_approximation
public import Proofs.box_projection_surjective
public import Proofs.entropy_support_bounds
public import Proofs.error_bound_power_decay
public import Proofs.quadratic_form_variance_bound
public import Proofs.approximation_bound_encoding

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.encoding_fiber_decomposition

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.partition_equidistribution

variable {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ]

theorem sum_decomposition_encoding_fiber_decomposition (e : root_continuity_and_factorization Pl h_pl_type σ) (f : σ → ℝ) :
    ∑ α, f α = ∑ π, ∑ i : Fin 2, f (index_pair_from_pi e π i) + ∑ i, f (e (Sum.inr i)) := by
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem entropy_recursive_decomposition (e : root_continuity_and_factorization Pl h_pl_type σ) (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    sum_st_diagonal n st = ∑ π, sum_st_diagonal n (fun i => st (index_pair_from_pi e π i)) + ∑ i, weighted_integral_sum_additive_combinatorics_sieve n (st (e (Sum.inr i))) (st (e (Sum.inr i))) := by
  unfold sum_st_diagonal
  exact sum_decomposition_encoding_fiber_decomposition e _

theorem permutation_decomposition_encoding_fiber_decomposition (e : root_continuity_and_factorization Pl h_pl_type σ) (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    sum_st_difference_up_lo e n st = ∑ π, sum_st_difference_up_lo unit_empty_equiv_fin_two n (fun i => st (index_pair_from_pi e π i)) := by
  unfold sum_st_difference_up_lo
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Fintype.sum_unique]
  rfl

theorem bound_x_squared {x h P K ε : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hK : 1 ≤ K) (hε : 0 ≤ ε) (epsilon_minus_one_mem : ε ≤ 21)
    (hxh : x ≤ h + ε) (hP : h ^ 2 ≤ P) (h3 : h ^ 2 ≤ 3 * K) : x ^ 2 ≤ P + 30 * K * ε := by
  have h1 : h ≤ 4 * K := by nlinarith
  have h2 : x ^ 2 ≤ (h + ε) ^ 2 := pow_le_pow_left₀ hx hxh 2
  nlinarith

theorem quadratic_bound_with_parameters_encoding_fiber_decomposition {x polynomial_coefficients_and_size S δ u M K T c : ℝ} (hT : 100 ≤ T) (h_delta_nonneg_3 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (omega1_relation : 0 ≤ M) (m_le_m_sq : M ≤ M ^ 2) (h_le_submodule : M ≤ T) (hK1 : 1 ≤ K) (kt_bound : M * K ≤ 2 * T ^ 2)
    (hc : 100000 ≤ c) (hx0 : 0 ≤ x) (h_poly_coeff_nonneg : 0 ≤ polynomial_coefficients_and_size) (hx : x ≤ √polynomial_coefficients_and_size + δ + 60 * M * u)
    (hA : polynomial_coefficients_and_size ≤ S + 30 * M * K * (δ + 20 * u) + M * δ) (hS : S ≤ 2 * M * K) :
    x ^ 2 ≤ S + T ^ 10 * δ + c * (M ^ 2 * K + 1) * u := by
  have hK0 : 0 ≤ K := by linarith
  have hP0 : 0 ≤ M * K := mul_nonneg omega1_relation hK0
  have h_m_le_m_sq_k : M ≤ M ^ 2 * K := le_trans m_le_m_sq (le_mul_of_one_le_right (sq_nonneg M) hK1)
  have hPK : M * K ≤ M ^ 2 * K := mul_le_mul_of_nonneg_right m_le_m_sq hK0
  have hm_applied : M ≤ M * K := le_mul_of_one_le_right omega1_relation hK1
  have h_mul_le_one : M * K * u ≤ M * K := mul_le_of_le_one_right hP0 hu1
  have m_pow_nonneg : M * δ ≤ M := mul_le_of_le_one_right omega1_relation hδ1
  have h_deg_le_delta : M * K * δ ≤ M * K := mul_le_of_le_one_right hP0 hδ1
  have hA' : polynomial_coefficients_and_size ≤ S + 30 * (M * K * δ) + 600 * (M * K * u) + M * δ := by
    have : 30 * M * K * (δ + 20 * u) = 30 * (M * K * δ) + 600 * (M * K * u) := by ring
    linarith
  have hA1 : polynomial_coefficients_and_size ≤ 700 * (M * K) := by linarith
  have hsq : √polynomial_coefficients_and_size ≤ 700 * (M * K) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hs0 : 0 ≤ √polynomial_coefficients_and_size := Real.sqrt_nonneg _
  have hx2 : x ^ 2 ≤ (√polynomial_coefficients_and_size + (δ + 60 * M * u)) ^ 2 := pow_le_pow_left₀ hx0 (by linarith) 2
  have exp_nilpotent_intertiner : (√polynomial_coefficients_and_size + (δ + 60 * M * u)) ^ 2 =
      polynomial_coefficients_and_size + 2 * (δ * √polynomial_coefficients_and_size) + 120 * (M * u * √polynomial_coefficients_and_size) + (δ + 60 * M * u) ^ 2 := by
    rw [add_sq, Real.sq_sqrt h_poly_coeff_nonneg]; ring
  have hc1 : δ * √polynomial_coefficients_and_size ≤ 700 * (M * K * δ) + δ := by
    have := mul_le_mul_of_nonneg_left hsq h_delta_nonneg_3
    linarith [show δ * (700 * (M * K) + 1) = 700 * (M * K * δ) + δ by ring]
  have h_mul_nonneg_5 : 0 ≤ M * u := mul_nonneg omega1_relation hu0
  have norm_inv_two_complex_le_one : M * u * √polynomial_coefficients_and_size ≤ 700 * (M ^ 2 * K * u) + M * u := by
    have := mul_le_mul_of_nonneg_left hsq h_mul_nonneg_5
    linarith [show M * u * (700 * (M * K) + 1) = 700 * (M ^ 2 * K * u) + M * u by ring]
  have h_preservation : M * u ≤ M ^ 2 * K * u := mul_le_mul_of_nonneg_right h_m_le_m_sq_k hu0
  have h_mul_le_mul_2 : M * K * u ≤ M ^ 2 * K * u := mul_le_mul_of_nonneg_right hPK hu0
  have hE : (δ + 60 * M * u) ^ 2 ≤ δ + 120 * (M * δ) + 3600 * (M ^ 2 * K * u) := by
    have h1 : δ ^ 2 ≤ δ := by nlinarith
    have h2 : δ * (M * u) ≤ M * δ := by
      have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right omega1_relation hu1) h_delta_nonneg_3
      linarith [show δ * M = M * δ by ring]
    have h3 : M ^ 2 * u ^ 2 ≤ M ^ 2 * K * u := by
      have hu2 : u ^ 2 ≤ u := by nlinarith
      have := mul_le_mul_of_nonneg_left hu2 (sq_nonneg M)
      have h4 : M ^ 2 * u ≤ M ^ 2 * K * u :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg M) hK1) hu0
      linarith
    have : (δ + 60 * M * u) ^ 2 = δ ^ 2 + 120 * (δ * (M * u)) + 3600 * (M ^ 2 * u ^ 2) := by ring
    linarith
  have t_plus_s1_ne : 4000 * T ^ 2 ≤ T ^ 10 := by
    have : T ^ 10 = T ^ 2 * T ^ 8 := by ring
    have z_sub_x_ne_zero : (4000 : ℝ) ≤ T ^ 8 := by
      calc (4000 : ℝ) ≤ 100 ^ 8 := by norm_num
        _ ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
    rw [this]; nlinarith [sq_nonneg T]
  have h_m_le_t_sq : M ≤ T ^ 2 := by nlinarith
  have h_poly_ineq_7 : 1430 * (M * K * δ) + 121 * (M * δ) + 3 * δ ≤ T ^ 10 * δ := by
    have h1 : 1430 * (M * K) + 121 * M + 3 ≤ T ^ 10 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 h_delta_nonneg_3
    linarith [show (1430 * (M * K) + 121 * M + 3) * δ = 1430 * (M * K * δ) + 121 * (M * δ) + 3 * δ by ring]
  have h_w_nonneg_2 : 0 ≤ M ^ 2 * K * u := by positivity
  have hcu : 100000 * (M ^ 2 * K * u) ≤ c * (M ^ 2 * K + 1) * u := by
    have h1 : c * (M ^ 2 * K + 1) * u = c * (M ^ 2 * K * u) + c * u := by ring
    have h2 := mul_le_mul_of_nonneg_right hc h_w_nonneg_2
    have h3 : 0 ≤ c * u := mul_nonneg (by linarith) hu0
    linarith
  linarith

theorem log_two_ratio_bound {m hi t : ℝ} (hm : 0 ≤ m) (hhi : 0 < hi) (h4 : 4 * hi ≤ t) :
    2 * m * hi ^ 2 * Real.log 2 / t ^ 2 ≤ m := by
  have ht : 0 < t := by linarith
  have hl : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h_last_bound_3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have pow_k_eq_16 : 16 * hi ^ 2 ≤ t ^ 2 := by nlinarith
  nlinarith [mul_nonneg hm (sq_nonneg hi), mul_nonneg (mul_nonneg hm (sq_nonneg hi)) h_last_bound_3.le]

theorem componentwise_independence {Q : σ → ℕ} [∀ α, NeZero (Q α)] (X : product_finite_type → Box Q) (hX : uniform_random_variable X) (α : σ) :
    uniform_random_variable fun o => X o α := by
  let φ : Box Q →+ ZMod (Q α) := Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α
  have hφ : Function.Surjective φ := fun y => ⟨Pi.single α y, by simp [φ]⟩
  exact matrix_word_data.composition_preserves_property_predicate_height_bounds (surjective_product_map_surjective φ hφ) X hX

theorem box_family_reindexing (e : root_continuity_and_factorization Pl h_pl_type σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (X : product_finite_type → Box Q) (hX : uniform_random_variable X)
    (π : Pl) : uniform_random_variable fun o (i : Fin 2) => X o (index_pair_from_pi e π i) := by
  let φ : Box Q →+ ∀ i : Fin 2, ZMod (Q (index_pair_from_pi e π i)) :=
    { toFun := fun x i => x (index_pair_from_pi e π i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact matrix_word_data.composition_preserves_property_predicate_height_bounds (surjective_product_map_surjective φ (box_projection_surjective_partition_equidistribution e π)) X hX

end spectral_character_approximation.encoding_fiber_decomposition

namespace spectral_character_approximation.global_zeta_properties.security_energy_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties
open spectral_character_approximation.global_zeta_properties.partition_equidistribution spectral_character_approximation.encoding_fiber_decomposition

theorem main_energy_estimate_security_energy_estimates (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, matrix_word_data.good_point_condition_predicate_height_bounds ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
      norm_from_origin ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
                       (fun o => zmod_shift_add (B' o) (Z o))) ^ 2 ≤
        sum_st_diagonal sc.n st - 2 * sum_st_difference_up_lo e sc.n st / (k * σ') +
          2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 + (sc.T ^ c₁)⁻¹ +
          c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' ∧
      norm_from_origin ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
                       (fun o => zmod_shift_add (B' o) (Z o))) ^ 2 ≤ sum_st_diagonal sc.n st + Fintype.card Pl * m + (sc.T ^ c₁)⁻¹ +
                       c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' := by
  obtain ⟨combined_param, hA⟩ := main_existence_theorem_encoding_fiber_decomposition hS (c₁ + 10)
  obtain ⟨tower_height_base, hB⟩ := main_approximation_bound_encoding_fiber_decomposition hS (c₁ + 10)
  obtain ⟨mod_Mprime_lift, hC⟩ := main_upper_bound_theorem (c₁ + 10)
  refine ⟨max (max combined_param tower_height_base) (max mod_Mprime_lift 100000), ?_⟩
  intro c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hs hhi hlh J k ν hν k_at_least_three h_length_bound_2 diff_helper
    σ' h_one_plus_sigma_le h_lo_bound_2 h_card_bound_25 hΛ R hR1 valuation_compat s hs' h_exp_bound_35 B' Z h_omega_bound_2
  have hermitian_matrix_eq : combined_param ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have h_nonvanishing_5 : tower_height_base ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_witness_62 : mod_Mprime_lift ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc0 : 100000 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  set X : product_finite_type → Box Q := fun o => zmod_shift_add (B' o) (Z o) with h_deriv_continuous
  have hX : uniform_random_variable X := matrix_word_data.composition_preserves_property_predicate_height_bounds box_pair_to_product_map (shifted_pair B' Z) h_omega_bound_2
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have hσ1 : (1 : ℝ) ≤ σ' := by exact_mod_cast h_one_plus_sigma_le
  have h_lo_le_one : 1 ≤ lo := le_trans hσ1 h_lo_bound_2
  have h_ratio_nonneg : 0 < hi := by linarith
  have transition_matrix_existence : (3 : ℝ) ≤ k := by exact_mod_cast k_at_least_three
  have nonneg_product_14 : (0 : ℝ) < k * σ' := by positivity
  obtain ⟨sqrt_card_le, h_digit_weighted_nonneg, h_card_bound_3, h_log_eq⟩ := cardinality_and_log_bounds (by omega : 1 ≤ c) hCS hs h_lo_le_one hhi
  have h_lin_comb_bound : ∀ π, sum_st_diagonal sc.n (fun i => st (index_pair_from_pi e π i)) ≤ 2 * m ∧
      0 ≤ sum_st_difference_up_lo unit_empty_equiv_fin_two sc.n (fun i => st (index_pair_from_pi e π i)) := fun π => by
    obtain ⟨h1, h2, -, -⟩ := cardinality_and_log_bounds (by omega : 1 ≤ c) (reindex_sieve_property e hCS π)
      (fun i j μ h => hs _ j μ h) h_lo_le_one hhi
    refine ⟨?_, h2⟩
    simpa using h1
  set δ : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with h_delta_pow_le_bound
  have h_delta_nonneg_3 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
  have hu0 : (0 : ℝ) ≤ 1 / (σ' : ℝ) := by positivity
  have hu1 : 1 / (σ' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hσ1
  have group_inclusion_hypothesis : 2 * (m : ℝ) * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ m := log_two_ratio_bound (by positivity) h_ratio_nonneg h_card_bound_25
  have h_val_eq_2 : ∀ π, norm_from_origin ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v =>
        lift_zmod_to_box unit_empty_equiv_fin_two (fun i => (J (index_pair_from_pi e π i)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y (fun o i => X o (index_pair_from_pi e π i))) ^ 2 ≤
      (sum_st_diagonal sc.n (fun i => st (index_pair_from_pi e π i)) - 2 * sum_st_difference_up_lo unit_empty_equiv_fin_two sc.n (fun i => st (index_pair_from_pi e π i)) / (k * σ') +
        2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) + 30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) := fun π => by
    obtain ⟨h, h0, hP, hx⟩ := hA c hermitian_matrix_eq w sc g hR hG unit_empty_equiv_fin_two (fun i => st (index_pair_from_pi e π i)) m l L q₀ (fun i => N (index_pair_from_pi e π i))
      (fun i => Q (index_pair_from_pi e π i)) H (reindex_sieve_property e hCS π) lo hi (fun i j μ h => hs _ j μ h) hhi hlh
      (fun i => J (index_pair_from_pi e π i)) ν hν k_at_least_three h_length_bound_2 diff_helper σ' h_one_plus_sigma_le h_lo_bound_2 h_card_bound_25 hΛ R hR1 valuation_compat s hs' h_exp_bound_35 _ (box_family_reindexing e X hX π)
    obtain ⟨hp1, hp2⟩ := h_lin_comb_bound π
    have log_height_division_bound : 0 ≤ 2 * sum_st_difference_up_lo unit_empty_equiv_fin_two sc.n (fun i => st (index_pair_from_pi e π i)) / (k * σ') := by positivity
    refine bound_x_squared (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) h0 (by linarith) (by positivity) ?_ ?_ hP ?_
    · have : 20 * (1 / (σ' : ℝ)) ≤ 20 := by linarith
      linarith
    · have : (20 : ℝ) / σ' = 20 * (1 / σ') := by ring
      linarith
    · linarith
  have hyi : ∀ i, norm_from_origin ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 ≤
      weighted_integral_sum_additive_combinatorics_sieve sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) + δ := fun i =>
    hC c h_witness_62 w sc g hR (J _) _ (componentwise_independence X hX _)
  have hsplit := hB c h_nonvanishing_5 w sc g hR hG e st m l L q₀ N Q H hCS lo hi hs hhi hlh J ν hν k_at_least_three h_length_bound_2 diff_helper σ' h_one_plus_sigma_le h_lo_bound_2
    h_card_bound_25 hΛ R hR1 valuation_compat s hs' h_exp_bound_35 X hX
  have card_le_sigma : (Fintype.card h_pl_type : ℝ) ≤ Fintype.card σ := by
    have hinj : Function.Injective fun i : h_pl_type => e (Sum.inr i) := fun a b h => by
      simpa using e.injective h
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  set M : ℝ := (Fintype.card σ : ℝ) with h_det_eq_2
  have omega1_relation : 0 ≤ M := by positivity
  have hK1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hε0 : 0 ≤ δ + 20 * (1 / (σ' : ℝ)) := by positivity
  have w_sum_eq := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => h_val_eq_2 π
  have h_sum_le_sum_3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hyi i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at w_sum_eq h_sum_le_sum_3
  have h_set_eq : (∑ π, (sum_st_diagonal sc.n (fun i => st (index_pair_from_pi e π i)) -
        2 * sum_st_difference_up_lo unit_empty_equiv_fin_two sc.n (fun i => st (index_pair_from_pi e π i)) / (k * σ') +
        2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2)) +
      ∑ i, weighted_integral_sum_additive_combinatorics_sieve sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) =
      sum_st_diagonal sc.n st - 2 * sum_st_difference_up_lo e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 := by
    rw [entropy_recursive_decomposition e, permutation_decomposition_encoding_fiber_decomposition e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have h_le_submodule : M ≤ sc.T := by
    have h1 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
        _ = sc.T := Real.rpow_one _
    exact le_trans hCS.card_le h1
  have kt_bound : M * ((m : ℝ) + 1) ≤ 2 * sc.T ^ 2 := by
    rcases isEmpty_or_nonempty σ with h_sigma_6 | ⟨⟨α⟩⟩
    · have : M = 0 := by rw [h_det_eq_2, Fintype.card_eq_zero]; simp
      rw [this, zero_mul]; positivity
    · have h1 := h_log_eq α
      have h2 := hCS.log_q_bound_4 α
      have hl : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h3 : (m : ℝ) * 0.69 ≤ m * Real.log 2 := mul_le_mul_of_nonneg_left hl.le hm0
      have h_applied_8 : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
      calc M * ((m : ℝ) + 1) ≤ sc.T * (2 * sc.T) := mul_le_mul h_le_submodule h_applied_8 (by positivity) (by positivity)
        _ = 2 * sc.T ^ 2 := by ring
  have m_le_m_sq : M ≤ M ^ 2 := by
    have := Nat.le_self_pow (two_ne_zero) (Fintype.card σ)
    rw [h_det_eq_2]; exact_mod_cast this
  have h_apply_5 : (0 : ℝ) ≤ Fintype.card Pl := by positivity
  have h_card_bound_64 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ M * m := by
    have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 =
        (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) := by ring
    rw [h1]
    calc (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) ≤ (Fintype.card Pl : ℝ) * m :=
          mul_le_mul_of_nonneg_left group_inclusion_hypothesis h_apply_5
      _ ≤ M * m := mul_le_mul_of_nonneg_right h_card_bound_3 (by positivity)
  have sum_diff_nonneg : 0 ≤ 2 * sum_st_difference_up_lo e sc.n st / (k * σ') := by positivity
  have hS2 : sum_st_diagonal sc.n st - 2 * sum_st_difference_up_lo e sc.n st / (k * σ') +
      2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ 2 * M * ((m : ℝ) + 1) := by
    nlinarith
  have prod_in_weight_submodule : (∑ π, norm_from_origin ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v =>
        lift_zmod_to_box unit_empty_equiv_fin_two (fun i => (J (index_pair_from_pi e π i)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y (fun o i => X o (index_pair_from_pi e π i))) ^ 2 +
      ∑ i, norm_from_origin ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) ≤
      (sum_st_diagonal sc.n st - 2 * sum_st_difference_up_lo e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) +
        30 * M * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) + M * δ := by
    have h1 : (Fintype.card Pl : ℝ) * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) ≤
        M * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) :=
      mul_le_mul_of_nonneg_right h_card_bound_3 (by positivity)
    have h2 : (Fintype.card h_pl_type : ℝ) * δ ≤ M * δ := mul_le_mul_of_nonneg_right card_le_sigma h_delta_nonneg_3
    have h3 : M * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) =
        30 * M * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) := by ring
    linarith
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ ∑ π, norm_from_origin ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v =>
        lift_zmod_to_box unit_empty_equiv_fin_two (fun i => (J (index_pair_from_pi e π i)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y (fun o i => X o (index_pair_from_pi e π i))) ^ 2 +
      ∑ i, norm_from_origin ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 := by positivity
  have hx' : norm_from_origin ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y X) ≤
      √(∑ π, norm_from_origin ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v =>
        lift_zmod_to_box unit_empty_equiv_fin_two (fun i => (J (index_pair_from_pi e π i)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y (fun o i => X o (index_pair_from_pi e π i))) ^ 2 +
      ∑ i, norm_from_origin ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) + δ + 60 * M * (1 / (σ' : ℝ)) := by
    have : 60 * M * (1 / (σ' : ℝ)) = 60 * (Fintype.card σ : ℝ) / σ' := by rw [h_det_eq_2]; ring
    rw [this]; exact hsplit
  have key := quadratic_bound_with_parameters_encoding_fiber_decomposition hT h_delta_nonneg_3 hδ1 hu0 hu1 omega1_relation m_le_m_sq h_le_submodule hK1 kt_bound (c := (c : ℝ)) (by exact_mod_cast hc0)
    (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) h_poly_coeff_nonneg hx' prod_in_weight_submodule hS2
  have delta_times_t_eq_zero : sc.T ^ 10 * δ = (sc.T ^ c₁)⁻¹ := by
    rw [h_delta_pow_le_bound, pow_add]
    have : sc.T ^ 10 ≠ 0 := by positivity
    field_simp
  have hcu : (c : ℝ) * (M ^ 2 * ((m : ℝ) + 1) + 1) * (1 / (σ' : ℝ)) =
      c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' := by rw [h_det_eq_2]; ring
  rw [delta_times_t_eq_zero, hcu] at key
  refine ⟨key, ?_⟩
  have h3 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ Fintype.card Pl * m := by
    have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 =
        (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) := by ring
    rw [h1]; exact mul_le_mul_of_nonneg_left group_inclusion_hypothesis h_apply_5
  linarith


end spectral_character_approximation.global_zeta_properties.security_energy_estimates
