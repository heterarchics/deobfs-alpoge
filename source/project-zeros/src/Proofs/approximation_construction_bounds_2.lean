module
public import Proofs.main_construction_data
public import Proofs.weighted_sum_sieve_data
public import Proofs.scaled_vector_evasion_construction
public import Proofs.repr_coefficient_house_bound
public import Proofs.scaled_coefficient_approximation
public import Proofs.approximation_error_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.approximation_construction_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {reindexed_Q : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (reindexed_Q γ)]

namespace field_parameter_bounds_3

theorem exp_neg_keta_le_three_pow {c c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) : (62 + (c' + 7)) * 90 ≤ c := by
  have h1 : 62 + (c' + 7) ≤ c' + 100 := by
    rw [Nat.add_comm 62 (c' + 7), Nat.add_assoc]; exact Nat.add_le_add_left (by norm_num) c'
  have h2 : (62 + (c' + 7)) * 90 ≤ (c' + 100) * 2000 := Nat.mul_le_mul h1 (by norm_num)
  exact h2.trans (by rw [Nat.mul_comm]; exact hc)

theorem field_power_bound {T β R₀ ceil_t_pow : ℝ} {c c' : ℕ} (hT : 100 ≤ T) (one_le_exp_beta : 1 ≤ β) (h_ceil_bound : ceil_t_pow + 2 ≤ T ^ 62)
    (transition_matrix_existence : 0 ≤ ceil_t_pow) (r_nonneg : 0 ≤ R₀) (h_r0_upper_bound : R₀ ≤ 3 * β * T ^ 6) (hc : 2000 * (c' + 100) ≤ c) :
    ((ceil_t_pow + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 90 ≤ (β * T) ^ c := by
  have exp_nilpotent_intertiner : (62 + (c' + 7)) * 90 ≤ c := exp_neg_keta_le_three_pow hc
  have reduction_coordinate_height_dichotomy : 6 ≤ c' + 6 := Nat.le_add_left 6 c'
  have a6_ne_zero : c' ≤ c' + 6 := Nat.le_add_right c' 6
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have h_product_ge_one : 1 ≤ β * T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have mul_support_subset : T ≤ β * T := le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
  have h_entropy_subadd_2 : β ^ 6 * T ^ 6 = (β * T) ^ 6 := by ring
  have h_beta_le_pow_six : β ≤ β ^ 6 := le_self_pow₀ one_le_exp_beta (by norm_num)
  have h_beta_pow_le : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ one_le_exp_beta (by norm_num)
  have valuation_power_ratio_2 : 0 < T ^ 6 := by positivity
  have hA : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    rw [← h_entropy_subadd_2]
    have : (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h_beta_pow_le valuation_power_ratio_2.le
  have hR : R₀ ≤ 3 * (β * T) ^ 6 := by
    have : 3 * β * T ^ 6 ≤ 3 * (β * T) ^ 6 := by
      rw [← h_entropy_subadd_2, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_beta_le_pow_six valuation_power_ratio_2.le) (by norm_num)
    exact h_r0_upper_bound.trans this
  have h_valuation_one : (1 : ℝ) ≤ (β * T) ^ 6 := one_le_pow₀ h_product_ge_one
  have beta_pow_bound : β * T ≤ (β * T) ^ 6 := le_self_pow₀ h_product_ge_one (by norm_num)
  have w_nonneg_product : (β * T) ^ 6 ≤ (β * T) ^ (c' + 6) := pow_le_pow_right₀ h_product_ge_one reduction_coordinate_height_dichotomy
  have hpc : (β * T) ^ c' ≤ (β * T) ^ (c' + 6) := pow_le_pow_right₀ h_product_ge_one a6_ne_zero
  have h_nonneg_6 : (β * T) ^ (c' + 7) = (β * T) ^ (c' + 6) * (β * T) := pow_succ _ _
  have hS : ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 ≤ (β * T) ^ (c' + 7) := by
    have z_sub_x_ne_zero : 8 * (β * T) ^ (c' + 6) ≤ (β * T) ^ (c' + 6) * (β * T) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [h_nonneg_6]; linarith
  have hS0 : 0 ≤ ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 := by positivity
  have h_ceil_t_pow_bound_2 : ceil_t_pow + 2 ≤ (β * T) ^ 62 := h_ceil_bound.trans (pow_le_pow_left₀ valuation_subring_integral.le mul_support_subset 62)
  have H_product_rule : (ceil_t_pow + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) ≤
      (β * T) ^ (62 + (c' + 7)) := by
    rw [pow_add]; exact mul_le_mul h_ceil_t_pow_bound_2 hS hS0 (by positivity)
  calc _ ≤ ((β * T) ^ (62 + (c' + 7))) ^ 90 := pow_le_pow_left₀ (by positivity) H_product_rule 90
    _ = (β * T) ^ ((62 + (c' + 7)) * 90) := (pow_mul _ _ _).symm
    _ ≤ (β * T) ^ c := pow_le_pow_right₀ h_product_ge_one exp_nilpotent_intertiner

theorem le_inv_T_pow4 {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (he0 : 0 < e) (h_ramification_tower : e ≤ 1 / T) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) (hc : 900 ≤ c) : τ / 4 ≤ (T ^ 900)⁻¹ := by
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have h_one_in_sup : 1 / T ≤ 1 := by rw [div_le_one valuation_subring_integral]; exact analytic_approx
  have e_over_t_le_one : e / T ≤ 1 := (div_le_self he0.le analytic_approx).trans (h_ramification_tower.trans h_one_in_sup)
  have h1 : (e / T) ^ 4 ≤ e / T := pow_le_of_le_one (by positivity) e_over_t_le_one (by norm_num)
  have h2 : e / T ≤ e := div_le_self he0.le analytic_approx
  have h3 : (T ^ c)⁻¹ ≤ (T ^ 900)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hc)
  linarith

theorem field_linear_over_power_bound {T x : ℝ} (hT : 100 ≤ T) (hx : x ≤ T) : 8 * x * (T ^ 900)⁻¹ ≤ 1 / 2 := by
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have linear_le_pow : 16 * T ≤ T ^ 900 :=
    calc 16 * T ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) valuation_subring_integral.le
      _ = T ^ 2 := (_root_.sq T).symm
      _ ≤ T ^ 900 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have hp0 : 0 < T ^ 900 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem field_shift_bound {T ceil_t_pow : ℝ} (hT : 100 ≤ T) (h_ceil_t_pow_bound : ceil_t_pow ≤ T ^ 61) : ceil_t_pow + 2 ≤ T ^ 62 := by
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h1 : 100 * T ^ 61 ≤ T ^ 62 := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
  have h2 : (1 : ℝ) ≤ T ^ 61 := one_le_pow₀ (by linarith)
  linarith

theorem ratio_bound_eight {T ceil_t_pow : ℝ} (hT : 100 ≤ T) (h_ceil_bound : ceil_t_pow + 2 ≤ T ^ 62) : (ceil_t_pow + 2) * (T ^ 190)⁻¹ ≤ 1 / 2 := by
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have hp0 : 0 < T ^ 190 := by positivity
  have log_109_le_log_128 : 100 ≤ T ^ 128 := hT.trans (le_self_pow₀ analytic_approx (by norm_num))
  have hsplit : T ^ 190 = T ^ 62 * T ^ 128 := by rw [← pow_add]
  have h_lambda_shrink : 2 * T ^ 62 ≤ T ^ 190 := by
    rw [hsplit]
    calc 2 * T ^ 62 ≤ T ^ 128 * T ^ 62 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 62 * T ^ 128 := mul_comm _ _
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem log_bound_by_T_sq {T x : ℝ} (hT : 100 ≤ T) (hx : 1 + |x| ≤ T ^ 62) : Real.log (1 + |x|) ≤ T ^ 2 := by
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have hpos : 0 < 1 + |x| := by positivity
  calc Real.log (1 + |x|) ≤ Real.log (T ^ 62) := Real.log_le_log hpos hx
    _ = 62 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 62 * T := by have := Real.log_le_sub_one_of_pos valuation_subring_integral; linarith
    _ ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) valuation_subring_integral.le
    _ = T ^ 2 := (_root_.sq T).symm

end field_parameter_bounds_3

open Classical in
theorem main_construction_existence_approximation_construction_bounds {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (sieve_card_bound : w.full_approximation_property_field_sieve_construction c sc g)
    (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (cN : Fin k → ℤ)
    (hinj : Function.Injective cN) (hrange : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k)
    (hg : ∀ v, D.g v = toF (upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, D.R v = theta_automorphic_forms.R₀) (hfin : ∀ v, w.finite_step_range_condition (D.z v))
    (hD : ∀ v, w.rat_integral_def (D.z v) ≤ (g.β * sc.T) ^ c')
    (almost_every : ∀ v, sc.ω.weight_exception_sum_bound (sc.T ^ 190)⁻¹ fun P =>
      ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sc.n), w.evasion_condition_field_sieve_construction_2 P sc.n (sc.τ / 4) E theta_automorphic_forms.V →
        dist (w.residual_map P (D.z v)) (w.omega_is_good.cone_module_from_family P sc.n theta_automorphic_forms.b
          (update_add_multiple_additive_combinatorics_sieve E (none, theta_automorphic_forms.τ) (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹) :
    sieve_data_structure_field_galois_approximation w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) ((g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + theta_automorphic_forms.R₀) ((g.β * sc.T) ^ c') theta_automorphic_forms.j theta_automorphic_forms.τ theta_automorphic_forms.b k theta_automorphic_forms.V cN D ∧
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨⟨he, -⟩, -, k_eta_bound_2, h_bound_122, term_rcuemq, h_beta_lattice, -, -, -⟩ := sieve_card_bound.1
  have hω : w.tendsto_to_zero_transverse_tendsto sc.ω := sieve_card_bound.2.2.1.omega_is_valid
  have h_support_bound_8 : w.supported_by_K_only ^ 10 ≤ sc.T := sieve_card_bound.2.2.2
  have norm_inv_two_complex_le_one : 2 ≤ c := by omega
  have h_c_ge_sixty_two : 62 ≤ c := by omega
  have h_sum_bound_25 : 200 ≤ c := by omega
  have h_c_ge_900 : 900 ≤ c := by omega
  have hc1 : 1 < c := by omega
  have beta_ne_zero : 0 < g.β := g.beta_pos_x
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans h_bound_122
  have h_product_ge_one : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have h_sup_nonneg : 0 < theta_automorphic_forms.scaled_power_matrix := lt_of_lt_of_le beta_ne_zero theta_automorphic_forms.beta_le_complexity
  have t_pow_le_k : sc.T ^ 60 ≤ k := hk ▸ Nat.le_ceil _
  have h_ceil_t_pow_bound : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ analytic_approx
    rw [hk]; linarith only [h1, h2, h3]
  have k_at_least_three : 3 ≤ k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ analytic_approx (by norm_num)
    have : (3 : ℝ) ≤ k := by linarith only [h1, t_pow_le_k, hT]
    exact_mod_cast this
  have transition_matrix_existence : 0 < k := by omega
  have h_ceil_bound : (k : ℝ) + 2 ≤ sc.T ^ 62 := field_parameter_bounds_3.field_shift_bound hT h_ceil_t_pow_bound
  have t_pow_le_g_beta : sc.T ^ 62 ≤ (g.β * sc.T) ^ c :=
    (pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta) 62).trans (pow_le_pow_right₀ h_product_ge_one h_c_ge_sixty_two)
  have hhi : 2 * g.β * sc.T ≤ g.β * sc.T ^ 2 := by
    have : 2 * sc.T ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) valuation_subring_integral.le
    have h := mul_le_mul_of_nonneg_left this beta_ne_zero.le
    rw [_root_.sq]; linarith
  obtain ⟨-, -, -, -, -, h_r0_upper_bound, transfer_prop_a, -, -⟩ := additive_combinatorics_sieve.polynomial_exponential_bounds.auxiliary_inequalities_collection (c := c) (k := k) (hi := 2 * g.β * sc.T)
    h_sum_bound_25 hT h_bound_122 h_sup_nonneg.le theta_automorphic_forms.masking_complexity_bound sc.chain_edge_lengths_positive he hhi t_pow_le_k
  have h_exp_lt_lo : g.β * Real.exp (g.K * g.η) < sc.lo := by
    have h1 : 1 < g.β * sc.T := one_lt_mul_of_le_of_lt one_le_exp_beta (by linarith)
    calc g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left k_eta_bound_2 beta_ne_zero.le
      _ < (g.β * sc.T) ^ c := lt_self_pow₀ h1 hc1
      _ ≤ sc.lo := term_rcuemq
  have eval2_homogeneous_scaling_compatible_embedding_lifting := additive_combinatorics_sieve.scaled_coefficient_properties theta_automorphic_forms.iterative_join theta_automorphic_forms.consistent_weighting_4 theta_automorphic_forms.le_one (h_lo_nonneg := sc.lo) h_sup_nonneg.le one_le_exp_beta h_exp_lt_lo
  have tensor_eval_eq_one := additive_combinatorics_sieve.scaled_coefficient_properties theta_automorphic_forms.iterative_join theta_automorphic_forms.consistent_weighting_4 theta_automorphic_forms.le_one (h_lo_nonneg := g.β * sc.T + 1) (scaled_power_matrix := 1) zero_le_one one_le_exp_beta
    (by have := mul_le_mul_of_nonneg_left k_eta_bound_2 beta_ne_zero.le; linarith)
  have h_support_card_bound : ∀ α m μ, theta_automorphic_forms.a α m μ ≠ 0 → μ < g.β * sc.T + 1 := by
    intro α m μ kernel_nonzero_2
    refine (tensor_eval_eq_one.2.2 α m μ ?_).2
    show (1 : ℝ).toNNReal * theta_automorphic_forms.a α m μ ≠ 0
    simpa using kernel_nonzero_2
  have coeff_nonzero : ∀ m μ, (theta_automorphic_forms.a (none, theta_automorphic_forms.τ) m μ : ℝ) - theta_automorphic_forms.a (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) m μ ≠ 0 →
      (0 ≤ μ ∧ μ ≤ 2 * g.β * sc.T) ∧
        g.β / sc.T ^ 2 ≤ theta_automorphic_forms.scaled_power_matrix * ((theta_automorphic_forms.a (none, theta_automorphic_forms.τ) m μ : ℝ) - theta_automorphic_forms.a (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) m μ) ∧
        theta_automorphic_forms.scaled_power_matrix * ((theta_automorphic_forms.a (none, theta_automorphic_forms.τ) m μ : ℝ) - theta_automorphic_forms.a (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) m μ) ≤ μ := by
    intro m μ kernel_nonzero_2
    obtain ⟨h1, h2⟩ := theta_automorphic_forms.distance_p1X_2L m μ kernel_nonzero_2
    have hμ : μ < g.β * sc.T + 1 := by
      by_cases ha : theta_automorphic_forms.a (none, theta_automorphic_forms.τ) m μ = 0
      · have hb : theta_automorphic_forms.a (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) m μ ≠ 0 := by
          intro hb; apply kernel_nonzero_2; rw [ha, hb]; simp
        exact h_support_card_bound _ m μ hb
      · exact h_support_card_bound _ m μ ha
    have : 0 < g.β / sc.T ^ 2 := by positivity
    exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  have hsg := additive_combinatorics_sieve.scaled_difference_bounds (n := sc.n) (i := ((none : Option (σ₀ ⊕ σ₁)), theta_automorphic_forms.τ))
    (j := (some (Sum.inr theta_automorphic_forms.j), theta_automorphic_forms.τ)) (homogeneous_approximation := g.β * sc.T ^ 2) (lo := 0) (hi := 2 * g.β * sc.T) h_sup_nonneg hhi
    transition_matrix_existence transfer_prop_a theta_automorphic_forms.int coeff_nonzero
  have finrank_eq_card_x : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    have hd : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by
      exact_mod_cast (Module.finrank_eq_card_basis w.b).symm
    have hg' : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [Fintype.card_eq_nat_card]; exact IsGalois.card_aut_eq_finrank ℚ L
    rw [Fintype.card_prod, Nat.cast_mul, hg', ← hd, mul_comm]
    exact theta_automorphic_forms.card
  have homogeneous_approx_bound : (100 : ℝ) ≤ g.β * sc.T ^ 2 := by
    have h1 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
    have h2 : sc.T ^ 2 ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_left (by positivity) one_le_exp_beta
    linarith
  have injective_mod_p : sc.ω.weight_exception_sum_bound (sc.T ^ 190)⁻¹ fun P => Function.Injective fun v => (cN v : ZMod P) := by
    refine prime_weight_structure.weight_exception_sum_bound.mono _ (prime_weight_structure.zero_of_all _ fun P hP => ?_) (by positivity) fun _ _ h => h
    intro v v' h_mul_self_sqrt
    have h_lo_le_p : sc.lo ≤ (P : ℝ) := (sc.scaled_component_has P hP).1
    have build_W_prime_M_F_from_E : (k : ℝ) + 2 < ((P : ℕ) : ℝ) := by
      have h1 : sc.T ^ 62 < (g.β * sc.T) ^ c + 1 := by linarith
      have : (k : ℝ) + 2 < sc.lo + 1 := by linarith
      have h_lambda_shrink : (k : ℝ) + 2 < sc.T ^ 62 + 1 := by linarith
      have hlo : sc.T ^ 62 ≤ sc.lo := t_pow_le_g_beta.trans term_rcuemq
      have h_k2_le_lo : (k : ℝ) + 2 ≤ sc.lo := h_ceil_bound.trans hlo
      have pow_bound_q : (k : ℝ) + 2 < (k : ℝ) + 3 := by linarith
      have two_k_le_38kq : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
        have h1 : 100 * sc.T ^ 61 ≤ sc.T ^ 62 := by
          rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
        have h2 : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ analytic_approx
        linarith
      linarith
    have k_plus_two_lt_p : (k : ℤ) + 2 < ((P : ℕ) : ℤ) := by exact_mod_cast build_W_prime_M_F_from_E
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h_mul_self_sqrt
    have h0 : cN v' - cN v = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hd ?_
      obtain ⟨a1, a2⟩ := hrange v
      obtain ⟨choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound⟩ := hrange v'
      rw [abs_lt]; constructor <;> omega
    exact hinj (by omega)
  have nonvanishing_log_representation : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ sc.T ^ 2 := by
    intro v
    obtain ⟨h1, h2⟩ := hrange v
    have h_coeff_eq_5 : -((k : ℝ) + 2) ≤ (cN v : ℝ) := by exact_mod_cast h1
    have h2' : (cN v : ℝ) ≤ -1 := by exact_mod_cast h2
    have habs : |(cN v : ℝ)| ≤ k + 2 := by rw [abs_le]; constructor <;> linarith
    have two_k_le_38kq : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
      have h1 : 100 * sc.T ^ 61 ≤ sc.T ^ 62 := by
        rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
      have h2 : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ analytic_approx
      linarith
    exact field_parameter_bounds_3.log_bound_by_T_sq hT (by linarith)
  have supported_by_k_3 : w.supported_by_K_only ≤ sc.T := by
    by_cases h : 1 ≤ w.supported_by_K_only
    · exact (le_self_pow₀ h (by norm_num)).trans h_support_bound_8
    · push Not at h; linarith
  have hn : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    calc sc.n * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.scaled_component_has P hP).2) (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.log_bound_34
  have hV : ∀ α, Loc (theta_automorphic_forms.V α) := by
    intro α
    cases α with
    | none => exact w.loc_preserved_under_map_field_sieve_construction 1 (X := theta_automorphic_forms.X) (theta_automorphic_forms.unit_interval_measure.1.comp Prod.fst)
    | some γ => exact w.loc_preserved_under_map_field_sieve_construction 1 (theta_automorphic_forms.proper_action_2 γ).1
  have heq : ∀ τ', τ' ≠ theta_automorphic_forms.τ → theta_automorphic_forms.b (none, τ') = theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), τ') := by
    intro τ' h
    show (fun m μ => theta_automorphic_forms.scaled_power_matrix.toNNReal * theta_automorphic_forms.a (none, τ') m μ) =
      fun m μ => theta_automorphic_forms.scaled_power_matrix.toNNReal * theta_automorphic_forms.a (some (.inr theta_automorphic_forms.j), τ') m μ
    rw [theta_automorphic_forms.eq τ' h]
  have mul_inv_cancel_2 : ∀ v, (D.R v : ℝ) ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + theta_automorphic_forms.R₀ := by
    intro v
    rw [hR v]; have : 0 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 := by positivity
    linarith
  have he₁ : g.β * (sc.T ^ 190)⁻¹ ≤ g.β * sc.T ^ 2 :=
    mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)).trans (one_le_pow₀ analytic_approx)) beta_ne_zero.le
  have approx_bound_2 : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + theta_automorphic_forms.R₀ := by
    have := Nat.cast_nonneg (α := ℝ) theta_automorphic_forms.R₀; linarith
  have hτ : 0 ≤ sc.τ / 4 := by have := sc.tau_positive_2; linarith
  have tau_le_bound := field_parameter_bounds_3.le_inv_T_pow4 hT sc.chain_edge_lengths_positive sc.linear_log_cubic_bound he sc.tau_le_bound_2 h_c_ge_900
  exact ⟨{
    hT := hT
    hn := hn
    hcard := theta_automorphic_forms.card
    hb := eval2_homogeneous_scaling_compatible_embedding_lifting.1
    homogeneous_approx_bound := homogeneous_approx_bound
    b_le_approximation := fun i m μ => (eval2_homogeneous_scaling_compatible_embedding_lifting.2.1 i m μ).trans theta_automorphic_forms.masking_complexity_bound
    he₁ := he₁
    approx_bound_2 := approx_bound_2
    hsupp := eval2_homogeneous_scaling_compatible_embedding_lifting.2.2
    prime_lower_bound := fun P hP => (sc.scaled_component_has P hP).1
    hint := hsg.1
    hk := k_at_least_three
    sieve_nonzero_cond := hsg.2.2
    heq := heq
    hV := hV
    hω := hω
    supported_by_k_3 := supported_by_k_3
    evasion_condition := main_construction_data_additive_combinatorics_sieve.main_construction_exists_field_sieve_construction norm_inv_two_complex_le_one sieve_card_bound hω theta_automorphic_forms
    hτ := hτ
    tau_le_bound := tau_le_bound
    h_bound_11 := field_parameter_bounds_3.field_linear_over_power_bound hT finrank_eq_card_x
    hc := hinj
    hneg := hrange
    nonvanishing_log_representation := nonvanishing_log_representation
    injective_mod_p := injective_mod_p
    hg := hg
    hR := mul_inv_cancel_2
    hfin := hfin
    hD := hD
    almost_every := almost_every
    hε := field_parameter_bounds_3.ratio_bound_eight hT h_ceil_bound
    hΛ := (field_parameter_bounds_3.field_power_bound hT one_le_exp_beta h_ceil_bound (Nat.cast_nonneg k) (Nat.cast_nonneg theta_automorphic_forms.R₀) h_r0_upper_bound hc).trans h_beta_lattice }, finrank_eq_card_x⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.approximation_construction_bounds
