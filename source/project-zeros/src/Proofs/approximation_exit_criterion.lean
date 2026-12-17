module

public import Proofs.sieve_weight_construction
public import Proofs.p_adic_cone_construction
public import Proofs.rational_point_approximation
public import Proofs.projection_contraction_props
public import Proofs.rational_approximation_sum_2
public import Proofs.exceptional_set_cone
public import Proofs.cone_module_rational_approx
public import Proofs.galois_valuation_combining
public import Proofs.weighted_prime_exception_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem uniform_distribution_property.exit {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {S G : ℝ} (hreg : w.ultrafilter_growth_data sc.ω S G) (hc : w.supported_by_K_only ≤ sc.T)
    (hST : S ≤ sc.T) (w_height_gap : sc.e ≤ S⁻¹ ^ 14) (h_tau_le_galois : sc.τ ≤ delta_i S) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.parameter_size_constraints_complexity_degree_bounds sc.ω S sc.n q) {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.valuation_lifting sc (q α) (a α))
    {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_c0_le_one_2 : c₀ ≤ 1) (h_inv_c_le_s : (c₀ : ℝ)⁻¹ ≤ S)
    (h_sigma_in_s : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {s : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : bounded_coefficient_condition_additive_combinatorics_sieve sc.ω S sc.n s) {B e ρ : ℝ} (hB : B ≤ G) (he : 0 ≤ e) (hρ : 0 ≤ ρ)
    (hd : ∀ P ∈ sc.ω.S, ∑ i : σ × (L ≃ₐ[ℚ] L), additive_combinatorics_sieve.Cone.defect_log (P : ℕ) sc.n (s P i) (a i.1 i.2) ≤ ρ ^ 2)
    (h : uniform_distribution_property w sc.ω S sc.n (fun P i => c₀ • s P i) q B e) :
    ∀ X : ∀ α, product_finite_type → vec_mod_q w.D (q α), uniform_random_variable (fun o α => X α o) →
      w.approximation_sequence (w.product_over_indexed_galois_families J X) (S ^ 3 / c₀) (B / c₀) (3 * e / c₀ + ρ + 1) := by
  classical
  intro X hX
  have h_height_bound_6 : (100 : ℝ) ≤ S := hreg.1.1
  have h_s_upper_bound : S ^ 50 ≤ G := hreg.1.2.1
  have h_pow_le_17 : G ^ 1000 ≤ sc.ω.Λ := hreg.1.2.2.2
  have hIn : w.tendsto_to_zero_transverse_tendsto sc.ω := hreg.2.1
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_le_pow_3 : S ≤ S ^ 50 := le_self_pow₀ hS1 (by norm_num)
  have wronskian_valuation_bounds_2 : 1 ≤ G := by linarith
  have h_iso : G ≤ G ^ 2 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_inv_submult : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h_height_bound_6
  have h_inv_nonneg_6 : 0 ≤ S⁻¹ := inv_nonneg.2 hS0.le
  have c_positive : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have g_nonzero_tau : 0 < sc.τ := sc.tau_positive_2
  have galois_action_bound : delta_i S ≤ 1 := by
    show S⁻¹ ^ 20 ≤ 1
    exact pow_le_one₀ h_inv_nonneg_6 (by linarith)
  have hτ1 : sc.τ ≤ 1 := h_tau_le_galois.trans galois_action_bound
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfm, hfy⟩ := h X (by convert hX)
  have hy' : w.IsRat (c₀⁻¹ • y) (S ^ 3 / c₀) (B / c₀) := by
    have h1 := hy.smul c₀⁻¹
    rw [NNReal.coe_inv] at h1
    rwa [div_eq_inv_mul, div_eq_inv_mul]
  obtain ⟨x', hx', h_degree_bound_14, h_eval_eq_zero⟩ := rational_approximation.rational_point_approximation_existence hreg hc hST w_height_gap h_tau_le_galois J h_sigma_in_s X hX
  set index_type_sum_product : ℝ := max (sc.G ^ 2 * S ^ 20) (G ^ 2) with h_exists_bound_2
  have h_g_sq_le_mul : G ^ 2 ≤ index_type_sum_product := le_max_right _ _
  have lam_ge_hundred : (100 : ℝ) ≤ index_type_sum_product := by linarith
  have h_g_le_g_sq_s : sc.G ≤ sc.G ^ 2 * S ^ 20 := by
    have h1 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have h2 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ (by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]) (by norm_num)
    nlinarith [sc.sc_T_lower_bound, sc.t_upper_bound]
  have h_supported_bound : w.supported_by_K_only ≤ index_type_sum_product := by
    have := le_max_left (sc.G ^ 2 * S ^ 20) (G ^ 2)
    linarith [sc.t_upper_bound]
  have h_inverse_bound_2 : 1 / index_type_sum_product ≤ S⁻¹ ^ 6 := by
    have reduction_coordinate_height_dichotomy : S ^ 6 ≤ index_type_sum_product := by
      have : S ^ 6 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
      linarith
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) reduction_coordinate_height_dichotomy
  have h_delta_bound_5 : S⁻¹ ^ 6 ≤ S⁻¹ := pow_le_of_le_one h_inv_nonneg_6 (by linarith) (by norm_num)
  have h_delta_nonneg_3 : 0 ≤ S⁻¹ ^ 6 := by positivity
  have r_eq_aeval_ratio : S ^ 3 / c₀ ≤ index_type_sum_product := by
    have h1 : S ^ 3 / c₀ ≤ S ^ 4 := by
      rw [div_eq_mul_inv]
      calc S ^ 3 * (c₀ : ℝ)⁻¹ ≤ S ^ 3 * S := mul_le_mul_of_nonneg_left h_inv_c_le_s (by positivity)
        _ = S ^ 4 := by ring
    have h2 : S ^ 4 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have eval_ne_zero_2 : B / c₀ ≤ index_type_sum_product := by
    rcases le_total 0 B with hB0 | hB0
    · have h1 : B / c₀ ≤ G * S := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hB h_inv_c_le_s (by positivity) (by linarith)
      have h2 : G * S ≤ G ^ 2 := by nlinarith
      linarith
    · have : B / c₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hB0 c_positive.le
      linarith
  have h_config_exists : sc.G ^ 2 * S ^ 20 ≤ index_type_sum_product := le_max_left _ _
  have hΛ : index_type_sum_product ^ 10 ≤ sc.ω.Λ := by
    have rank_exp_bound : (G ^ 2) ^ 10 ≤ sc.ω.Λ := by
      rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)) h_pow_le_17
    have hinv : S ^ 14 ≤ 1 / sc.e := by
      rw [le_div_iff₀ he0]
      calc S ^ 14 * sc.e ≤ S ^ 14 * S⁻¹ ^ 14 := mul_le_mul_of_nonneg_left w_height_gap (by positivity)
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hS0.ne', one_pow]
    have one_le_lambda : (sc.G ^ 2 * S ^ 20) ^ 10 ≤ sc.ω.Λ := by
      refine le_trans ?_ sc.scale_bound
      have h_min_spec : 0 ≤ sc.G := by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]
      rw [div_eq_mul_one_div, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      refine mul_le_mul (le_of_eq (by norm_num)) ?_ (by positivity) (by positivity)
      calc S ^ (20 * 10) ≤ S ^ 280 := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 14) ^ 20 := by rw [← pow_mul]
        _ ≤ (1 / sc.e) ^ 20 := pow_le_pow_left₀ (by positivity) hinv 20
    rcases max_choice (sc.G ^ 2 * S ^ 20) (G ^ 2) with hm | hm <;> rw [h_exists_bound_2, hm] <;> assumption
  obtain ⟨v, -, -, hMb⟩ := rational_approximation_sum_existence w sc.ω hIn lam_ge_hundred h_supported_bound h_inverse_bound_2 (by linarith) r_eq_aeval_ratio h_config_exists eval_ne_zero_2 h_config_exists hΛ hy' hx'
  have hK : 0 < 3 * e + c₀ / 8 := by linarith
  have hMf := prime_weight_structure.weighted_bound_scaling sc.ω rational_in_zmultiples_implies_zero (K := 3 * e + c₀ / 8) hK hfm
  have h_div_le_3 : e / (3 * e + c₀ / 8) ≤ 1 / 3 := by rw [div_le_iff₀ hK]; linarith
  obtain ⟨P, hP, ⟨hfP, h_poly_eval⟩, hxP⟩ :=
    prime_weight_structure.weight_exception_sum_bound.exists sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω hMf hMb) h_eval_eq_zero) (by linarith)
  have hSp : P ∈ w.multiplicative_submultiplicative := hIn (Finset.mem_coe.mpr hP)
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have log_height_nonneg : (0 : ℝ) ≤ sc.Y := le_trans (by positivity) h_diag
  set Q : ℕ := (P : ℕ) ^ sc.n * ⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ with hQ
  have h_gen_diff_eq_one : 0 < (Fintype.card w.D : ℝ) / sc.τ := div_pos (by linarith) g_nonzero_tau
  have hPQ : (P : ℕ) ^ sc.n ≤ Q := by
    rw [hQ]; exact Nat.le_mul_of_pos_right _ (Nat.ceil_pos.2 h_gen_diff_eq_one)
  have coeff_eq_one : ∀ α, Q ≤ q α := fun α => by
    have h1 := (J α 1).hat
    have hceil : (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) ≤ (Fintype.card w.D : ℝ) / sc.τ + 1 :=
      (Nat.ceil_lt_add_one h_gen_diff_eq_one.le).le
    have h_find_spec : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
    have h_sub_ne_zero : 1 ≤ 9 * (Fintype.card w.D : ℝ) / sc.τ := by rw [le_div_iff₀ g_nonzero_tau]; linarith
    have eval_sum_result : (Fintype.card w.D : ℝ) / sc.τ + 1 ≤ 10 * (Fintype.card w.D : ℝ) / sc.τ := by
      have : 10 * (Fintype.card w.D : ℝ) / sc.τ = (Fintype.card w.D : ℝ) / sc.τ + 9 * (Fintype.card w.D : ℝ) / sc.τ := by
        ring
      linarith
    have hd_one_one : sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ) / sc.τ) ≤ q α := by
      rw [← mul_div_assoc, div_le_iff₀ g_nonzero_tau]
      have : sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ)) = 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by ring
      linarith
    have key : ((P : ℕ) : ℝ) ^ sc.n * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) ≤ q α :=
      calc ((P : ℕ) : ℝ) ^ sc.n * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ)
          ≤ sc.Y ^ sc.n * ((Fintype.card w.D : ℝ) / sc.τ + 1) :=
            mul_le_mul h_find_spec hceil (by positivity) (pow_nonneg log_height_nonneg _)
        _ ≤ sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ) / sc.τ) :=
            mul_le_mul_of_nonneg_left eval_sum_result (pow_nonneg log_height_nonneg _)
        _ ≤ q α := hd_one_one
    rw [hQ]
    exact_mod_cast key
  obtain ⟨E, h_etale_field⟩ := w.existence_of_modular_bound hSp sc.n Q hPQ coeff_eq_one X hX
  have h_sum_bound_3 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (Q : ℝ) ≤ sc.τ := by
    rw [hQ]
    push_cast
    have commuting_prod_ne_zero : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.prop.pos) _
    have hc : (Fintype.card w.D : ℝ) / sc.τ ≤ (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := Nat.le_ceil _
    have hc0 : (0 : ℝ) < (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := lt_of_lt_of_le h_gen_diff_eq_one hc
    rw [div_le_iff₀ (by positivity)]
    have hdc : (Fintype.card w.D : ℝ) ≤ sc.τ * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := by
      rw [div_le_iff₀ g_nonzero_tau] at hc; linarith
    nlinarith
  have root_field_bound : w.evasion_condition_field_sieve_construction_2 P sc.n sc.τ E (fun α => w.twisted_module_map 1 (X α)) :=
    ⟨h_etale_field.1, fun α τ' => (h_etale_field.2 α τ').trans h_sum_bound_3⟩
  have morphism_point : w.valid_modular_assignment P sc.n (delta_i S) E (scaled_pair_of_spectral_projections w X) := ⟨by convert h_etale_field.1, fun i => (root_field_bound.2 i.1 i.2).trans h_tau_le_galois⟩
  have h1 : dist (w.residual_map P y) (w.omega_is_good.cone_module_from_family P sc.n (fun i => c₀ • s P i) E) ≤ f P := hfy P hP E (by convert morphism_point)
  have aeval_homogeneous_scaling_span_integrality_transcendence : w.omega_is_good.cone_module_from_family P sc.n (fun i => c₀ • s P i) E = c₀ • w.omega_is_good.cone_module_from_family P sc.n (s P) E :=
    additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.smul_rational_approximation_construction w.omega_is_good P h7 (hs.1 P hP).1 c₀ (by convert h_etale_field.1)
  have h5 : dist (w.residual_map P (c₀⁻¹ • y)) (w.omega_is_good.cone_module_from_family P sc.n (s P) E) ≤ (3 * e + c₀ / 8) / c₀ := by
    have e1 : w.omega_is_good.cone_module_from_family P sc.n (s P) E = c₀⁻¹ • (c₀ • w.omega_is_good.cone_module_from_family P sc.n (s P) E) :=
      (inv_smul_smul₀ hc₀.ne' _).symm
    have e2 : @dist ((w.A.res P).M.F) _ (w.residual_map P (c₀⁻¹ • y)) (w.omega_is_good.cone_module_from_family P sc.n (s P) E) =
        ((c₀⁻¹ : ℝ≥0) : ℝ) * dist (w.residual_map P y) (w.omega_is_good.cone_module_from_family P sc.n (fun i => c₀ • s P i) E) := by
      rw [w.operator_homogeneity, e1, ← aeval_homogeneous_scaling_span_integrality_transcendence]
      exact normed_smul_metric_space.dist_smul_nnreal _ _ _
    rw [e2]
    calc ((c₀⁻¹ : ℝ≥0) : ℝ) * dist (w.residual_map P y) (w.omega_is_good.cone_module_from_family P sc.n (fun i => c₀ • s P i) E)
        ≤ ((c₀⁻¹ : ℝ≥0) : ℝ) * (3 * e + c₀ / 8) :=
          mul_le_mul_of_nonneg_left (h1.trans hfP) (by positivity)
      _ = (3 * e + c₀ / 8) / c₀ := by rw [NNReal.coe_inv]; ring
  have h2 : dist (w.omega_is_good.cone_module_from_family P sc.n (s P) E) (w.omega_is_good.cone_module_from_family P sc.n (fun i => a i.1 i.2) E) ≤ ρ := by
    have hsq := w.dist_squared_cone_sum h7 (hs.1 P hP).1 (fun i => (J i.1 i.2).iterative_join) (by convert h_etale_field.1)
    exact (pow_le_pow_iff_left₀ dist_nonneg hρ two_ne_zero).1 (by rw [hsq]; exact hd P hP)
  have h3 : @dist ((w.A.res P).M.F) _ (w.omega_is_good.cone_module_from_family P sc.n (fun i => a i.1 i.2) E) (w.residual_map P (w.product_over_indexed_galois_families J X)) ≤
      S⁻¹ :=
    (dist_comm _ _).le.trans (hxP E root_field_bound)
  have h4 : dist (w.residual_map P (w.product_over_indexed_galois_families J X)) (w.residual_map P x') ≤ S⁻¹ :=
    (w.projection_is_contraction_field_sieve_construction_3 P _ _).trans (by rw [dist_comm]; exact h_degree_bound_14)
  have h_rank_bound : @dist ((w.A.res P).M.F) _ (w.residual_map P (c₀⁻¹ • y)) (w.omega_is_good.cone_module_from_family P sc.n (s P) E) ≤
      (3 * e + c₀ / 8) / c₀ := h5
  have h2' : @dist ((w.A.res P).M.F) _ (w.omega_is_good.cone_module_from_family P sc.n (s P) E)
      (w.omega_is_good.cone_module_from_family P sc.n (fun i => a i.1 i.2) E) ≤ ρ := h2
  have h_g3_fixed : @dist ((w.A.res P).M.F) _ (w.omega_is_good.cone_module_from_family P sc.n (fun i => a i.1 i.2) E) (w.residual_map P (w.product_over_indexed_galois_families J X)) ≤
      S⁻¹ := h3
  have ht := dist_triangle4 (w.residual_map P (c₀⁻¹ • y)) (w.omega_is_good.cone_module_from_family P sc.n (s P) E)
    (w.omega_is_good.cone_module_from_family P sc.n (fun i => a i.1 i.2) E) (w.residual_map P (w.product_over_indexed_galois_families J X))
  have height_of_pair_u_one := dist_triangle (w.residual_map P (c₀⁻¹ • y)) (w.residual_map P (w.product_over_indexed_galois_families J X)) (w.residual_map P x')
  have h_main_bound_3 : dist (w.residual_map P (c₀⁻¹ • y)) (w.residual_map P x') ≤ (3 * e + c₀ / 8) / c₀ + ρ + 2 * S⁻¹ := by linarith
  have hKc : (3 * e + c₀ / 8) / c₀ = 3 * e / c₀ + 1 / 8 := by field_simp
  refine ⟨c₀⁻¹ • y, hy', ?_⟩
  have max_coefficient_norm := dist_triangle (c₀⁻¹ • y) x' (w.product_over_indexed_galois_families J X)
  linarith [h_poly_eval.2]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
