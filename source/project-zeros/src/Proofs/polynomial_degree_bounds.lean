module
public import Proofs.lattice_search_constructions
public import Proofs.lattice_pairing_reduction
public import Proofs.field_volume_ratio_bound
public import Proofs.zmod_lift_independence
public import Proofs.repr_coefficient_house_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace lattice_search_data

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p} (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S)

private theorem degree_identity : sum_additive_combinatorics_sieve_3 sc.n D.theta_automorphic_forms.b = D.theta_automorphic_forms.scaled_power_matrix * (D.extended_sum_with_sigma + D.def_height_bounds_and_constructions_5) := by
  have h_poly_coeff_nonneg : 0 ≤ D.theta_automorphic_forms.scaled_power_matrix := le_trans g.beta_pos_x.le D.theta_automorphic_forms.beta_le_complexity
  have hs : ∀ i, single_weight_integral_sum sc.n (D.theta_automorphic_forms.b i) = D.theta_automorphic_forms.scaled_power_matrix * single_weight_integral_sum sc.n (D.theta_automorphic_forms.a i) := by
    intro i
    simp only [single_weight_integral_sum, structured_data.b, NNReal.coe_mul, Real.coe_toNNReal _ h_poly_coeff_nonneg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext μ
    ring
  simp only [sum_additive_combinatorics_sieve_3, hs, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp only [extended_sum_with_sigma, base_sum_none, def_height_bounds_and_constructions_5, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  ring

private theorem top_coefficient_bound (B : partition_block) (hB : B.Is fun o => (D.theta_automorphic_forms.X o, D.theta_automorphic_forms.T₀ o, D.Y o)) :
    norm_from_origin (B.top w.W) ^ 2 ≤ 3 * sc.T := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hTop : B.top w.W = kernel_quotient_path_construction w.W (fun o => (D.theta_automorphic_forms.X o, D.theta_automorphic_forms.T₀ o, D.Y o)) := by
    rw [kernel_quotient_path_construction, hB]
    rfl
  rw [hTop, norm_sq_W_eq_H hB.depends_on]
  refine (additive_combinatorics_sieve.entropy_upper_bound_log_card hB.depends_on).trans ?_
  rw [Fintype.card_prod, Fintype.card_prod, w.card_finite_type_eq_q_pow, w.card_finite_type_eq_q_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card witt_vector_root_data) with h0 | h0
  · rw [h0]
    simp only [zero_mul, mul_zero, Nat.cast_zero, Real.log_zero]
    linarith
  · have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hQ : (0 : ℝ) < reindexed_Q (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hΘ : (0 : ℝ) < Fintype.card witt_vector_root_data := by exact_mod_cast h0
    push_cast
    rw [Real.log_mul (pow_pos hN _).ne' (mul_pos hΘ (pow_pos hQ _)).ne',
      Real.log_mul hΘ.ne' (pow_pos hQ _).ne', Real.log_pow, Real.log_pow]
    have h1 := D.theta_automorphic_forms.h_galois_bound_4.2
    have h2 := (D.theta_automorphic_forms.h_galois_bound_3 (.inr ())).2
    have h3 : Real.log (Fintype.card witt_vector_root_data) ≤ sc.T := by
      rw [Real.log_le_iff_le_exp hΘ]
      exact D.theta_automorphic_forms.card_le_exp_t_2
    linarith

variable {D}

theorem root_lower_bound (B : partition_block) (hB : B.Is fun o => (D.theta_automorphic_forms.X o, D.theta_automorphic_forms.T₀ o, D.Y o)) :
    -(D.extended_sum_with_sigma + D.def_height_bounds_and_constructions_5) - D.o / (g.β * sc.T ^ 2) ≤
      inner_product_form D.def_height_bounds_and_constructions_2 (martingale_type_via_monotone_linear_growth.c_of_sub_eval (prime_field_construction p.1.P) (S.residual_map (B.tag_negate w.W))) := by
  have hβ := g.beta_pos_x
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hA : g.β ≤ D.theta_automorphic_forms.scaled_power_matrix := D.theta_automorphic_forms.beta_le_complexity
  have h_poly_coeff_nonneg : 0 < D.theta_automorphic_forms.scaled_power_matrix := lt_of_lt_of_le hβ hA
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
    rw [D.cur.hk]
    exact Nat.le_ceil _
  have h_t_squared : 0 < sc.T ^ 60 := by positivity
  have transition_matrix_existence : 0 < (D.cur.k : ℝ) := lt_of_lt_of_le h_t_squared hk
  have hneg := D.cur.neg B (top_coefficient_bound D B hB)
  have hip := S.res.field_sum_volume_bound D.cur.D D.cur.k D.theta_automorphic_forms.scaled_power_matrix.toNNReal (B.tag_negate w.W)
  rw [Real.coe_toNNReal _ h_poly_coeff_nonneg.le] at hip
  refine le_trans ?_ hip
  rw [le_div_iff₀ (mul_pos transition_matrix_existence h_poly_coeff_nonneg)]
  refine le_trans ?_ hneg
  rw [degree_identity D]
  have h_sum_bound_3 : D.cur.err ≤ D.o * (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix) := by
    have e1 : D.o = 20 * g.β / sc.T ^ 20 := by
      simp only [o, zpow_neg, zpow_ofNat]
      ring
    rw [e1]
    have e2 : 20 * g.β / sc.T ^ 20 * (sc.T ^ 60 * g.β) = 20 * g.β ^ 2 * sc.T ^ 40 := by
      field_simp
    have t_pow_bound_2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hb2 : 0 < g.β ^ 2 := by positivity
    calc D.cur.err ≤ g.β ^ 2 * sc.T ^ 30 := D.cur.bound_N_times_T_inv
      _ ≤ 20 * g.β ^ 2 * sc.T ^ 40 := by
        have h5 := mul_le_mul_of_nonneg_left t_pow_bound_2 hb2.le
        have reduction_coordinate_height_dichotomy : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
        linarith
      _ = 20 * g.β / sc.T ^ 20 * (sc.T ^ 60 * g.β) := e2.symm
      _ ≤ 20 * g.β / sc.T ^ 20 * (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix) := by gcongr
  have beta_in_t : 0 < g.β * sc.T ^ 2 := by positivity
  have h4 : D.cur.err / (g.β * sc.T ^ 2) ≤ D.o / (g.β * sc.T ^ 2) * (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h_sum_bound_3 beta_in_t.le
  have eval_rename_sum_inr_eq_aeval_map : (-(D.extended_sum_with_sigma + D.def_height_bounds_and_constructions_5) - D.o / (g.β * sc.T ^ 2)) * (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix) =
      -(D.cur.k * (D.theta_automorphic_forms.scaled_power_matrix * (D.extended_sum_with_sigma + D.def_height_bounds_and_constructions_5))) - D.o / (g.β * sc.T ^ 2) * (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix) := by
    ring
  rw [eval_rename_sum_inr_eq_aeval_map]
  linarith

end lattice_search_data

end spectral_character_approximation.lattice_approximation_and_height_bounds
