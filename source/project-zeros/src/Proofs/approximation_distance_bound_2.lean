module

public import Proofs.diophantine_approximation_stability
public import Proofs.weight_subadditivity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem Z_satisfies_relation : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (a s : bounded_measurable_function L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → bounded_measurable_function.is_pull_family E.g m a → bounded_measurable_function.is_pull_family E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → E.good_norm_condition m r E.top →
      ∀ (D : product_finite_type → vec_mod_q E.w.D E.top) (W : product_finite_type → vec_mod_q E.w.D (E.complement_power E.υ)), uniform_random_variable (shifted_pair W D) →
        dist (E.eval_S a (E.complement_power E.υ) W ⊞₂ E.eval_S s E.top D)
            (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ : Unit => s) (fun _ => E.top) (fun _ => D))) ≤
          Real.sqrt (automorphism_family_distance m a a) + (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₀, hc₀⟩ := crt_combining_and_approximation_framework.single_var_weight_sq_bound (L := L)
  refine ⟨max (max c₀ (2 * k)) 7, ?_⟩
  intro E hE m r a s hm1 witt_map_eq hmn ha hs hr depth_bound_hypothesis D W h_intro_19
  have h_disjoint_surj_4 : E.valid_encoding_structure_conditional_midpoint_protocol c₀ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have hZT : E.Z ^ (max (max c₀ (2 * k)) 7) ≤ E.sc.T := hE.2.1
  have valuation_subring_integral : (0 : ℝ) < E.sc.T := lt_of_lt_of_le (by norm_num) E.sc.sc_T_lower_bound
  have hW : uniform_random_variable W := independent_family_measure.indep_fst h_intro_19
  have hsum : E.product_construction_diophantine_approximation_main_10 (fun _ : Unit => s) (fun _ => E.top) (fun _ => D) = E.ℛ.sieve_map_definition s E.top D := by
    simp only [main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10, span_of_finset_pairwise, Finset.univ_unique, Finset.toList_singleton, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil, op_zero_right]
  rw [hsum]
  have hcR : 1 ≤ E.nat_matrix_to_real := le_trans (le_trans (by norm_num) (le_max_right _ _)) hE.1
  obtain ⟨⟨-, ⟨-, -, h_bound_122, term_rcuemq, -⟩⟩, -⟩ := E.beta_T_bounds
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have one_le_exp_beta : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ analytic_approx) h_bound_122
  have h_lo_le_one : (1 : ℝ) ≤ E.sc.lo := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx)) term_rcuemq
  have hP1 : 1 ≤ E.P := le_trans (by norm_num) E.lower_bound_on_M
  have upsilon_eq_pow : ((E.Υ : ℕ) : ℝ) = ((E.P : ℕ) : ℝ) ^ E.υ := by simp [main_structure_spectral_character_approximation.Υ]
  have lo_le_upsilon : E.sc.lo ≤ ((E.Υ : ℕ) : ℝ) := by
    rw [upsilon_eq_pow]; nlinarith [E.sc_lo_sq_bound]
  have h_upsilon_nonneg : (0 : ℝ) < ((E.Υ : ℕ) : ℝ) := lt_of_lt_of_le one_pos (le_trans h_lo_le_one lo_le_upsilon)
  have nonpos_on_special_7 : E.top ≤ E.complement_power E.υ * E.Υ := by
    simp only [main_structure_spectral_character_approximation.top, main_structure_spectral_character_approximation.complement_power, main_structure_spectral_character_approximation.Υ, ← pow_add]
    exact Nat.pow_le_pow_right hP1 (by omega)
  have htop : ((E.top : ℕ) : ℝ) ≤ ((E.complement_power E.υ : ℕ) : ℝ) * ((E.Υ : ℕ) : ℝ) := by exact_mod_cast nonpos_on_special_7
  have complement_power_le_top : E.complement_power E.υ ≤ E.top := by
    simp only [main_structure_spectral_character_approximation.top, main_structure_spectral_character_approximation.complement_power]
    exact Nat.pow_le_pow_right hP1 (Nat.sub_le _ _)
  have h_valid_params : E.sc.Y ^ m * E.sc.lo ≤ ((E.complement_power E.υ : ℕ) : ℝ) := by
    have h1 := depth_bound_hypothesis.1
    have height_of_finite_family_nonneg : (0 : ℝ) ≤ ((E.complement_power E.υ : ℕ) : ℝ) := Nat.cast_nonneg _
    have h_y_le_u_sq : E.sc.Y ^ m * ((E.Υ : ℕ) : ℝ) ≤ ((E.complement_power E.υ : ℕ) : ℝ) := by
      by_contra hcon
      have := mul_lt_mul_of_pos_right (lt_of_not_ge hcon) h_upsilon_nonneg
      nlinarith
    rcases le_or_gt 0 (E.sc.Y ^ m) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left lo_le_upsilon hy) h_y_le_u_sq
    · nlinarith
  have coefficient_growth_bound : (Fintype.card E.w.D : ℝ) * Real.log ((E.complement_power E.υ : ℕ) : ℝ) ≤ E.sc.T := by
    have h_t_2 : (1 : ℝ) ≤ ((E.P : ℕ) : ℝ) := by exact_mod_cast hP1
    have log_witness_bound : 0 ≤ Real.log ((E.P : ℕ) : ℝ) := Real.log_nonneg h_t_2
    have moller_character_formula : (0 : ℝ) ≤ (Fintype.card E.w.D : ℝ) := Nat.cast_nonneg _
    have hlt : Real.log ((E.complement_power E.υ : ℕ) : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.P : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((E.complement_power E.υ : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (E.complement_power E.υ))
      have h := Real.log_le_log hpos (show ((E.complement_power E.υ : ℕ) : ℝ) ≤ ((E.top : ℕ) : ℝ) by exact_mod_cast complement_power_le_top)
      refine le_trans h (le_of_eq ?_)
      simp only [main_structure_spectral_character_approximation.top, Nat.cast_pow, Real.log_pow]
    have hdP : (Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℕ) : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (lt_of_lt_of_le one_pos h_t_2) _) E.pow_le
    have h_log_bound_166 : Real.log E.Z ≤ E.Z := by
      have := Real.add_one_le_exp (Real.log E.Z)
      rw [Real.exp_log h_z_nonneg] at this; linarith
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (pow_nonneg h_z_nonneg.le _))
    have h_param_12 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ jac_det_field (by norm_num)
    have h_z_pow_le_sc : E.Z ^ 7 ≤ E.sc.T := le_trans (pow_le_pow_right₀ jac_det_field (le_max_right _ _)) hZT
    have hc0 : (0 : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.cast_nonneg _
    calc (Fintype.card E.w.D : ℝ) * Real.log ((E.complement_power E.υ : ℕ) : ℝ)
        ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.P : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlt moller_character_formula
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℕ) : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := by
          apply mul_le_mul hceil (le_trans hdP h_log_bound_166) (mul_nonneg moller_character_formula log_witness_bound) (by positivity)
      _ ≤ E.Z ^ 7 := by nlinarith [pow_pos h_z_nonneg 6]
      _ ≤ E.sc.T := h_z_pow_le_sc
  have h_good_regime : E.parameter_size_constraints_complexity_degree_bounds m a (E.complement_power E.υ) := ⟨hm1, hmn, witt_map_eq, ha, h_valid_params, coefficient_growth_bound⟩
  have hn := hc₀ E h_disjoint_surj_4 m (E.complement_power E.υ) a W h_good_regime hW
  have hd : dist (E.eval_S a (E.complement_power E.υ) W ⊞₂ E.eval_S s E.top D) (E.S.residual_map (E.ℛ.sieve_map_definition s E.top D)) ≤
      norm_from_origin (E.eval_S a (E.complement_power E.υ) W) := by
    have h := entropy_decomposition_determinant.normed_smul_metric_space.op_lipschitz (E.eval_S a (E.complement_power E.υ) W) (E.eval_S s E.top D) 0 (E.eval_S s E.top D)
    rw [entropy_decomposition_determinant.normed_smul_metric_space.midpoint_zero_left, dist_self, add_zero] at h
    exact h
  refine le_trans hd ?_
  have hε0 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos h_z_nonneg _)
  have h_inv_t_bound_2 : E.sc.T⁻¹ ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul]
    apply inv_anti₀ (pow_pos h_z_nonneg _)
    refine le_trans (pow_le_pow_right₀ jac_det_field ?_) hZT
    exact le_trans (by omega) (le_trans (le_max_right c₀ (2 * k)) (le_max_left _ _))
  have valuation_bound_submodule_2 := entropy_decomposition_determinant.normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (E.eval_S a (E.complement_power E.υ) W)
  have hS0 : 0 ≤ Real.sqrt (automorphism_family_distance m a a) := Real.sqrt_nonneg _
  have hG : automorphism_family_distance m a a ≤ Real.sqrt (automorphism_family_distance m a a) ^ 2 := by
    rcases le_or_gt 0 (automorphism_family_distance m a a) with h | h
    · rw [Real.sq_sqrt h]
    · nlinarith
  nlinarith
