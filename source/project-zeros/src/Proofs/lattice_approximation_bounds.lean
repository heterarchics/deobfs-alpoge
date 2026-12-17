module
public import Proofs.lattice_search_constructions
public import Proofs.lattice_pairing_reduction
public import Proofs.distance_squared_lattice_bounds
public import Proofs.det_nonzero_dist_bound
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_commutes
public import Proofs.projection_norm_lipschitz

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.lattice_approximation_and_height_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem quadratic_inequality_with_epsilon {a s ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hs : a - ε ≤ s) :
    a ^ 2 - 3 * ε * a - ε ^ 2 / 4 ≤ s ^ 2 - ε * s := by
  by_cases h : a ≤ 3 * ε
  · nlinarith [sq_nonneg (s - ε / 2)]
  · push_neg at h
    have h1 : 0 ≤ s - ε / 2 - (a - 3 * ε / 2) := by linarith
    have h2 : 0 ≤ s - ε / 2 + (a - 3 * ε / 2) := by linarith
    nlinarith [mul_nonneg h1 h2]


theorem neg_int_pow_eq_inv_pow_lattice_approximation_and_height_bounds (T : ℝ) (n : ℕ) : T ^ (-(n : ℤ)) = T⁻¹ ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

theorem main_parametric_inequality_lattice_approximation_and_height_bounds {t a F K A e O T β : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hT : 100 ≤ T) (hβ : 0 < β)
    (hA : β ≤ A) (hK : T ^ 60 ≤ K) (he : e = β / T ^ 9 + β / T ^ 100) (hO : O = β ^ 2 * T ^ 40)
    (hFa : A * a - e ≤ F / K) :
    t * a ^ 2 - t * (a + 1) * T ^ (-8 : ℤ) ≤ t * (F ^ 2 / K - O - e * F) / (K * A ^ 2) := by
  have h_t_pos_2 : 0 < T := by linarith
  have h_num_ne_zero : 0 < A := hβ.trans_le hA
  have abs_norm_pos_3 : 0 < K := (pow_pos h_t_pos_2 60).trans_le hK
  set y := T⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 h_t_pos_2
  have hy1 : y ≤ 1 / 100 := by rw [hy, one_div]; exact inv_anti₀ (by norm_num) hT
  have house_pow_le_pow_house : ∀ n : ℕ, T ^ n = (y ^ n)⁻¹ := fun n => by rw [hy, inv_pow, inv_inv]
  set s := F / (K * A) with h_s_def
  set ε := e / A with h_epsilon_def_2
  have hε0 : 0 ≤ ε := by rw [h_epsilon_def_2, he]; positivity
  have hs : a - ε ≤ s := by
    have : (A * a - e) / A ≤ F / K / A := div_le_div_of_nonneg_right hFa h_num_ne_zero.le
    rw [sub_div, mul_div_cancel_left₀ _ h_num_ne_zero.ne', div_div] at this
    exact this
  have exp_nilpotent_intertiner : (F ^ 2 / K - O - e * F) / (K * A ^ 2) = s ^ 2 - ε * s - O / (K * A ^ 2) := by
    rw [h_s_def, h_epsilon_def_2]; field_simp; ring
  have hq := quadratic_inequality_with_epsilon ha hε0 hs
  have bound_le_t : β / A ≤ 1 := (div_le_one h_num_ne_zero).2 hA
  have hε : ε ≤ 2 * y ^ 9 := by
    have lam_ge_hundred : y ^ 100 ≤ y ^ 9 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
    have : ε = β / A * (y ^ 9 + y ^ 100) := by
      rw [h_epsilon_def_2, he, house_pow_le_pow_house 9, house_pow_le_pow_house 100]; field_simp
    rw [this]
    calc β / A * (y ^ 9 + y ^ 100) ≤ 1 * (y ^ 9 + y ^ 9) := by gcongr
      _ = 2 * y ^ 9 := by ring
  have h_comap_bound : O / (K * A ^ 2) ≤ y ^ 20 := by
    rw [hO, div_le_iff₀ (by positivity)]
    have h1 : β ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hβ.le hA 2
    have h3 : T ^ 40 = y ^ 20 * T ^ 60 := by
      rw [hy]; field_simp
    calc β ^ 2 * T ^ 40 = y ^ 20 * (β ^ 2 * T ^ 60) := by rw [h3]; ring
      _ ≤ y ^ 20 * (A ^ 2 * K) := by gcongr
      _ = y ^ 20 * (K * A ^ 2) := by ring
  have hfin : 3 * ε * a + ε ^ 2 / 4 + O / (K * A ^ 2) ≤ (a + 1) * T ^ (-8 : ℤ) := by
    have z_sub_x_ne_zero : T ^ (-8 : ℤ) = y ^ 8 := by rw [hy]; exact_mod_cast neg_int_pow_eq_inv_pow_lattice_approximation_and_height_bounds T 8
    rw [z_sub_x_ne_zero]
    have h_pow_eq_k : 0 < y ^ 8 := pow_pos hy0 8
    have e1 : 3 * ε * a ≤ 6 * y ^ 9 * a := mul_le_mul_of_nonneg_right (by linarith) ha
    have e2 : 6 * y ^ 9 ≤ y ^ 8 := by
      calc 6 * y ^ 9 = y ^ 8 * (6 * y) := by ring
        _ ≤ y ^ 8 * 1 := mul_le_mul_of_nonneg_left (by linarith) h_pow_eq_k.le
        _ = y ^ 8 := mul_one _
    have eval_rename_sum_inr_eq_aeval_map : ε ^ 2 / 4 ≤ y ^ 18 := by
      have : ε ^ 2 ≤ (2 * y ^ 9) ^ 2 := pow_le_pow_left₀ hε0 hε 2
      have h4 : (2 * y ^ 9) ^ 2 = 4 * y ^ 18 := by ring
      linarith
    have bounded_rational_projection_from_linear_map : y ^ 18 ≤ y ^ 8 / 2 := by
      have : y ^ 18 = y ^ 8 * y ^ 10 := by ring
      have eval_sum_result : y ^ 10 ≤ 1 / 2 := by
        calc y ^ 10 ≤ y ^ 1 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
          _ ≤ 1 / 2 := by rw [pow_one]; linarith
      have := mul_le_mul_of_nonneg_left eval_sum_result h_pow_eq_k.le
      linarith
    have bounded_height_and_index_main_implication : y ^ 20 ≤ y ^ 8 / 2 := by
      have : y ^ 20 = y ^ 8 * y ^ 12 := by ring
      have h12 : y ^ 12 ≤ 1 / 2 := by
        calc y ^ 12 ≤ y ^ 1 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
          _ ≤ 1 / 2 := by rw [pow_one]; linarith
      have := mul_le_mul_of_nonneg_left h12 h_pow_eq_k.le
      linarith
    have nonzero_weight_existence_main_implication_chains_2 : 6 * y ^ 9 * a ≤ y ^ 8 * a := mul_le_mul_of_nonneg_right e2 ha
    linarith
  rw [mul_div_assoc, exp_nilpotent_intertiner]
  have : a ^ 2 - (a + 1) * T ^ (-8 : ℤ) ≤ s ^ 2 - ε * s - O / (K * A ^ 2) := by linarith
  calc t * a ^ 2 - t * (a + 1) * T ^ (-8 : ℤ) = t * (a ^ 2 - (a + 1) * T ^ (-8 : ℤ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this ht

namespace lattice_search_data

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p} (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S)

theorem cur_k_at_least_T_pow_60 : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem cur_k_at_least_two : 2 ≤ D.cur.k := by
  have hT := sc.sc_T_lower_bound
  have h1 : (2 : ℝ) ≤ sc.T ^ 60 := by
    calc (2 : ℝ) ≤ 100 := by norm_num
      _ ≤ sc.T := hT
      _ = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
  exact_mod_cast h1.trans D.cur_k_at_least_T_pow_60

theorem scaled_element_map_eq (u : 𝓞 L) (v : C) (huv : p.1.ι (D.theta_automorphic_forms.τ • u) = p.1.ι (D.theta_automorphic_forms.τ • D.ul v)) :
    (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • u)).map p.1.ι = matrix_from_fin3 (D.def_height_bounds_and_constructions_3 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper_unipotent_matrix_field_valuation_galois, matrix_from_fin3, lattice_search_data.def_height_bounds_and_constructions_3, huv]

theorem toF_eq_pair (u : 𝓞 L) :
    matrix_to_pair (toF (𝔽 := L) (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • u))) = ((((D.theta_automorphic_forms.τ • u : 𝓞 L)) : L), 1) := by
  simp [matrix_to_pair, toF, upper_unipotent_matrix_field_valuation_galois]

theorem toF_in_range (u : 𝓞 L) (hu : ∀ v', D.theta_automorphic_forms.τ • u ≠ (D.cur.cN v' : 𝓞 L)) :
    D.cur.D.twisted_all_steps_in_complement (matrix_to_pair (toF (𝔽 := L) (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • u)))) := by
  rw [D.toF_eq_pair u]
  refine ⟨by simp, fun v' => ?_⟩
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, D.cur.hg v', toF, upper_unipotent_matrix_field_valuation_galois]
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, map_one, map_neg, mul_one, one_mul]
  intro h
  apply hu v'
  apply NumberField.RingOfIntegers.ext
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h)


theorem distance_bound_main_height_and_distance_bounds (u : 𝓞 L) (hu : ∀ v', D.theta_automorphic_forms.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : product_finite_type → 𝓞 L) (v_bound_2 : Loc V₀)
    (hpr : probability_x (fun o => V₀ o ≠ D.theta_automorphic_forms.V none o + u * D.theta_automorphic_forms.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.good_reduction_element sc D.theta_automorphic_forms.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.theta_automorphic_forms.U γ)) x) :
    dist (S.res.field_map (((D.cur.k : ℝ≥0))⁻¹ • D.cur.D.mk_step_function_data.support_pair (matrix_to_pair (toF (𝔽 := L) (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • u))))))
      (D.theta_automorphic_forms.scaled_power_matrix.toNNReal • S.residual_map x) ≤ g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
  rw [D.toF_eq_pair u]
  have last_component_7 := D.cur.h_house_bound_8 u hu hh V₀ v_bound_2 hpr x hx
  have h_sieve_weight_2 := D.cur.mean ((((D.theta_automorphic_forms.τ • u : 𝓞 L)) : L), 1) (by simp)
  have h_k_pos : (0 : ℝ) < D.cur.k := by have := D.cur_k_at_least_two; positivity
  have h_main_bound_3 : D.theta_automorphic_forms.scaled_power_matrix.toNNReal • S.residual_map x = S.res.field_map (D.theta_automorphic_forms.scaled_power_matrix.toNNReal • x) :=
    (S.res.commutes_with_smul _ _).symm
  rw [h_main_bound_3]
  refine (S.res.dist_nonexpanding_under _ _).trans ?_
  set f := D.cur.D.mk_step_function_data.support_pair ((((D.theta_automorphic_forms.τ • u : 𝓞 L)) : L), 1)
  have hc : dist (((D.cur.k : ℝ≥0))⁻¹ • f) (((D.cur.k : ℝ≥0))⁻¹ • f.is_rat_of) ≤ g.β / sc.T ^ 100 := by
    rw [normed_smul_metric_space.dist_smul_nnreal, dist_comm, field_lifting_and_implicit_function.dist_eq_abs_val, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ h_k_pos]
    rw [mul_div_assoc] at h_sieve_weight_2
    exact h_sieve_weight_2
  calc _ ≤ dist (((D.cur.k : ℝ≥0))⁻¹ • f) (((D.cur.k : ℝ≥0))⁻¹ • f.is_rat_of) +
        dist (((D.cur.k : ℝ≥0))⁻¹ • f.is_rat_of) (D.theta_automorphic_forms.scaled_power_matrix.toNNReal • x) := dist_triangle _ _ _
    _ ≤ g.β / sc.T ^ 100 + g.β / sc.T ^ 9 := add_le_add hc last_component_7
    _ = _ := add_comm _ _

theorem quadratic_bound_implies_linear_height_and_distance_bounds (v : C) {d : ℝ} (hd : 0 ≤ d)
    (h : d ^ 2 ≤ 2 * S.res.integrated D.cur.D.mk_step_function_data (D.def_height_bounds_and_constructions_3 v) (2 * (D.theta_automorphic_forms.R₀ + 3)) / D.cur.k) : d ≤ g.β / sc.T ^ 9 := by
  have hT := sc.sc_T_lower_bound
  have h_t_pos_2 : 0 < sc.T := by linarith
  have h_k_pos : (0 : ℝ) < D.cur.k := by have := D.cur_k_at_least_two; positivity
  have hOr := D.ord v (2 * (D.theta_automorphic_forms.R₀ + 3))
  have hβ := g.beta_pos_x
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  refine h.trans ?_
  rw [div_pow, div_le_div_iff₀ h_k_pos (by positivity)]
  have hk := D.cur_k_at_least_T_pow_60
  have h_pow_ineq_12 : 2 * sc.T ^ 58 ≤ sc.T ^ 60 := by
    have : sc.T ^ 60 = sc.T ^ 58 * sc.T ^ 2 := by ring
    rw [this]
    have : (2 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    nlinarith [pow_pos h_t_pos_2 58]
  have hO : S.res.integrated D.cur.D.mk_step_function_data (D.def_height_bounds_and_constructions_3 v) (2 * (D.theta_automorphic_forms.R₀ + 3)) ≤ g.β ^ 2 * sc.T ^ 40 := hOr
  calc 2 * S.res.integrated D.cur.D.mk_step_function_data (D.def_height_bounds_and_constructions_3 v) (2 * (D.theta_automorphic_forms.R₀ + 3)) * (sc.T ^ 9) ^ 2
      ≤ 2 * (g.β ^ 2 * sc.T ^ 40) * (sc.T ^ 9) ^ 2 := by gcongr
    _ = g.β ^ 2 * (2 * sc.T ^ 58) := by ring
    _ ≤ g.β ^ 2 * sc.T ^ 60 := by gcongr
    _ ≤ g.β ^ 2 * D.cur.k := by gcongr

variable {D}

theorem distance_bound_via_v (u : 𝓞 L) (hu : ∀ v', D.theta_automorphic_forms.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.theta_automorphic_forms.τ • u) = p.1.ι (D.theta_automorphic_forms.τ • D.ul v)) (V₀ : product_finite_type → 𝓞 L) (v_bound_2 : Loc V₀)
    (hpr : probability_x (fun o => V₀ o ≠ D.theta_automorphic_forms.V none o + u * D.theta_automorphic_forms.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.good_reduction_element sc D.theta_automorphic_forms.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.theta_automorphic_forms.U γ)) x) :
    dist (D.def_height_bounds_and_constructions_2.support_pair (D.def_height_bounds_and_constructions_3 v)) (S.residual_map x) ≤ D.tolerance_epsilon := by
  have hT := sc.sc_T_lower_bound
  have h_t_pos_2 : 0 < sc.T := by linarith
  have hβ := g.beta_pos_x
  have h_key_result_3 : 0 < D.theta_automorphic_forms.scaled_power_matrix := hβ.trans_le D.theta_automorphic_forms.beta_le_complexity
  have hg : (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • u)).det = 1 := by simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two]
  have hsq := S.res.dist_bound_scaled_diophantine_approx D.cur.D D.cur_k_at_least_two (fun v' => (D.cur.hR v').le) hg
    (D.scaled_element_map_eq u v huv) (D.toF_in_range u hu) (le_refl (2 * (D.theta_automorphic_forms.R₀ + 3)))
  have moller_column_decomposition := D.quadratic_bound_implies_linear_height_and_distance_bounds v dist_nonneg hsq
  have modular_difference_expression_derivative := D.distance_bound_main_height_and_distance_bounds u hu hh V₀ v_bound_2 hpr x hx
  have existence_special_eigenvector : matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (D.def_height_bounds_and_constructions_3 v) = matrix_to_pair (matrix_from_fin3 (D.def_height_bounds_and_constructions_3 v)) := by simp [lattice_search_data.def_height_bounds_and_constructions_3, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3, matrix_to_pair, matrix_from_fin3]
  set A₀ : ℝ≥0 := D.theta_automorphic_forms.scaled_power_matrix.toNNReal
  have hA₀ : (A₀ : ℝ) = D.theta_automorphic_forms.scaled_power_matrix := Real.coe_toNNReal _ h_key_result_3.le
  have h_a_ne_zero : A₀ ≠ 0 := by
    intro h; have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h; simp only [hA₀, NNReal.coe_zero] at this; linarith
  set elementary_transform_set := S.res.filtration_from_basis D.cur.D.mk_step_function_data (matrix_to_pair (matrix_from_fin3 (D.def_height_bounds_and_constructions_3 v)))
  set Af := S.res.field_map (((D.cur.k : ℝ≥0))⁻¹ • D.cur.D.mk_step_function_data.support_pair (matrix_to_pair (toF (𝔽 := L) (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • u)))))
  have e1 : D.def_height_bounds_and_constructions_2.support_pair (D.def_height_bounds_and_constructions_3 v) = A₀⁻¹ • (((D.cur.k : ℝ≥0))⁻¹ • elementary_transform_set) := by
    rw [lattice_search_data.def_height_bounds_and_constructions_2, reduction_data_field_valuation_galois.scaled_section_eval, existence_special_eigenvector, smul_smul, mul_inv, mul_comm]
  have e2 : S.residual_map x = A₀⁻¹ • (A₀ • S.residual_map x) := by
    rw [smul_smul, inv_mul_cancel₀ h_a_ne_zero, one_smul]
  rw [e1, e2, normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_inv, hA₀]
  have distance_triangle_ineq : dist (((D.cur.k : ℝ≥0))⁻¹ • elementary_transform_set) (A₀ • S.residual_map x) ≤
      g.β / sc.T ^ 9 + (g.β / sc.T ^ 9 + g.β / sc.T ^ 100) := by
    calc _ ≤ dist (((D.cur.k : ℝ≥0))⁻¹ • elementary_transform_set) Af + dist Af (A₀ • S.residual_map x) := dist_triangle _ _ _
      _ ≤ _ := by rw [dist_comm] at moller_column_decomposition; linarith
  have bound_le_t : g.β / D.theta_automorphic_forms.scaled_power_matrix ≤ 1 := (div_le_one h_key_result_3).2 D.theta_automorphic_forms.beta_le_complexity
  have lam_ge_hundred : 1 / sc.T ^ 100 ≤ 1 / sc.T ^ 9 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_sub_ne_zero : (0 : ℝ) ≤ 1 / sc.T ^ 9 := by positivity
  calc D.theta_automorphic_forms.scaled_power_matrix⁻¹ * dist (((D.cur.k : ℝ≥0))⁻¹ • elementary_transform_set) (A₀ • S.residual_map x)
      ≤ D.theta_automorphic_forms.scaled_power_matrix⁻¹ * (g.β / sc.T ^ 9 + (g.β / sc.T ^ 9 + g.β / sc.T ^ 100)) :=
        mul_le_mul_of_nonneg_left distance_triangle_ineq (inv_nonneg.2 h_key_result_3.le)
    _ = g.β / D.theta_automorphic_forms.scaled_power_matrix * (2 * (1 / sc.T ^ 9) + 1 / sc.T ^ 100) := by field_simp; ring
    _ ≤ 1 * (2 * (1 / sc.T ^ 9) + 1 / sc.T ^ 9) := by gcongr
    _ ≤ D.tolerance_epsilon := by
      rw [lattice_search_data.tolerance_epsilon, show (-9 : ℤ) = -((9 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← one_div]
      linarith

theorem height_inequality_scaled (u : 𝓞 L) (hu : ∀ v', D.theta_automorphic_forms.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.theta_automorphic_forms.τ • u) = p.1.ι (D.theta_automorphic_forms.τ • D.ul v)) (V₀ : product_finite_type → 𝓞 L) (v_bound_2 : Loc V₀)
    (hpr : probability_x (fun o => V₀ o ≠ D.theta_automorphic_forms.V none o + u * D.theta_automorphic_forms.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.good_reduction_element sc D.theta_automorphic_forms.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.theta_automorphic_forms.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.theta_automorphic_forms.scaled_power_matrix) :
    t * norm_from_origin (S.residual_map x) ^ 2 - t * (norm_from_origin (S.residual_map x) + 1) * sc.T ^ (-8 : ℤ) ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (D.def_height_bounds_and_constructions_3 v) (t • S.residual_map x) D.def_height_bounds_and_constructions_2 := by
  have hT := sc.sc_T_lower_bound
  have hβ := g.beta_pos_x
  have h_key_result_3 : 0 < D.theta_automorphic_forms.scaled_power_matrix := hβ.trans_le D.theta_automorphic_forms.beta_le_complexity
  have hg : (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • u)).det = 1 := by simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two]
  have hA₀ : ((D.theta_automorphic_forms.scaled_power_matrix.toNNReal : ℝ≥0) : ℝ) = D.theta_automorphic_forms.scaled_power_matrix := Real.coe_toNNReal _ h_key_result_3.le
  have ht' : t ≤ D.theta_automorphic_forms.scaled_power_matrix.toNNReal := by
    rw [← NNReal.coe_le_coe, hA₀]; exact ht
  have h_k_pos : (0 : ℝ) < D.cur.k := by have := D.cur_k_at_least_two; positivity
  have he := D.distance_bound_main_height_and_distance_bounds u hu hh V₀ v_bound_2 hpr x hx
  have hcon := S.res.bilinear_form_lower_bound_scaled_section_coefficient_bounds D.cur.D D.cur_k_at_least_two (fun v' => (D.cur.hR v').le) D.theta_automorphic_forms.scaled_power_matrix.toNNReal hg
    (D.scaled_element_map_eq u v huv) (D.toF_in_range u hu) (le_refl (2 * (D.theta_automorphic_forms.R₀ + 3)))
    (D.ord v (2 * (D.theta_automorphic_forms.R₀ + 3))) he ht'
  refine le_trans ?_ hcon
  set f := D.cur.D.mk_step_function_data.support_pair (matrix_to_pair (toF (𝔽 := L) (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • u))))
  have rational_in_zmultiples_implies_zero : matrix_to_pair (toF (𝔽 := L) (upper_unipotent_matrix_field_valuation_galois (D.theta_automorphic_forms.τ • u))) ≠ 0 := by
    rw [D.toF_eq_pair u]; simp
  have apply_extension : norm_from_origin (S.res.field_specialization_construction D.cur.D.mk_step_function_data) = norm_from_origin f := S.res.specialization_eq_scaled_section_coefficient_bounds_3 D.cur.D.mk_step_function_data rational_in_zmultiples_implies_zero
  rw [apply_extension, hA₀]
  have hFa : D.theta_automorphic_forms.scaled_power_matrix * norm_from_origin (S.residual_map x) - (g.β / sc.T ^ 9 + g.β / sc.T ^ 100) ≤ norm_from_origin f / D.cur.k := by
    have h1 := field_lifting_and_implicit_function.norm_triangle_ineq_norm_group_action_properties (D.theta_automorphic_forms.scaled_power_matrix.toNNReal • S.residual_map x)
      (S.res.field_map (((D.cur.k : ℝ≥0))⁻¹ • f))
    rw [normed_smul_metric_space.norm_smul_nnreal, hA₀, (S.res.restriction_preserves_invariants (((D.cur.k : ℝ≥0))⁻¹ • f)).2, normed_smul_metric_space.norm_smul_nnreal, NNReal.coe_inv, NNReal.coe_natCast,
      dist_comm] at h1
    have h2 : (D.cur.k : ℝ)⁻¹ * norm_from_origin f = norm_from_origin f / D.cur.k := by rw [inv_mul_eq_div]
    linarith
  exact main_parametric_inequality_lattice_approximation_and_height_bounds t.2 (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) hT hβ D.theta_automorphic_forms.beta_le_complexity D.cur_k_at_least_T_pow_60 rfl rfl hFa

end lattice_search_data

end spectral_character_approximation.lattice_approximation_and_height_bounds
