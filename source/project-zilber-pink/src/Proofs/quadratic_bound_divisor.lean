module
public import Proofs.field_sieve_height_constructions
public import Proofs.distance_squared_lattice_bounds
public import Proofs.scaled_diophantine_dist
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_commutes
public import Proofs.projection_norm_lipschitz

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem quadratic_inequality_a_minus_eps {a s ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hs : a - ε ≤ s) :
    a ^ 2 - 3 * ε * a - ε ^ 2 / 4 ≤ s ^ 2 - ε * s := by
  by_cases h : a ≤ 3 * ε
  · nlinarith [sq_nonneg (s - ε / 2)]
  · push_neg at h
    have h1 : 0 ≤ s - ε / 2 - (a - 3 * ε / 2) := by linarith
    have h2 : 0 ≤ s - ε / 2 + (a - 3 * ε / 2) := by linarith
    nlinarith [mul_nonneg h1 h2]


theorem neg_int_pow_inverse (T : ℝ) (n : ℕ) : T ^ (-(n : ℤ)) = T⁻¹ ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

theorem main_quadratic_bound_field_sieve_quadratic_bounds {t a F K A e O T β : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hT : 100 ≤ T) (hβ : 0 < β)
    (hA : β ≤ A) (hK : T ^ 60 ≤ K) (he : e = β / T ^ 9 + β / T ^ 100) (hO : O = β ^ 2 * T ^ 40)
    (hFa : A * a - e ≤ F / K) :
    t * a ^ 2 - t * (a + 1) * T ^ (-8 : ℤ) ≤ t * (F ^ 2 / K - O - e * F) / (K * A ^ 2) := by
  have h_t_pos_2 : 0 < T := by linarith
  have h_num_ne_zero : 0 < A := hβ.trans_le hA
  have abs_norm_pos_4 : 0 < K := (pow_pos h_t_pos_2 60).trans_le hK
  set y := T⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 h_t_pos_2
  have hy1 : y ≤ 1 / 100 := by rw [hy, one_div]; exact inv_anti₀ (by norm_num) hT
  have house_pow_le_pow_house : ∀ n : ℕ, T ^ n = (y ^ n)⁻¹ := fun n => by rw [hy, inv_pow, inv_inv]
  set s := F / (K * A) with h_s_def
  set ε := e / A with h_epsilon_def
  have hε0 : 0 ≤ ε := by rw [h_epsilon_def, he]; positivity
  have hs : a - ε ≤ s := by
    have : (A * a - e) / A ≤ F / K / A := div_le_div_of_nonneg_right hFa h_num_ne_zero.le
    rw [sub_div, mul_div_cancel_left₀ _ h_num_ne_zero.ne', div_div] at this
    exact this
  have exp_nilpotent_intertiner : (F ^ 2 / K - O - e * F) / (K * A ^ 2) = s ^ 2 - ε * s - O / (K * A ^ 2) := by
    rw [h_s_def, h_epsilon_def]; field_simp; ring
  have hq := quadratic_inequality_a_minus_eps ha hε0 hs
  have bound_le_t : β / A ≤ 1 := (div_le_one h_num_ne_zero).2 hA
  have hε : ε ≤ 2 * y ^ 9 := by
    have lam_ge_hundred : y ^ 100 ≤ y ^ 9 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
    have : ε = β / A * (y ^ 9 + y ^ 100) := by
      rw [h_epsilon_def, he, house_pow_le_pow_house 9, house_pow_le_pow_house 100]; field_simp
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
    have z_sub_x_ne_zero : T ^ (-8 : ℤ) = y ^ 8 := by rw [hy]; exact_mod_cast neg_int_pow_inverse T 8
    rw [z_sub_x_ne_zero]
    have h_pow_eq_k : 0 < y ^ 8 := pow_pos hy0 8
    have e1 : 3 * ε * a ≤ 6 * y ^ 9 * a := mul_le_mul_of_nonneg_right (by linarith) ha
    have e2 : 6 * y ^ 9 ≤ y ^ 8 := by
      calc 6 * y ^ 9 = y ^ 8 * (6 * y) := by ring
        _ ≤ y ^ 8 * 1 := mul_le_mul_of_nonneg_left (by linarith) h_pow_eq_k.le
        _ = y ^ 8 := mul_one _
    have g_inverse_lipschitz : ε ^ 2 / 4 ≤ y ^ 18 := by
      have : ε ^ 2 ≤ (2 * y ^ 9) ^ 2 := pow_le_pow_left₀ hε0 hε 2
      have h4 : (2 * y ^ 9) ^ 2 = 4 * y ^ 18 := by ring
      linarith
    have eventually_property_c_at_top : y ^ 18 ≤ y ^ 8 / 2 := by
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

namespace matrix_step_function_data_structure

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C] {p : transcendental_witness L}
  (D : matrix_step_function_data_structure w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p)

theorem cur_k_pow_60_le_T : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem cur_k_ge_two : 2 ≤ D.cur.k := by
  have hT := sc.sc_T_lower_bound
  have h1 : (2 : ℝ) ≤ sc.T ^ 60 := by
    calc (2 : ℝ) ≤ 100 := by norm_num
      _ ≤ sc.T := hT
      _ = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
  exact_mod_cast h1.trans D.cur_k_pow_60_le_T

theorem tau_scalar_map_eq (u : 𝓞 L) (v : C) (huv : p.1.ι (D.signed_divisors.τ • u) = p.1.ι (D.signed_divisors.τ • D.ul v)) :
    (modified_weights (D.signed_divisors.τ • u)).map p.1.ι = one_point_matrix_matrix_step_filtration_foundations (D.scaled_y0 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [modified_weights, one_point_matrix_matrix_step_filtration_foundations, matrix_step_function_data_structure.scaled_y0, huv]

theorem toF_tau_u (u : 𝓞 L) :
    matrix_to_pair (toF (𝔽 := L) (modified_weights (D.signed_divisors.τ • u))) = ((((D.signed_divisors.τ • u : 𝓞 L)) : L), 1) := by
  simp [matrix_to_pair, toF, modified_weights]

theorem cur_D_applied_to_toF (u : 𝓞 L) (hu : ∀ v', D.signed_divisors.τ • u ≠ (D.cur.cN v' : 𝓞 L)) :
    D.cur.D.bounded_prime_predicate (matrix_to_pair (toF (𝔽 := L) (modified_weights (D.signed_divisors.τ • u)))) := by
  rw [D.toF_tau_u u]
  refine ⟨by simp, fun v' => ?_⟩
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, D.cur.hg v', toF, modified_weights]
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, map_one, map_neg, mul_one, one_mul]
  intro h
  apply hu v'
  apply NumberField.RingOfIntegers.ext
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h)


theorem dist_bound_beta_over_T_powers (u : 𝓞 L) (hu : ∀ v', D.signed_divisors.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : saturation_set → 𝓞 L) (v_bound : Loc V₀)
    (hpr : probability_x (fun o => V₀ o ≠ D.signed_divisors.V none o + u * D.signed_divisors.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.good_reduction_element sc D.signed_divisors.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.signed_divisors.U γ)) x) :
    dist ((w.res p).field_map (((D.cur.k : ℝ≥0))⁻¹ • D.cur.D.prime_power_vanishing.box_sum_over_finite_set (matrix_to_pair (toF (𝔽 := L) (modified_weights (D.signed_divisors.τ • u))))))
      (D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • w.field_map p x) ≤ g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
  rw [D.toF_tau_u u]
  have last_component_5 := D.cur.h_house_bound_9 u hu hh V₀ v_bound hpr x hx
  have h_sieve_weight_2 := D.cur.mean ((((D.signed_divisors.τ • u : 𝓞 L)) : L), 1) (by simp)
  have h_k_pos : (0 : ℝ) < D.cur.k := by have := D.cur_k_ge_two; positivity
  have h_main_bound_2 : D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • w.field_map p x = (w.res p).field_map (D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x) :=
    ((w.res p).proj_smul_x _ _).symm
  rw [h_main_bound_2]
  refine ((w.res p).dist_nonexpanding_under _ _).trans ?_
  set f := D.cur.D.prime_power_vanishing.box_sum_over_finite_set ((((D.signed_divisors.τ • u : 𝓞 L)) : L), 1)
  have hc : dist (((D.cur.k : ℝ≥0))⁻¹ • f) (((D.cur.k : ℝ≥0))⁻¹ • f.is_rat_of) ≤ g.β / sc.T ^ 100 := by
    rw [normed_smul_metric_space.dist_smul_nnreal, dist_comm, matrix_reduction_relation.dist_eq_abs_val, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ h_k_pos]
    rw [mul_div_assoc] at h_sieve_weight_2
    exact h_sieve_weight_2
  calc _ ≤ dist (((D.cur.k : ℝ≥0))⁻¹ • f) (((D.cur.k : ℝ≥0))⁻¹ • f.is_rat_of) +
        dist (((D.cur.k : ℝ≥0))⁻¹ • f.is_rat_of) (D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x) := dist_triangle _ _ _
    _ ≤ g.β / sc.T ^ 100 + g.β / sc.T ^ 9 := add_le_add hc last_component_5
    _ = _ := add_comm _ _

theorem distance_bound_via_quadratic_inequality (v : C) {d : ℝ} (hd : 0 ≤ d)
    (h : d ^ 2 ≤ 2 * (w.res p).integrated D.cur.D.prime_power_vanishing (D.scaled_y0 v) (2 * (D.signed_divisors.R₀ + 3)) / D.cur.k) : d ≤ g.β / sc.T ^ 9 := by
  have hT := sc.sc_T_lower_bound
  have h_t_pos_2 : 0 < sc.T := by linarith
  have h_k_pos : (0 : ℝ) < D.cur.k := by have := D.cur_k_ge_two; positivity
  have hOr := D.ord v (2 * (D.signed_divisors.R₀ + 3))
  have hβ := g.beta_pos_x
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  refine h.trans ?_
  rw [div_pow, div_le_div_iff₀ h_k_pos (by positivity)]
  have hk := D.cur_k_pow_60_le_T
  have h_pow_ineq_7 : 2 * sc.T ^ 58 ≤ sc.T ^ 60 := by
    have : sc.T ^ 60 = sc.T ^ 58 * sc.T ^ 2 := by ring
    rw [this]
    have : (2 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    nlinarith [pow_pos h_t_pos_2 58]
  have hO : (w.res p).integrated D.cur.D.prime_power_vanishing (D.scaled_y0 v) (2 * (D.signed_divisors.R₀ + 3)) ≤ g.β ^ 2 * sc.T ^ 40 := hOr
  calc 2 * (w.res p).integrated D.cur.D.prime_power_vanishing (D.scaled_y0 v) (2 * (D.signed_divisors.R₀ + 3)) * (sc.T ^ 9) ^ 2
      ≤ 2 * (g.β ^ 2 * sc.T ^ 40) * (sc.T ^ 9) ^ 2 := by gcongr
    _ = g.β ^ 2 * (2 * sc.T ^ 58) := by ring
    _ ≤ g.β ^ 2 * sc.T ^ 60 := by gcongr
    _ ≤ g.β ^ 2 * D.cur.k := by gcongr

theorem distance_bound_under_locality_conditions (u : 𝓞 L) (hu : ∀ v', D.signed_divisors.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.signed_divisors.τ • u) = p.1.ι (D.signed_divisors.τ • D.ul v)) (V₀ : saturation_set → 𝓞 L) (v_bound : Loc V₀)
    (hpr : probability_x (fun o => V₀ o ≠ D.signed_divisors.V none o + u * D.signed_divisors.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.good_reduction_element sc D.signed_divisors.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.signed_divisors.U γ)) x) :
    dist (D.def_height_bounds_and_constructions_2.box_sum_over_finite_set (D.scaled_y0 v)) (w.field_map p x) ≤ D.tolerance_epsilon := by
  have hT := sc.sc_T_lower_bound
  have h_t_pos_2 : 0 < sc.T := by linarith
  have hβ := g.beta_pos_x
  have h_key_result_3 : 0 < D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := hβ.trans_le D.signed_divisors.beta_le_complexity
  have hg : (modified_weights (D.signed_divisors.τ • u)).det = 1 := by simp [modified_weights, Matrix.det_fin_two]
  have hsq := (w.res p).dist_bound_scaled_diophantine_approx D.cur.D D.cur_k_ge_two (fun v' => (D.cur.hR v').le) hg
    (D.tau_scalar_map_eq u v huv) (D.cur_D_applied_to_toF u hu) (le_refl (2 * (D.signed_divisors.R₀ + 3)))
  have moller_column_decomposition := D.distance_bound_via_quadratic_inequality v dist_nonneg hsq
  have modular_difference_expression_derivative := D.dist_bound_beta_over_T_powers u hu hh V₀ v_bound hpr x hx
  have existence_special_eigenvector : matrix_step_filtration_foundations.scaled_y0 (D.scaled_y0 v) = matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations (D.scaled_y0 v)) := by simp [matrix_step_function_data_structure.scaled_y0, matrix_step_filtration_foundations.scaled_y0, matrix_to_pair, one_point_matrix_matrix_step_filtration_foundations]
  set A₀ : ℝ≥0 := D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal
  have hA₀ : (A₀ : ℝ) = D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := Real.coe_toNNReal _ h_key_result_3.le
  have h_a_ne_zero : A₀ ≠ 0 := by
    intro h; have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h; simp only [hA₀, NNReal.coe_zero] at this; linarith
  set elementary_transform_set := (w.res p).filtration_from_basis D.cur.D.prime_power_vanishing (matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations (D.scaled_y0 v)))
  set Af := (w.res p).field_map (((D.cur.k : ℝ≥0))⁻¹ • D.cur.D.prime_power_vanishing.box_sum_over_finite_set (matrix_to_pair (toF (𝔽 := L) (modified_weights (D.signed_divisors.τ • u)))))
  have e1 : D.def_height_bounds_and_constructions_2.box_sum_over_finite_set (D.scaled_y0 v) = A₀⁻¹ • (((D.cur.k : ℝ≥0))⁻¹ • elementary_transform_set) := by
    rw [matrix_step_function_data_structure.def_height_bounds_and_constructions_2, reduction_data_field_valuation_galois.scaled_section_eval, existence_special_eigenvector, smul_smul, mul_inv, mul_comm]
  have e2 : w.field_map p x = A₀⁻¹ • (A₀ • w.field_map p x) := by
    rw [smul_smul, inv_mul_cancel₀ h_a_ne_zero, one_smul]
  rw [e1, e2, normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_inv, hA₀]
  have distance_triangle_ineq : dist (((D.cur.k : ℝ≥0))⁻¹ • elementary_transform_set) (A₀ • w.field_map p x) ≤
      g.β / sc.T ^ 9 + (g.β / sc.T ^ 9 + g.β / sc.T ^ 100) := by
    calc _ ≤ dist (((D.cur.k : ℝ≥0))⁻¹ • elementary_transform_set) Af + dist Af (A₀ • w.field_map p x) := dist_triangle _ _ _
      _ ≤ _ := by rw [dist_comm] at moller_column_decomposition; linarith
  have bound_le_t : g.β / D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ 1 := (div_le_one h_key_result_3).2 D.signed_divisors.beta_le_complexity
  have lam_ge_hundred : 1 / sc.T ^ 100 ≤ 1 / sc.T ^ 9 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_sub_ne_zero : (0 : ℝ) ≤ 1 / sc.T ^ 9 := by positivity
  calc D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function⁻¹ * dist (((D.cur.k : ℝ≥0))⁻¹ • elementary_transform_set) (A₀ • w.field_map p x)
      ≤ D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function⁻¹ * (g.β / sc.T ^ 9 + (g.β / sc.T ^ 9 + g.β / sc.T ^ 100)) :=
        mul_le_mul_of_nonneg_left distance_triangle_ineq (inv_nonneg.2 h_key_result_3.le)
    _ = g.β / D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * (2 * (1 / sc.T ^ 9) + 1 / sc.T ^ 100) := by field_simp; ring
    _ ≤ 1 * (2 * (1 / sc.T ^ 9) + 1 / sc.T ^ 9) := by gcongr
    _ ≤ D.tolerance_epsilon := by
      rw [matrix_step_function_data_structure.tolerance_epsilon, show (-9 : ℤ) = -((9 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← one_div]
      linarith

theorem height_inequality_scaled (u : 𝓞 L) (hu : ∀ v', D.signed_divisors.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.signed_divisors.τ • u) = p.1.ι (D.signed_divisors.τ • D.ul v)) (V₀ : saturation_set → 𝓞 L) (v_bound : Loc V₀)
    (hpr : probability_x (fun o => V₀ o ≠ D.signed_divisors.V none o + u * D.signed_divisors.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.good_reduction_element sc D.signed_divisors.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.signed_divisors.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) :
    t * p_adic_norm_formula (w.field_map p x) ^ 2 - t * (p_adic_norm_formula (w.field_map p x) + 1) * sc.T ^ (-8 : ℤ) ≤ martingale_type_via_monotone_linear_growth.derivation_image (D.scaled_y0 v) (t • w.field_map p x) D.def_height_bounds_and_constructions_2 := by
  have hT := sc.sc_T_lower_bound
  have hβ := g.beta_pos_x
  have h_key_result_3 : 0 < D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := hβ.trans_le D.signed_divisors.beta_le_complexity
  have hg : (modified_weights (D.signed_divisors.τ • u)).det = 1 := by simp [modified_weights, Matrix.det_fin_two]
  have hA₀ : ((D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal : ℝ≥0) : ℝ) = D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := Real.coe_toNNReal _ h_key_result_3.le
  have ht' : t ≤ D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal := by
    rw [← NNReal.coe_le_coe, hA₀]; exact ht
  have h_k_pos : (0 : ℝ) < D.cur.k := by have := D.cur_k_ge_two; positivity
  have he := D.dist_bound_beta_over_T_powers u hu hh V₀ v_bound hpr x hx
  have hcon := (w.res p).bilinear_form_lower_bound_scaled_section_coefficient_bounds D.cur.D D.cur_k_ge_two (fun v' => (D.cur.hR v').le) D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal hg
    (D.tau_scalar_map_eq u v huv) (D.cur_D_applied_to_toF u hu) (le_refl (2 * (D.signed_divisors.R₀ + 3)))
    (D.ord v (2 * (D.signed_divisors.R₀ + 3))) he ht'
  refine le_trans ?_ hcon
  set f := D.cur.D.prime_power_vanishing.box_sum_over_finite_set (matrix_to_pair (toF (𝔽 := L) (modified_weights (D.signed_divisors.τ • u))))
  have rational_in_zmultiples_implies_zero : matrix_to_pair (toF (𝔽 := L) (modified_weights (D.signed_divisors.τ • u))) ≠ 0 := by
    rw [D.toF_tau_u u]; simp
  have apply_extension : p_adic_norm_formula ((w.res p).field_specialization_construction D.cur.D.prime_power_vanishing) = p_adic_norm_formula f := (w.res p).specialization_eq_scaled_section_coefficient_bounds_3 D.cur.D.prime_power_vanishing rational_in_zmultiples_implies_zero
  rw [apply_extension, hA₀]
  have hFa : D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * p_adic_norm_formula (w.field_map p x) - (g.β / sc.T ^ 9 + g.β / sc.T ^ 100) ≤ p_adic_norm_formula f / D.cur.k := by
    have h1 := matrix_reduction_relation.triangle_ineq_x (D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • w.field_map p x)
      ((w.res p).field_map (((D.cur.k : ℝ≥0))⁻¹ • f))
    rw [normed_smul_metric_space.norm_smul_nnreal, hA₀, ((w.res p).map_preserves_lattice_configuration_box_element_3 _).2, normed_smul_metric_space.norm_smul_nnreal, NNReal.coe_inv, NNReal.coe_natCast,
      dist_comm] at h1
    have h2 : (D.cur.k : ℝ)⁻¹ * p_adic_norm_formula f = p_adic_norm_formula f / D.cur.k := by rw [inv_mul_eq_div]
    linarith
  exact main_quadratic_bound_field_sieve_quadratic_bounds t.2 (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) hT hβ D.signed_divisors.beta_le_complexity D.cur_k_pow_60_le_T rfl rfl hFa

end matrix_step_function_data_structure

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds
