module
public import Proofs.height_bounds_constructions
public import Proofs.distance_squared_lattice_bounds
public import Proofs.prime_field_specialization
public import Proofs.reduction_map_commutes
public import Proofs.vojta_integral_functional
public import Proofs.projective_distance_sieve
public import Proofs.projection_norm_lipschitz

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.quadratic_and_decay_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

theorem quadratic_bound_inequality_quadratic_and_decay_bounds {t a X N e ε k Or s : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hk : 0 < k) (hX : 0 ≤ X)
    (hN : 0 ≤ N) (h_norm_convergence : |N / k - a * X| ≤ ε) (he : e ≤ ε) (h1 : 3 * ε ≤ a * s) (h2 : 2 * ε ^ 2 ≤ a ^ 2 * s) :
    t * X ^ 2 - t * (X + 1) * s - t * Or / (k * a ^ 2) ≤ t * (N ^ 2 / k - Or - e * N) / (k * a ^ 2) := by
  set F := N / k with hF
  have hF0 : 0 ≤ F := div_nonneg hN hk.le
  obtain ⟨hl, hu⟩ := abs_le.mp h_norm_convergence
  have coeff_abs_le_x : 0 ≤ a * X := mul_nonneg ha.le hX
  have hsq : (a * X) ^ 2 - 3 * ε * (a * X) - 2 * ε ^ 2 ≤ F ^ 2 - ε * F := by
    nlinarith [mul_nonneg coeff_abs_le_x (by linarith : 0 ≤ F - a * X + ε), sq_nonneg (F - a * X - ε / 2), sq_nonneg ε]
  have heF : F ^ 2 - ε * F ≤ F ^ 2 - e * F := by nlinarith [mul_nonneg hF0 (sub_nonneg.mpr he)]
  have h3 : 3 * ε * (a * X) ≤ a * s * (a * X) := mul_le_mul_of_nonneg_right h1 coeff_abs_le_x
  have log_bound_2 : a ^ 2 * (X ^ 2 - (X + 1) * s) ≤ F ^ 2 - e * F := by nlinarith
  have heq : t * (N ^ 2 / k - Or - e * N) / (k * a ^ 2) = t * (F ^ 2 - e * F) / a ^ 2 - t * Or / (k * a ^ 2) := by
    rw [hF]; field_simp; ring
  have hleft : t * X ^ 2 - t * (X + 1) * s = t * (a ^ 2 * (X ^ 2 - (X + 1) * s)) / a ^ 2 := by
    field_simp
  rw [heq, hleft]
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left log_bound_2 ht) (sq_nonneg a)
  linarith

theorem beta_power_decay_bounds {β a T : ℝ} (hβ : 0 < β) (inductive_bound : β ≤ a) (hT : 100 ≤ T) :
    3 * (β / T ^ 9 + β / T ^ 100) ≤ a * T ^ (-8 : ℤ) ∧ 2 * (β / T ^ 9 + β / T ^ 100) ^ 2 ≤ a ^ 2 * T ^ (-8 : ℤ) := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx_3 : 1 ≤ T := by linarith
  have ha : 0 < a := lt_of_lt_of_le hβ inductive_bound
  rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  set u := (T ^ 8)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx_3)
  have h_sub_ne_zero : β / T ^ 9 = β * u / T := by rw [hu]; field_simp
  have quad_form_nonneg : β / T ^ 9 ≤ a * u / 100 := by
    rw [h_sub_ne_zero, div_le_div_iff₀ valuation_subring_integral (by norm_num)]
    have : β * 100 ≤ a * T := mul_le_mul inductive_bound hT (by norm_num) ha.le
    nlinarith
  have lam_ge_hundred : β / T ^ 100 ≤ β / T ^ 9 :=
    div_le_div_of_nonneg_left hβ.le (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by norm_num))
  have hε0 : 0 ≤ β / T ^ 9 + β / T ^ 100 := by positivity
  have hε : β / T ^ 9 + β / T ^ 100 ≤ a * u / 50 := by linarith
  have hau : 0 ≤ a * u := by positivity
  refine ⟨by linarith, ?_⟩
  have hsq : (β / T ^ 9 + β / T ^ 100) ^ 2 ≤ (a * u / 50) ^ 2 := pow_le_pow_left₀ hε0 hε 2
  have h_u_le_pow13 : u ^ 2 ≤ u := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h_u_le_pow13 (sq_nonneg a)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C] {p : transcendental_witness L}
  (D : field_construction_data_main_existence_theorem_3 w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p)

theorem quadratic_height_lower_bound {Or : ℝ}
    (hOr : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q → (w.res p).integrated D.cur.D.prime_power_vanishing OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.good_reduction_element sc (D.signed_divisors.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.signed_divisors.τ) (some (.inr ()), D.signed_divisors.τ))
      D.signed_divisors.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) :
    t * p_adic_norm_formula (w.field_map p x) ^ 2 - t * (p_adic_norm_formula (w.field_map p x) + 1) * sc.T ^ (-8 : ℤ) - t * Or / (D.cur.k * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function ^ 2) ≤
      martingale_type_via_monotone_linear_growth.derivation_image OnePoint.infty (t • w.field_map p x) D.def_height_bounds_and_constructions_2 := by
  have hβ : 0 < g.β := g.beta_pos_x
  have h_key_result_3 : 0 < D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := lt_of_lt_of_le hβ D.signed_divisors.beta_le_complexity
  have ha₀ : ((D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal : ℝ≥0) : ℝ) = D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := Real.coe_toNNReal _ h_key_result_3.le
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have from_membership : (1 : ℝ) < sc.T ^ 60 := one_lt_pow₀ (by linarith) (by norm_num)
  have hk : 2 ≤ D.cur.k := by
    rw [D.cur.hk]; exact Nat.lt_ceil.mpr (by exact_mod_cast from_membership)
  have h_k_le_d : (0 : ℝ) < D.cur.k := by exact_mod_cast (by omega : 0 < D.cur.k)
  set gl_int_to_matrix_R : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0] with hgm
  have differentiability_of_matrix_determinant : gl_int_to_matrix_R.det = 1 := by simp [hgm, Matrix.det_fin_two]
  have hgx : gl_int_to_matrix_R.map p.1.ι = one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint (algebraic_closure_zmod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hgm, one_point_matrix_matrix_step_filtration_foundations]
  have hz : matrix_to_pair (toF gl_int_to_matrix_R : Matrix (Fin 2) (Fin 2) L) = (-1, 0) := by
    simp [hgm, matrix_to_pair, toF]
  have hoff : D.cur.D.bounded_prime_predicate (matrix_to_pair (toF gl_int_to_matrix_R : Matrix (Fin 2) (Fin 2) L)) := by
    rw [hz]
    refine ⟨by simp, fun v => ?_⟩
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, D.cur.hg v, toF, modified_weights]
  have hR : ∀ v, D.cur.D.R v ≤ D.signed_divisors.R₀ := fun v => (D.cur.hR v).le
  have integral_valued_implies_bounded_denominator : 2 * (D.signed_divisors.R₀ + 3) ≤ max (2 * (D.signed_divisors.R₀ + 3)) (2 * field_degree_bound_field_galois_approximation sc g) := le_max_left _ _
  have norm_inv_two_rat_le_one : 2 * field_degree_bound_field_galois_approximation sc g ≤ max (2 * (D.signed_divisors.R₀ + 3)) (2 * field_degree_bound_field_galois_approximation sc g) := le_max_right _ _
  have h_div_le_self_3 : t ≤ D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal := by rw [← NNReal.coe_le_coe, ha₀]; exact ht
  have key := (w.res p).bilinear_form_lower_bound_scaled_section_coefficient_bounds (Φ := w.field_map p x) D.cur.D hk hR D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal differentiability_of_matrix_determinant hgx hoff integral_valued_implies_bounded_denominator
    (hOr _ norm_inv_two_rat_le_one) le_rfl h_div_le_self_3
  have hf : D.cur.D.prime_power_vanishing.box_sum_over_finite_set (matrix_to_pair (toF gl_int_to_matrix_R : Matrix (Fin 2) (Fin 2) L)) = D.cur.D.prime_power_vanishing.box_sum_over_finite_set (1, 0) := by
    rw [hz, show ((-1 : L), (0 : L)) = (-1 : L) • ((1 : L), (0 : L)) by simp,
      additive_combinatorics_sieve.distance_invariant_under_scaling D.cur.D _ (by norm_num)]
  have kernel_nonzero : ((1 : L), (0 : L)) ≠ 0 := by simp
  have apply_extension : p_adic_norm_formula ((w.res p).field_specialization_construction D.cur.D.prime_power_vanishing) = p_adic_norm_formula (D.cur.D.prime_power_vanishing.box_sum_over_finite_set (1, 0)) := (w.res p).specialization_eq_scaled_section_coefficient_bounds_3 _ kernel_nonzero
  rw [hf, apply_extension, ha₀] at key
  have hinf := D.cur.galois_approx_bound_4 x hx
  have h_sieve_weight_2 := D.cur.mean (1, 0) kernel_nonzero
  have h_bounded_dep : (((D.cur.k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (D.cur.k : ℝ)⁻¹ := by simp
  have moller_column_decomposition : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.prime_power_vanishing.box_sum_over_finite_set (1, 0)) ((D.cur.k : ℝ≥0)⁻¹ • (D.cur.D.prime_power_vanishing.box_sum_over_finite_set (1, 0)).is_rat_of) ≤
      g.β / sc.T ^ 100 := by
    rw [normed_smul_metric_space.dist_smul_nnreal, h_bounded_dep, dist_comm, entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_reduction_relation.dist_eq_abs_val, inv_mul_le_iff₀ h_k_le_d]
    calc _ ≤ D.cur.k * g.β / sc.T ^ 100 := h_sieve_weight_2
      _ = _ := by ring
  have hd : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.prime_power_vanishing.box_sum_over_finite_set (1, 0)) (D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x) ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have := dist_triangle ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.prime_power_vanishing.box_sum_over_finite_set (1, 0))
      ((D.cur.k : ℝ≥0)⁻¹ • (D.cur.D.prime_power_vanishing.box_sum_over_finite_set (1, 0)).is_rat_of) (D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x)
    linarith
  have he1 : dist ((w.res p).field_map ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.prime_power_vanishing.box_sum_over_finite_set (1, 0))) (D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • w.field_map p x) ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have hs : D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • w.field_map p x = (w.res p).field_map (D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x) :=
      ((w.res p).proj_smul_x _ _).symm
    rw [hs]
    exact (masking_structure.map_is_lipschitz_one_lattice_configuration_box_element w.tomasking_structure p _ _).trans hd
  have hx0 : p_adic_norm_formula x = p_adic_norm_formula (w.field_map p x) := (masking_structure.map_preserves_lattice_configuration_box_element_3 w.tomasking_structure p x).2.symm
  have h_norm_convergence : |p_adic_norm_formula (D.cur.D.prime_power_vanishing.box_sum_over_finite_set (1, 0)) / D.cur.k - D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * p_adic_norm_formula (w.field_map p x)| ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have h0 := abs_dist_sub_le ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.prime_power_vanishing.box_sum_over_finite_set (1, 0)) (D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x) 0
    have e1 : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.prime_power_vanishing.box_sum_over_finite_set (1, 0)) 0 = p_adic_norm_formula (D.cur.D.prime_power_vanishing.box_sum_over_finite_set (1, 0)) / D.cur.k := by
      change p_adic_norm_formula ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.prime_power_vanishing.box_sum_over_finite_set (1, 0)) = _
      rw [normed_smul_metric_space.norm_smul_nnreal, h_bounded_dep]; ring
    have e2 : dist (D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x) 0 = D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * p_adic_norm_formula (w.field_map p x) := by
      change p_adic_norm_formula (D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x) = _
      rw [normed_smul_metric_space.norm_smul_nnreal, ha₀, hx0]
    rw [e1, e2] at h0
    exact h0.trans hd
  obtain ⟨h1, h2⟩ := beta_power_decay_bounds hβ D.signed_divisors.beta_le_complexity hT
  refine le_trans ?_ key
  exact quadratic_bound_inequality_quadratic_and_decay_bounds t.2 h_key_result_3 h_k_le_d (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) h_norm_convergence he1 h1 h2

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.quadratic_and_decay_bounds
