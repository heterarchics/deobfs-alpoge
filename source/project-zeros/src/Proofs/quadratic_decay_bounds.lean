module
public import Proofs.lattice_search_constructions
public import Proofs.lattice_pairing_reduction
public import Proofs.distance_squared_lattice_bounds
public import Proofs.prime_field_specialization
public import Proofs.reduction_map_commutes
public import Proofs.reduction_map_monotonicity
public import Proofs.rat_integral_functional
public import Proofs.projective_distance_sieve
public import Proofs.projection_norm_lipschitz

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.lattice_approximation_and_height_bounds.quadratic_and_decay_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.lattice_approximation_and_height_bounds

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
  have log_bound_8 : a ^ 2 * (X ^ 2 - (X + 1) * s) ≤ F ^ 2 - e * F := by nlinarith
  have heq : t * (N ^ 2 / k - Or - e * N) / (k * a ^ 2) = t * (F ^ 2 - e * F) / a ^ 2 - t * Or / (k * a ^ 2) := by
    rw [hF]; field_simp; ring
  have hleft : t * X ^ 2 - t * (X + 1) * s = t * (a ^ 2 * (X ^ 2 - (X + 1) * s)) / a ^ 2 := by
    field_simp
  rw [heq, hleft]
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left log_bound_8 ht) (sq_nonneg a)
  linarith

theorem beta_power_decay_bounds {β a T : ℝ} (hβ : 0 < β) (inductive_bound : β ≤ a) (hT : 100 ≤ T) :
    3 * (β / T ^ 9 + β / T ^ 100) ≤ a * T ^ (-8 : ℤ) ∧ 2 * (β / T ^ 9 + β / T ^ 100) ^ 2 ≤ a ^ 2 * T ^ (-8 : ℤ) := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have ha : 0 < a := lt_of_lt_of_le hβ inductive_bound
  rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  set u := (T ^ 8)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
  have h_sub_ne_zero : β / T ^ 9 = β * u / T := by rw [hu]; field_simp
  have quad_form_nonneg : β / T ^ 9 ≤ a * u / 100 := by
    rw [h_sub_ne_zero, div_le_div_iff₀ valuation_subring_integral (by norm_num)]
    have : β * 100 ≤ a * T := mul_le_mul inductive_bound hT (by norm_num) ha.le
    nlinarith
  have lam_ge_hundred : β / T ^ 100 ≤ β / T ^ 9 :=
    div_le_div_of_nonneg_left hβ.le (by positivity) (pow_le_pow_right₀ analytic_approx (by norm_num))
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
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p} (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S)

theorem quadratic_bound_geometric {Or : ℝ}
    (hOr : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q → S.res.integrated D.cur.D.mk_step_function_data OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.good_reduction_element sc (D.theta_automorphic_forms.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.theta_automorphic_forms.τ) (some (.inr ()), D.theta_automorphic_forms.τ))
      D.theta_automorphic_forms.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.theta_automorphic_forms.scaled_power_matrix) :
    t * norm_from_origin (S.residual_map x) ^ 2 - t * (norm_from_origin (S.residual_map x) + 1) * sc.T ^ (-8 : ℤ) - t * Or / (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix ^ 2) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (t • S.residual_map x) D.def_height_bounds_and_constructions_2 := by
  have hβ : 0 < g.β := g.beta_pos_x
  have h_key_result_3 : 0 < D.theta_automorphic_forms.scaled_power_matrix := lt_of_lt_of_le hβ D.theta_automorphic_forms.beta_le_complexity
  have ha₀ : ((D.theta_automorphic_forms.scaled_power_matrix.toNNReal : ℝ≥0) : ℝ) = D.theta_automorphic_forms.scaled_power_matrix := Real.coe_toNNReal _ h_key_result_3.le
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have from_membership : (1 : ℝ) < sc.T ^ 60 := one_lt_pow₀ (by linarith) (by norm_num)
  have hk : 2 ≤ D.cur.k := by
    rw [D.cur.hk]; exact Nat.lt_ceil.mpr (by exact_mod_cast from_membership)
  have h_k_le_d : (0 : ℝ) < D.cur.k := by exact_mod_cast (by omega : 0 < D.cur.k)
  set gl_int_to_matrix_R : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0] with hgm
  have det_bound_divisibility : gl_int_to_matrix_R.det = 1 := by simp [hgm, Matrix.det_fin_two]
  have hgx : gl_int_to_matrix_R.map p.1.ι = matrix_from_fin3 (OnePoint.infty : OnePoint (algebraic_closure_zmod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hgm, matrix_from_fin3]
  have hz : matrix_to_pair (toF gl_int_to_matrix_R : Matrix (Fin 2) (Fin 2) L) = (-1, 0) := by
    simp [hgm, matrix_to_pair, toF]
  have hoff : D.cur.D.twisted_all_steps_in_complement (matrix_to_pair (toF gl_int_to_matrix_R : Matrix (Fin 2) (Fin 2) L)) := by
    rw [hz]
    refine ⟨by simp, fun v => ?_⟩
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, D.cur.hg v, toF, upper_unipotent_matrix_field_valuation_galois]
  have hR : ∀ v, D.cur.D.R v ≤ D.theta_automorphic_forms.R₀ := fun v => (D.cur.hR v).le
  have integral_valued_implies_bounded_denominator : 2 * (D.theta_automorphic_forms.R₀ + 3) ≤ max (2 * (D.theta_automorphic_forms.R₀ + 3)) (2 * field_degree_bound_field_galois_approximation sc g) := le_max_left _ _
  have norm_inv_two_rat_le_one : 2 * field_degree_bound_field_galois_approximation sc g ≤ max (2 * (D.theta_automorphic_forms.R₀ + 3)) (2 * field_degree_bound_field_galois_approximation sc g) := le_max_right _ _
  have h_div_le_self_3 : t ≤ D.theta_automorphic_forms.scaled_power_matrix.toNNReal := by rw [← NNReal.coe_le_coe, ha₀]; exact ht
  have key := S.res.bilinear_form_lower_bound_scaled_section_coefficient_bounds (Φ := S.residual_map x) D.cur.D hk hR D.theta_automorphic_forms.scaled_power_matrix.toNNReal det_bound_divisibility hgx hoff integral_valued_implies_bounded_denominator
    (hOr _ norm_inv_two_rat_le_one) le_rfl h_div_le_self_3
  have hf : D.cur.D.mk_step_function_data.support_pair (matrix_to_pair (toF gl_int_to_matrix_R : Matrix (Fin 2) (Fin 2) L)) = D.cur.D.mk_step_function_data.support_pair (1, 0) := by
    rw [hz, show ((-1 : L), (0 : L)) = (-1 : L) • ((1 : L), (0 : L)) by simp,
      additive_combinatorics_sieve.distance_invariant_under_scaling D.cur.D _ (by norm_num)]
  have kernel_nonzero_2 : ((1 : L), (0 : L)) ≠ 0 := by simp
  have apply_extension : norm_from_origin (S.res.field_specialization_construction D.cur.D.mk_step_function_data) = norm_from_origin (D.cur.D.mk_step_function_data.support_pair (1, 0)) := S.res.specialization_eq_scaled_section_coefficient_bounds_3 _ kernel_nonzero_2
  rw [hf, apply_extension, ha₀] at key
  have hinf := D.cur.galois_approx_bound_4 x hx
  have h_sieve_weight_2 := D.cur.mean (1, 0) kernel_nonzero_2
  have h_bounded_dep_2 : (((D.cur.k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (D.cur.k : ℝ)⁻¹ := by simp
  have moller_column_decomposition : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.mk_step_function_data.support_pair (1, 0)) ((D.cur.k : ℝ≥0)⁻¹ • (D.cur.D.mk_step_function_data.support_pair (1, 0)).is_rat_of) ≤
      g.β / sc.T ^ 100 := by
    rw [normed_smul_metric_space.dist_smul_nnreal, h_bounded_dep_2, dist_comm, entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function.dist_eq_abs_val, inv_mul_le_iff₀ h_k_le_d]
    calc _ ≤ D.cur.k * g.β / sc.T ^ 100 := h_sieve_weight_2
      _ = _ := by ring
  have hd : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.mk_step_function_data.support_pair (1, 0)) (D.theta_automorphic_forms.scaled_power_matrix.toNNReal • x) ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have := dist_triangle ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.mk_step_function_data.support_pair (1, 0))
      ((D.cur.k : ℝ≥0)⁻¹ • (D.cur.D.mk_step_function_data.support_pair (1, 0)).is_rat_of) (D.theta_automorphic_forms.scaled_power_matrix.toNNReal • x)
    linarith
  have he1 : dist (S.res.field_map ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.mk_step_function_data.support_pair (1, 0))) (D.theta_automorphic_forms.scaled_power_matrix.toNNReal • S.residual_map x) ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have hs : D.theta_automorphic_forms.scaled_power_matrix.toNNReal • S.residual_map x = S.res.field_map (D.theta_automorphic_forms.scaled_power_matrix.toNNReal • x) :=
      (S.res.commutes_with_smul _ _).symm
    rw [hs]
    exact (S.res.dist_nonexpanding_under _ _).trans hd
  have hx0 : norm_from_origin x = norm_from_origin (S.residual_map x) := (S.res.restriction_preserves_invariants x).2.symm
  have h_norm_convergence : |norm_from_origin (D.cur.D.mk_step_function_data.support_pair (1, 0)) / D.cur.k - D.theta_automorphic_forms.scaled_power_matrix * norm_from_origin (S.residual_map x)| ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have h0 := abs_dist_sub_le ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.mk_step_function_data.support_pair (1, 0)) (D.theta_automorphic_forms.scaled_power_matrix.toNNReal • x) 0
    have e1 : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.mk_step_function_data.support_pair (1, 0)) 0 = norm_from_origin (D.cur.D.mk_step_function_data.support_pair (1, 0)) / D.cur.k := by
      change norm_from_origin ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.mk_step_function_data.support_pair (1, 0)) = _
      rw [normed_smul_metric_space.norm_smul_nnreal, h_bounded_dep_2]; ring
    have e2 : dist (D.theta_automorphic_forms.scaled_power_matrix.toNNReal • x) 0 = D.theta_automorphic_forms.scaled_power_matrix * norm_from_origin (S.residual_map x) := by
      change norm_from_origin (D.theta_automorphic_forms.scaled_power_matrix.toNNReal • x) = _
      rw [normed_smul_metric_space.norm_smul_nnreal, ha₀, hx0]
    rw [e1, e2] at h0
    exact h0.trans hd
  obtain ⟨h1, h2⟩ := beta_power_decay_bounds hβ D.theta_automorphic_forms.beta_le_complexity hT
  refine le_trans ?_ key
  exact quadratic_bound_inequality_quadratic_and_decay_bounds t.2 h_key_result_3 h_k_le_d (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) h_norm_convergence he1 h1 h2

end spectral_character_approximation.lattice_approximation_and_height_bounds.quadratic_and_decay_bounds
