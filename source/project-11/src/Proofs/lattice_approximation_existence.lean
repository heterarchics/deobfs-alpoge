import Proofs.approximation_property_lattice
import Proofs.perturbation_isometry_bounds
import Proofs.evaluation_lipschitz_scaling
import Proofs.submodule_vanishing_filter
import Proofs.approximation_threshold
import Proofs.approximation_exponent_algebra
import Proofs.renaming_approximate_coupling

open scoped NNReal BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous.lattice_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

def scalar_mul_preserves_properties : Prop :=
  ∀ {A : adelic_structure} (d : entropy_structure A) (y : A.M.F) (R : ℕ) (g : exists_renaming_subgroup), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R →
    A.finite_step_range_condition (g • y) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • y) R ∧ d.D (g • y) = d.D y

theorem scalar_mul_preserves_properties_proof : scalar_mul_preserves_properties := fun d _ _ g hF hI =>
  ⟨hF.map_scalar_mult g, asymptotic_bounds_and_scaling.group_action_preserves_predicate hI g, d.degree_invariant_under_torsor g hF⟩

def real_scalar_mul_properties : Prop :=
  ∀ {A : adelic_structure} (d : entropy_structure A) (y : A.M.F) (R k : ℕ), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R →
    A.finite_step_range_condition ((k : ℝ≥0) • y) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

theorem real_scalar_mul_properties_proof : real_scalar_mul_properties := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.depth_scalar_mul_exact (k : ℝ≥0) 0 y
  rw [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] at h
  rw [h, NNReal.coe_natCast]

def approximation_existence_lattice_approximation : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → locally_approximable_within_error (Z α) (z α) π → S.s_bound_2 + π + p ≤ 1 / 2 →
    ∃ y, A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (⌈(ξ : ℝ) * S.witness_exponent_floor⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.witness_reciprocal_log) * ((j : ℕ) + 1) * S.κ * z α + S.expr_a_scale_weighted_power_sum) ∧
      ∀ P ∈ S.prime_count_in_range, ∀ E, approximation_by_modular_encoding ((P : ℕ) ^ n) Z E p →
        dist (A.res_functorial_map P y) (S.construct_jacket_instance P E (Pi.single (α, j) ξ)) ≤ ξ * (S.expr_b_scale_weighted_power_sum + S.def_lambda_bound
            (S.s_bound_2 + π + p)) + 2

theorem approximation_existence_main_theorem : approximation_existence_lattice_approximation := by
  intro A d n S σ _ _ Z z π p α j ξ hz morphism_evaluation_at_points hp
  obtain ⟨g, hg⟩ := prove_single_variable_renaming_bound (Z α) (z α) π morphism_evaluation_at_points (S.sizes_nonneg _ hz)
  obtain ⟨fL, lL, lie_algebra_map_abbrev, hL⟩ := S.lift_spec (z α) hz j
  obtain ⟨y, successor_x, vanishing_on_invertible_R_matrices, ny, ly⟩ := asymptotic_bounds_and_scaling.kernel_eq_image_pi_smul d (fL.map_scalar_mult g) ξ
  refine ⟨y, successor_x, ly _ (asymptotic_bounds_and_scaling.group_action_preserves_predicate lL g), ?_, fun P hP E hE => ?_⟩
  · rw [d.degree_invariant_under_torsor g fL] at vanishing_on_invertible_R_matrices
    exact vanishing_on_invertible_R_matrices.trans (mul_le_mul_of_nonneg_left lie_algebra_map_abbrev ξ.coe_nonneg)
  have hζ := S.minkowski_axiom P hP
  obtain ⟨E₀, h_disjoint_surj_2, h_exists_e⟩ := hL P hP
  have loc : Loc (probabilistic_independence_bounds.shifted_exp_index (z α) 0) := ⟨_, probabilistic_independence_bounds.depends_on_finite_set_probabilistic_independence_bounds_2 (z α) 0⟩
  have hoff : disagreement_probability_le (apply_function_to_family g
      fun _ : Unit => probabilistic_independence_bounds.shifted_exp_index (z α) 0) (fun _ : Unit => Z α) π := by
    simpa [disagreement_probability_le, apply_function_to_family] using hg
  have h_approx_condition := height_shift_under_equivalence_holds _ _ _ _ _ _ (proof_group_action_invariance _ _ _ _ h_disjoint_surj_2 (fun _ => loc) g) hoff
  have of_target := perturbation_stability_proof S (fun _ : Unit => Z α) P (fun u => loc_rename g (E₀ u))
    (E ∘ zeta_function_truncation.only α) (S.s_bound_2 + π) p (Pi.single ((), j) 1) hP h_approx_condition
    (proof_embedding_invariance _ _ _ _ hE (zeta_function_truncation.only α)) (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul, ← hζ.r_equivariance_under_sl2z E₀ _ g h_disjoint_surj_2.1] at of_target
  have aeval_scaling_homogeneous_norm_and_integral_dependence : S.construct_jacket_instance P E (Pi.single (α, j) ξ) = ξ • S.construct_jacket_instance P E (Pi.single (α, j) 1) := by
    rw [← hζ.smul E ξ _ hE.1, ← Pi.single_smul, smul_eq_mul, mul_one]
  have h_main_bound_2 : A.res_functorial_map P (ξ • A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g (S.lift (z α) j)) =
      ξ • (A.res P).map_scalar_mult g (A.res_functorial_map P (S.lift (z α) j)) := by
    rw [adelic_structure.proj_smul_x, adelic_structure.equivariant_under_to]
  have h_approx_bound_6 : dist (A.res_functorial_map P y) (A.res_functorial_map P (ξ • A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g (S.lift (z α) j))) ≤ 2 :=
    ((adelic_structure.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul _ _).trans (by simpa using ny)
  have hiso : dist ((A.res P).map_scalar_mult g (A.res_functorial_map P (S.lift (z α) j))) (g • S.construct_jacket_instance P E₀ (Pi.single ((), j)
      1))
      ≤ S.expr_b_scale_weighted_power_sum := by
    rwa [admissible_structure_entropy_decomposition_determinant.admissible_smul_unfold, ((A.res P).action_isometry_admissible_group_action g).dist_eq]
  have log_height_bound : dist ((A.res P).map_scalar_mult g (A.res_functorial_map P (S.lift (z α) j))) (S.construct_jacket_instance P E (Pi.single (α, j) 1))
      ≤ S.expr_b_scale_weighted_power_sum + S.def_lambda_bound (S.s_bound_2 + π + p) := by
    rw [zeta_function_truncation.zeta_single_decompose hζ hE.1 (α, j) 1]
    exact (dist_triangle _ _ _).trans (add_le_add hiso of_target)
  calc dist (A.res_functorial_map P y) (S.construct_jacket_instance P E (Pi.single (α, j) ξ))
      ≤ 2 + ξ * (S.expr_b_scale_weighted_power_sum + S.def_lambda_bound (S.s_bound_2 + π + p)) := by
        refine (dist_triangle _ (A.res_functorial_map P (ξ • A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g (S.lift (z α) j))) _).trans
          (add_le_add h_approx_bound_6 ?_)
        rw [h_main_bound_2, aeval_scaling_homogeneous_norm_and_integral_dependence, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
        exact mul_le_mul_of_nonneg_left log_height_bound ξ.coe_nonneg
    _ = ξ * (S.expr_b_scale_weighted_power_sum + S.def_lambda_bound (S.s_bound_2 + π + p)) + 2 := add_comm _ _

def main_existence_statement_lattice_approximation : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ locally_approximable_within_error (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.witness_exponent_floor⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.sum_abs_finset → S.s_bound_2 + π + p ≤ 1 / 2 →
    ∃ y, A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (Fintype.card (σ × Fin n) * r) ∧
        d.D y ≤ weighted_sum_with_bound S z a ∧
      divisibility_pair S Z a y
          ((∑ x, (a x : ℝ)) * (S.expr_b_scale_weighted_power_sum + S.def_lambda_bound (S.s_bound_2 + π + p)) + Fintype.card (σ ×
              Fin n) *
              (2 + S.beta_real_definition)) p
        (2 * weighted_sum_with_bound S z a / S.η)

theorem main_existence_proof_lattice_approximation : main_existence_statement_lattice_approximation := by
  intro A d n S σ _ _ Z z π p a r morphism_evaluation_at_points hr hcard hπ
  choose y successor_x ly dyadic_divisibility ry using fun x : σ × Fin n =>
    approximation_existence_main_theorem S Z z π p x.1 x.2 (a x) (morphism_evaluation_at_points x.1).1 (morphism_evaluation_at_points x.1).2 hπ
  obtain ⟨Y, err, core_W_prime_M_F, hY⟩ := growth_sequence_moments.good_tuple_existence d y S.height_basic_properties_hold (r := r) S.sum_abs_ge_one successor_x
    (fun x => (ly x).weight_dominate (hr x)) Finset.univ (by rwa [Finset.card_univ])
  rw [Finset.card_univ] at core_W_prime_M_F
  have hD : ∑ x, d.D (y x) + Fintype.card (σ × Fin n) * (2 * S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^
      2) ≤
      weighted_sum_with_bound S z a := by
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => dyadic_divisibility x
    rw [weighted_sum_with_bound]
    linarith
  obtain ⟨B, hB, cone_satisfaction⟩ := approx_from_weighted_log_sum_multivariate_polynomial_homogeneous_3 S err (weighted_sum_with_bound S z a) S.η
    hY.sc9_nonneg S.h_eta_pos_3 fun s => by
      have := hY.height s
      rw [Finset.card_univ] at this
      linarith [d.depth_nonnegative hY.fin]
  refine ⟨Y, hY.fin, core_W_prime_M_F, ?_, B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero, Finset.card_univ] at h0
    linarith
  have hζ := S.minkowski_axiom P hP
  have zeta_nonneg : S.construct_jacket_instance P E 0 = 0 := by
    simpa using hζ.smul E 0 0 hE.1
  have h_main_bound_2 := hY.red P (fun w => S.construct_jacket_instance P E w) (fun x => Pi.single x (a x)) zeta_nonneg
    fun u v => hζ.add E u v hE.1
  rw [Finset.univ_sum_single a, Finset.card_univ] at h_main_bound_2
  have log_height_bound : ∑ x, dist (A.res_functorial_map P (y x)) (S.construct_jacket_instance P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.expr_b_scale_weighted_power_sum + S.def_lambda_bound (S.s_bound_2 + π + p)) + Fintype.card (σ × Fin n)
          * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.sum_abs_finset : ℝ) * err P) ≤ S.beta_real_definition :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (cone_satisfaction P hP theta_in_nonunits) (by positivity))
  calc dist (A.res_functorial_map P Y) (S.construct_jacket_instance P E a) ≤ _ := h_main_bound_2
    _ ≤ _ := add_le_add log_height_bound (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
    _ = _ := by ring

end multivariate_polynomial_homogeneous.lattice_approximation
