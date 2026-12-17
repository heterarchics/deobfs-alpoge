import Proofs.step_function_degree_bounds
import Proofs.aux_hypothesis_bundle

open scoped NNReal
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

namespace parameter_data_structure
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {K : parameter_data_structure d n}
  {σ : Type} [Fintype σ] [DecidableEq σ]


private theorem instance_ring_hom : lattice_approximation.monotone_in_error_params := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := lattice_approximation.main_conjunction_holds_lattice_approximation; exact h

private theorem instance_add_monoid_hom : lattice_approximation.group_action_transforms_system := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      lattice_approximation.main_conjunction_holds_lattice_approximation; exact h

private theorem instance_mul_hom : lattice_approximation.parameter_shift_decreases_p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      lattice_approximation.main_conjunction_holds_lattice_approximation; exact h

private theorem instance_monoid_hom : lattice_approximation.pairwise_weighted_sum_property := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := lattice_approximation.main_conjunction_holds_lattice_approximation; exact h

private theorem instance_add_hom : lattice_approximation.bound_restriction_to_embedding := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      lattice_approximation.main_conjunction_holds_lattice_approximation
  exact h

private theorem instance_semiring_hom : lattice_approximation.lattice_sum_closure_prop := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    lattice_approximation.main_conjunction_holds_lattice_approximation
  exact h

private theorem instance_add_monoid_hom_class : lattice_approximation.bound_scaling_property := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    lattice_approximation.main_conjunction_holds_lattice_approximation
  exact h

private theorem instance_ring_hom_class : lattice_approximation.lattice_distance_approximation_prop := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    lattice_approximation.main_conjunction_holds_lattice_approximation
  exact h

private theorem lattice_single_point_bound_base_case : lattice_approximation.lattice_single_point_bound_prop := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    lattice_approximation.main_conjunction_holds_lattice_approximation
  exact h

private theorem lattice_bilinear_form_base_case_two : lattice_approximation.lattice_bilinear_form_approximation_prop := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    h, -⟩ := lattice_approximation.main_conjunction_holds_lattice_approximation
  exact h

private theorem shifted_evaluation_property_base_case_three : lattice_approximation.shifted_evaluation_property :=
    lattice_approximation.main_conjunction_holds_lattice_approximation.1

private theorem surjective_lift_auxiliary_bound : group_action_approximation.surjective_lift_prop := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := group_action_approximation.auxiliary_result_from_hypothesis_bundle main_hypothesis_holds_multivariate_polynomial_homogeneous_3 hypotheses_bundle_holds
      lattice_approximation.main_conjunction_holds_lattice_approximation; exact h

private theorem monotone_in_p_decaying_lambda_parameters {S : siegel_lemma_data_multivariate_polynomial_homogeneous d n} {Z : σ → integer_field_index} {p p' m : ℝ} (morphism_evaluation_at_points :
    lattice_approximation.siegel_lemma_approximation_property S Z p m)
    (hp : p ≤ p') : lattice_approximation.siegel_lemma_approximation_property S Z p' m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_approx_monotone, -⟩ :=
    main_hypothesis_holds_multivariate_polynomial_homogeneous_3
  obtain ⟨B, hB, hW⟩ := morphism_evaluation_at_points
  exact ⟨B, hB, fun P hP theta_in_nonunits => (hW P hP theta_in_nonunits).imp fun E hE => h_approx_monotone _ Z E p p' hE hp⟩

private theorem invariant_under_group_action_decaying_lambda_parameters {S : siegel_lemma_data_multivariate_polynomial_homogeneous d n} {Z : σ → integer_field_index} {p m : ℝ} (morphism_evaluation_at_points :
    lattice_approximation.siegel_lemma_approximation_property S Z p m)
    (hL : ∀ α, Loc (Z α)) (g : exists_renaming_subgroup) : lattice_approximation.siegel_lemma_approximation_property S (apply_function_to_family g Z) p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_eval_property, -⟩ := main_hypothesis_holds_multivariate_polynomial_homogeneous_3
  obtain ⟨B, hB, hW⟩ := morphism_evaluation_at_points
  exact ⟨B, hB, fun P hP theta_in_nonunits => (hW P hP theta_in_nonunits).elim fun E hE => ⟨_, h_eval_property _ Z E p hE hL g⟩⟩

private theorem perturbation_shifts_p {S : siegel_lemma_data_multivariate_polynomial_homogeneous d n} {Z Z' : σ → integer_field_index} {p m π : ℝ} (morphism_evaluation_at_points :
    lattice_approximation.siegel_lemma_approximation_property S Z p m)
    (hZ' : disagreement_probability_le Z Z' π) : lattice_approximation.siegel_lemma_approximation_property S Z' (p + π) m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, eval_linear_fiber_at_infinity, -⟩ := main_hypothesis_holds_multivariate_polynomial_homogeneous_3
  obtain ⟨B, hB, hW⟩ := morphism_evaluation_at_points
  exact ⟨B, hB, fun P hP theta_in_nonunits => (hW P hP theta_in_nonunits).imp fun E hE => eval_linear_fiber_at_infinity _ Z Z' E p π hE hZ'⟩

private theorem trivial_relation_zero (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (Z : σ → integer_field_index) (p m : ℝ) (hm : 0 ≤ m) :
    lattice_approximation.divisibility_pair S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.minkowski_axiom P hP).smul E 0 0 hE.1
  simp only [_root_.smul_zero, normed_smul_metric_space.zero_smul'] at hζ
  have hr := adelic_structure.proj_smul_x P (0 : ℝ≥0) (0 : A.M.F)
  simp only [normed_smul_metric_space.zero_smul'] at hr
  simp [hζ, hr]

theorem representative_condition.mono (h : K.parameter_constraints_decaying_lambda_parameters) {Z : σ → integer_field_index} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' : ℝ} {i i' c c' : ℕ} (hy : K.representative_condition Z a y e i c) (he : e ≤ e') (hi : i' ≤ i)
    (hc : c ≤ c') : K.representative_condition Z a y e' i' c' :=
  ⟨hy.1.mono h hc, instance_ring_hom _ _ _ _ _ _ _ _ _ _ hy.2 he
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h.normalized_squared_norm.1.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.lattice_mu_nonneg)⟩

theorem representative_condition.smul (h : K.parameter_constraints_decaying_lambda_parameters) {Z : σ → integer_field_index} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (g : exists_renaming_subgroup) (morphism_evaluation_at_points : ∀ α, Loc (Z α)) (hy : K.representative_condition Z a y e i c) :
    K.representative_condition (apply_function_to_family g Z) a (g • y) e i c :=
  ⟨hy.1.smul h g, instance_add_monoid_hom _ _ _ _ _ _ _ g hy.2 (instance_monoid_hom K.level a).1 morphism_evaluation_at_points⟩

theorem representative_condition.decrease_index_under_perturbation (h : K.parameter_constraints_decaying_lambda_parameters) {Z Z' : σ → integer_field_index} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i c : ℕ} (morphism_evaluation_at_points : disagreement_probability_le Z Z' K.π) (hy : K.representative_condition Z a y e (i + 1) c) :
    K.representative_condition Z' a y e i c := by
  refine ⟨hy.1, ?_⟩
  have h' := instance_mul_hom _ _ _ _ _ _ _ Z' K.π hy.2 morphism_evaluation_at_points
  rwa [Nat.cast_succ, add_one_mul, add_sub_cancel_right] at h'

theorem representative_condition.partial_sum_in_set (h : K.parameter_constraints_decaying_lambda_parameters) {Z : σ → integer_field_index} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i c c' : ℕ} (hy : K.representative_condition Z a y e i c)
    (hy' : K.representative_condition Z b y' e' i c') (hc : c + c' ≤ K.Q ^ 60) :
    K.representative_condition Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1) := by
  have ideal_restriction_norm_bound := hy.1.low h ((Nat.le_add_right c c').trans hc)
  have low_bound_apply := hy'.1.low h ((Nat.le_add_left c' c).trans hc)
  refine ⟨hy.1.partial_sum_in_set h hy'.1 hc, instance_ring_hom _ _ _ _ _ _ _ _ _ _
    (instance_semiring_hom _ _ _ _ _ _ _ _ _ _ _ hy.2 hy'.2 ideal_restriction_norm_bound low_bound_apply) ?_ le_rfl ?_⟩
  · linarith [h.level_le_one]
  · push_cast
    linarith [h.sieve_constant.2.1]

theorem representative_condition.le_integer_shift (h : K.parameter_constraints_decaying_lambda_parameters) {Z : σ → integer_field_index} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (N : ℕ) (hy : K.representative_condition Z a y e i c) :
    K.representative_condition Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c) := by
  have hrep := instance_add_monoid_hom_class _ _ _ _ _ _ _ (N : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  refine ⟨(hy.1.le_integer_shift h N).mono h (Nat.mul_le_mul_right c N.le_succ),
    instance_ring_hom _ _ _ _ _ _ _ _ _ _ hrep le_rfl le_rfl ?_⟩
  have := mul_nonneg (mul_nonneg N.cast_nonneg c.cast_nonneg) h.lattice_mu_nonneg
  push_cast
  linarith

theorem representative_condition.single_count_scalar_k (h : K.parameter_constraints_decaying_lambda_parameters) {Z : σ → integer_field_index} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i : ℕ} (hs : K.base_good_point y) (hy : K.representative_condition Z a y e i 1) :
    K.representative_condition Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1 := by
  have hrep := instance_add_monoid_hom_class _ _ _ _ _ _ _ (K.k : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  exact ⟨hs.scaled_element_has_small_height_one h hy.1.1, hrep⟩

theorem zero_input_trivial (h : K.parameter_constraints_decaying_lambda_parameters) (Z : σ → integer_field_index) (i : ℕ) : K.representative_condition Z 0 0 0 i 0 :=
  ⟨zero_has_small_height_zero h, trivial_relation_zero _ _ _ _ (by simp)⟩

theorem representative_condition.injective_reindexing (h : K.parameter_constraints_decaying_lambda_parameters) {τ : Type} [Fintype τ] [DecidableEq τ] {f : τ → σ}
    {Z : σ → integer_field_index} {a : σ × Fin n → ℝ≥0} {b : τ × Fin n → ℝ≥0} {y : A.M.F} {e : ℝ} {i c : ℕ}
    (hf : Function.Injective f) (hab : ∀ β j, a (f β, j) = b (β, j))
    (ha : ∀ x, x.1 ∉ Set.range f → a x = 0) (hy : K.representative_condition (Z ∘ f) b y e i c) :
    K.representative_condition Z a y e i c := by
  have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
  refine ⟨hy.1, instance_add_hom _ ⟨f, hf⟩ _ _ _ _ _ _ ?_ ha⟩
  change lattice_approximation.divisibility_pair K.level (Z ∘ f)
      (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
  rw [hb]
  exact hy.2

theorem representative_condition.scaled_level_bound_from_approximation (h : K.parameter_constraints_decaying_lambda_parameters) {Z : σ → integer_field_index} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (hy : K.representative_condition Z a y e i c) :
    group_action_approximation.uniform_approx_condition K.level Z y e (i * K.π) (c * K.μ) := by
  have hs := surjective_lift_auxiliary_bound K.level Z Z _ y e _ _ 0 (fun _ => AddMonoidHom.id _) hy.2
    (instance_monoid_hom K.level a).1 ⟨∅, by simp, fun _ _ _ => ⟨fun x => ⟨x, rfl⟩, fun _ => rfl⟩⟩
  rwa [add_zero] at hs

theorem level_bound_and_transfer_existence (h : K.parameter_constraints_decaying_lambda_parameters) {Z Z' : σ → integer_field_index} {z : σ → ℝ} (g : exists_renaming_subgroup)
    (morphism_evaluation_at_points : gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z 0) (hz : ∀ α, K.dist_approx ≤ z α) (hcard : Fintype.card σ ≤ K.Q ^ 15) :
    lattice_approximation.siegel_lemma_approximation_property K.level Z K.π 0 ∧ lattice_approximation.siegel_lemma_approximation_property K.level Z (10 * K.π) 0 ∧
      (disagreement_probability_le (apply_function_to_family g Z) Z' K.π → lattice_approximation.siegel_lemma_approximation_property K.level Z' (10 * K.π) 0) := by
  have hsum : ∑ α, 2 * Real.exp (n * K.level.homog_poly_degree - z α) ≤ K.π := calc
    _ ≤ ∑ _α : σ, 2 * Real.exp (n * K.level.homog_poly_degree - K.dist_approx) :=
        Finset.sum_le_sum fun α _ => by have := hz α; gcongr
    _ = Fintype.card σ * (2 * Real.exp (n * K.level.homog_poly_degree - K.dist_approx)) := by simp
    _ ≤ 100 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.level.homog_poly_degree - K.dist_approx) := by
        have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
        nlinarith [Real.exp_pos (n * K.level.homog_poly_degree - K.dist_approx), h.Q_pow_positive 15]
    _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.homog_poly_degree - K.dist_approx) := by
        gcongr; exact h.Q_pow_gap_exceeds_100 (by norm_num)
    _ ≤ K.π := h.normalized_squared_norm.2.2
  have hπ := h.normalized_squared_norm.1
  have h₁ : lattice_approximation.siegel_lemma_approximation_property K.level Z K.π 0 := monotone_in_p_decaying_lambda_parameters (shifted_evaluation_property_base_case_three K.level Z z 0
      morphism_evaluation_at_points) (by linarith)
  exact ⟨h₁, monotone_in_p_decaying_lambda_parameters h₁ (by linarith),
    fun hZ' => monotone_in_p_decaying_lambda_parameters (perturbation_shifts_p (invariant_under_group_action_decaying_lambda_parameters h₁ morphism_evaluation_at_points.1 g) hZ') (by linarith)⟩

theorem representative_condition.approximation_distance_estimates (h : K.parameter_constraints_decaying_lambda_parameters) {Z : σ → integer_field_index} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i i' c c' : ℕ} (morphism_evaluation_at_points : lattice_approximation.siegel_lemma_approximation_property K.level Z (10 * K.π) 0)
    (hy : K.representative_condition Z a y e i c) (hy' : K.representative_condition Z b y' e' i' c') (hi : 10 ≤ i)
    (hi' : 10 ≤ i') (hc : c + c' ≤ K.Q ^ 59) :
    |dist y y' - lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level a b| ≤ e + e' + 1 ∧
      |inner_product_form y.shift_by_neg_mean y'.shift_by_neg_mean - lattice_approximation.bilinear_form_sum_lattice_approximation K.level (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
        e * lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level b 0 + e' * (lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level a 0 + 2 *
            e) + 1 ∧
      |norm_from_origin y.shift_by_neg_mean - lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level a 0| ≤ e ∧ |y.step_mean| ≤ e ∧
          lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level a a = 0 := by
  have hμ := h.lattice_mu_nonneg
  have c_le_pow : c + c' ≤ K.Q ^ 60 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [h.q_lower_bound]) (by norm_num))
  have sieve_card_bound : (c : ℝ) * K.μ + c' * K.μ + 0 + K.level.alpha_real_definition < K.level.prime_count_in_range.card := by
    refine h.x_lt_card_of_le_q60_mu ?_
    have h_basis_ext : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have hQ := h.Q_pow_gap_exceeds_100 (i := 59) (j := 60) (by norm_num)
    push_cast at h_basis_ext
    nlinarith [h.sieve_constant.2.1, h.Q_pow_ge_one 59]
  have h_card_positive : (c : ℝ) * K.μ + 0 < K.level.prime_count_in_range.card := by
    nlinarith [h.sieve_constant.1, c'.cast_nonneg (α := ℝ)]
  have h_card_pos : (c' : ℝ) * K.μ + 0 < K.level.prime_count_in_range.card := by
    nlinarith [h.sieve_constant.1, c.cast_nonneg (α := ℝ)]
  have ideal_restriction_norm_bound := hy.1.low h ((Nat.le_add_right c c').trans c_le_pow)
  have low_bound_apply := hy'.1.low h ((Nat.le_add_left c' c).trans c_le_pow)
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ j * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h.normalized_squared_norm.1.le
  have r : lattice_approximation.divisibility_pair K.level Z a y e (10 * K.π) (c * K.μ) :=
    instance_ring_hom _ _ _ _ _ _ _ _ _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : lattice_approximation.divisibility_pair K.level Z b y' e' (10 * K.π) (c' * K.μ) :=
    instance_ring_hom _ _ _ _ _ _ _ _ _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := instance_ring_hom_class _ _ _ _ _ _ _ _ _ _ _ _ r r' ideal_restriction_norm_bound low_bound_apply morphism_evaluation_at_points sieve_card_bound
  have hI := lattice_bilinear_form_base_case_two _ _ _ _ _ _ _ _ _ _ _ _ r r' ideal_restriction_norm_bound low_bound_apply morphism_evaluation_at_points sieve_card_bound
  have hN := lattice_single_point_bound_base_case _ _ _ _ _ _ _ _ r morphism_evaluation_at_points h_card_positive
  have hN' := lattice_single_point_bound_base_case _ _ _ _ _ _ _ _ r' morphism_evaluation_at_points h_card_pos
  have pred_trace := h.level_le_one
  have trace_eq_g : 0 ≤ K.level.beta_real_definition := Real.sqrt_nonneg _
  have coroot_commutes_with_other_e : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : norm_from_origin y ≤ lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans
      (by linarith), hI.trans ?_, hN.2.1, hN.2.2,
      by simp [lattice_approximation.sqrt_bilinear_difference_lattice_approximation, lattice_approximation.bilinear_form_sum_lattice_approximation]⟩
  nlinarith [mul_le_mul_of_nonneg_left hny coroot_commutes_with_other_e]

end parameter_data_structure

end multivariate_polynomial_homogeneous.scale_params
