module

public import Proofs.witt_vector_modular_forms
public import Proofs.binomial_triangular_matrix
public import Proofs.det_truncation_invariance
public import Proofs.gauge_function_additivity
public import Proofs.cone_partition_integral

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction.gl2_action_invariance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix spectral_character_approximation.cone_evaluation_bounds

section heights_valuations_kahler
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K} [DecidableEq K]

theorem action_fixes_base_point_gl2_action_invariance (γ : GL (Fin 2) K) (z : M.F) : (martingale_type_via_monotone_linear_growth.c_of_sub_eval Λ z).gamma_order_equiv γ = martingale_type_via_monotone_linear_growth.c_of_sub_eval Λ z := by
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  simp only [martingale_type_via_monotone_linear_growth.gamma_order_equiv, martingale_type_via_monotone_linear_growth.c_of_sub_eval, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
  exact type_c.ext fun s => rfl

theorem pairing_invariant_under_action (γ : GL (Fin 2) K) (z : M.F) (ξ : martingale_type_via_monotone_linear_growth Λ M) :
    inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval Λ z) (ξ.gamma_order_equiv γ) = inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval Λ z) ξ := by
  have h := (martingale_type_via_monotone_linear_growth.gl_action_invariance_martingale_evaluation_projection_properties_3 (martingale_type_via_monotone_linear_growth.c_of_sub_eval Λ z) ξ OnePoint.infty z γ).1
  rwa [action_fixes_base_point_gl2_action_invariance] at h

theorem norm_squared_invariant_under_action (γ : GL (Fin 2) K) (ξ : martingale_type_via_monotone_linear_growth Λ M) : norm_from_origin (ξ.gamma_order_equiv γ) ^ 2 = norm_from_origin ξ ^ 2 := by
  rw [← normed_smul_metric_space.norm_sq_eq_sq_norm, ← normed_smul_metric_space.norm_sq_eq_sq_norm]
  exact (martingale_type_via_monotone_linear_growth.gl_action_invariance_martingale_evaluation_projection_properties_3 ξ ξ OnePoint.infty 0 γ).1

theorem invariant_under_action_gl2_action_invariance (γ : GL (Fin 2) K) (ξ : martingale_type_via_monotone_linear_growth Λ M) : (ξ.gamma_order_equiv γ).residual_half_max = ξ.residual_half_max :=
  (martingale_type_via_monotone_linear_growth.gl_action_invariance_martingale_evaluation_projection_properties_3 ξ ξ OnePoint.infty 0 γ).2.1

theorem gamma_equiv_transform (γ : GL (Fin 2) K) (ξ : martingale_type_via_monotone_linear_growth Λ M) (s : OnePoint K) (z : M.F) :
    martingale_type_via_monotone_linear_growth.lipschitz_extension s z (ξ.gamma_order_equiv γ) = martingale_type_via_monotone_linear_growth.lipschitz_extension (γ • s) z ξ :=
  (martingale_type_via_monotone_linear_growth.gl_action_invariance_martingale_evaluation_projection_properties_3 ξ ξ s z γ).2.2

end heights_valuations_kahler

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}

theorem onepoint_coe_some_gl2_action_invariance (w : ℤ) : option_int_type.def_height_bounds_and_constructions_3 p (some w) = ((w : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
  simp [option_int_type.def_height_bounds_and_constructions_3, option_int_type.mk_word, onepoint_embedding_zmodp_to_k]

theorem onepoint_coe_none_is_infinity_gl2_action_invariance : option_int_type.def_height_bounds_and_constructions_3 p none = (OnePoint.infty : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
  simp [option_int_type.def_height_bounds_and_constructions_3, option_int_type.mk_word, onepoint_embedding_zmodp_to_k]

theorem unipotent_matrix_form (v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    ((unipotent_matrix v : GL (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : Matrix (Fin 2) (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = !![1, v; 0, 1] := rfl

open Classical in
theorem unipotent_fixes_infinity (v : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : unipotent_matrix v • (OnePoint.infty : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = OnePoint.infty := by
  rw [OnePoint.smul_infty_eq_self_iff, unipotent_matrix_form]
  simp

open Classical in
theorem unipotent_shift_some (v₀ w : ℤ) :
    unipotent_matrix (-(v₀ : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) • option_int_type.def_height_bounds_and_constructions_3 p (some w) = option_int_type.def_height_bounds_and_constructions_3 p (some (w - v₀)) := by
  rw [onepoint_coe_some_gl2_action_invariance, onepoint_coe_some_gl2_action_invariance, OnePoint.smul_some_eq_ite, unipotent_matrix_form]
  simp [sub_eq_add_neg]

open Classical in
theorem unipotent_shift_general (v₀ : ℤ) (v : option_int_type) :
    unipotent_matrix (-(v₀ : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) • option_int_type.def_height_bounds_and_constructions_3 p v = option_int_type.def_height_bounds_and_constructions_3 p (v.map (· - v₀)) := by
  cases v with
  | none => simp only [Option.map_none]; rw [onepoint_coe_none_is_infinity_gl2_action_invariance]; exact unipotent_fixes_infinity _
  | some w => exact unipotent_shift_some v₀ w

theorem sum_shift_invariance_gl2_action_invariance_2 (a : mono_data r) (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) (v₀ w : ℤ) :
    cone_with_integer_shift S n a (fun ω => binomial_power_matrix (v₀ : ZMod (p ^ n)) (Z ω)) (w - v₀) = cone_with_integer_shift S n a Z w := by
  unfold cone_with_integer_shift
  congr 1
  funext ω
  simp only [binomial_power_matrix, Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3]
  congr 2
  push_cast
  ring

theorem product_shift_invariance {a : mono_data r} (ha : all_satisfy_predicate n a) (bilinear_form_add_left_pointwise_product_bilinear_shift : modulus_growth_condition_sieve_constructions p a) {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (s : ZMod (p ^ n)) : cone_reversed_coefficients S n a (fun ω => binomial_power_matrix s (Z ω)) = cone_reversed_coefficients S n a Z := by
  unfold cone_reversed_coefficients
  exact block_triangular_id_preserves_cone_count S (fun i => ha (Fin.rev i)) (finsupp_weight_graded_submodule.reverse_preserves_property bilinear_form_add_left_pointwise_product_bilinear_shift) (block_triangular_unit_diagonal r s).1
    (fun i => by rw [(block_triangular_unit_diagonal r s).2 i]; exact isUnit_one) one_point_weighted_sum_probabilistic_independence_bounds

theorem sum_shift_invariance_gl2_action_invariance_3 {a : mono_data r} (ha : all_satisfy_predicate n a) (bilinear_form_add_left_pointwise_product_bilinear_shift : modulus_growth_condition_sieve_constructions p a) {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (v₀ : ℤ) (v : option_int_type) :
    cone_family_by_option_int S n a Z v = cone_family_by_option_int S n a (fun ω => binomial_power_matrix (v₀ : ZMod (p ^ n)) (Z ω)) (v.map (· - v₀)) := by
  cases v with
  | none => exact (product_shift_invariance S ha bilinear_form_add_left_pointwise_product_bilinear_shift one_point_weighted_sum_probabilistic_independence_bounds _).symm
  | some w => exact (sum_shift_invariance_gl2_action_invariance_2 S a Z v₀ w).symm

omit [Fact p.Prime] [W.IsDense] in
theorem scalar_mul_preserves_condition_gl2_action_invariance {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (k : ℕ) : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (k • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨k • B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa [Pi.smul_apply] using (hm m).const_smul k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hB m μ) k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hd m μ) k
  · simp [hz m hm']

theorem open_subset_x (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) :
    all_satisfy_predicate n (decreasing_scalar_cone_sequence r n (combined_subspace U)) := fun _ =>
  scalar_mul_preserves_condition_gl2_action_invariance (additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds.measurable_set_condition_cone_partition_and_integral_bounds hW hUo.measurableSet hUI le_rfl) _

omit [Fact p.Prime] [W.IsDense] in
theorem constructed_object_satisfies_condition (γ : ℝ → ℝ≥0) : modulus_growth_condition_sieve_constructions p (decreasing_scalar_cone_sequence r n γ) := by
  intro i j μ _
  simp only [decreasing_scalar_cone_sequence, Pi.smul_apply]
  exact nsmul_le_nsmul_left zero_le (by simp; omega)

end spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction.gl2_action_invariance

namespace spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}

open Classical in
theorem sum_shift_congruence (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p)
    {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {v₀ : ℤ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : antitone_finitely_supported n c)
    {η : linear_recurrence_and_polynomial_bounds p W.M} (hη : height_bound_structure_cone_evaluation_bounds_3 S n U (fun ω => binomial_power_matrix (v₀ : ZMod (p ^ n)) (Z ω)) 0 c η) :
    height_bound_structure_cone_evaluation_bounds_3 S n U Z v₀ c (martingale_type_via_monotone_linear_growth.gamma_order_equiv (unipotent_matrix (-(v₀ : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) η) := by
  have h_case : ∀ y : Fin (r + 1) → ℕ → ℝ≥0, antitone_finitely_supported n y → all_satisfy_predicate n (scalar_multiple_of_set_sequence y U) := fun y hy => binomial_matrix_interpolation_properties.single_term_is_good hy hU.measurableSet hUI
  have hUT : all_satisfy_predicate n (decreasing_scalar_cone_sequence r n (combined_subspace U)) := gl2_action_invariance.open_subset_x hW hU hUI
  refine
    { property_2 := ?_, fix := ?_, pos := ?_, neg := ?_, sq_norm_eq_integral_sq := ?_, con := ?_, fib := ?_, dg := ?_,
      modulus_growth := ?_, eval_bound_eq := ?_, gen := ?_, cone_evaluation_bound_2 := ?_, approximate_nondecreasing_prop := ?_ }
  · unfold martingale_type_via_monotone_linear_growth.martingale_integrable
    rw [gl2_action_invariance.invariant_under_action_gl2_action_invariance]
    exact hη.property_2
  · intro s g hg
    rw [martingale_type_via_monotone_linear_growth.gl_action_on]
    refine hη.fix _ g ?_
    change (fun ω => binomial_power_matrix (v₀ : ZMod (p ^ n)) (loc_action g Z ω)) = _
    rw [hg]
  · intro u hu
    rw [gl2_action_invariance.pairing_invariant_under_action]
    exact hη.pos u hu
  · intro B
    rw [gl2_action_invariance.pairing_invariant_under_action]
    exact hη.neg B
  · rw [gl2_action_invariance.norm_squared_invariant_under_action]
    exact hη.sq_norm_eq_integral_sq
  · intro y hy hg
    rw [gl2_action_invariance.gamma_equiv_transform, gl2_action_invariance.unipotent_shift_some, ← gl2_action_invariance.sum_shift_invariance_gl2_action_invariance_2 S (scalar_multiple_of_set_sequence y U) Z v₀ v₀, sub_self]
    exact hη.con y hy hg
  · intro hg
    rw [martingale_type_via_monotone_linear_growth.gl_action_on, gl2_action_invariance.unipotent_shift_some, ← gl2_action_invariance.sum_shift_invariance_gl2_action_invariance_2 S (scalar_multiple_of_set_sequence c U) Z v₀ v₀, sub_self]
    exact hη.fib hg
  · intro hf
    unfold martingale_type_via_monotone_linear_growth.sup_value
    rw [gl2_action_invariance.invariant_under_action_gl2_action_invariance]
    exact hη.dg hf
  · intro hf x hx
    rw [gl2_action_invariance.gamma_equiv_transform, gl2_action_invariance.unipotent_fixes_infinity,
      ← gl2_action_invariance.product_shift_invariance S hUT (gl2_action_invariance.constructed_object_satisfies_condition _) one_point_weighted_sum_probabilistic_independence_bounds (v₀ : ZMod (p ^ n))]
    exact hη.modulus_growth hf x hx
  · intro hf y hy hfy hg
    rw [gl2_action_invariance.gamma_equiv_transform, gl2_action_invariance.unipotent_fixes_infinity,
      ← gl2_action_invariance.product_shift_invariance S (h_case y hy) hfy one_point_weighted_sum_probabilistic_independence_bounds (v₀ : ZMod (p ^ n))]
    exact hη.eval_bound_eq hf y hy hfy hg
  · intro hf y hy hfy v
    rw [gl2_action_invariance.pairing_invariant_under_action, gl2_action_invariance.sum_shift_invariance_gl2_action_invariance_3 S (h_case y hy) hfy one_point_weighted_sum_probabilistic_independence_bounds v₀ v]
    exact hη.gen hf y hy hfy _
  · intro hi v
    rw [martingale_type_via_monotone_linear_growth.gl_action_on, gl2_action_invariance.unipotent_shift_general, gl2_action_invariance.sum_shift_invariance_gl2_action_invariance_3 S (h_case c hc) hi.1 one_point_weighted_sum_probabilistic_independence_bounds v₀ v]
    exact hη.cone_evaluation_bound_2 hi _
  · intro hi w y hy hg
    rw [gl2_action_invariance.gamma_equiv_transform, gl2_action_invariance.unipotent_shift_some, ← gl2_action_invariance.sum_shift_invariance_gl2_action_invariance_2 S (scalar_multiple_of_set_sequence y U) Z v₀ w]
    exact hη.approximate_nondecreasing_prop hi _ y hy hg

end spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction

