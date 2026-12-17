import Mathlib
import Proofs.descent_approximation
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework
open Matrix Complex
open W hiding universal_tuple_predicate exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open matrix_determinant_diophantine_approximation hiding joint_property_prop subring_sup_etale_patching existence_of_galois_span_family linear_independence_span_bound goal_g transfer_of_structure_between_domains
open matrix_quadratic_form_bounds (triplet_structure matrix_over chain_threshold_structure)

theorem cast_one_eq_one_descent_approximation_framework {m : ℕ} : over_morphism_component_properties (1 : sq_matrix m ℚ) = 1 := by
  unfold over_morphism_component_properties; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem mem_ball_iff_mem_X {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} : y ∈ symplectic_structure D (over_morphism_component_properties 1) ↔ y ∈ D.X := by
  simp [symplectic_structure, cast_one_eq_one_descent_approximation_framework]

theorem mem_ball_implies_mem_X {D : data_bundle_almost_complex_lattice_automorphic} {l : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ} (h : y ∈ symplectic_structure D (over_morphism_component_properties l)) : y ∈ D.X := by
  simp only [symplectic_structure, Set.mem_setOf_eq] at h; exact h.1

theorem distance_nonneg_descent_approximation_framework (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : 0 ≤ inner_product_of_Z_up D y := by
  unfold matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up; exact norm_nonneg _

theorem kernel_nonneg_descent_approximation_framework (D : data_bundle_almost_complex_lattice_automorphic) (k : ℕ) (f : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) : 0 ≤ p_adic_norm_formula D k f y := by
  unfold p_adic_norm_formula; positivity

theorem kernel_zero_fn_eq_zero (D : data_bundle_almost_complex_lattice_automorphic) (k : ℕ) (y : vec_2 D.n ℝ) : p_adic_norm_formula D k 0 y = 0 := by
  unfold p_adic_norm_formula; simp

theorem kernel_sub_triangle_ineq (D : data_bundle_almost_complex_lattice_automorphic) (k : ℕ) (f g : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) :
    p_adic_norm_formula D k (f - g) y ≤ p_adic_norm_formula D k f y + p_adic_norm_formula D k g y := by
  unfold p_adic_norm_formula; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)

theorem seminorm_triangle_inequality_descent_approximation_framework (D : data_bundle_almost_complex_lattice_automorphic) (k : ℕ) (f g : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) :
    p_adic_norm_formula D k (f + g) y ≤ p_adic_norm_formula D k f y + p_adic_norm_formula D k g y := by
  unfold p_adic_norm_formula; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem seminorm_scalar_multiplication (D : data_bundle_almost_complex_lattice_automorphic) (k : ℕ) (c : ℂ) (f : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) :
    p_adic_norm_formula D k (c • f) y = ‖c‖ * p_adic_norm_formula D k f y := by
  unfold p_adic_norm_formula; rw [Pi.smul_apply, norm_smul]; ring

theorem seminorm_product_multiplicativity (D : data_bundle_almost_complex_lattice_automorphic) (a b : ℕ) (f g : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) :
    p_adic_norm_formula D (a + b) (f * g) y = p_adic_norm_formula D a f y * p_adic_norm_formula D b g y := by
  unfold p_adic_norm_formula
  rw [Pi.mul_apply, norm_mul, pow_add, Real.sqrt_mul (pow_nonneg (distance_nonneg_descent_approximation_framework D y) a)]; ring

theorem polynomial_class_closed_under_addition {D : data_bundle_almost_complex_lattice_automorphic} {f g : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) (hg : D.smooth_decay_condition g) : D.smooth_decay_condition (f + g) := by
  unfold data_bundle_almost_complex_lattice_automorphic.smooth_decay_condition at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp only [Pi.add_apply, e y hy, e' y hy]⟩

theorem polynomial_class_closed_under_subtraction {D : data_bundle_almost_complex_lattice_automorphic} {f g : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) (hg : D.smooth_decay_condition g) : D.smooth_decay_condition (f - g) := by
  unfold data_bundle_almost_complex_lattice_automorphic.smooth_decay_condition at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ - ψ, hφ.sub hψ, fun y hy => by simp only [Pi.sub_apply, e y hy, e' y hy]⟩

theorem polynomial_class_closed_under_multiplication {D : data_bundle_almost_complex_lattice_automorphic} {f g : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) (hg : D.smooth_decay_condition g) : D.smooth_decay_condition (f * g) := by
  unfold data_bundle_almost_complex_lattice_automorphic.smooth_decay_condition at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp only [Pi.mul_apply, e y hy, e' y hy]⟩

theorem polynomial_class_closed_under_scalar_mult {D : data_bundle_almost_complex_lattice_automorphic} {f : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) (c : ℂ) : D.smooth_decay_condition (c • f) := by
  unfold data_bundle_almost_complex_lattice_automorphic.smooth_decay_condition at *
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨c • φ, hφ.const_smul c, fun y hy => by simp only [Pi.smul_apply, e y hy]⟩

theorem zero_function_is_polynomial_growth {D : data_bundle_almost_complex_lattice_automorphic} : D.smooth_decay_condition (0 : vec_2 D.n ℝ → ℂ) := by
  unfold data_bundle_almost_complex_lattice_automorphic.smooth_decay_condition
  exact ⟨0, differentiableOn_const 0, fun y _ => rfl⟩

theorem poly_growth_sum_on_set {m : ℕ} {S : Set (vec_2 m ℝ)} {f g : vec_2 m ℝ → ℂ}
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j)
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y + g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  obtain ⟨C', j', h'⟩ := hg
  refine ⟨|C| + |C'|, j + j', fun y hy => ?_⟩
  have p1 : (1:ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have a1 : (1 + ‖y‖) ^ j ≤ (1 + ‖y‖) ^ (j + j') := pow_le_pow_right₀ p1 (by omega)
  have a2 : (1 + ‖y‖) ^ j' ≤ (1 + ‖y‖) ^ (j + j') := pow_le_pow_right₀ p1 (by omega)
  have q0 : 0 ≤ (1 + ‖y‖) ^ j := by positivity
  have poly_factor : 0 ≤ (1 + ‖y‖) ^ j' := by positivity
  have bound_iterated : C * (1 + ‖y‖) ^ j ≤ |C| * (1 + ‖y‖) ^ (j + j') :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) q0) (mul_le_mul_of_nonneg_left a1 (abs_nonneg C))
  have k_leq_R_bound : C' * (1 + ‖y‖) ^ j' ≤ |C'| * (1 + ‖y‖) ^ (j + j') :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self C') poly_factor) (mul_le_mul_of_nonneg_left a2 (abs_nonneg C'))
  have := norm_add_le (f y) (g y)
  have := h y hy
  have := h' y hy
  nlinarith

theorem poly_growth_negation_on_set {m : ℕ} {S : Set (vec_2 m ℝ)} {g : vec_2 m ℝ → ℂ}
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖-g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hg
  exact ⟨C, j, fun y hy => by rw [norm_neg]; exact h y hy⟩

theorem poly_growth_product_on_set {m : ℕ} {S : Set (vec_2 m ℝ)} {f g : vec_2 m ℝ → ℂ}
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j)
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y * g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  obtain ⟨C', j', h'⟩ := hg
  refine ⟨C * C', j + j', fun y hy => ?_⟩
  rw [norm_mul, pow_add]
  calc ‖f y‖ * ‖g y‖ ≤ (C * (1 + ‖y‖) ^ j) * (C' * (1 + ‖y‖) ^ j') :=
        mul_le_mul (h y hy) (h' y hy) (norm_nonneg _) (le_trans (norm_nonneg _) (h y hy))
    _ = C * C' * ((1 + ‖y‖) ^ j * (1 + ‖y‖) ^ j') := by ring

theorem poly_growth_scalar_mult_on_set {m : ℕ} {S : Set (vec_2 m ℝ)} {f : vec_2 m ℝ → ℂ} (c : ℂ)
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖c * f y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  refine ⟨‖c‖ * C, j, fun y hy => ?_⟩
  rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg c)

theorem rational_polynomial_class_closed_under_addition {D : data_bundle_almost_complex_lattice_automorphic} {l : sq_matrix D.n ℚ} {f g : vec_2 D.n ℝ → ℂ} (hf : matrix_determinant_diophantine_approximation.cell_lifting_data D l f) (hg : matrix_determinant_diophantine_approximation.cell_lifting_data D l g) :
    matrix_determinant_diophantine_approximation.cell_lifting_data D l (f + g) := by
  unfold matrix_determinant_diophantine_approximation.cell_lifting_data at *
  exact ⟨polynomial_class_closed_under_addition hf.1 hg.1, poly_growth_sum_on_set hf.2 hg.2⟩

theorem rational_polynomial_class_closed_under_subtraction {D : data_bundle_almost_complex_lattice_automorphic} {l : sq_matrix D.n ℚ} {f g : vec_2 D.n ℝ → ℂ} (hf : matrix_determinant_diophantine_approximation.cell_lifting_data D l f) (hg : matrix_determinant_diophantine_approximation.cell_lifting_data D l g) :
    matrix_determinant_diophantine_approximation.cell_lifting_data D l (f - g) := by
  unfold matrix_determinant_diophantine_approximation.cell_lifting_data at *
  refine ⟨polynomial_class_closed_under_subtraction hf.1 hg.1, ?_⟩
  obtain ⟨C, j, h⟩ := poly_growth_sum_on_set hf.2 (poly_growth_negation_on_set hg.2)
  exact ⟨C, j, fun y hy => by simpa [sub_eq_add_neg] using h y hy⟩

theorem rational_polynomial_class_closed_under_multiplication {D : data_bundle_almost_complex_lattice_automorphic} {l : sq_matrix D.n ℚ} {f g : vec_2 D.n ℝ → ℂ} (hf : matrix_determinant_diophantine_approximation.cell_lifting_data D l f) (hg : matrix_determinant_diophantine_approximation.cell_lifting_data D l g) :
    matrix_determinant_diophantine_approximation.cell_lifting_data D l (f * g) := by
  unfold matrix_determinant_diophantine_approximation.cell_lifting_data at *
  exact ⟨polynomial_class_closed_under_multiplication hf.1 hg.1, poly_growth_product_on_set hf.2 hg.2⟩

theorem rational_polynomial_class_closed_under_scalar_mult {D : data_bundle_almost_complex_lattice_automorphic} {l : sq_matrix D.n ℚ} {f : vec_2 D.n ℝ → ℂ} (hf : matrix_determinant_diophantine_approximation.cell_lifting_data D l f) (c : ℂ) :
    matrix_determinant_diophantine_approximation.cell_lifting_data D l (c • f) := by
  unfold matrix_determinant_diophantine_approximation.cell_lifting_data at *
  exact ⟨polynomial_class_closed_under_scalar_mult hf.1 c, poly_growth_scalar_mult_on_set c hf.2⟩

theorem zero_function_is_modular_form_of_weight_l {D : data_bundle_almost_complex_lattice_automorphic} {l : sq_matrix D.n ℚ} : matrix_determinant_diophantine_approximation.cell_lifting_data D l (0 : vec_2 D.n ℝ → ℂ) := by
  unfold matrix_determinant_diophantine_approximation.cell_lifting_data
  exact ⟨zero_function_is_polynomial_growth, 0, 0, fun y _ => by simp⟩

theorem weight_one_implies_weight_l {D : data_bundle_almost_complex_lattice_automorphic} {u : vec_2 D.n ℝ → ℂ} (hu : matrix_determinant_diophantine_approximation.cell_lifting_data D 1 u) (l : sq_matrix D.n ℚ) : matrix_determinant_diophantine_approximation.cell_lifting_data D l u := by
  unfold matrix_determinant_diophantine_approximation.cell_lifting_data at *
  obtain ⟨h1, C, j, h⟩ := hu
  exact ⟨h1, C, j, fun y hy => h y (mem_ball_iff_mem_X.mpr (mem_ball_implies_mem_X hy))⟩

theorem automorphic_function_transformation_law_descent_approximation_framework_3 {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {K : ℕ} {v : vec_2 D.n ℝ → ℂ} (boolean_component_weight : poly_degree_bound_structure D Γ 1 K v)
    {γ : gl_int D.n} (hγ : γ ∈ Γ) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) : v (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ K * v y := by
  unfold poly_degree_bound_structure at boolean_component_weight
  exact boolean_component_weight.2 γ hγ (by rw [mul_one, one_mul]) y (mem_ball_iff_mem_X.mpr hy)

theorem automorphic_implies_modular_form {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {K : ℕ} {v : vec_2 D.n ℝ → ℂ} (boolean_component_weight : poly_degree_bound_structure D Γ 1 K v) :
    matrix_determinant_diophantine_approximation.cell_lifting_data D 1 v := by
  unfold poly_degree_bound_structure at boolean_component_weight; exact boolean_component_weight.1

theorem automorphic_sum_closed {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {K : ℕ} {v w : vec_2 D.n ℝ → ℂ}
    (boolean_component_weight : poly_degree_bound_structure D Γ 1 K v) (hw : poly_degree_bound_structure D Γ 1 K w) : poly_degree_bound_structure D Γ 1 K (v + w) := by
  unfold poly_degree_bound_structure
  refine ⟨rational_polynomial_class_closed_under_addition (automorphic_implies_modular_form boolean_component_weight) (automorphic_implies_modular_form hw), fun γ hγ _ y hy => ?_⟩
  have hy' := mem_ball_iff_mem_X.mp hy
  simp only [Pi.add_apply]
  rw [automorphic_function_transformation_law_descent_approximation_framework_3 boolean_component_weight hγ hy', automorphic_function_transformation_law_descent_approximation_framework_3 hw hγ hy']; ring

theorem automorphic_scalar_closed {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {K : ℕ} {v : vec_2 D.n ℝ → ℂ}
    (boolean_component_weight : poly_degree_bound_structure D Γ 1 K v) (c : ℂ) : poly_degree_bound_structure D Γ 1 K (c • v) := by
  unfold poly_degree_bound_structure
  refine ⟨rational_polynomial_class_closed_under_scalar_mult (automorphic_implies_modular_form boolean_component_weight) c, fun γ hγ _ y hy => ?_⟩
  have hy' := mem_ball_iff_mem_X.mp hy
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [automorphic_function_transformation_law_descent_approximation_framework_3 boolean_component_weight hγ hy']; ring

theorem zero_automorphic {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {K : ℕ} : poly_degree_bound_structure D Γ 1 K (0 : vec_2 D.n ℝ → ℂ) := by
  unfold poly_degree_bound_structure
  exact ⟨zero_function_is_modular_form_of_weight_l, fun γ _ _ y _ => by simp⟩

theorem truncation_monotone_in_level {D : data_bundle_almost_complex_lattice_automorphic} {Z Z' : ℕ} {y : vec_2 D.n ℝ} (h : Z ≤ Z') (hT : section_data D Z y) : section_data D Z' y := by
  unfold section_data at *
  refine ⟨hT.1, fun a ha => ?_⟩
  have h1 := hT.2 a ha
  have one_point_weighted_sum_probabilistic_independence_bounds : (Z : ℝ) ≤ Z' := by exact_mod_cast h
  have h_z_nonneg : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  rcases le_or_gt (int_to_rat_coe (cast_vec_int_to_rat a) ⬝ᵥ D.real_quadratic_operator y *ᵥ int_to_rat_coe (cast_vec_int_to_rat a)) 0 with hq | hq
  · nlinarith
  · nlinarith

theorem approximation_monotone_in_T {D : data_bundle_almost_complex_lattice_automorphic} {y₀ : vec_2 D.n ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {η : ℝ} {T T' : ℕ}
    {l : Fin 2 → sq_matrix D.n ℚ} {x : vec_2 D.n ℝ} (h : contraction_condition_matrix_determinant_diophantine_approximation D y₀ t η T l x) (hT : T ≤ T') : contraction_condition_matrix_determinant_diophantine_approximation D y₀ t η T' l x := by
  unfold contraction_condition_matrix_determinant_diophantine_approximation multiplicative_submultiplicative at *
  obtain ⟨⟨h_log_height_bound_2, theorem_aux, N, hN, hcx⟩, h2, h3⟩ := h
  exact ⟨⟨truncation_monotone_in_level hT h_log_height_bound_2, theorem_aux, N, le_trans hN hT, hcx⟩, h2, h3⟩

theorem fourier_approximation_monotone_in_T {D : data_bundle_almost_complex_lattice_automorphic} {y₀ : vec_2 D.n ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {η : ℝ} {Γ : Subgroup (gl_int D.n)}
    {B T T' k : ℕ} {f : pair_nb_condition D} (hT : bounded_commutator_data D y₀ t η Γ B T k f) (h : T' ≤ T) : bounded_commutator_data D y₀ t η Γ B T' k f := by
  unfold bounded_commutator_data at *
  exact ⟨hT.1, fun l x hl hx => hT.2 l x hl (approximation_monotone_in_T hx h)⟩

theorem fourier_approximation_product_weight {D : data_bundle_almost_complex_lattice_automorphic} {y₀ : vec_2 D.n ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {η : ℝ} {Γ : Subgroup (gl_int D.n)}
    {B T k k₀ : ℕ} {f : pair_nb_condition D} {u : vec_2 D.n ℝ → ℂ} (hT : bounded_commutator_data D y₀ t η Γ B T k f) (hu : poly_degree_bound_structure D Γ 1 k₀ u) :
    bounded_commutator_data D y₀ t η Γ B T (k₀ + k) (fun i l => u * f i l) := by
  unfold bounded_commutator_data holds_free_lattice_evaluation at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨rational_polynomial_class_closed_under_multiplication (weight_one_implies_weight_l (automorphic_implies_modular_form hu) l) (h1 i l hl y hy).1, fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · have e1 := automorphic_function_transformation_law_descent_approximation_framework_3 hu hγ (mem_ball_implies_mem_X hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.mul_apply]
    rw [e1, e2]; ring
  · simp only [Pi.mul_apply]
    rw [h2 l x hl hx]

theorem fourier_approximation_scaled_difference {D : data_bundle_almost_complex_lattice_automorphic} {y₀ : vec_2 D.n ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {η : ℝ} {Γ : Subgroup (gl_int D.n)}
    {B T K : ℕ} {F : pair_nb_condition D} {v : vec_2 D.n ℝ → ℂ} (hT : bounded_commutator_data D y₀ t η Γ B T K F) (boolean_component_weight : poly_degree_bound_structure D Γ 1 K v) (c : ℂ) :
    bounded_commutator_data D y₀ t η Γ B T K (fun i l => c • (F i l - v)) := by
  unfold bounded_commutator_data holds_free_lattice_evaluation at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨rational_polynomial_class_closed_under_scalar_mult (rational_polynomial_class_closed_under_subtraction (h1 i l hl y hy).1 (weight_one_implies_weight_l (automorphic_implies_modular_form boolean_component_weight) l)) c,
    fun γ hγ => ?_⟩, fun l x hl hx => ?_⟩
  · have e1 := automorphic_function_transformation_law_descent_approximation_framework_3 boolean_component_weight hγ (mem_ball_implies_mem_X hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [e1, e2]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [h2 l x hl hx]

theorem domain_trivial_automorphic (D : data_bundle_almost_complex_lattice_automorphic) : D.matroid_isomorphism D 1 := by
  unfold data_bundle_almost_complex_lattice_automorphic.matroid_isomorphism data_bundle_almost_complex_lattice_automorphic.Hom
  refine ⟨by simp [Matrix.rank_one], rfl, fun x => by simp, fun y hy => ?_⟩
  rw [show ((1 : sq_matrix D.n ℚ).map (Rat.cast : ℚ → ℝ)) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one,
    Matrix.one_mulVec]
  exact hy

theorem rational_one_satisfies_predicate {D : data_bundle_almost_complex_lattice_automorphic} : denominators_bounded_by 1 (1 : sq_matrix D.n ℚ) := by
  refine ⟨1, one_pos, le_rfl, fun i j => ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem x_exp_neg_x_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h1 := Real.add_one_le_exp x
  have h : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-x)]

theorem exp_neg_nat_le_half_pow (m : ℕ) : Real.exp (-(m : ℝ)) ≤ (2⁻¹ : ℝ) ^ m := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h1 : Real.exp (-1) ≤ 2⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) h2
  calc Real.exp (-(m : ℝ)) = Real.exp (-1) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 m

theorem half_pow_le_exp_neg_nat (κ : ℕ) : (2⁻¹ : ℝ) ^ (2 * κ) ≤ Real.exp (-(κ : ℝ)) := by
  have h4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
  have h1 : (2⁻¹ : ℝ) ^ 2 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    calc (2⁻¹ : ℝ) ^ 2 = 4⁻¹ := by norm_num
      _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) h4
  calc (2⁻¹ : ℝ) ^ (2 * κ) = ((2⁻¹ : ℝ) ^ 2) ^ κ := pow_mul _ _ _
    _ ≤ (Real.exp (-1)) ^ κ := pow_le_pow_left₀ (by positivity) h1 κ
    _ = Real.exp (-(κ : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem exp_bound_by_half_pow (cS κ : ℕ) : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) +
    2 * (((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ))) ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
  have hx : ((2 * κ + 2 * cS + 3 : ℕ) : ℝ) = ((2 * κ : ℕ) : ℝ) + ((2 * cS + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [hx, neg_add, Real.exp_add]
  have ha : Real.exp (-((2 * κ : ℕ) : ℝ)) ≤ (2⁻¹ : ℝ) ^ (2 * κ) := exp_neg_nat_le_half_pow (2 * κ)
  have hb := x_exp_neg_x_le_one ((2 * cS + 3 : ℕ) : ℝ)
  have ha0 := (Real.exp_pos (-((2 * κ : ℕ) : ℝ))).le
  have corollary_Q := (Real.exp_pos (-((2 * cS + 3 : ℕ) : ℝ))).le
  have hm := mul_le_mul_of_nonneg_left hb ha0
  push_cast at ha ha0 corollary_Q hb hm ⊢
  nlinarith

theorem nat_power_inequality_descent_approximation_framework (W k k₀ κ cS sigma_embedding_s_component : ℕ) :
    (W + (k₀ + k) + (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component + 2) ^ cS ≤
      (W + k + k₀ + κ + 2) ^ ((2 * cS + 10) * (sigma_embedding_s_component + 2) * (cS + 1)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = W + k + k₀ + κ + 2 := ⟨_, rfl⟩
  rw [← hs]
  have pfaffian_as_determinant_of_submatrix : 2 ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have hb : W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2 ≤ (2 * cS + 8) * s := by
    have : cS * 2 ≤ cS * s := Nat.mul_le_mul_left _ pfaffian_as_determinant_of_submatrix
    nlinarith
  have hA' : 2 * cS + 8 ≤ s ^ (2 * cS + 8) :=
    le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left pfaffian_as_determinant_of_submatrix _)
  have hb' : W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2 ≤ s ^ (2 * cS + 9) := by
    calc _ ≤ (2 * cS + 8) * s := hb
      _ ≤ s ^ (2 * cS + 8) * s := Nat.mul_le_mul_right _ hA'
      _ = s ^ (2 * cS + 9) := (pow_succ s _).symm
  have one_point_weighted_sum_probabilistic_independence_bounds : (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component ≤ s ^ ((2 * cS + 9) * (sigma_embedding_s_component + 1)) := by
    calc _ ≤ (s ^ (2 * cS + 9)) ^ sigma_embedding_s_component := Nat.pow_le_pow_left hb' sigma_embedding_s_component
      _ = s ^ ((2 * cS + 9) * sigma_embedding_s_component) := (pow_mul s _ sigma_embedding_s_component).symm
      _ ≤ _ := Nat.pow_le_pow_right hs1 (Nat.mul_le_mul_left _ (Nat.le_succ sigma_embedding_s_component))
  have orthogonal_bracket_yields_scalar : s ≤ s ^ ((2 * cS + 9) * (sigma_embedding_s_component + 1)) := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ _ := Nat.pow_le_pow_right hs1 (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hsum : W + (k₀ + k) + (W + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component + 2 ≤
      s ^ ((2 * cS + 9) * (sigma_embedding_s_component + 1) + 1) := by
    have h1 : W + (k₀ + k) + 2 ≤ s := by omega
    have h2 : s ^ ((2 * cS + 9) * (sigma_embedding_s_component + 1)) * 2 ≤ s ^ ((2 * cS + 9) * (sigma_embedding_s_component + 1)) * s := Nat.mul_le_mul_left _ pfaffian_as_determinant_of_submatrix
    rw [pow_succ]; omega
  have exp_nilpotent_intertiner : ((2 * cS + 9) * (sigma_embedding_s_component + 1) + 1) * cS ≤ (2 * cS + 10) * (sigma_embedding_s_component + 2) * (cS + 1) := by
    have e1 : (2 * cS + 9) * (sigma_embedding_s_component + 1) + 1 ≤ (2 * cS + 10) * (sigma_embedding_s_component + 2) := by nlinarith
    exact Nat.mul_le_mul e1 (Nat.le_succ cS)
  calc _ ≤ (s ^ ((2 * cS + 9) * (sigma_embedding_s_component + 1) + 1)) ^ cS := Nat.pow_le_pow_left hsum cS
    _ = s ^ (((2 * cS + 9) * (sigma_embedding_s_component + 1) + 1) * cS) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hs1 exp_nilpotent_intertiner

theorem approximation_and_multiplicative_imply_decay_bound : combined_implication := by
  intro hS hD η hη D₀ y₀ t₀ h_k_g_snd n
  obtain ⟨cS, τS, -, hS'⟩ := hS η hη D₀ y₀ t₀ h_k_g_snd n
  obtain ⟨sigma_embedding_s_component, hD'⟩ := hD n
  refine ⟨(2 * cS + 10) * (sigma_embedding_s_component + 2) * (cS + 1), (), trivial, ?_⟩
  intro D ι X t h_discriminant_3 hn hBC h_poly_comb_prop Γ Y B h_intro_var_3 k k₀ κ f u₀ hk₀ hB hT h_measure_bound_4 h_u0_le_u h_remaining_11
  have differentiability_of_matrix_determinant : |(transpose_relation D.L ℤ).det| ≤ (X : ℤ) := by unfold theta_functoriality at hBC; exact hBC.2.2.2.2.1
  have hdc_2 := hD' D X hn h_discriminant_3 differentiability_of_matrix_determinant
  have hSc := hS' D ι X t h_discriminant_3 hn hBC h_poly_comb_prop Γ Y B h_intro_var_3
  have hermitian_matrix_eq : cS + 1 ≤ (2 * cS + 10) * (sigma_embedding_s_component + 2) * (cS + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have transition_matrix_existence : 0 < k₀ := by omega
  have hK : 0 < k₀ + k := by omega
  have h_alg_map_in_e : cS ≤ k₀ + k := by omega
  have hsB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  have h_frobenius_defect_eq : ∀ (K κ' : ℕ) (C : ℝ) (w : vec_2 D.n ℝ → ℂ), 0 < K → 1 ≤ C → poly_degree_bound_structure D Γ 1 K w →
      (∀ y ∈ D.X, p_adic_norm_formula D K w y ≤ C) → ∀ y ∈ D.X, ¬ section_data D ((X + Y + 1 + K + κ' + 2) ^ sigma_embedding_s_component) y →
        p_adic_norm_formula D K w y ≤ C * Real.exp (-(κ' : ℝ)) := by
    intro K κ' C w hK0 hC hw hwb y hy h_log_height_bound_2
    have valuation_compat_2 : 0 < C := by linarith
    have cost_bound_scaled : ‖((C : ℂ))⁻¹‖ = C⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg valuation_compat_2.le]
    have hb : ∀ y ∈ symplectic_structure D (over_morphism_component_properties 1), p_adic_norm_formula D K ((C : ℂ)⁻¹ • w) y ≤ 1 := by
      intro y hy
      rw [seminorm_scalar_multiplication, cost_bound_scaled]
      exact (inv_mul_le_iff₀ valuation_compat_2).mpr (by linarith [hwb y (mem_ball_iff_mem_X.mp hy)])
    have := hdc_2 Γ Y 1 1 K κ' ((C : ℂ)⁻¹ • w) h_intro_var_3 (domain_trivial_automorphic D) (mul_one _) rational_one_satisfies_predicate hK0
      (automorphic_scalar_closed hw _) hb y (mem_ball_iff_mem_X.mpr hy) h_log_height_bound_2
    rw [seminorm_scalar_multiplication, cost_bound_scaled] at this
    exact (inv_mul_le_iff₀ valuation_compat_2).mp this
  have h_no_section : ∀ y, ¬ section_data D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component) y →
      ¬ section_data D ((X + Y + 1 + k₀ + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component) y := by
    intro y h h'
    exact h (truncation_monotone_in_level (Nat.pow_le_pow_left (by omega) _) h')
  have h_ring_expand : ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D k (f i l) y ≤ 1 := by
    unfold bounded_by_constant_descent_approximation_framework holds_free_lattice_evaluation at h_measure_bound_4; exact h_measure_bound_4
  have g_in_closure : ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D (k₀ + k) (u₀ * f i l) y ≤ 1 := by
    intro i l hl y hy
    rw [seminorm_product_multiplicativity]
    have a := h_remaining_11 y (mem_ball_implies_mem_X hy)
    have b := h_ring_expand i l hl y hy
    have c0 := kernel_nonneg_descent_approximation_framework D k₀ u₀ y
    have c1 := kernel_nonneg_descent_approximation_framework D k (f i l) y
    nlinarith
  have h_bound_instance : ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l),
      ¬ section_data D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component) y →
        p_adic_norm_formula D (k₀ + k) (u₀ * f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := by
    intro i l hl y hy h_log_height_bound_2
    rw [seminorm_product_multiplicativity]
    have a := h_frobenius_defect_eq k₀ (2 * κ + 2 * cS + 3) 1 u₀ transition_matrix_existence le_rfl h_u0_le_u h_remaining_11 y (mem_ball_implies_mem_X hy) (h_no_section y h_log_height_bound_2)
    have b := h_ring_expand i l hl y hy
    have c1 := kernel_nonneg_descent_approximation_framework D k (f i l) y
    rw [one_mul] at a
    calc p_adic_norm_formula D k₀ u₀ y * p_adic_norm_formula D k (f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) * 1 :=
          mul_le_mul a b c1 (Real.exp_pos _).le
      _ = _ := mul_one _
  have h_threshold_le_t : bounded_commutator_data D (integrality_conditions_main ι y₀) t η Γ B (B ^ cS) (k₀ + k) (fun i l => u₀ * f i l) :=
    fourier_approximation_product_weight (fourier_approximation_monotone_in_T hT (Nat.pow_le_pow_right hsB (by omega))) h_u0_le_u
  have h_omega_bound : (X + Y + (k₀ + k) + (X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component + 2) ^ cS ≤ B :=
    le_trans (nat_power_inequality_descent_approximation_framework (X + Y) k k₀ κ cS sigma_embedding_s_component) hB
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have mu_prime_at_base : 0 ≤ E := by rw [hE]; positivity
  have hnum : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) + 2 * E ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
    rw [hE]; exact exp_bound_by_half_pow cS κ
  have key : ∀ j, j ≤ 2 * κ → ∃ v, poly_degree_bound_structure D Γ 1 (k₀ + k) v ∧
      (∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D (k₀ + k) (u₀ * f i l - v) y ≤ (2⁻¹ : ℝ) ^ j) ∧
      (∀ y ∈ D.X, ¬ section_data D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component) y →
        p_adic_norm_formula D (k₀ + k) v y ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * E) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, zero_automorphic, fun i l hl y hy => ?_, fun y _ _ => ?_⟩
      · rw [sub_zero, pow_zero]; exact g_in_closure i l hl y hy
      · rw [kernel_zero_fn_eq_zero]; simp
    | succ j ih =>
      intro hj
      obtain ⟨v, boolean_component_weight, hv1, global_presentation_existence_conjecture_trivial⟩ := ih (by omega)
      have height_product_bound := fourier_approximation_scaled_difference h_threshold_le_t boolean_component_weight ((2 : ℂ) ^ j)
      have h_l_bound_2 : bounded_by_constant_descent_approximation_framework D t B (k₀ + k) (fun i l => (2 : ℂ) ^ j • (u₀ * f i l - v)) 1 := by
        unfold bounded_by_constant_descent_approximation_framework holds_free_lattice_evaluation
        intro i l hl y hy
        rw [seminorm_scalar_multiplication, norm_pow, Complex.norm_ofNat]
        have := hv1 i l hl y hy
        calc (2 : ℝ) ^ j * p_adic_norm_formula D (k₀ + k) (u₀ * f i l - v) y ≤ 2 ^ j * (2⁻¹ : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      obtain ⟨u, hu, select_local_pick_structure, hu2⟩ := hSc (k₀ + k) _ _ h_alg_map_in_e h_omega_bound height_product_bound h_l_bound_2
      unfold holds_free_lattice_evaluation at hu2
      have h_subset_7 : ∀ y ∈ D.X, ¬ section_data D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component) y →
          p_adic_norm_formula D (k₀ + k) u y ≤ E := by
        intro y hy h_log_height_bound_2
        rw [hE]
        have hc0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg cS
        exact h_frobenius_defect_eq (k₀ + k) (2 * κ + 2 * cS + 3) ((cS : ℝ) + 1) u hK (by linarith) hu
          (fun y hy => by linarith [select_local_pick_structure y hy]) y hy h_log_height_bound_2
      have p0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ j := by positivity
      have hn2 : ‖((2 : ℂ)⁻¹) ^ j‖ = (2⁻¹ : ℝ) ^ j := by rw [norm_pow, norm_inv, Complex.norm_ofNat]
      refine ⟨v + ((2 : ℂ)⁻¹) ^ j • u, automorphic_sum_closed boolean_component_weight (automorphic_scalar_closed hu _), fun i l hl y hy => ?_,
        fun y hy h_log_height_bound_2 => ?_⟩
      · by_cases h_log_height_bound_2 : section_data D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component) y
        · have h2 : p_adic_norm_formula D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y ≤ 1 / 2 := hu2 i l hl y hy h_log_height_bound_2
          have e : (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (-((2 : ℂ)⁻¹) ^ j) * (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
            have : ((2 : ℂ)⁻¹) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
            linear_combination (-(u₀ y * f i l y - v y)) * this
          have hn : p_adic_norm_formula D (k₀ + k) (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (2⁻¹ : ℝ) ^ j * p_adic_norm_formula D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            unfold p_adic_norm_formula; rw [e, norm_mul, norm_neg, hn2]; ring
          rw [hn, pow_succ]
          exact mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) p0
        · have a := h_bound_instance i l hl y hy h_log_height_bound_2
          have b := global_presentation_existence_conjecture_trivial y (mem_ball_implies_mem_X hy) h_log_height_bound_2
          have c := h_subset_7 y (mem_ball_implies_mem_X hy) h_log_height_bound_2
          have s1 := kernel_sub_triangle_ineq D (k₀ + k) (u₀ * f i l) (v + ((2 : ℂ)⁻¹) ^ j • u) y
          have s2 := seminorm_triangle_inequality_descent_approximation_framework D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
          rw [seminorm_scalar_multiplication, hn2] at s2
          have house_pow_le_pow_house : (2⁻¹ : ℝ) ^ (2 * κ) ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          have q_bracket_bound : (2⁻¹ : ℝ) ^ j * p_adic_norm_formula D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
          have pm_identity : 0 ≤ (2⁻¹ : ℝ) ^ j * E := mul_nonneg p0 mu_prime_at_base
          nlinarith
      · have b := global_presentation_existence_conjecture_trivial y hy h_log_height_bound_2
        have c := h_subset_7 y hy h_log_height_bound_2
        have s2 := seminorm_triangle_inequality_descent_approximation_framework D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
        rw [seminorm_scalar_multiplication, hn2] at s2
        have q_bracket_bound : (2⁻¹ : ℝ) ^ j * p_adic_norm_formula D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
        rw [pow_succ]
        nlinarith
  obtain ⟨v, boolean_component_weight, hv1, -⟩ := key (2 * κ) le_rfl
  refine ⟨v, boolean_component_weight, ?_⟩
  unfold bounded_by_constant_descent_approximation_framework holds_free_lattice_evaluation
  intro i l hl y hy
  exact le_trans (hv1 i l hl y hy) (half_pow_le_exp_neg_nat κ)

end almost_complex_lattice_automorphic.descent_approximation_framework
