import Mathlib
import Proofs.descent_approximation_framework
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework
open Matrix Complex
open W hiding universal_tuple_predicate exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open matrix_determinant_diophantine_approximation hiding joint_property_prop subring_sup_etale_patching existence_of_galois_span_family linear_independence_span_bound goal_g transfer_of_structure_between_domains

theorem map_one_is_one_descent_approximation_framework {m : ℕ} : over_morphism_component_properties (1 : sq_matrix m ℚ) = 1 := by
  unfold over_morphism_component_properties; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem membership_under_unit_map_iff {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} : y ∈ symplectic_structure D (over_morphism_component_properties 1) ↔ y ∈ D.X := by
  simp [symplectic_structure, map_one_is_one_descent_approximation_framework]

theorem mem_image_subset_domain {D : data_bundle_almost_complex_lattice_automorphic} {l : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ} (h : y ∈ symplectic_structure D (over_morphism_component_properties l)) : y ∈ D.X := by
  simp only [symplectic_structure, Set.mem_setOf_eq] at h; exact h.1

theorem seminorm_nonneg_descent_approximation_framework (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : 0 ≤ inner_product_of_Z_up D y := by
  unfold matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up; exact norm_nonneg _

theorem weighted_seminorm_nonneg (D : data_bundle_almost_complex_lattice_automorphic) (k : ℕ) (f : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) : 0 ≤ p_adic_norm_formula D k f y := by
  unfold p_adic_norm_formula; positivity

theorem weighted_seminorm_zero (D : data_bundle_almost_complex_lattice_automorphic) (k : ℕ) (y : vec_2 D.n ℝ) : p_adic_norm_formula D k 0 y = 0 := by
  unfold p_adic_norm_formula; simp

theorem weighted_seminorm_sub_triangle (D : data_bundle_almost_complex_lattice_automorphic) (k : ℕ) (f g : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) :
    p_adic_norm_formula D k (f - g) y ≤ p_adic_norm_formula D k f y + p_adic_norm_formula D k g y := by
  unfold p_adic_norm_formula; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)

theorem weighted_seminorm_triangle (D : data_bundle_almost_complex_lattice_automorphic) (k : ℕ) (f g : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) :
    p_adic_norm_formula D k (f + g) y ≤ p_adic_norm_formula D k f y + p_adic_norm_formula D k g y := by
  unfold p_adic_norm_formula; rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem weighted_seminorm_scalar_mul (D : data_bundle_almost_complex_lattice_automorphic) (k : ℕ) (c : ℂ) (f : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) :
    p_adic_norm_formula D k (c • f) y = ‖c‖ * p_adic_norm_formula D k f y := by
  unfold p_adic_norm_formula; rw [Pi.smul_apply, norm_smul]; ring

theorem weighted_seminorm_product (D : data_bundle_almost_complex_lattice_automorphic) (a b : ℕ) (f g : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) :
    p_adic_norm_formula D (a + b) (f * g) y = p_adic_norm_formula D a f y * p_adic_norm_formula D b g y := by
  unfold p_adic_norm_formula
  rw [Pi.mul_apply, norm_mul, pow_add, Real.sqrt_mul (pow_nonneg (seminorm_nonneg_descent_approximation_framework D y) a)]; ring

theorem class_add_closed {D : data_bundle_almost_complex_lattice_automorphic} {f g : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) (hg : D.smooth_decay_condition g) : D.smooth_decay_condition (f + g) := by
  unfold data_bundle_almost_complex_lattice_automorphic.smooth_decay_condition at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp only [Pi.add_apply, e y hy, e' y hy]⟩

theorem class_sub_closed {D : data_bundle_almost_complex_lattice_automorphic} {f g : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) (hg : D.smooth_decay_condition g) : D.smooth_decay_condition (f - g) := by
  unfold data_bundle_almost_complex_lattice_automorphic.smooth_decay_condition at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ - ψ, hφ.sub hψ, fun y hy => by simp only [Pi.sub_apply, e y hy, e' y hy]⟩

theorem class_mul_closed {D : data_bundle_almost_complex_lattice_automorphic} {f g : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) (hg : D.smooth_decay_condition g) : D.smooth_decay_condition (f * g) := by
  unfold data_bundle_almost_complex_lattice_automorphic.smooth_decay_condition at *
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp only [Pi.mul_apply, e y hy, e' y hy]⟩

theorem class_scalar_closed {D : data_bundle_almost_complex_lattice_automorphic} {f : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) (c : ℂ) : D.smooth_decay_condition (c • f) := by
  unfold data_bundle_almost_complex_lattice_automorphic.smooth_decay_condition at *
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨c • φ, hφ.const_smul c, fun y hy => by simp only [Pi.smul_apply, e y hy]⟩

theorem class_zero {D : data_bundle_almost_complex_lattice_automorphic} : D.smooth_decay_condition (0 : vec_2 D.n ℝ → ℂ) := by
  unfold data_bundle_almost_complex_lattice_automorphic.smooth_decay_condition
  exact ⟨0, differentiableOn_const 0, fun y _ => rfl⟩

theorem polynomial_growth_sum {m : ℕ} {S : Set (vec_2 m ℝ)} {f g : vec_2 m ℝ → ℂ}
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

theorem polynomial_growth_neg {m : ℕ} {S : Set (vec_2 m ℝ)} {g : vec_2 m ℝ → ℂ}
    (hg : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖g y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖-g y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hg
  exact ⟨C, j, fun y hy => by rw [norm_neg]; exact h y hy⟩

theorem polynomial_growth_product {m : ℕ} {S : Set (vec_2 m ℝ)} {f g : vec_2 m ℝ → ℂ}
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

theorem polynomial_growth_scalar_multiple {m : ℕ} {S : Set (vec_2 m ℝ)} {f : vec_2 m ℝ → ℂ} (c : ℂ)
    (hf : ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ S, ‖c * f y‖ ≤ C * (1 + ‖y‖) ^ j := by
  obtain ⟨C, j, h⟩ := hf
  refine ⟨‖c‖ * C, j, fun y hy => ?_⟩
  rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg c)

theorem almost_polynomial_sum {D : data_bundle_almost_complex_lattice_automorphic} {l : sq_matrix D.n ℚ} {f g : vec_2 D.n ℝ → ℂ} (hf : matrix_determinant_diophantine_approximation.cell_lifting_data D l f) (hg : matrix_determinant_diophantine_approximation.cell_lifting_data D l g) :
    matrix_determinant_diophantine_approximation.cell_lifting_data D l (f + g) := by
  unfold matrix_determinant_diophantine_approximation.cell_lifting_data at *
  exact ⟨class_add_closed hf.1 hg.1, polynomial_growth_sum hf.2 hg.2⟩

theorem almost_polynomial_diff {D : data_bundle_almost_complex_lattice_automorphic} {l : sq_matrix D.n ℚ} {f g : vec_2 D.n ℝ → ℂ} (hf : matrix_determinant_diophantine_approximation.cell_lifting_data D l f) (hg : matrix_determinant_diophantine_approximation.cell_lifting_data D l g) :
    matrix_determinant_diophantine_approximation.cell_lifting_data D l (f - g) := by
  unfold matrix_determinant_diophantine_approximation.cell_lifting_data at *
  refine ⟨class_sub_closed hf.1 hg.1, ?_⟩
  obtain ⟨C, j, h⟩ := polynomial_growth_sum hf.2 (polynomial_growth_neg hg.2)
  exact ⟨C, j, fun y hy => by simpa [sub_eq_add_neg] using h y hy⟩

theorem almost_polynomial_product {D : data_bundle_almost_complex_lattice_automorphic} {l : sq_matrix D.n ℚ} {f g : vec_2 D.n ℝ → ℂ} (hf : matrix_determinant_diophantine_approximation.cell_lifting_data D l f) (hg : matrix_determinant_diophantine_approximation.cell_lifting_data D l g) :
    matrix_determinant_diophantine_approximation.cell_lifting_data D l (f * g) := by
  unfold matrix_determinant_diophantine_approximation.cell_lifting_data at *
  exact ⟨class_mul_closed hf.1 hg.1, polynomial_growth_product hf.2 hg.2⟩

theorem almost_polynomial_scalar_multiple {D : data_bundle_almost_complex_lattice_automorphic} {l : sq_matrix D.n ℚ} {f : vec_2 D.n ℝ → ℂ} (hf : matrix_determinant_diophantine_approximation.cell_lifting_data D l f) (c : ℂ) :
    matrix_determinant_diophantine_approximation.cell_lifting_data D l (c • f) := by
  unfold matrix_determinant_diophantine_approximation.cell_lifting_data at *
  exact ⟨class_scalar_closed hf.1 c, polynomial_growth_scalar_multiple c hf.2⟩

theorem almost_polynomial_zero {D : data_bundle_almost_complex_lattice_automorphic} {l : sq_matrix D.n ℚ} : matrix_determinant_diophantine_approximation.cell_lifting_data D l (0 : vec_2 D.n ℝ → ℂ) := by
  unfold matrix_determinant_diophantine_approximation.cell_lifting_data
  exact ⟨class_zero, 0, 0, fun y _ => by simp⟩

theorem almost_polynomial_degree_monotone {D : data_bundle_almost_complex_lattice_automorphic} {u : vec_2 D.n ℝ → ℂ} (hu : matrix_determinant_diophantine_approximation.cell_lifting_data D 1 u) (l : sq_matrix D.n ℚ) : matrix_determinant_diophantine_approximation.cell_lifting_data D l u := by
  unfold matrix_determinant_diophantine_approximation.cell_lifting_data at *
  obtain ⟨h1, C, j, h⟩ := hu
  exact ⟨h1, C, j, fun y hy => h y (membership_under_unit_map_iff.mpr (mem_image_subset_domain hy))⟩

theorem automorphic_function_transformation_law_descent_approximation_framework_2 {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {K : ℕ} {v : vec_2 D.n ℝ → ℂ} (boolean_component_weight : poly_degree_bound_structure D Γ 1 K v)
    {γ : gl_int D.n} (hγ : γ ∈ Γ) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) : v (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ K * v y := by
  unfold poly_degree_bound_structure at boolean_component_weight
  exact boolean_component_weight.2 γ hγ (by rw [mul_one, one_mul]) y (membership_under_unit_map_iff.mpr hy)

theorem automorphic_implies_almost_polynomial {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {K : ℕ} {v : vec_2 D.n ℝ → ℂ} (boolean_component_weight : poly_degree_bound_structure D Γ 1 K v) :
    matrix_determinant_diophantine_approximation.cell_lifting_data D 1 v := by
  unfold poly_degree_bound_structure at boolean_component_weight; exact boolean_component_weight.1

theorem automorphic_sum {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {K : ℕ} {v w : vec_2 D.n ℝ → ℂ}
    (boolean_component_weight : poly_degree_bound_structure D Γ 1 K v) (hw : poly_degree_bound_structure D Γ 1 K w) : poly_degree_bound_structure D Γ 1 K (v + w) := by
  unfold poly_degree_bound_structure
  refine ⟨almost_polynomial_sum (automorphic_implies_almost_polynomial boolean_component_weight) (automorphic_implies_almost_polynomial hw), fun γ hγ _ y hy => ?_⟩
  have hy' := membership_under_unit_map_iff.mp hy
  simp only [Pi.add_apply]
  rw [automorphic_function_transformation_law_descent_approximation_framework_2 boolean_component_weight hγ hy', automorphic_function_transformation_law_descent_approximation_framework_2 hw hγ hy']; ring

theorem automorphic_scalar_multiple {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {K : ℕ} {v : vec_2 D.n ℝ → ℂ}
    (boolean_component_weight : poly_degree_bound_structure D Γ 1 K v) (c : ℂ) : poly_degree_bound_structure D Γ 1 K (c • v) := by
  unfold poly_degree_bound_structure
  refine ⟨almost_polynomial_scalar_multiple (automorphic_implies_almost_polynomial boolean_component_weight) c, fun γ hγ _ y hy => ?_⟩
  have hy' := membership_under_unit_map_iff.mp hy
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [automorphic_function_transformation_law_descent_approximation_framework_2 boolean_component_weight hγ hy']; ring

theorem automorphic_zero {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {K : ℕ} : poly_degree_bound_structure D Γ 1 K (0 : vec_2 D.n ℝ → ℂ) := by
  unfold poly_degree_bound_structure
  exact ⟨almost_polynomial_zero, fun γ _ _ y _ => by simp⟩

theorem truncation_level_monotone {D : data_bundle_almost_complex_lattice_automorphic} {Z Z' : ℕ} {y : vec_2 D.n ℝ} (h : Z ≤ Z') (hT : section_data D Z y) : section_data D Z' y := by
  unfold section_data at *
  refine ⟨hT.1, fun a ha => ?_⟩
  have h1 := hT.2 a ha
  have one_point_weighted_sum_probabilistic_independence_bounds : (Z : ℝ) ≤ Z' := by exact_mod_cast h
  have h_z_nonneg : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  rcases le_or_gt (int_to_rat_coe (cast_vec_int_to_rat a) ⬝ᵥ D.real_quadratic_operator y *ᵥ int_to_rat_coe (cast_vec_int_to_rat a)) 0 with hq | hq
  · nlinarith
  · nlinarith

theorem approximation_bound_monotone_descent_approximation_framework {D : data_bundle_almost_complex_lattice_automorphic} {y₀ : vec_2 D.n ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {η : ℝ} {T T' : ℕ}
    {l : Fin 2 → sq_matrix D.n ℚ} {x : vec_2 D.n ℝ} (h : contraction_condition_matrix_determinant_diophantine_approximation D y₀ t η T l x) (hT : T ≤ T') : contraction_condition_matrix_determinant_diophantine_approximation D y₀ t η T' l x := by
  unfold contraction_condition_matrix_determinant_diophantine_approximation multiplicative_submultiplicative at *
  obtain ⟨⟨h_log_height_bound_2, theorem_aux, N, hN, hcx⟩, h2, h3⟩ := h
  exact ⟨⟨truncation_level_monotone hT h_log_height_bound_2, theorem_aux, N, le_trans hN hT, hcx⟩, h2, h3⟩

theorem poincare_series_bound_monotone {D : data_bundle_almost_complex_lattice_automorphic} {y₀ : vec_2 D.n ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {η : ℝ} {Γ : Subgroup (gl_int D.n)}
    {B T T' k : ℕ} {f : pair_nb_condition D} (hT : bounded_commutator_data D y₀ t η Γ B T k f) (h : T' ≤ T) : bounded_commutator_data D y₀ t η Γ B T' k f := by
  unfold bounded_commutator_data at *
  exact ⟨hT.1, fun l x hl hx => hT.2 l x hl (approximation_bound_monotone_descent_approximation_framework hx h)⟩

theorem poincarere_series_weight_addition {D : data_bundle_almost_complex_lattice_automorphic} {y₀ : vec_2 D.n ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {η : ℝ} {Γ : Subgroup (gl_int D.n)}
    {B T k k₀ : ℕ} {f : pair_nb_condition D} {u : vec_2 D.n ℝ → ℂ} (hT : bounded_commutator_data D y₀ t η Γ B T k f) (hu : poly_degree_bound_structure D Γ 1 k₀ u) :
    bounded_commutator_data D y₀ t η Γ B T (k₀ + k) (fun i l => u * f i l) := by
  unfold bounded_commutator_data holds_free_lattice_evaluation at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨almost_polynomial_product (almost_polynomial_degree_monotone (automorphic_implies_almost_polynomial hu) l) (h1 i l hl y hy).1, fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · have e1 := automorphic_function_transformation_law_descent_approximation_framework_2 hu hγ (mem_image_subset_domain hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.mul_apply]
    rw [e1, e2]; ring
  · simp only [Pi.mul_apply]
    rw [h2 l x hl hx]

theorem shift_preserves_condition_descent_approximation_framework {D : data_bundle_almost_complex_lattice_automorphic} {y₀ : vec_2 D.n ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {η : ℝ} {Γ : Subgroup (gl_int D.n)}
    {B T K : ℕ} {F : pair_nb_condition D} {v : vec_2 D.n ℝ → ℂ} (hT : bounded_commutator_data D y₀ t η Γ B T K F) (boolean_component_weight : poly_degree_bound_structure D Γ 1 K v) (c : ℂ) :
    bounded_commutator_data D y₀ t η Γ B T K (fun i l => c • (F i l - v)) := by
  unfold bounded_commutator_data holds_free_lattice_evaluation at *
  obtain ⟨h1, h2⟩ := hT
  refine ⟨fun i l hl y hy => ⟨almost_polynomial_scalar_multiple (almost_polynomial_diff (h1 i l hl y hy).1 (almost_polynomial_degree_monotone (automorphic_implies_almost_polynomial boolean_component_weight) l)) c,
    fun γ hγ => ?_⟩, fun l x hl hx => ?_⟩
  · have e1 := automorphic_function_transformation_law_descent_approximation_framework_2 boolean_component_weight hγ (mem_image_subset_domain hy)
    have e2 := (h1 i l hl y hy).2 γ hγ
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [e1, e2]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [h2 l x hl hx]


theorem condition_monotone_subgroup {D : data_bundle_almost_complex_lattice_automorphic} {Γ Γ' : Subgroup (gl_int D.n)} {l : sq_matrix D.n ℚ} {K : ℕ} {v : vec_2 D.n ℝ → ℂ}
    (boolean_component_weight : poly_degree_bound_structure D Γ' l K v) (h : Γ ≤ Γ') : poly_degree_bound_structure D Γ l K v := by
  unfold poly_degree_bound_structure at *
  exact ⟨boolean_component_weight.1, fun γ hγ => boolean_component_weight.2 γ (h hγ)⟩

theorem sum_preserves_vanishing_descent_approximation_framework {D : data_bundle_almost_complex_lattice_automorphic} {l : sq_matrix D.n ℚ} {ι : Type} (s : Finset ι) (F : ι → vec_2 D.n ℝ → ℂ)
    (h : ∀ j ∈ s, matrix_determinant_diophantine_approximation.cell_lifting_data D l (F j)) : matrix_determinant_diophantine_approximation.cell_lifting_data D l (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (almost_polynomial_zero (D := D) (l := l))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact almost_polynomial_sum (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem conjugate_l_is_l {D : data_bundle_almost_complex_lattice_automorphic} {γ : gl_int D.n} {l : sq_matrix D.n ℚ} (h : map_int_to_rat γ * l = l * map_int_to_rat γ) : map_int_to_rat γ * l * map_int_to_rat γ⁻¹ = l := by
  have h1 : map_int_to_rat γ * map_int_to_rat γ⁻¹ = 1 := by
    unfold map_int_to_rat
    show ((↑γ : Matrix (Fin D.n) (Fin D.n) ℤ).map (Int.castRingHom ℚ)) * ((↑γ⁻¹ : Matrix (Fin D.n) (Fin D.n) ℤ).map (Int.castRingHom ℚ)) = 1
    rw [← Matrix.map_mul, Units.mul_inv]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [h, mul_assoc, h1, mul_one]

theorem linear_combination_preserves_condition {D : data_bundle_almost_complex_lattice_automorphic} {y₀ : vec_2 D.n ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {η : ℝ} {Γ : Subgroup (gl_int D.n)}
    {B T k m : ℕ} {f : Fin m → pair_nb_condition D} (hf : ∀ j, bounded_commutator_data D y₀ t η Γ B T k (f j)) (a : Fin m → ℂ) :
    bounded_commutator_data D y₀ t η Γ B T k (fun i l => ∑ j, a j • f j i l) := by
  unfold bounded_commutator_data holds_free_lattice_evaluation at *
  refine ⟨fun i l hl y hy => ⟨sum_preserves_vanishing_descent_approximation_framework _ _ fun j _ => almost_polynomial_scalar_multiple ((hf j).1 i l hl y hy).1 (a j), fun γ hγ => ?_⟩,
    fun l x hl hx => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [((hf j).1 i l hl y hy).2 γ hγ]; ring
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [(hf j).2 l x hl hx]

theorem norm_bound_linear_combination_descent_approximation_framework {D : data_bundle_almost_complex_lattice_automorphic} {k m : ℕ} (a : Fin m → ℂ) (F : Fin m → vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ)
    (h : ∀ j, p_adic_norm_formula D k (F j) y ≤ 1) : p_adic_norm_formula D k (∑ j, a j • F j) y ≤ ∑ j, ‖a j‖ := by
  unfold p_adic_norm_formula at *
  rw [Finset.sum_apply]
  calc ‖∑ j, (a j • F j) y‖ * √(inner_product_of_Z_up D y ^ k) ≤ (∑ j, ‖(a j • F j) y‖) * √(inner_product_of_Z_up D y ^ k) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)
    _ = ∑ j, ‖a j‖ * (‖F j y‖ * √(inner_product_of_Z_up D y ^ k)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, norm_smul]; ring
    _ ≤ ∑ j, ‖a j‖ * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)
    _ = ∑ j, ‖a j‖ := by simp

theorem exponential_bound_inequality_descent_approximation_framework (s B κ d₀ K Y combined_param supported_by_K_only e₁ c : ℕ) (hs : 2 ≤ s) (hK : K + 2 ≤ s) (hY : Y + 2 ≤ s)
    (hd : d₀ ≤ s ^ e₁) (he₁ : 1 ≤ e₁)
    (hc : 3 * (combined_param + (supported_by_K_only + e₁) * combined_param) + 2 * (5 ^ combined_param * 3 ^ ((supported_by_K_only + e₁) * combined_param) * ((supported_by_K_only + e₁) * combined_param + 1).factorial) + 1 ≤ c)
    (hB : s ^ c ≤ B)
    (hκ : (κ : ℝ) ≤ ((K : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ supported_by_K_only + Real.log ((d₀ : ℝ) + 2) + 1) :
    (s + κ) ^ combined_param ≤ B := by
  obtain ⟨m, hm⟩ : ∃ m, m = (supported_by_K_only + e₁) * combined_param := ⟨_, rfl⟩
  rw [← hm] at hc
  have hc1 : 1 ≤ c := by omega
  have eval2_homogeneous_scaling_compatible_embedding_lifting : s ≤ s ^ c := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ c := Nat.pow_le_pow_right (by omega) hc1
  have hsB : s ≤ B := le_trans eval2_homogeneous_scaling_compatible_embedding_lifting hB
  have h_rs_bound : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have h_b_le_c_n : ((s : ℝ)) ^ c ≤ B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hB0 : (0 : ℝ) < B := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log B := ⟨_, rfl⟩
  have h_exp_eq_abs_norm : Real.exp L = B := by rw [hL]; exact Real.exp_log hB0
  have l_pos : 0 ≤ L := by rw [hL]; exact Real.log_nonneg hB1
  have h_evals_vanish : (Y : ℝ) + 2 ≤ B := by exact_mod_cast (by omega : Y + 2 ≤ B)
  have h_log_y_eq : Real.log ((B : ℝ) + Y + 2) ≤ 1 + L := by
    have h1 : Real.log ((B : ℝ) + Y + 2) ≤ Real.log (2 * B) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hB0.ne'] at h1
    have := Real.log_two_lt_d9
    rw [hL]; linarith
  have h_log_pos_3 : 0 ≤ Real.log ((B : ℝ) + Y + 2) := Real.log_nonneg (by linarith)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = s + L + 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hsA : (s : ℝ) ≤ A := by rw [hA]; linarith
  have k_div_r_nonneg : (K : ℝ) + 2 ≤ s := by exact_mod_cast hK
  have hP : ((K : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ supported_by_K_only ≤ A ^ supported_by_K_only :=
    pow_le_pow_left₀ (by positivity) (by rw [hA]; linarith) supported_by_K_only
  have hD : Real.log ((d₀ : ℝ) + 2) ≤ (s : ℝ) ^ e₁ + 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < d₀ + 2)
    have h2 : (d₀ : ℝ) ≤ (s : ℝ) ^ e₁ := by exact_mod_cast hd
    linarith
  have e1 : A ≤ A ^ (supported_by_K_only + e₁) := le_self_pow₀ hA1 (by omega)
  have e2 : A ^ supported_by_K_only ≤ A ^ (supported_by_K_only + e₁) := pow_le_pow_right₀ hA1 (by omega)
  have g_inverse_lipschitz : (s : ℝ) ^ e₁ ≤ A ^ (supported_by_K_only + e₁) :=
    le_trans (pow_le_pow_left₀ (by positivity) hsA e₁) (pow_le_pow_right₀ hA1 (by omega))
  have eventually_property_c_at_top : (1 : ℝ) ≤ A ^ (supported_by_K_only + e₁) := one_le_pow₀ hA1
  have hsum : (s : ℝ) + κ ≤ 5 * A ^ (supported_by_K_only + e₁) := by linarith
  have house_pow_le_pow_house : ((s : ℝ) + κ) ^ combined_param ≤ 5 ^ combined_param * A ^ m := by
    calc ((s : ℝ) + κ) ^ combined_param ≤ (5 * A ^ (supported_by_K_only + e₁)) ^ combined_param := pow_le_pow_left₀ (by positivity) hsum combined_param
      _ = 5 ^ combined_param * A ^ m := by rw [mul_pow, ← pow_mul, hm]
  have combined_param_bound : ((s : ℝ) + κ) ^ combined_param ≤ B := by
    refine le_trans house_pow_le_pow_house ?_
    have h_unit_valuation : 4 * (s : ℝ) ≤ (s : ℝ) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ s) (by linarith : (0:ℝ) ≤ s - 2))
        (by linarith : (0:ℝ) ≤ s + 2)]
    rcases le_or_gt L s with h_decomposition_2 | h_decomposition_2
    · have coeff_map_3 : A ≤ (s : ℝ) ^ 3 := by rw [hA]; linarith
      have h5 : (5 : ℝ) ≤ (s : ℝ) ^ 3 :=    by linarith
      calc (5 : ℝ) ^ combined_param * A ^ m ≤ ((s : ℝ) ^ 3) ^ combined_param * ((s : ℝ) ^ 3) ^ m :=
            mul_le_mul (pow_le_pow_left₀    (by norm_num) h5 combined_param) (pow_le_pow_left₀ (by linarith) coeff_map_3 m)
              (by positivity) (by positivity)
        _ = (s : ℝ) ^ (3 * (combined_param + m)) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
        _ ≤ (s : ℝ) ^ c := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ B := h_b_le_c_n
    · have complexification_tensor_lift_2 : 1 ≤ L := by linarith
      have coeff_map_3 : A ≤ 3 * L := by rw [hA]; linarith
      have hLc : (c : ℝ) / 2 ≤    L := by
        have h1 : Real.log ((s    : ℝ) ^ c) ≤ L := by rw [hL]; exact Real.log_le_log (by positivity) h_b_le_c_n
        rw [Real.log_pow] at h1
        have h2 : Real.log 2 ≤    Real.log s := Real.log_le_log (by norm_num) h_rs_bound
        have := Real.log_two_gt_d9
        have h3 : (c : ℝ) * (1/2) ≤ c * Real.log s := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hQ : ((5 ^ combined_param * 3 ^ m * (m + 1).factorial : ℕ) : ℝ) ≤ L := by
        have : ((2 * (5 ^ combined_param * 3 ^ m * (m + 1).factorial) : ℕ) : ℝ) ≤ c := by exact_mod_cast (by omega)
        push_cast at this ⊢; linarith
      push_cast at hQ
      have hfac : (0 : ℝ) < (m    + 1).factorial := by exact_mod_cast Nat.factorial_pos _
      have exp_nilpotent_intertiner := Real.pow_div_factorial_le_exp L l_pos (m + 1)
      rw [h_exp_eq_abs_norm] at exp_nilpotent_intertiner
      calc (5 : ℝ) ^ combined_param * A ^ m ≤ 5 ^ combined_param * (3 * L) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) coeff_map_3 m) (by positivity)
        _ = (5 ^ combined_param * 3 ^ m * (m + 1).factorial) * L ^ m / (m + 1).factorial := by
            rw [mul_pow, eq_div_iff hfac.ne']; ring
        _ ≤ L * L ^ m / (m + 1).factorial := by
            apply div_le_div_of_nonneg_right _ hfac.le
            exact mul_le_mul_of_nonneg_right hQ (by positivity)
        _ = L ^ (m + 1) / (m +    1).factorial := by rw [pow_succ]; ring
        _ ≤ B := exp_nilpotent_intertiner
  exact_mod_cast combined_param_bound

open scoped BoundedContinuousFunction

def index_set_type (D : data_bundle_almost_complex_lattice_automorphic) (t : Fin 2 → sq_matrix D.n ℚ) (B : ℕ) : Type :=
  {p : Fin 2 × sq_matrix D.n ℚ × vec_2 D.n ℝ // morphism_data_spectral_diophantine_framework D B (t p.1) p.2.1 ∧ p.2.2 ∈ symplectic_structure D (over_morphism_component_properties p.2.1)}

instance index_set_discrete_topology (D : data_bundle_almost_complex_lattice_automorphic) (t : Fin 2 → sq_matrix D.n ℚ) (B : ℕ) : TopologicalSpace (index_set_type D t B) := ⊥

instance index_set_is_discrete (D : data_bundle_almost_complex_lattice_automorphic) (t : Fin 2 → sq_matrix D.n ℚ) (B : ℕ) : DiscreteTopology (index_set_type D t B) := ⟨rfl⟩

def eval_scaled_function {D : data_bundle_almost_complex_lattice_automorphic} {t : Fin 2 → sq_matrix D.n ℚ} {B : ℕ} (K : ℕ) (F : pair_nb_condition D) (p : index_set_type D t B) : ℂ :=
  F p.1.1 p.1.2.1 p.1.2.2 * ((√(inner_product_of_Z_up D p.1.2.2 ^ K) : ℝ) : ℂ)

theorem norm_of_scaled_eval {D : data_bundle_almost_complex_lattice_automorphic} {t : Fin 2 → sq_matrix D.n ℚ} {B : ℕ} (K : ℕ) (F : pair_nb_condition D) (p : index_set_type D t B) :
    ‖eval_scaled_function K F p‖ = p_adic_norm_formula D K (F p.1.1 p.1.2.1) p.1.2.2 := by
  unfold eval_scaled_function p_adic_norm_formula; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

def bounded_continuous_function_from_eval {D : data_bundle_almost_complex_lattice_automorphic} {t : Fin 2 → sq_matrix D.n ℚ} {B : ℕ} (K : ℕ) (F : pair_nb_condition D) (C : ℝ)
    (h : ∀ p : index_set_type D t B, ‖eval_scaled_function K F p‖ ≤ C) : index_set_type D t B →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfDiscrete (eval_scaled_function K F) (2 * C) fun x y => by
    have := dist_le_norm_add_norm (eval_scaled_function K F x) (eval_scaled_function K F y); linarith [h x, h y]

theorem bounded_continuous_function_coeval {D : data_bundle_almost_complex_lattice_automorphic} {t : Fin 2 → sq_matrix D.n ℚ} {B : ℕ} (K : ℕ) (F : pair_nb_condition D) (C : ℝ)
    (h : ∀ p : index_set_type D t B, ‖eval_scaled_function K F p‖ ≤ C) (p : index_set_type D t B) : bounded_continuous_function_from_eval K F C h p = eval_scaled_function K F p := rfl

def linear_combination_def_descent_approximation_framework {D : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} (f : Fin m → pair_nb_condition D) (a : Fin m → ℂ) : pair_nb_condition D := fun i l => ∑ j, a j • f j i l

def index_set_mk {D : data_bundle_almost_complex_lattice_automorphic} {t : Fin 2 → sq_matrix D.n ℚ} {B : ℕ} (i : Fin 2) (l : sq_matrix D.n ℚ) (y : vec_2 D.n ℝ)
    (hl : morphism_data_spectral_diophantine_framework D B (t i) l) (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) : index_set_type D t B := Subtype.mk (i, l, y) ⟨hl, hy⟩

theorem chain_of_five_hypotheses_implies_conclusion : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property → matrix_determinant_diophantine_approximation.rank_transfer_property → multiplicative_approximation → bounded_growth_with_lub_condition → good_triples_height → linear_dependence_property := by
  intro h_regularization h_gen_result h_intro_var_55 h_last_component_11 h_intro_124 η hη D₀ y₀ t₀ h_k_g_snd n
  obtain ⟨combined_param, tau_pow_mem_A, -, hA⟩ := h_intro_var_55 η hη D₀ y₀ t₀ h_k_g_snd n
  obtain ⟨supported_by_K_only, tau_map, -, hL⟩ := h_last_component_11 D₀ y₀ t₀ h_k_g_snd n
  obtain ⟨countable_mv_polynomial, hM⟩ := h_gen_result D₀ h_k_g_snd.exists_decomposition.1 n
  obtain ⟨c, hermitian_matrix_eq, supported_by_k_3, hc⟩ : ∃ c : ℕ, combined_param ≤ c ∧ supported_by_K_only ≤ c ∧ 3 * (combined_param + (supported_by_K_only + (countable_mv_polynomial + n + 1)) * combined_param) +
      2 * (5 ^ combined_param * 3 ^ ((supported_by_K_only + (countable_mv_polynomial + n + 1)) * combined_param) * ((supported_by_K_only + (countable_mv_polynomial + n + 1)) * combined_param + 1).factorial) + 1 ≤ c :=
    ⟨3 * (combined_param + (supported_by_K_only + (countable_mv_polynomial + n + 1)) * combined_param) + 2 * (5 ^ combined_param * 3 ^ ((supported_by_K_only + (countable_mv_polynomial + n + 1)) * combined_param) *
      ((supported_by_K_only + (countable_mv_polynomial + n + 1)) * combined_param + 1).factorial) + 1 + combined_param + supported_by_K_only, by omega, by omega, by omega⟩
  refine ⟨c, (), trivial, ?_⟩
  intro D ι X t h_discriminant_3 hn hBC h_poly_comb_prop Γ Y B h_intro_var_3 k k₀ N z f hk hk₀ hB theta_span_submodule_2 hf
  have hΓ : Γ ≤ D.tag_of 3 := h_intro_var_3.1
  obtain ⟨-, -, -, -, C₁, c₁, hgr, -⟩ := h_regularization D
  have gram_det_result : ∀ y ∈ D.X, 0 < inner_product_of_Z_up D y := fun y hy => (hgr y hy).1
  have hc1 : 1 ≤ c := by omega
  have pfaffian_as_determinant_of_submatrix : 2 ≤ X + Y + 2 := by omega
  have c_lt_two_pow : c < 2 ^ c := Nat.lt_two_pow_self
  have h_analytic_at_3 : 2 ^ c ≤ (X + Y + 2) ^ c := Nat.pow_le_pow_left pfaffian_as_determinant_of_submatrix c
  have h_le_k0 : combined_param ≤ k₀ := by omega
  have algebra_map_mem_2 : (X + 2) ^ supported_by_K_only ≤ k₀ :=
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) supported_by_K_only) (Nat.pow_le_pow_right (by omega) supported_by_k_3)) hk₀
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  obtain ⟨u₀, h_u_zero, h_remaining_11, h_u_2⟩ := hL D ι X t h_discriminant_3 hn hBC h_poly_comb_prop B k₀ algebra_map_mem_2
  have degree_bound_struct : poly_degree_bound_structure D Γ 1 k₀ u₀ := condition_monotone_subgroup h_u_zero.1 hΓ
  have hde : derivation_as_end D ≤ n := by
    unfold derivation_as_end good_dim
    exact le_trans (Nat.div_le_self _ _) (le_trans (Matrix.rank_le_width _) hn)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = (X + 2) ^ countable_mv_polynomial * Y * (k₀ + k + 1) ^ derivation_as_end D := ⟨_, rfl⟩
  have h_d0_bound_2 : d₀ ≤ (X + Y + k + k₀ + 2) ^ (countable_mv_polynomial + n + 1) := by
    rw [hd₀]
    have a1 : (X + 2) ^ countable_mv_polynomial ≤ (X + Y + k + k₀ + 2) ^ countable_mv_polynomial := Nat.pow_le_pow_left (by omega) countable_mv_polynomial
    have a2 : Y ≤ X + Y + k + k₀ + 2 := by omega
    have a3 : (k₀ + k + 1) ^ derivation_as_end D ≤ (X + Y + k + k₀ + 2) ^ n :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hde)
    calc (X + 2) ^ countable_mv_polynomial * Y * (k₀ + k + 1) ^ derivation_as_end D ≤ (X + Y + k + k₀ + 2) ^ countable_mv_polynomial * (X + Y + k + k₀ + 2) *
          (X + Y + k + k₀ + 2) ^ n := Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = (X + Y + k + k₀ + 2) ^ (countable_mv_polynomial + n + 1) := by ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((k₀ : ℝ) + k + Real.log (B + Y + 2) + 2) ^ supported_by_K_only := ⟨_, rfl⟩
  have one_le_b : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hP0 : 0 ≤ P := by
    rw [hP]; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ B + Y + 2); positivity
  have log_le_id : 0 ≤ Real.log ((d₀ : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d₀ : (0:ℝ) ≤ d₀)])
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = ⌈P + Real.log ((d₀ : ℝ) + 2)⌉₊ := ⟨_, rfl⟩
  have h_kappa_ge_one : P + Real.log ((d₀ : ℝ) + 2) ≤ κ := by rw [hκ]; exact Nat.le_ceil _
  have h_softplus_cont_diff : (κ : ℝ) ≤ (((k₀ + k : ℕ) : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ supported_by_K_only + Real.log ((d₀ : ℝ) + 2) + 1 := by
    have := Nat.ceil_lt_add_one (add_nonneg hP0 log_le_id)
    rw [← hκ, hP] at this; push_cast; linarith
  have hBA : (X + Y + k + k₀ + κ + 2) ^ combined_param ≤ B := by
    have := exponential_bound_inequality_descent_approximation_framework (X + Y + k + k₀ + 2) B κ d₀ (k₀ + k) Y combined_param supported_by_K_only (countable_mv_polynomial + n + 1) c (by omega) (by omega) (by omega)
      h_d0_bound_2 (by omega) hc hB h_softplus_cont_diff
    rwa [show X + Y + k + k₀ + 2 + κ = X + Y + k + k₀ + κ + 2 by omega] at this
  have hdim : ∀ (j : ℕ) (F : Fin j → vec_2 D.n ℝ → ℂ), (∀ i, poly_degree_bound_structure D Γ 1 (k₀ + k) (F i)) →
      LinearIndependent ℂ (fun i (y : D.X) => F i y) → j ≤ d₀ := fun j F h1 h2 => by
    rw [hd₀]; exact hM D ι X Γ Y (k₀ + k) j F h_discriminant_3 hn hBC h_intro_var_3 h1 h2
  have factorial_degree_bound : ∀ a, bounded_commutator_data D (integrality_conditions_main ι y₀) t η Γ B (B ^ c) k (linear_combination_def_descent_approximation_framework f a) := fun a => linear_combination_preserves_condition (fun j => (hf j).1) a
  have analytic_structure_prop : ∀ a, bounded_commutator_data D (integrality_conditions_main ι y₀) t η Γ B (B ^ combined_param) k (linear_combination_def_descent_approximation_framework f a) :=
    fun a => poincare_series_bound_monotone (factorial_degree_bound a) (Nat.pow_le_pow_right hB1 hermitian_matrix_eq)
  have h_measure_bound_4 : ∀ j i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D k (f j i l) y ≤ 1 := by
    intro j; have := (hf j).2; unfold bounded_by_constant_descent_approximation_framework holds_free_lattice_evaluation at this; exact this
  have h_norm_sum_bound : ∀ a i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D k (linear_combination_def_descent_approximation_framework f a i l) y ≤ ∑ j, ‖a j‖ :=
    fun a i l hl y hy => norm_bound_linear_combination_descent_approximation_framework a (fun j => f j i l) y (fun j => h_measure_bound_4 j i l hl y hy)
  have h_degree_bound_41 : ∀ a i l y, morphism_data_spectral_diophantine_framework D B (t i) l → y ∈ symplectic_structure D (over_morphism_component_properties l) → poly_degree_bound_structure D Γ l k (linear_combination_def_descent_approximation_framework f a i l) := by
    intro a i l y hl hy
    have h := factorial_degree_bound a
    unfold bounded_commutator_data holds_free_lattice_evaluation at h
    unfold poly_degree_bound_structure
    refine ⟨(h.1 i l hl y hy).1, fun γ hγ hcomm y' hy' => ?_⟩
    have e := (h.1 i l hl y' hy').2 γ hγ
    rwa [conjugate_l_is_l hcomm] at e
  have diag_conjugator_low_eigenvalue : ∀ a i l y, morphism_data_spectral_diophantine_framework D B (t i) l → y ∈ symplectic_structure D (over_morphism_component_properties l) → ∀ M : ℝ,
      (∀ y' ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D (k₀ + k) (u₀ * linear_combination_def_descent_approximation_framework f a i l) y' ≤ M) →
        p_adic_norm_formula D k (linear_combination_def_descent_approximation_framework f a i l) y ≤ Real.exp P * M := by
    intro a i l y hl hy M hMb
    have kernel_nonzero : (p_adic_norm_formula D k (linear_combination_def_descent_approximation_framework f a i l) '' symplectic_structure D (over_morphism_component_properties l)).Nonempty := ⟨_, Set.mem_image_of_mem _ hy⟩
    have hbdd : BddAbove (p_adic_norm_formula D k (linear_combination_def_descent_approximation_framework f a i l) '' symplectic_structure D (over_morphism_component_properties l)) := by
      refine ⟨∑ j, ‖a j‖, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      exact h_norm_sum_bound a i l hl y' hy'
    obtain ⟨y', hy', hC⟩ := (h_u_2 Γ Y k (linear_combination_def_descent_approximation_framework f a i l) _ i l h_intro_var_3 hl (h_degree_bound_41 a i l y hl hy)).2 hk
      (isLUB_csSup kernel_nonzero hbdd)
    calc p_adic_norm_formula D k (linear_combination_def_descent_approximation_framework f a i l) y ≤ sSup (p_adic_norm_formula D k (linear_combination_def_descent_approximation_framework f a i l) '' symplectic_structure D (over_morphism_component_properties l)) :=
          le_csSup hbdd (Set.mem_image_of_mem _ hy)
      _ ≤ _ := hC
      _ ≤ Real.exp P * M := by rw [← hP]; exact mul_le_mul_of_nonneg_left (hMb y' hy') (Real.exp_pos _).le

  have hgb : ∀ j (p : index_set_type D t B), ‖eval_scaled_function (k₀ + k) (fun i l => u₀ * f j i l) p‖ ≤ 1 := by
    intro j p
    rw [norm_of_scaled_eval]
    show p_adic_norm_formula D (k₀ + k) (u₀ * f j p.1.1 p.1.2.1) p.1.2.2 ≤ 1
    rw [weighted_seminorm_product]
    have a1 := h_remaining_11 _ (mem_image_subset_domain p.2.2)
    have a2 := h_measure_bound_4 j _ _ p.2.1 _ p.2.2
    have a3 := weighted_seminorm_nonneg D k (f j p.1.1 p.1.2.1) p.1.2.2
    have a_le_t_minus_invR_times_J_with_Q := weighted_seminorm_nonneg D k₀ u₀ p.1.2.2
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g : Fin (N + 1) → (index_set_type D t B →ᵇ ℂ),
      g = fun j => bounded_continuous_function_from_eval (k₀ + k) (fun i l => u₀ * f j i l) 1 (hgb j) := ⟨_, rfl⟩
  have linear_dep_witness : ∀ (a : Fin (N + 1) → ℂ) (p : index_set_type D t B),
      (∑ j, a j • g j) p = eval_scaled_function (k₀ + k) (fun i l => u₀ * linear_combination_def_descent_approximation_framework f a i l) p := by
    intro a p
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    simp only [BoundedContinuousFunction.smul_apply, hg, bounded_continuous_function_coeval, eval_scaled_function, linear_combination_def_descent_approximation_framework, Pi.mul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  let V : Submodule ℂ (index_set_type D t B →ᵇ ℂ) :=
    { carrier := {φ | ∃ w, poly_degree_bound_structure D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = eval_scaled_function (k₀ + k) (fun _ _ => w) p}
      add_mem' := by
        rintro φ ψ ⟨w, hw, e⟩ ⟨w', hw', e'⟩
        refine ⟨w + w', automorphic_sum hw hw', fun p => ?_⟩
        rw [show (φ + ψ) p = φ p + ψ p from rfl, e p, e' p]
        unfold eval_scaled_function; simp only [Pi.add_apply]; ring
      zero_mem' := ⟨0, automorphic_zero, fun p => by simp [eval_scaled_function]⟩
      smul_mem' := by
        rintro r φ ⟨w, hw, e⟩
        refine ⟨r • w, automorphic_scalar_multiple hw r, fun p => ?_⟩
        rw [BoundedContinuousFunction.smul_apply, e p]
        unfold eval_scaled_function; simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have h_span_membership_4 : ∀ φ, φ ∈ V ↔ ∃ w, poly_degree_bound_structure D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = eval_scaled_function (k₀ + k) (fun _ _ => w) p :=
    fun φ => Iff.rfl
  have finrank_eq_4 : Module.rank ℂ V ≤ ((min N d₀ : ℕ) : Cardinal) := by
    apply rank_le
    intro s hs
    have hch : ∀ φ : s, ∃ w, poly_degree_bound_structure D Γ 1 (k₀ + k) w ∧
        ∀ p, ((φ : V) : index_set_type D t B →ᵇ ℂ) p = eval_scaled_function (k₀ + k) (fun _ _ => w) p := fun φ => (h_span_membership_4 _).mp (φ : V).2
    choose W hW using hch
    have key : ∀ cc : s → ℂ, (∀ y ∈ D.X, ∑ φ, cc φ * W φ y = 0) → ∀ φ, cc φ = 0 := by
      intro cc hcc
      apply (Fintype.linearIndependent_iff.mp hs) cc
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro p
      rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul, Submodule.coe_zero,
        BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      have e : ∀ φ : s, cc φ * ((φ : V) : index_set_type D t B →ᵇ ℂ) p =
          cc φ * W φ p.1.2.2 * ((√(inner_product_of_Z_up D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ) := fun φ => by
        rw [(hW φ).2 p]; unfold eval_scaled_function; ring
      rw [Finset.sum_congr rfl (fun φ _ => e φ), ← Finset.sum_mul, hcc _ (mem_image_subset_domain p.2.2), zero_mul]
    have hb : ∀ φ : s, ∃ b : Fin N → ℂ, ∀ y ∈ D.X, W φ y = b ⬝ᵥ z y := fun φ => theta_span_submodule_2.2 _ (hW φ).1
    choose b hb using hb
    have h_lin_indep_2 : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro cc hcc
      apply key cc
      intro y hy
      have h0 : (∑ φ, cc φ • b φ) ⬝ᵥ z y = 0 := by rw [hcc]; simp
      rw [sum_dotProduct] at h0
      simp only [smul_dotProduct, smul_eq_mul] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun φ _ => by rw [hb φ y hy]
    have h1 : s.card ≤ N := by
      have := h_lin_indep_2.fintype_card_le_finrank
      simpa [Module.finrank_fin_fun] using this
    have h2 : s.card ≤ d₀ := by
      apply hdim s.card (fun i => W (s.equivFin.symm i)) (fun i => (hW _).1)
      rw [Fintype.linearIndependent_iff]
      intro gg hgg i
      have := key (fun φ => gg (s.equivFin φ)) (fun y hy => by
        have h3 := congrFun hgg ⟨y, hy⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        rw [← h3, ← Equiv.sum_comp s.equivFin.symm]
        simp) (s.equivFin.symm i)
      simpa using this
    exact le_min h1 h2

  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (index_set_type D t B →ᵇ ℂ), U = Submodule.span ℂ (Set.range g) := ⟨_, rfl⟩
  have h_poly_exists : ∀ u ∈ U, ∃ v ∈ V, (((min N d₀ : ℕ) : ℝ) + 2) * ‖u - v‖ ≤ ‖u‖ := by
    intro u hu
    rw [hU] at hu
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    by_cases h0 : ‖∑ j, a j • g j‖ = 0
    · exact ⟨0, V.zero_mem, by rw [sub_zero, h0]; simp⟩
    have hpos : 0 < ‖∑ j, a j • g j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp P * ‖∑ j, a j • g j‖ := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have measurable_g : ∀ i l y, morphism_data_spectral_diophantine_framework D B (t i) l → y ∈ symplectic_structure D (over_morphism_component_properties l) → p_adic_norm_formula D k (linear_combination_def_descent_approximation_framework f a i l) y ≤ m := by
      intro i l y hl hy
      rw [hm]
      apply diag_conjugator_low_eigenvalue a i l y hl hy
      intro y' hy'
      have := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) (index_set_mk i l y' hl hy')
      rw [linear_dep_witness, norm_of_scaled_eval] at this
      exact this
    obtain ⟨a', ha'⟩ : ∃ a' : Fin (N + 1) → ℂ, a' = ((m : ℂ))⁻¹ • a := ⟨_, rfl⟩
    have h_g_monotone : ∀ i l, linear_combination_def_descent_approximation_framework f a i l = (m : ℂ) • linear_combination_def_descent_approximation_framework f a' i l := by
      intro i l; funext y
      have h_eq_bound : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      simp only [linear_combination_def_descent_approximation_framework, ha', Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have h_pos_expr : ‖((m : ℂ))‖ = m := by rw [Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have h_ring_expand : bounded_by_constant_descent_approximation_framework D t B k (linear_combination_def_descent_approximation_framework f a') 1 := by
      unfold bounded_by_constant_descent_approximation_framework holds_free_lattice_evaluation; intro i l hl y hy
      have h1 := measurable_g i l y hl hy
      rw [h_g_monotone, weighted_seminorm_scalar_mul, h_pos_expr] at h1
      nlinarith [weighted_seminorm_nonneg D k (linear_combination_def_descent_approximation_framework f a' i l) y]
    obtain ⟨v', hv', h_valuations_separate⟩ := hA D ι X t h_discriminant_3 hn hBC h_poly_comb_prop Γ Y B h_intro_var_3 k k₀ κ (linear_combination_def_descent_approximation_framework f a') u₀ h_le_k0 hBA (analytic_structure_prop a')
      h_ring_expand degree_bound_struct h_remaining_11
    unfold bounded_by_constant_descent_approximation_framework holds_free_lattice_evaluation at h_valuations_separate
    have h_kappa_2 : Real.exp (-(κ : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ; linarith
    have hdiff : ∀ p : index_set_type D t B, ‖eval_scaled_function (k₀ + k) (fun i l => u₀ * linear_combination_def_descent_approximation_framework f a i l) p -
        eval_scaled_function (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      intro p
      have hG := congrFun (h_g_monotone p.1.1 p.1.2.1) p.1.2.2
      simp only [Pi.smul_apply, smul_eq_mul] at hG
      have e : eval_scaled_function (k₀ + k) (fun i l => u₀ * linear_combination_def_descent_approximation_framework f a i l) p - eval_scaled_function (k₀ + k) (fun _ _ => (m : ℂ) • v') p =
          (m : ℂ) * eval_scaled_function (k₀ + k) (fun i l => u₀ * linear_combination_def_descent_approximation_framework f a' i l - v') p := by
        unfold eval_scaled_function
        simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (u₀ p.1.2.2 * ((√(inner_product_of_Z_up D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ)) * hG
      rw [e, norm_mul, h_pos_expr, norm_of_scaled_eval]
      exact mul_le_mul_of_nonneg_left (h_valuations_separate _ _ p.2.1 _ p.2.2) hm0.le
    have hvb : ∀ p : index_set_type D t B, ‖eval_scaled_function (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ ‖∑ j, a j • g j‖ + m := by
      intro p
      have h1 := hdiff p
      have h2 := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) p
      rw [linear_dep_witness] at h2
      have h3 := norm_sub_norm_le (eval_scaled_function (k₀ + k) (fun i l => u₀ * linear_combination_def_descent_approximation_framework f a i l) p)
        (eval_scaled_function (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
      have h4 : m * Real.exp (-(κ : ℝ)) ≤ m := by nlinarith
      have h5 := norm_le_insert' (eval_scaled_function (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
        (eval_scaled_function (k₀ + k) (fun i l => u₀ * linear_combination_def_descent_approximation_framework f a i l) p)
      rw [norm_sub_rev] at h5
      linarith
    refine ⟨bounded_continuous_function_from_eval (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb, (h_span_membership_4 _).mpr ⟨(m : ℂ) • v', automorphic_scalar_multiple hv' _,
      fun p => rfl⟩, ?_⟩
    have hnorm : ‖∑ j, a j • g j - bounded_continuous_function_from_eval (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro p
      rw [BoundedContinuousFunction.sub_apply, bounded_continuous_function_coeval, linear_dep_witness]
      exact hdiff p
    have h_det_nonzero : (((min N d₀ : ℕ) : ℝ) + 2) ≤ (d₀ : ℝ) + 2 := by
      have : ((min N d₀ : ℕ) : ℝ) ≤ d₀ := by exact_mod_cast min_le_right N d₀
      linarith
    have modular_difference_expression_derivative : (0 : ℝ) < (d₀ : ℝ) + 2 := by positivity
    have h_exp_bound_12 : Real.exp P * Real.exp (-(κ : ℝ)) ≤ ((d₀ : ℝ) + 2)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_log modular_difference_expression_derivative, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (((min N d₀ : ℕ) : ℝ) + 2) * ‖∑ j, a j • g j - bounded_continuous_function_from_eval (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖
        ≤ ((d₀ : ℝ) + 2) * (m * Real.exp (-(κ : ℝ))) :=
          mul_le_mul h_det_nonzero hnorm (norm_nonneg _) modular_difference_expression_derivative.le
      _ = ((d₀ : ℝ) + 2) * (Real.exp P * Real.exp (-(κ : ℝ))) * ‖∑ j, a j • g j‖ := by rw [hm]; ring
      _ ≤ ((d₀ : ℝ) + 2) * ((d₀ : ℝ) + 2)⁻¹ * ‖∑ j, a j • g j‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left h_exp_bound_12 modular_difference_expression_derivative.le
      _ = ‖∑ j, a j • g j‖ := by rw [mul_inv_cancel₀ modular_difference_expression_derivative.ne', one_mul]
  have u_r_nonneg := h_intro_124 (index_set_type D t B →ᵇ ℂ) U V (min N d₀) finrank_eq_4 h_poly_exists
  have not_indep_x : ¬ LinearIndependent ℂ g := by
    intro hli
    have hmem : ∀ j, g j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span (Set.mem_range_self j)
    have h_ring_extension : LinearIndependent ℂ (fun j => (⟨g j, hmem j⟩ : U)) := LinearIndependent.of_comp U.subtype hli
    have h1 := h_ring_extension.cardinal_le_rank
    rw [Cardinal.mk_fin] at h1
    have h2 := h1.trans u_r_nonneg
    have h3 : N + 1 ≤ min N d₀ := by exact_mod_cast h2
    omega
  obtain ⟨a, ha0, j, hj⟩ := Fintype.not_linearIndependent_iff.mp not_indep_x
  refine ⟨a, fun h => hj (by rw [h]; rfl), ?_⟩
  unfold holds_free_lattice_evaluation
  intro i l hl y hy
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ y' ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D (k₀ + k) (u₀ * linear_combination_def_descent_approximation_framework f a i l) y' ≤ 0 := by
    intro y' hy'
    have h1 : (∑ j, a j • g j) (index_set_mk i l y' hl hy') = 0 := by rw [ha0]; rfl
    rw [linear_dep_witness] at h1
    have h2 := norm_of_scaled_eval (k₀ + k) (fun i l => u₀ * linear_combination_def_descent_approximation_framework f a i l) (index_set_mk i l y' hl hy')
    rw [h1, norm_zero] at h2
    exact le_of_eq h2.symm
  have h1 := diag_conjugator_low_eigenvalue a i l y hl hy 0 house_zero_eq_zero_house_function_and_theta_polynomials
  rw [mul_zero] at h1
  have h2 : p_adic_norm_formula D k (linear_combination_def_descent_approximation_framework f a i l) y = 0 := le_antisymm h1 (weighted_seminorm_nonneg _ _ _ _)
  unfold p_adic_norm_formula at h2
  have hsq : 0 < √(inner_product_of_Z_up D y ^ k) := Real.sqrt_pos.mpr (pow_pos (gram_det_result y (mem_image_subset_domain hy)) k)
  have h3 : ‖linear_combination_def_descent_approximation_framework f a i l y‖ = 0 := (mul_eq_zero.mp h2).resolve_right hsq.ne'
  rw [norm_eq_zero] at h3
  simpa [linear_combination_def_descent_approximation_framework, Finset.sum_apply] using h3

end almost_complex_lattice_automorphic.descent_approximation_framework
