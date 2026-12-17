import Proofs.adjoint_weight_decomp

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.S
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Set
open theta_series_lie_algebra (real_cast_bound_at_level)
variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {y v : vec_2 n ℝ} {s μ μ₀ : vec_2 n ℂ} {a c c' : sq_matrix n ℝ} {ι : Type} (ρ : ι → vec_2 n ℂ) {χ : vec_2 n ℚ}

def rho_structure : Subalgebra ℝ (ι → ℝ) where
  carrier := {f | ∃ (C : ℝ) (N : ℕ), ∀ t, |f t| ≤ C * (1 + ‖ρ t‖) ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun t => by
    rw [Pi.mul_apply, abs_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h t) (h' t) (abs_nonneg _) ((abs_nonneg _).trans (h t))⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C + C', N + N', fun t => by
    have p : ∀ k, 1 ≤ (1 + ‖ρ t‖) ^ k := fun k => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    rw [pow_add, add_mul, ← mul_assoc, mul_left_comm C']
    exact (abs_add_le _ _).trans (add_le_add ((h t).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h t)) (p _)))
      ((h' t).trans (le_mul_of_one_le_left ((abs_nonneg _).trans (h' t)) (p _))))⟩
  algebraMap_mem' x := ⟨|x|, 0, fun t => by simp⟩
theorem dominated_function_in_growth_subalgebra {f g : ι → ℝ} (h : g ∈ rho_structure ρ) (e : ∀ t, |f t| ≤ g t) : f ∈ rho_structure ρ :=
  h.imp fun _ h => h.imp fun _ h t => (e t).trans ((le_abs_self _).trans (h t))
theorem constant_function_in_growth_subalgebra (x : ℝ) : (fun _ => x) ∈ rho_structure ρ := (rho_structure ρ).algebraMap_mem x
theorem finite_sum_in_growth_subalgebra_special_eigenspace_transform {κ : Type} [Fintype κ] {f : κ → ι → ℝ} (h : ∀ k, f k ∈ rho_structure ρ) : (fun t => ∑ k, f k t) ∈ rho_structure ρ :=
  Finset.sum_fn _ f ▸ sum_mem fun k _ => h k
def matrix_entrywise_polynomial_growth_bound : Subalgebra ℝ (ι → sq_matrix n ℝ) where
  carrier := {F | ∀ i j, (fun t => F t i j) ∈ rho_structure ρ}
  mul_mem' h h' i j := finite_sum_in_growth_subalgebra_special_eigenspace_transform ρ fun k => mul_mem (h i k) (h' k j)
  add_mem' h h' i j := add_mem (h i j) (h' i j)
  algebraMap_mem' _ _ _ := constant_function_in_growth_subalgebra ρ _
theorem constant_matrix_in_matrix_growth_subalgebra (A : sq_matrix n ℝ) : (fun _ => A) ∈ matrix_entrywise_polynomial_growth_bound ρ := fun _ _ => constant_function_in_growth_subalgebra ρ _
theorem bilinear_form_in_family {F : ι → sq_matrix n ℝ} (h : F ∈ matrix_entrywise_polynomial_growth_bound ρ) (u v : vec_2 n ℝ) : (fun t => u ⬝ᵥ F t *ᵥ v) ∈ rho_structure ρ :=
  finite_sum_in_growth_subalgebra_special_eigenspace_transform ρ fun i => mul_mem (constant_function_in_growth_subalgebra ρ _) (finite_sum_in_growth_subalgebra_special_eigenspace_transform ρ fun j => mul_mem (h i j) (constant_function_in_growth_subalgebra ρ _))
theorem linear_map_composition_in_family (f : ℂ →ₗ[ℝ] ℝ) (P : sq_matrix n ℂ) : (fun t => ad D.L ℝ (f ∘ (P *ᵥ ρ t))) ∈ matrix_entrywise_polynomial_growth_bound ρ := fun i j =>
  let T := LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ ∘ₗ f.compLeft _ ∘ₗ P.mulVecLin.restrictScalars ℝ)
  ⟨‖T‖, 1, fun t => (T.le_opNorm (ρ t)).trans (mul_le_mul_of_nonneg_left (by simp) (norm_nonneg _))⟩
theorem operator_and_negation_in_family {x : ι → vec_2 n ℝ} (h : (fun t => ad D.L ℝ (x t)) ∈ matrix_entrywise_polynomial_growth_bound ρ) : (fun t => scaled_lambda D (x t)) ∈ matrix_entrywise_polynomial_growth_bound ρ ∧ (fun t => scaled_lambda D (-x t)) ∈ matrix_entrywise_polynomial_growth_bound ρ :=
  ⟨add_mem (add_mem (one_mem _) h) ((matrix_entrywise_polynomial_growth_bound ρ).smul_mem (pow_mem h 2) _), by
    simp only [scaled_lambda, ad_negation_simultaneous_diagonalization_lie]
    exact add_mem (add_mem (one_mem _) (neg_mem h)) ((matrix_entrywise_polynomial_growth_bound ρ).smul_mem (pow_mem (neg_mem h) 2) _)⟩

def h_lift_zmod (D : theta_structure_torus_fourier_theta_series n) (x : vec_2 n ℝ) : vec_2 n ℝ := poly_p D ℝ *ᵥ x - iterated_power_tower_bounded_height_finiteness D ℝ x • bounded_of_le ℝ D.w
def imag_det_def (D : theta_structure_torus_fourier_theta_series n) (χ : vec_2 n ℚ) (y x : vec_2 n ℝ) : ℝ := -(h_lift_zmod D x ⬝ᵥ (transpose_relation D.L ℝ * left_mult_conjugation D.L y) *ᵥ h_lift_zmod D x) + iterated_power_tower_bounded_height_finiteness D ℝ x ^ 2 +
  bounded_of_le ℝ χ ⬝ᵥ (ad D.L ℝ (poly_q D ℝ *ᵥ x) * ad D.L ℝ y) *ᵥ poly_q D ℝ *ᵥ x + (lie_adjoint_and_bilinear_forms D ℝ *ᵥ x) ⬝ᵥ lie_adjoint_and_bilinear_forms D ℝ *ᵥ x
def symmetric_matrix_def (D : theta_structure_torus_fourier_theta_series n) (χ : vec_2 n ℚ) : sq_matrix n ℝ := transpose_relation D.L ℝ + analytic_path_structure D ℝ χ + (lie_adjoint_and_bilinear_forms D ℝ)ᵀ * lie_adjoint_and_bilinear_forms D ℝ
theorem bilinear_expansion_of_symmetric_matrix (u z : vec_2 n ℝ) : u ⬝ᵥ symmetric_matrix_def D χ *ᵥ z = u ⬝ᵥ transpose_relation D.L ℝ *ᵥ z - bounded_of_le ℝ χ ⬝ᵥ ad D.L ℝ (poly_q D ℝ *ᵥ u) *ᵥ poly_q D ℝ *ᵥ z +
    (lie_adjoint_and_bilinear_forms D ℝ *ᵥ u) ⬝ᵥ lie_adjoint_and_bilinear_forms D ℝ *ᵥ z := by
  rw [symmetric_matrix_def, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, skew_form_bilinear_identity, ← mulVec_mulVec z, dotProduct_mulVec u _ᵀ, vecMul_transpose,
    sub_eq_add_neg]
section
variable (h : is_admissible_sub D y) (p : hermitian_complex_structure D y (bounded_of_le ℝ χ))
include h p
theorem quadratic_form_positivity_special_eigenspace_transform {x : vec_2 n ℝ} (z : x ≠ 0) : 0 < imag_det_def D χ y x := by
  have a : h_lift_zmod D x ≠ 0 → h_lift_zmod D x ⬝ᵥ (transpose_relation D.L ℝ * left_mult_conjugation D.L y) *ᵥ h_lift_zmod D x < 0 := fun c =>
    (h.2.1 _ (sub_mem (zero_ring_subsingleton x) ((G D ℝ 0).smul_mem _ w_is_grade_zero))).2 c (by rw [← invariance_under]; exact ad_injective_via_dot_product (perturbation_weight h) _)
  have b := p _ (identity_map_ofReal x)
  rw [mulVec_mulVec] at b
  have a' : h_lift_zmod D x ⬝ᵥ (transpose_relation D.L ℝ * left_mult_conjugation D.L y) *ᵥ h_lift_zmod D x ≤ 0 := (eq_or_ne (h_lift_zmod D x) 0).elim (fun e => by simp [e]) fun e => (a e).le
  have b' : 0 ≤ bounded_of_le ℝ χ ⬝ᵥ (ad D.L ℝ (poly_q D ℝ *ᵥ x) * ad D.L ℝ y) *ᵥ poly_q D ℝ *ᵥ x :=
    (eq_or_ne (poly_q D ℝ *ᵥ x) 0).elim (fun e => by simp [e, -mulVec_mulVec]) fun e => (b e).le
  have c' : 0 ≤ (lie_adjoint_and_bilinear_forms D ℝ *ᵥ x) ⬝ᵥ lie_adjoint_and_bilinear_forms D ℝ *ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have d := sq_nonneg (iterated_power_tower_bounded_height_finiteness D ℝ x)
  refine not_le.1 fun q => z ?_
  rw [imag_det_def] at q
  have e0 : h_lift_zmod D x = 0 := by_contra fun e => by linarith [a e]
  rw [h_lift_zmod, pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (show iterated_power_tower_bounded_height_finiteness D ℝ x ^ 2 = 0 by linarith), zero_smul, sub_zero] at e0
  rw [← c_vertex_element (D := D) x, e0, show poly_q D ℝ *ᵥ x = 0 from by_contra fun e => by linarith [b e],
    dotProduct_self_eq_zero.1 (show (lie_adjoint_and_bilinear_forms D ℝ *ᵥ x) ⬝ᵥ lie_adjoint_and_bilinear_forms D ℝ *ᵥ x = 0 by linarith), add_zero, add_zero]
theorem coordinate_bound_by_quadratic_form_special_eigenspace_transform : ∃ ε > 0, ∀ x i, |x i| ≤ 1 + ε * imag_det_def D χ y x := by
  obtain ⟨ε, e, q⟩ := (isCompact_sphere (0 : vec_2 n ℝ) 1).exists_forall_le' (f := imag_det_def D χ y) (a := 0)
    (Continuous.continuousOn (by unfold imag_det_def h_lift_zmod iterated_power_tower_bounded_height_finiteness; fun_prop)) fun x m => quadratic_form_positivity_special_eigenspace_transform h p (by rintro rfl; simp at m)
  refine ⟨ε⁻¹, inv_pos.2 e, fun x i => (norm_le_pi_norm x i).trans ?_⟩
  obtain rfl | z := eq_or_ne x 0
  · simp [imag_det_def, h_lift_zmod, iterated_power_tower_bounded_height_finiteness]
  obtain ⟨t, u, m, p, rfl⟩ : ∃ t : ℝ, ∃ u : vec_2 n ℝ, ‖u‖ = 1 ∧ 0 < t ∧ x = t • u :=
    ⟨‖x‖, ‖x‖⁻¹ • x, by simp [norm_smul, z], norm_pos_iff.2 z, (smul_inv_smul₀ (norm_ne_zero_iff.2 z) x).symm⟩
  have e1 : h_lift_zmod D (t • u) = t • h_lift_zmod D u := by simp only [h_lift_zmod, iterated_power_tower_bounded_height_finiteness, mulVec_smul, smul_dotProduct, smul_sub, smul_assoc]
  have e2 : imag_det_def D χ y (t • u) = t ^ 2 * imag_det_def D χ y u := by
    simp only [imag_det_def, e1, iterated_power_tower_bounded_height_finiteness, mulVec_smul, smul_dotProduct, dotProduct_smul, ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc, smul_mulVec, smul_eq_mul]; ring
  have := (one_le_inv_mul₀ e).2 (q u (by simpa using m))
  rw [e2, norm_smul, m, Real.norm_of_nonneg p.le, mul_left_comm]
  nlinarith [sq_nonneg (t - 1), mul_le_mul_of_nonneg_left this (sq_nonneg t)]
theorem symmetric_matrix_nonsingular : IsUnit (symmetric_matrix_def D χ).det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero (symmetric_matrix_def D χ).mulVecLin).2 fun z e => by_contra fun c => (quadratic_form_positivity_special_eigenspace_transform h p c).ne' (by
  have f : ∀ u, _ = (0 : ℝ) := fun u => (bilinear_expansion_of_symmetric_matrix u z).symm.trans (by rw [show symmetric_matrix_def D χ *ᵥ z = 0 from e, dotProduct_zero])
  have kappa_injective : ∀ u, transpose_relation D.L ℝ *ᵥ poly_p D ℝ *ᵥ u = transpose_relation D.L ℝ *ᵥ u := fun u => by
    conv_rhs => rw [← c_vertex_element (D := D) u, mulVec_add, mulVec_add, vector_action_zero_on_level_k_plus_one (identity_map_ofReal u), vector_action_zero_on_level_k_plus_one (double_poly_map u), add_zero, add_zero]
  have k : ∀ u, u ⬝ᵥ transpose_relation D.L ℝ *ᵥ z = 0 := fun u => by
    rw [dot_product_symmetry, ← kappa_injective, dot_product_symmetry]; simpa [e_operators_on_grade_zero (zero_ring_subsingleton u), ad_zero_simultaneous_diagonalization_lie, -mulVec_mulVec] using f (poly_p D ℝ *ᵥ u)
  have t : iterated_power_tower_bounded_height_finiteness D ℝ z = 0 := by rw [unfolding_x, dot_product_symmetry z, k, mul_zero]
  have m := ad_level_zero_maps_to_level_k h.1 (identity_map_ofReal z)
  have f1 := f (ad D.L ℝ y *ᵥ poly_q D ℝ *ᵥ z)
  have f2 := f (lie_adjoint_and_bilinear_forms D ℝ *ᵥ z)
  rw [k, (e_operators_on_grade_one m).2.1, (e_operators_on_grade_one m).2.2, ad_antisymmetric_simultaneous_diagonalization_lie] at f1
  rw [k, (e_operators_on_grade_two (double_poly_map z)).2.1, (e_operators_on_grade_two (double_poly_map z)).2.2, ad_zero_simultaneous_diagonalization_lie] at f2
  rw [imag_det_def, h_lift_zmod, t, zero_smul, sub_zero, ← mulVec_mulVec, ← mulVec_mulVec, dot_product_symmetry, kappa_injective, k]
  simp only [dotProduct_neg, zero_dotProduct, zero_mulVec, dotProduct_zero] at f1 f2
  linarith)))
end
theorem commute_inverse (h : is_admissible_sub D y) (hc : parabolic_automorphism_structure D.L c) (e : c * c' = 1) (w : c *ᵥ bounded_of_le ℝ D.w = bounded_of_le ℝ D.w) (f : ∀ s ∈ G D ℝ 2, c *ᵥ s = s) :
    (∀ x, imag_det_def D χ (c *ᵥ y) (c *ᵥ x) = imag_det_def D χ y x) ∧ cᵀ * symmetric_matrix_def D χ * c = symmetric_matrix_def D χ := by
  have p : ∀ x, poly_p D ℝ *ᵥ c *ᵥ x = c *ᵥ poly_p D ℝ *ᵥ x ∧ poly_q D ℝ *ᵥ c *ᵥ x = c *ᵥ poly_q D ℝ *ᵥ x ∧ lie_adjoint_and_bilinear_forms D ℝ *ᵥ c *ᵥ x = lie_adjoint_and_bilinear_forms D ℝ *ᵥ x := fun x => by
    have := is_lift_unique (G_is_in_domain hc w (zero_ring_subsingleton x)) (G_is_in_domain hc w (identity_map_ofReal x)) (G_is_in_domain hc w (double_poly_map x))
    rwa [← mulVec_add, ← mulVec_add, c_vertex_element, f _ (double_poly_map x)] at this
  have k : ∀ u v, (c *ᵥ u) ⬝ᵥ transpose_relation D.L ℝ *ᵥ c *ᵥ v = u ⬝ᵥ transpose_relation D.L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hc.transpose_relation e]
  refine ⟨fun x => ?_, matrix_bilinear_form_injective fun u z => ?_⟩
  · have t : iterated_power_tower_bounded_height_finiteness D ℝ (c *ᵥ x) = iterated_power_tower_bounded_height_finiteness D ℝ x := by rw [unfolding_x, unfolding_x, ← k x, w]
    have g : h_lift_zmod D (c *ᵥ x) = c *ᵥ h_lift_zmod D x := by rw [h_lift_zmod, h_lift_zmod, t, (p x).1, mulVec_sub, mulVec_smul, w]
    simp only [imag_det_def, t, g, p, hc.left_mult_conjugation e, ← mulVec_mulVec, ← hc.commutator_x, k, f _ (ad_level_one_maps_to_level_two (identity_map_ofReal x) (ad_level_zero_maps_to_level_k h.1 (identity_map_ofReal x)))]
    rw [mulVec_mulVec _ c', mul_eq_one_comm.1 e,         one_mulVec]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [bilinear_expansion_of_symmetric_matrix, p, k, ← hc.commutator_x, f _ (ad_level_one_maps_to_level_two (identity_map_ofReal u) (identity_map_ofReal z))]
theorem coord_change_map (h : is_admissible_sub D y) (boolean_component_weight : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : (-imLm : ℂ →ₗ[ℝ] ℝ) ∘ (poly_p D ℂ *ᵥ iterated_twist D y v s) = y ∧
    ((2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (poly_q D ℂ *ᵥ iterated_twist D y v s) = v ∧ reLm ∘ (lie_adjoint_and_bilinear_forms D ℂ *ᵥ iterated_twist D y v s) = reLm ∘ s := by
  obtain ⟨a, b, c⟩ := transform_action_identities h boolean_component_weight hs
  rw [a, b, c, complex_adjoint_commutes_with, complex_adjoint_commutes_with]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> simp [unit_conjugate, bounded_of_le]
theorem lift_matrix_invariance {y' : vec_2 n ℝ} {s' : vec_2 n ℂ} (h : is_admissible_sub D y) (h' : is_admissible_sub D y') (hs : s ∈ G D ℂ 2) (hs' : s' ∈ G D ℂ 2) (b : preserves_structure D μ₀ a)
    (e : real_cast_bound_at_level a *ᵥ iterated_twist D y 0 s = iterated_twist D y' 0 s') : (scaled_lambda D (reLm ∘ s - reLm ∘ s') * a) *ᵥ bounded_of_le ℝ D.w = bounded_of_le ℝ D.w ∧
      (scaled_lambda D (reLm ∘ s - reLm ∘ s') * a) *ᵥ y = y' := by
  rw [at_zero_special_eigenspace_transform h hs, at_zero_special_eigenspace_transform h' hs', m₀, m₀, mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, ← preserves_special_eigenspace_transform, commutes_with_matrix_vector_mult, commutes_with_matrix_vector_mult, fixes_extends_to_complex b.2.2.1 hs] at e
  have m := sub_mem (real_part_preserves_grading reLm hs) (real_part_preserves_grading reLm hs')
  have m' := sub_mem (real_part_preserves_grading imLm hs) (real_part_preserves_grading imLm hs')
  have e1 : a *ᵥ bounded_of_le ℝ D.w = bounded_of_le ℝ D.w + (2 : ℝ) • (reLm ∘ s - reLm ∘ s') := funext fun i => by
    have := congrArg re (congrFun e i); simp [unit_conjugate] at this ⊢; linarith
  have e2 : a *ᵥ y = y' + (imLm ∘ s - imLm ∘ s') := funext fun i => by
    have := congrArg im (congrFun e i); simp [unit_conjugate] at this ⊢; linarith
  generalize reLm ∘ s - reLm ∘ s' = t, imLm ∘ s - imLm ∘ s' = u at *
  have g_inverse_lipschitz := parabolic_automorphism_structure.commutator_x b.2.1 y (bounded_of_le ℝ D.w)
  rw [e1, e2] at g_inverse_lipschitz
  simp only [ad_on_w_gives_negative_scalar (k := 0) h.1, ad_on_w_gives_negative_scalar (k := 0) h'.1, ad_on_w_gives_negative_scalar m', ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_smul, ad_grade_two_times_grade_two_is_zero m' m, h'.2.2.2 t m] at g_inverse_lipschitz
  have eventually_property_c_at_top : u = 0 := by simpa using g_inverse_lipschitz
  simp only [← mulVec_mulVec, e1, e2, eventually_property_c_at_top, scaled_lambda, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_smul, mulVec_neg, ad_on_w_gives_negative_scalar m,
    ad_grade_two_times_grade_two_is_zero m m, ad_antisymmetric_simultaneous_diagonalization_lie t y', h'.2.2.2 t m, mulVec_zero]
  constructor <;> module
theorem size (h₀ : μ₀ ∈ special_mu_set D) (q : μ ∈ affine_set D μ₀) :
    ∃ (C : ℝ) (N : ℕ), ∀ a, preserves_structure D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖real_cast_bound_at_level a *ᵥ μ‖) ^ N := by
  obtain ⟨y₀, v₀, s₀, h, boolean_component_weight, hs, rfl⟩ := h₀
  obtain ⟨y, m, v, b, s, d, rfl⟩ := (height_bound_iff_monic_polynomial h boolean_component_weight hs).1 q
  have hy := has_relatively_compact_range.nondegenerate_implies_pure m
  obtain ⟨χ, p⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (predicate_local_constancy (D := D) (y := y) fun u q => (hy.2.2.1.choose_spec u q).2)
  obtain ⟨ε, -, l⟩ := coordinate_bound_by_quadratic_form_special_eigenspace_transform (χ := χ) hy p
  have u := symmetric_matrix_nonsingular (χ := χ) hy p
  let ρ := fun a : {a // preserves_structure D (iterated_twist D y₀ v₀ s₀) a} => real_cast_bound_at_level a.1 *ᵥ iterated_twist D y v s
  have k : ∀ a, ∃ c c' : sq_matrix n ℝ, (∀ i j, |c' i j| ≤ 1 + ε * imag_det_def D χ ((-imLm : ℂ →ₗ[ℝ] ℝ) ∘ (poly_p D ℂ *ᵥ ρ a)) (Pi.single j 1)) ∧
      c = (symmetric_matrix_def D χ)⁻¹ * (c'ᵀ * symmetric_matrix_def D χ) ∧ ∀ v' t, v' = ((2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (poly_q D ℂ *ᵥ ρ a) →
        t = reLm ∘ s - reLm ∘ (lie_adjoint_and_bilinear_forms D ℂ *ᵥ ρ a) → a.1 = scaled_lambda D v' * scaled_lambda D (-t) * c * scaled_lambda D (-v) ∧
          a.1⁻¹ = scaled_lambda D v * c' * scaled_lambda D t * scaled_lambda D (-v') := fun a => by
    obtain ⟨y', m', v', b', s', d', e⟩ := (height_bound_iff_monic_polynomial h boolean_component_weight hs).1 (stability_implies_eigenspace_preservation a.2 q)
    obtain ⟨c0, c1, c2⟩ := coord_change_map (has_relatively_compact_range.nondegenerate_implies_pure m') b' d'
    have A := unit_product (grade1_element_satisfies_stability h boolean_component_weight hs (neg_mem b')) (unit_product a.2 (grade1_element_satisfies_stability h boolean_component_weight hs b))
    have T := sub_mem (real_part_preserves_grading reLm d) (real_part_preserves_grading reLm d')
    have C := unit_product (one_plus_ad_L_real h boolean_component_weight hs T) A
    obtain ⟨w, z⟩ := lift_matrix_invariance hy (has_relatively_compact_range.nondegenerate_implies_pure m') d d' A (by
      rw [complexify_preserves_matrix_mul, complexify_preserves_matrix_mul, ← mulVec_mulVec, ← mulVec_mulVec, exponential_decay_bound_on_set hy b d, e, inverse_shift_cancels (has_relatively_compact_range.nondegenerate_implies_pure m') b' d'])
    generalize hc : scaled_lambda D (reLm ∘ s - reLm ∘ s') * _ = c at C w z
    obtain ⟨c', i_two_ge_one⟩ : ∃ c', c * c' = 1 := ⟨_, mul_nonsing_inv _ C.1.isUnit⟩
    obtain ⟨g1, g2⟩ := commute_inverse (χ := χ) hy C.2.1 i_two_ge_one w C.2.2.1
    simp only [ρ, e, c0, c1, c2]
    refine ⟨c, c', fun i j => ?_, ?_, ?_⟩
    · have := l (c' *ᵥ Pi.single j 1) i
      rwa [← g1, z, mulVec_mulVec, i_two_ge_one, one_mulVec, mulVec_single_one] at this
    · rw [show c'ᵀ * symmetric_matrix_def D χ = symmetric_matrix_def D χ * c by
        conv_lhs => rw [← g2, ← mul_assoc, ← mul_assoc, ← transpose_mul, i_two_ge_one, transpose_one, one_mul], nonsing_inv_mul_cancel_left _ _ u]
    rintro v' _ rfl rfl
    have inv_gamma_mul_eq_one := mul_eq_one_comm.1 i_two_ge_one
    have delta_x_expansion_sum := (cayley_exp_grade_k_plus_one b).2.1
    have delta_eq_difference := (cayley_exp_grade_k_plus_one b').2.1
    have h_main_implication := mul_eq_one_comm.1 (cayley_exp_grade_k_plus_one T).2.1
    subst hc
    generalize scaled_lambda D v = X, scaled_lambda D (-v) = X', scaled_lambda D v' = Y, scaled_lambda D (-v') = Y', scaled_lambda D (-(_ - _)) = Z', scaled_lambda D (_ - _) = Z at inv_gamma_mul_eq_one delta_x_expansion_sum delta_eq_difference h_main_implication ⊢
    exact ⟨by linear_combination (norm := noncomm_ring) -(a.1 * delta_x_expansion_sum) - delta_eq_difference * a.1 * X * X' - Y * h_main_implication * Y' * a.1 * X * X',
      inv_eq_left_inv (by linear_combination (norm := noncomm_ring) X * inv_gamma_mul_eq_one * X' + delta_x_expansion_sum - X * c' * Z * Y' * a.1 * delta_x_expansion_sum)⟩
  choose c c' matrix_right_inverse matrix_left_inverse unit_shift_lemma using k
  have Y := linear_map_composition_in_family (D := D) ρ (-imLm) (poly_p D ℂ)
  have V := operator_and_negation_in_family ρ (linear_map_composition_in_family (D := D) ρ ((2 : ℝ) • reLm) (poly_q D ℂ))
  have T := operator_and_negation_in_family (D := D) ρ (x := fun a => reLm ∘ s - reLm ∘ (lie_adjoint_and_bilinear_forms D ℂ *ᵥ ρ a)) (by
    simp only [ad_subtractive_simultaneous_diagonalization_lie]; exact sub_mem (constant_matrix_in_matrix_growth_subalgebra ρ _) (linear_map_composition_in_family ρ _ _))
  have n1 : c' ∈ matrix_entrywise_polynomial_growth_bound ρ := fun i j => dominated_function_in_growth_subalgebra ρ (add_mem (one_mem _) (mul_mem (constant_function_in_growth_subalgebra ρ ε) (add_mem (add_mem (add_mem (neg_mem (bilinear_form_in_family ρ
    (mul_mem (constant_matrix_in_matrix_growth_subalgebra ρ _) (add_mem (one_mem _) ((matrix_entrywise_polynomial_growth_bound ρ).smul_mem (pow_mem Y 2) 2))) _ _)) (constant_function_in_growth_subalgebra ρ _))
      (bilinear_form_in_family ρ (mul_mem (constant_matrix_in_matrix_growth_subalgebra ρ _) Y) _ _)) (constant_function_in_growth_subalgebra ρ _)))) fun a => matrix_right_inverse a i j
  have shift_two : c ∈ matrix_entrywise_polynomial_growth_bound ρ := (congrArg (· ∈ matrix_entrywise_polynomial_growth_bound ρ) (funext matrix_left_inverse)).mpr
    (mul_mem (constant_matrix_in_matrix_growth_subalgebra ρ _) (mul_mem (show (fun a => (c' a)ᵀ) ∈ matrix_entrywise_polynomial_growth_bound ρ from fun i j => n1 j i) (constant_matrix_in_matrix_growth_subalgebra ρ _)))
  have degree_triple := (congrArg (· ∈ matrix_entrywise_polynomial_growth_bound ρ) (funext fun a => (unit_shift_lemma a _ _ rfl rfl).1)).mpr (mul_mem (mul_mem (mul_mem V.1 T.2) shift_two) (constant_matrix_in_matrix_growth_subalgebra ρ _))
  have square_cubic_bound := (congrArg (· ∈ matrix_entrywise_polynomial_growth_bound ρ) (funext fun a => (unit_shift_lemma a _ _ rfl rfl).2)).mpr (mul_mem (mul_mem (mul_mem (constant_matrix_in_matrix_growth_subalgebra ρ _) n1) T.1) V.2)
  have ad_orthogonality : ∀ f ∈ rho_structure ρ, (fun a => |f a|) ∈ rho_structure ρ := fun f h => h.imp fun _ h => h.imp fun _ h a => (abs_abs _).trans_le (h a)
  obtain ⟨C, N, z⟩ := finite_sum_in_growth_subalgebra_special_eigenspace_transform ρ fun p : Fin n × Fin n => add_mem (ad_orthogonality _ (degree_triple p.1 p.2)) (ad_orthogonality _ (square_cubic_bound p.1 p.2))
  exact ⟨C, N, fun a m i j => (Finset.single_le_sum (f := fun p : Fin n × Fin n => |a p.1 p.2| + |a⁻¹ p.1 p.2|)
    (fun _ _ => by positivity) (Finset.mem_univ (i, j))).trans ((le_abs_self _).trans (z ⟨a, m⟩))⟩

def over_element_in_subring (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ) : Subgroup (gl_int n) where
  carrier := {γ | preserves_structure D μ₀ (gl_int_to_matrix_R ℝ γ)}
  mul_mem' a b := (congrArg (preserves_structure D μ₀) (gl_int_to_matrix_R_mul _ _)).mpr (unit_product a b)
  one_mem' := (congrArg (preserves_structure D μ₀) gl_int_to_matrix_R_one).mpr one_is_in_domain
  inv_mem' a := (congrArg (preserves_structure D μ₀) (inv_eq_right_inv (gl_int_to_matrix_R_inv _).1)).mp (stability_inverse a)
theorem finite_index_characterization {Γ : Subgroup (gl_int n)} : galois_scheme_definitions D μ₀ Γ ↔ Γ ≤ over_element_in_subring D μ₀ ∧ (Γ.subgroupOf (over_element_in_subring D μ₀)).FiniteIndex :=
  and_congr_right fun l => ⟨fun ⟨T, f, h⟩ => by
    have := (f.preimage (over_element_in_subring D μ₀).subtype_injective.injOn).to_subtype
    have : Finite (over_element_in_subring D μ₀ ⧸ Γ.subgroupOf (over_element_in_subring D μ₀)) := .of_surjective
      (fun t : (over_element_in_subring D μ₀).subtype ⁻¹' T => QuotientGroup.mk t.1) fun q => QuotientGroup.induction_on q fun γ => by
        obtain ⟨t, a, b⟩ := h γ γ.2
        exact ⟨⟨⟨t, by simpa using (over_element_in_subring D μ₀).mul_mem γ.2 ((over_element_in_subring D μ₀).inv_mem (l _ b))⟩, a⟩, QuotientGroup.eq.2 b⟩
    exact Subgroup.finiteIndex_of_finite_quotient,
  fun _ => ⟨range fun q : over_element_in_subring D μ₀ ⧸ Γ.subgroupOf (over_element_in_subring D μ₀) => q.out.1, finite_range _, fun γ m =>
    ⟨_, ⟨QuotientGroup.mk ⟨γ, m⟩, rfl⟩, (QuotientGroup.eq (s := Γ.subgroupOf (over_element_in_subring D μ₀))).1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨γ, m⟩))⟩⟩⟩
theorem gamma_in_level3_implies_L_property : structural_axioms := fun _ D μ₀ h₀ => by
  refine ⟨fun _ _ a b => ⟨unit_product a b, stability_inverse a⟩, fun μ q => ⟨fun s m => ?_, eigenspace_element_decomposition h₀ q, size h₀ q⟩, fun Γ Γ' a b => ?_⟩
  · obtain ⟨y₀, v₀, s₀, h, boolean_component_weight, hs, rfl⟩ := h₀
    exact one_plus_ad_preserves_eigenspace h boolean_component_weight hs m q
  obtain ⟨-, a⟩ := finite_index_characterization.1 a
  obtain ⟨-, b⟩ := finite_index_characterization.1 b
  refine ⟨(Γ.subgroupOf (over_element_in_subring D μ₀) ⊓ Γ'.subgroupOf (over_element_in_subring D μ₀)).normalCore.map (over_element_in_subring D μ₀).subtype, ?_,
    finite_index_characterization.2 ⟨Subgroup.map_subtype_le _, ?_⟩, ?_⟩
  · rintro _ ⟨γ, m, rfl⟩
    exact (Γ.subgroupOf (over_element_in_subring D μ₀) ⊓ Γ'.subgroupOf (over_element_in_subring D μ₀)).normalCore_le m
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective (over_element_in_subring D μ₀).subtype_injective]
    infer_instance
  · rintro γ m _ ⟨s, q, rfl⟩
    exact ⟨_, (Subgroup.normalCore_normal _).conj_mem s q ⟨γ, m⟩, rfl⟩
end automorphic_transfer_framework.S
