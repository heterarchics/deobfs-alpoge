import Proofs.adjoint_weight_decomp

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.S
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Set
open theta_series_lie_algebra (real_cast_bound_at_level)
variable {n m k : ℕ} {D : theta_structure_torus_fourier_theta_series n} {y y₀ v : vec_2 n ℝ} {s u ξ ν μ : vec_2 n ℂ}

theorem auxiliary_analytic_bound {M N : sq_matrix n ℝ} (h : ∀ u ∈ G D ℝ k, M *ᵥ u = N *ᵥ u) (q : u ∈ G D ℂ k) : real_cast_bound_at_level M *ᵥ u = real_cast_bound_at_level N *ᵥ u := by
  rw [complex_decomposition_real_imag u, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, commutes_with_matrix_vector_mult, commutes_with_matrix_vector_mult, commutes_with_matrix_vector_mult, commutes_with_matrix_vector_mult, h _ (real_part_preserves_grading _ q), h _ (real_part_preserves_grading _ q)]
theorem base_zero_as (h : ∀ f : ℂ →ₗ[ℝ] ℝ, f ∘ u = 0) : u = 0 := by rw [complex_decomposition_real_imag u, h, h, embedding_preserves_zero_special_eigenspace_transform]; simp
theorem ad_m0y_on_weight_one_special_eigenspace_transform_2 (q : u ∈ G D ℂ k) : ad D.L ℂ (m₀ D y) *ᵥ u = -I • ad D.L ℂ (unit_conjugate y) *ᵥ u - ((2 : ℂ)⁻¹ * k) • u := by
  rw [m₀, ad_subtractive_simultaneous_diagonalization_lie, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, sub_mulVec, smul_mulVec, smul_mulVec, ← W, group_G_membership.1 q, smul_smul]
theorem domain_conditions {x : vec_2 n ℂ} (h : x ∈ G D ℂ 0) (e : ad D.L ℂ x *ᵥ ξ = -ξ) : ad D.L ℂ x *ᵥ poly_p D ℂ *ᵥ ξ = -(poly_p D ℂ *ᵥ ξ) ∧
    ad D.L ℂ x *ᵥ poly_q D ℂ *ᵥ ξ = -(poly_q D ℂ *ᵥ ξ) := by
  have := commutator_span (D := D) x ξ
  simp only [e, e_operators_on_grade_zero h, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, add_zero, mulVec_neg] at this
  exact ⟨this.1.symm, this.2.1.symm⟩
theorem ad_mu_cubed_eigenvalue_neg_one_consequence (c : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ) (e : ad D.L ℂ μ *ᵥ ξ = -ξ) :
    ad D.L ℂ ξ * p_minus (ad D.L ℂ μ) = 0 ∧ ad D.L ℂ ξ ^ 3 = 0 :=
  (indicator_energy_bound c (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, e, ad_negation_simultaneous_diagonalization_lie])).imp_right And.right
theorem ultrametric_bounded_growth_conclusion (c : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ) (e : ad D.L ℂ μ *ᵥ ν = ν) : p_minus (ad D.L ℂ μ) * ad D.L ℂ ν = 0 := by
  have k := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) μ ν
  rw [e] at k
  have := (indicator_energy_bound (H := -ad D.L ℂ μ) (W := ad D.L ℂ ν) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.1
  rwa [p_plus, neg_mul_neg, neg_add_eq_sub] at this
theorem e2_product_properties (boolean_component_weight : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : parabolic_automorphism_structure D.L (e2 D s * e2 D (unit_conjugate v)) ∧
    e2 D s * e2 D (unit_conjugate v) * (e2 D (-unit_conjugate v) * e2 D (-s)) = 1 ∧ iterated_twist D y v s = (e2 D s * e2 D (unit_conjugate v)) *ᵥ m₀ D y :=
  have a := e2_nilpotent_inverse (mem_submodule_eigenvector hs)
  have b := e2_nilpotent_inverse (mem_submodule_eigenvector (scaled_evaluation_set boolean_component_weight))
  ⟨a.1.mul b.1, by rw [mul_assoc, ← mul_assoc (e2 D (unit_conjugate v)), b.2, one_mul, a.2], by rw [factorization_special_eigenspace_transform, e2_linear_on_grade_two hs, mulVec_mulVec]⟩
section
variable (h : is_admissible_sub D y)
include h
theorem m0y_in_zero_eigenspace : m₀ D y ∈ G D ℂ 0 := sub_mem (Submodule.smul_mem _ _ (scaled_evaluation_set (k := 0) h.1)) (Submodule.smul_mem _ _ w_is_grade_zero)
theorem main_result_step_two (q : u ∈ G D ℂ 1) : ad D.L ℂ (m₀ D y) *ᵥ ad D.L ℂ (m₀ D y) *ᵥ u = -(ad D.L ℂ (m₀ D y) *ᵥ u) := by
  have := auxiliary_analytic_bound (M := ad D.L ℝ y * ad D.L ℝ y) (N := (-4⁻¹ : ℝ) • 1) (fun v m => by
    have := (h.2.2.1.choose_spec v m).1
    rw [smul_mulVec, pow_two] at this
    rw [smul_mulVec, one_mulVec]; linear_combination (norm := module) (4⁻¹ : ℝ) • this) q
  rw [complexify_preserves_matrix_mul, adjoint_complexification, ← mulVec_mulVec, show real_cast_bound_at_level ((-4⁻¹ : ℝ) • 1 : sq_matrix n ℝ) = (-4⁻¹ : ℂ) • 1 by
    ext i j; by_cases e : i = j <;> simp [real_cast_bound_at_level, e], smul_mulVec, one_mulVec] at this
  rw [ad_m0y_on_weight_one_special_eigenspace_transform_2 (ad_level_zero_maps_to_level_k (m0y_in_zero_eigenspace h) q), ad_m0y_on_weight_one_special_eigenspace_transform_2 q, mulVec_sub, mulVec_smul, mulVec_smul, this]
  match_scalars <;> ring_nf
  rw [I_sq]; norm_num
theorem embed_inr_to_complex (q : u ∈ G D ℂ 2) : ad D.L ℂ (m₀ D y) *ᵥ u = -u := by rw [ad_m0y_on_weight_one_special_eigenspace_transform_2 q, ad_x_mul_vec_G2_eigenvalue (perturbation_weight h) _ q, complex_lift_vanishes h]; simp
theorem ad_m0y_cubed_idempotent : ad D.L ℂ (m₀ D y) * ad D.L ℂ (m₀ D y) * ad D.L ℂ (m₀ D y) = ad D.L ℂ (m₀ D y) := eigenvector_separation fun u => by
  have a := scaled_evaluation_set (k := 0) h.1
  have := auxiliary_analytic_bound (M := ad D.L ℝ y * (ad D.L ℝ y * ad D.L ℝ y)) (N := ad D.L ℝ (-y)) (fun v m => by
    rw [← pow_three, (h.2.1 v m).1, ad_negation_simultaneous_diagonalization_lie, neg_mulVec]) (zero_ring_subsingleton u)
  rw [complexify_preserves_matrix_mul, complexify_preserves_matrix_mul, adjoint_complexification, adjoint_complexification, embedding_is_odd, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at this
  rw [← c_vertex_element (D := D) u]
  simp only [← mulVec_mulVec, mulVec_add, main_result_step_two h (identity_map_ofReal u), embed_inr_to_complex h (double_poly_map u), mulVec_neg, neg_neg, ad_m0y_on_weight_one_special_eigenspace_transform_2 (zero_ring_subsingleton u), ad_m0y_on_weight_one_special_eigenspace_transform_2 (ad_level_zero_maps_to_level_k a (zero_ring_subsingleton u)),
    ad_m0y_on_weight_one_special_eigenspace_transform_2 (ad_level_zero_maps_to_level_k a (ad_level_zero_maps_to_level_k a (zero_ring_subsingleton u))), mulVec_smul, this, Nat.cast_zero, mul_zero, zero_smul, sub_zero]
  match_scalars <;> simp
theorem ad_m0y_on_weight_one_special_eigenspace_transform_3 (q : u ∈ G D ℂ 1) : p_minus (ad D.L ℂ (m₀ D y)) *ᵥ u = -(ad D.L ℂ (m₀ D y) *ᵥ u) := by
  rw [p_minus, smul_mulVec, sub_mulVec, ← mulVec_mulVec, main_result_step_two h q]; module
theorem reLm_composition_ad_m0y (q : v ∈ G D ℝ 1) : ((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ unit_conjugate v) = v := by
  rw [ad_m0y_on_weight_one_special_eigenspace_transform_2 (scaled_evaluation_set q), complex_adjoint_commutes_with]; funext i; simp [unit_conjugate]
end
theorem trace_nilpotency_bound (h : μ ∈ special_mu_set D) : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ := by
  obtain ⟨y, v, s, h, boolean_component_weight, hs, rfl⟩ := h
  obtain ⟨a, b, c⟩ := e2_product_properties (y := y) boolean_component_weight hs
  have b' := mul_eq_one_comm.1 b
  have := ad_m0y_cubed_idempotent h
  rw [← iterated_twist, c, a.ad_linear_expansion b]
  generalize e2 D s * e2 D (unit_conjugate v) = g, e2 D (-unit_conjugate v) * e2 D (-s) = g', ad D.L ℂ (m₀ D y) = M at *
  linear_combination (norm := noncomm_ring) g * this * g' + g * M * b' * M * g' * g * M * g' + g * M * M * b' * M * g'
def structure_morphism_data (D : theta_structure_torus_fourier_theta_series n) (μ₀ ξ μ : vec_2 n ℂ) : Prop := ad D.L ℂ μ *ᵥ (μ - (μ₀ + ξ)) = μ - (μ₀ + ξ)
theorem structure_morphism_data.map {μ₀ : vec_2 n ℂ} {g : sq_matrix n ℂ} (t : structure_morphism_data D μ₀ ξ μ) (a : parabolic_automorphism_structure D.L g) : structure_morphism_data D (g *ᵥ μ₀) (g *ᵥ ξ) (g *ᵥ μ) := by
  rw [structure_morphism_data, ← mulVec_add, ← mulVec_sub, ← a.commutator_x, t]
section
variable (h₀ : is_admissible_sub D y₀) (h : is_admissible_sub D y) (x0 : ξ ∈ G D ℂ 0) (e : ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ) (t : structure_morphism_data D (m₀ D y₀) ξ (m₀ D y))
include h₀ h x0 e t
theorem analytic_diophantine_approximation (q : u ∈ G D ℂ 1) : ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) ∈ G D ℂ 1 ∧
    ad D.L ℂ (m₀ D y₀) *ᵥ ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) = -(ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ)) ∧
    ad D.L ℂ (m₀ D y) *ᵥ ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) = ad D.L ℂ (m₀ D y) *ᵥ u := by
  have a := congrArg (· *ᵥ u) (ad_mu_cubed_eigenvalue_neg_one_consequence (ad_m0y_cubed_idempotent h₀) e).1
  have b := congrArg (· *ᵥ u) (ultrametric_bounded_growth_conclusion (ad_m0y_cubed_idempotent h) t)
  have k := add_mem (m0y_in_zero_eigenspace h₀) x0
  simp only [← mulVec_mulVec, ad_m0y_on_weight_one_special_eigenspace_transform_3 h₀ q, ad_m0y_on_weight_one_special_eigenspace_transform_3 h (ad_level_zero_maps_to_level_k (sub_mem (m0y_in_zero_eigenspace h) k) q), mulVec_neg, zero_mulVec, neg_eq_zero] at a b
  rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mulVec_sub, main_result_step_two h q, sub_eq_zero] at b
  rw [ad_antisymmetric_simultaneous_diagonalization_lie u, mulVec_neg, mulVec_neg, ← b, neg_neg, neg_neg]
  exact ⟨neg_mem (ad_level_zero_maps_to_level_k k q), by rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, main_result_step_two h₀ q, twisted_discriminant _ ξ, e, a, ad_negation_simultaneous_diagonalization_lie, neg_mulVec]; abel, rfl⟩
theorem real_part_adjoint_identity {χ : vec_2 n ℝ} (p₀ : hermitian_complex_structure D y₀ χ) (p : hermitian_complex_structure D y χ) (q : u ∈ G D ℂ 1) (f : ad D.L ℂ (m₀ D y₀) *ᵥ u = -u) :
    ad D.L ℂ (unit_conjugate (((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ u))) *ᵥ (m₀ D y₀ + ξ) = u := by
  have boolean_component_weight := real_part_preserves_grading ((-2 : ℝ) • reLm) (ad_level_zero_maps_to_level_k (m0y_in_zero_eigenspace h) q)
  have r := reLm_composition_ad_m0y h boolean_component_weight
  obtain ⟨a, b, c⟩ := analytic_diophantine_approximation h₀ h x0 e t (scaled_evaluation_set boolean_component_weight)
  rw [← c] at r
  generalize ad D.L ℂ (unit_conjugate _) *ᵥ (m₀ D y₀ + ξ) = u' at a b r ⊢
  have d := sub_mem a q
  have d' := ad_level_zero_maps_to_level_k (m0y_in_zero_eigenspace h) d
  have z : ad D.L ℂ (m₀ D y) *ᵥ (u' - u) = 0 := by
    have e1 := main_result_step_two h d
    have e2 : reLm ∘ (ad D.L ℂ (m₀ D y) *ᵥ (u' - u)) = 0 := funext fun i => by
      simpa [mulVec_sub, sub_eq_zero] using congrFun r i
    generalize ad D.L ℂ (m₀ D y) *ᵥ (u' - u) = x at *
    have g_inverse_lipschitz := reLm_composition_ad_m0y h (real_part_preserves_grading imLm d')
    rw [complex_decomposition_real_imag x, e2, embedding_preserves_zero_special_eigenspace_transform, zero_add] at e1 ⊢
    rw [mulVec_smul, ← smul_neg, smul_right_inj I_ne_zero] at e1
    rw [e1] at g_inverse_lipschitz
    rw [show imLm ∘ x = 0 from funext fun i => by have := congrFun g_inverse_lipschitz i; simp [unit_conjugate] at this ⊢; linarith, embedding_preserves_zero_special_eigenspace_transform, smul_zero]
  have z' : ad D.L ℂ (m₀ D y₀) *ᵥ (u' - u) = -(u' - u) := by rw [mulVec_sub, b, f]; abel
  rw [ad_m0y_on_weight_one_special_eigenspace_transform_2 d] at z z'
  have total_scale : real_cast_bound_at_level (ad D.L ℝ y₀ + ad D.L ℝ y) *ᵥ (u' - u) = 0 := smul_right_injective _ (neg_ne_zero.2 I_ne_zero) (by
    rw [← ad_additive_adjoint_structure_constants, adjoint_complexification, show unit_conjugate (y₀ + y) = unit_conjugate y₀ + unit_conjugate y from map_add (real_to_complex_linear_map_simultaneous_diagonalization_lie n) _ _, ad_additive_adjoint_structure_constants, add_mulVec]
    linear_combination (norm := module) z + z')
  refine sub_eq_zero.1 (base_zero_as fun φ => by_contra fun c => (add_pos (p₀ _ (real_part_preserves_grading φ d) c) (p _ (real_part_preserves_grading φ d) c)).ne' ?_)
  rw [← dotProduct_add, ← mulVec_add, ← add_mulVec, ← real_linear_map_commutes_with φ (_ + _), total_scale, show φ ∘ (0 : vec_2 n ℂ) = 0 from funext fun _ => φ.map_zero]
  simp
theorem iterated_tower_bounds (boolean_component_weight : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) (f : ad D.L ℂ (unit_conjugate v) *ᵥ (m₀ D y₀ + ξ) = u) :
    structure_morphism_data D (m₀ D y₀) (ξ + u + (s + (2 : ℂ)⁻¹ • ad D.L ℂ (unit_conjugate v) *ᵥ u)) (iterated_twist D y v s) := by
  obtain ⟨a, -, c⟩ := e2_product_properties (y := y) boolean_component_weight hs
  have q := f ▸ (analytic_diophantine_approximation h₀ h x0 e t (scaled_evaluation_set boolean_component_weight)).1
  have z : iterated_power_tower_bounded_height_finiteness D ℂ ξ = 0 := by rw [← neg_neg ξ, ← e, ← mulVec_neg, ad_mul_vec_is_zero]
  have := t.map a
  rw [structure_morphism_data, ← c, ← mulVec_add] at this
  rw [structure_morphism_data, show m₀ D y₀ + (ξ + u + _) = (e2 D s * e2 D (unit_conjugate v)) *ᵥ (m₀ D y₀ + ξ) from ?_, this]
  simp only [e2_linear_on_grade_two hs, ← mulVec_mulVec]
  simp only [e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, f, mulVec_add (ad D.L ℂ s), mulVec_smul, ad_grade_two_times_grade_one_is_zero hs q,
    ad_grade_two_times_grade_two_is_zero hs (ad_level_one_maps_to_level_two (scaled_evaluation_set boolean_component_weight) q), ad_antisymmetric_simultaneous_diagonalization_lie s ξ, ad_antisymmetric_simultaneous_diagonalization_lie s (m₀ D y₀), embed_inr_to_complex h₀ hs, ad_x_mul_vec_G2_eigenvalue (perturbation_weight h) ξ hs, z]
  module
end
end automorphic_transfer_framework.S
