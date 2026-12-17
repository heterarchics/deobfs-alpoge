module
public import Proofs.gaussian_theta_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

private theorem smul_eval_eq_mul (c : ℂ) (F : localized_ring_gaussian_theta_transformations g) (x : invertible_matrix_opens g) : (c • F).1 x = c * F.1 x := rfl

private theorem residue_transform_formula (F : extended_domain_as_option g → localized_ring_gaussian_theta_transformations g) (x : invertible_matrix_opens g) :
    (residue_integral_transform F).1 x = ((2 * Real.pi * I) ^ Fintype.card (upper_triangle_indices g))⁻¹ *
      (x.1 none ^ (2 * g + 3) * (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def F).1 x) := rfl

private theorem automorphism_data_structure.slash_operator_eval {M : ℕ} (Γ : automorphism_data_structure g M) (F : localized_ring_gaussian_theta_transformations g) (x : invertible_matrix_opens g) :
    (Γ.comap_alg_hom F).1 x = F.1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ := rfl

private theorem coercion_eval_eq_apply (x : invertible_matrix_opens g) (F : localized_ring_gaussian_theta_transformations g) : smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x F = F.1 x := rfl

private theorem valuation_of_aeval_bounded {σ : Type} (v : σ → localized_ring_gaussian_theta_transformations g) (P : MvPolynomial σ ℚ) (x : invertible_matrix_opens g) :
    smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => (v i).1 x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  have h := MvPolynomial.eval₂_comp_left (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x).toRingHom (algebraMap ℚ (localized_ring_gaussian_theta_transformations g)) v P
  rw [RingHom.ext_rat ((smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x).toRingHom.comp (algebraMap ℚ (localized_ring_gaussian_theta_transformations g))) (algebraMap ℚ ℂ)] at h
  exact h

private theorem aeval_homogeneous_scaling_weighted_dehomogenization_cone {σ A : Type} [CommRing A] [Algebra ℚ A]
    {P : MvPolynomial σ ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (v : σ → A) :
    MvPolynomial.aeval (fun i => a * v i) P = a ^ d * MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hP.degree_eq_sum_deg_support hs, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  ring

private theorem norm_eq_one_gaussian_theta_transformations (M : ℕ) : ‖root_of_unity_exponential M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [root_of_unity_exponential, h, norm_exp_ofReal_mul_I]

private theorem product_smul_distributes (c : extended_domain_as_option g → ℂ) (F : extended_domain_as_option g → localized_ring_gaussian_theta_transformations g) :
    residue_integral_transform (fun s => c s • F s) = (∏ s, c s) • residue_integral_transform F := by
  have h : smooth_function_subalgebra_ring_localization_derivation.det_ratio_def (fun s => c s • F s) =
      algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (∏ s, c s) * smooth_function_subalgebra_ring_localization_derivation.det_ratio_def F := by
    unfold smooth_function_subalgebra_ring_localization_derivation.det_ratio_def
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold residue_integral_transform
  rw [h]
  simp only [Algebra.smul_def]
  ring

theorem automorphism_data_structure.residue_slash_commute {M : ℕ} (Γ : automorphism_data_structure g M) (F : extended_domain_as_option g → localized_ring_gaussian_theta_transformations g) :
    residue_integral_transform (fun s => Γ.comap_alg_hom (F s)) =
      root_of_unity_exponential M ^ Γ.n_degree • Γ.comap_alg_hom (residue_integral_transform F) := by
  apply Subtype.ext
  funext x
  have hj : (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def fun s => Γ.comap_alg_hom (F s)).1 x =
      (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ *
        LinearMap.det (fderiv ℂ Γ.map x.1 : (extended_domain_as_option g → ℂ) →ₗ[ℂ] extended_domain_as_option g → ℂ) :=
    smooth_function_subalgebra_ring_localization_derivation.wronskian_composition_rule Γ.map Γ.contDiffOn Γ.mapsTo F x
  change (residue_integral_transform fun s => Γ.comap_alg_hom (F s)).1 x =
    root_of_unity_exponential M ^ Γ.n_degree * (residue_integral_transform F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [residue_transform_formula, residue_transform_formula, hj, Γ.det_fderiv_eq x]
  change _ = _ * (_ * (Γ.map x.1 none ^ (2 * g + 3) * _))
  rw [Γ.map_none x]
  ring

theorem automorphism_data_structure.eisenstein_series_perm_formula {M : ℕ} (Γ : automorphism_data_structure g M) (a : derivation_rank_kernel_structure g M) :
    theta_series_with_characteristic M a = root_of_unity_exponential M ^ Γ.exponent a • Γ.comap_alg_hom (theta_series_with_characteristic M (Γ.perm a)) := by
  apply Subtype.ext
  funext x
  have hx : symmetric_positive_definite_complex_matrix (matrix_from_extended_function x.1) := x.2
  change (theta_series_with_characteristic M a).1 x = root_of_unity_exponential M ^ Γ.exponent a * (theta_series_with_characteristic M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [eval_of_single_coefficient, eval_of_single_coefficient]
  change _ = _ * (Γ.map x.1 none * theta_series_zero_linear_term M (matrix_from_extended_function (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.matrix_commutes x, Γ.gaussian_sum_scaling _ hx a]
  ring

theorem automorphism_data_structure.multi_eisenstein_perm_formula {M : ℕ} (Γ : automorphism_data_structure g M) (E : Fin g → derivation_rank_kernel_structure g M) :
    frame_determinant_element M E =
      root_of_unity_exponential M ^ (Γ.degree_3 + ∑ i, Γ.exponent (E i)) • Γ.comap_alg_hom (frame_determinant_element M (Γ.perm ∘ E)) := by
  apply Subtype.ext
  funext x
  have hx : symmetric_positive_definite_complex_matrix (matrix_from_extended_function x.1) := x.2
  change (frame_determinant_element M E).1 x = root_of_unity_exponential M ^ (Γ.degree_3 + ∑ i, Γ.exponent (E i)) *
    (frame_determinant_element M (Γ.perm ∘ E)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [eval_of_family_construction_gaussian_theta_transformations, eval_of_family_construction_gaussian_theta_transformations]
  change _ = _ * (Γ.map x.1 none ^ (g + 2) * determinant_of_column_matrix M (matrix_from_extended_function (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.matrix_commutes x, Γ.determinant_factorization_via_embedding _ hx E]
  ring

theorem automorphism_data_structure.frame_measure_product_factorization {M : ℕ} (Γ : automorphism_data_structure g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (f : Frame g M) :
    extended_frame_determinant M τ f = root_of_unity_exponential M ^ (Γ.n_degree + ∑ s, Γ.exponent (f s)) *
      Γ.factor τ ^ dimension_formula_g g * extended_frame_determinant M (Γ.act τ) (Γ.perm ∘ f) := by
  obtain ⟨x, h_decomposition_11, hx1⟩ := extend_invertible_matrix hτ 1
  have key : frame_polynomial_gaussian_theta_transformations M f = root_of_unity_exponential M ^ (Γ.n_degree + ∑ s, Γ.exponent (f s)) •
      Γ.comap_alg_hom (frame_polynomial_gaussian_theta_transformations M (Γ.perm ∘ f)) := by
    have hθ : (fun s => theta_series_with_characteristic M (f s)) =
        fun s => root_of_unity_exponential M ^ Γ.exponent (f s) • Γ.comap_alg_hom (theta_series_with_characteristic M (Γ.perm (f s))) :=
      funext fun s => Γ.eisenstein_series_perm_formula (f s)
    rw [frame_polynomial_gaussian_theta_transformations, hθ, product_smul_distributes, Γ.residue_slash_commute, smul_smul,
      Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    rfl
  have h := congrArg (fun F : localized_ring_gaussian_theta_transformations g => F.1 x) key
  change (frame_polynomial_gaussian_theta_transformations M f).1 x = root_of_unity_exponential M ^ (Γ.n_degree + ∑ s, Γ.exponent (f s)) *
    (frame_polynomial_gaussian_theta_transformations M (Γ.perm ∘ f)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ at h
  rw [eval_of_frame_construction, eval_of_frame_construction] at h
  change _ = _ * (Γ.map x.1 none ^ dimension_formula_g g * extended_frame_determinant M (matrix_from_extended_function (Γ.map x.1)) _) at h
  rw [Γ.map_none x, Γ.matrix_commutes x, h_decomposition_11, hx1, one_pow, one_mul, one_mul] at h
  rw [h]
  ring

theorem main_result_implication_gaussian_theta_transformations (h : global_uniform_bound_gaussian_theta_transformations) : norm_scaling_conjecture := by
  intro g
  obtain ⟨c, hc, h_main_bound_3⟩ := h g
  refine ⟨c, hc, fun M hM h4 τ hτ => ?_⟩
  obtain ⟨Γ, hΓ⟩ := h_main_bound_3 M hM h4 τ hτ
  refine ⟨Γ.act τ, ‖Γ.factor τ‖, Γ.perm, Γ.rank_kernel_perm, hΓ, norm_pos_iff.2 (Γ.scalar_nonzero_from_nonzero_component τ hτ),
    Γ.perm_preserves_quadrant, fun a => ?_, fun f => ?_⟩
  · rw [Γ.gaussian_sum_scaling τ hτ a, norm_mul, norm_mul, norm_pow, norm_eq_one_gaussian_theta_transformations, one_pow, one_mul]
  · rw [Γ.frame_measure_product_factorization hτ f, norm_mul, norm_mul, norm_pow, norm_pow, norm_eq_one_gaussian_theta_transformations, one_pow, one_mul]

theorem eisenstein_series_in_lattice (M : ℕ) (c : derivation_rank_kernel_structure g M) : theta_series_with_characteristic M c ∈ generated_subalgebra_closure g M := by
  rw [generated_subalgebra_closure, Algebra.mem_sInf]
  exact fun S hS => hS.2.1 c

theorem multi_eisenstein_in_lattice (M : ℕ) (E : Fin g → derivation_rank_kernel_structure g M) :
    frame_determinant_element M E ∈ generated_subalgebra_closure g M := by
  rw [generated_subalgebra_closure, Algebra.mem_sInf]
  exact fun S hS => hS.2.2.1 E

theorem constant_in_lattice (M : ℕ) : algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M) ∈ generated_subalgebra_closure g M := by
  rw [generated_subalgebra_closure, Algebra.mem_sInf]
  exact fun S hS => hS.1

theorem update_preserves_lattice {M : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ generated_subalgebra_closure g M) (f : Frame g M)
    (i : extended_domain_as_option g) : residue_integral_transform (Function.update (fun s => theta_series_with_characteristic M (f s)) i F) ∈ generated_subalgebra_closure g M := by
  rw [generated_subalgebra_closure, Algebra.mem_sInf] at hF ⊢
  exact fun S hS => hS.2.2.2 F (hF S hS) f i

theorem frame_product_in_lattice (M : ℕ) (f : Frame g M) : frame_polynomial_gaussian_theta_transformations M f ∈ generated_subalgebra_closure g M := by
  have h := update_preserves_lattice (eisenstein_series_in_lattice M (f none)) f none
  rwa [Function.update_eq_self] at h

private theorem aeval_in_ideal (M : ℕ) (P : MvPolynomial (derivation_rank_kernel_structure g M) ℚ) :
    MvPolynomial.aeval (theta_series_with_characteristic (g := g) M) P ∈ generated_subalgebra_closure g M := by
  have h : MvPolynomial.aeval (theta_series_with_characteristic (g := g) M) P ∈ Algebra.adjoin ℚ (Set.range (theta_series_with_characteristic (g := g) M)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨c, rfl⟩
  exact eisenstein_series_in_lattice M c

private theorem proj_aeval (M : ℕ) {P : MvPolynomial (derivation_rank_kernel_structure g M) ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) (x : invertible_matrix_opens g) :
    (MvPolynomial.aeval (theta_series_with_characteristic M) P).1 x =
      x.1 none ^ d * MvPolynomial.aeval (theta_series_zero_linear_term M (matrix_from_extended_function x.1)) P := by
  rw [← coercion_eval_eq_apply, valuation_of_aeval_bounded]
  simp only [eval_of_single_coefficient]
  exact aeval_homogeneous_scaling_weighted_dehomogenization_cone hP (x.1 none) (theta_series_zero_linear_term M (matrix_from_extended_function x.1))

private theorem evaluation_function_identity (M : ℕ) (x : invertible_matrix_opens g) :
    (fun f => (frame_polynomial_gaussian_theta_transformations M f).1 x) = (x.1 none ^ dimension_formula_g g) • extended_frame_determinant M (matrix_from_extended_function x.1) := by
  funext f
  rw [eval_of_frame_construction, Pi.smul_apply, smul_eq_mul]

theorem main_result_placeholder_gaussian_theta_transformations_2 (h : all_properties_hold_eventually) : polynomial_dependence_eventually := by
  intro g
  obtain ⟨M₀, h_continuous_bound⟩ := h g
  refine ⟨M₀, fun M hM h_extra_hyp h4 => ?_⟩
  have hB := (h_continuous_bound M hM h_extra_hyp h4).2.2.2.1
  intro T P hP hbound
  obtain ⟨C, hC⟩ := hbound
  have hk : 0 < dimension_formula_g g := by
    unfold dimension_formula_g
    positivity
  have group_convolution_form : ∀ f : Frame g M,
      frame_polynomial_gaussian_theta_transformations M f ∈ generated_subalgebra_closure g M ∧ is_polynomial_of_degree (dimension_formula_g g) (frame_polynomial_gaussian_theta_transformations M f) :=
    fun f => ⟨frame_product_in_lattice M f, fun τ => extended_frame_determinant M τ f, eval_of_frame_construction M f⟩
  have degree_bound_8 : is_polynomial_of_degree (dimension_formula_g g * T) (MvPolynomial.aeval (theta_series_with_characteristic M) P) :=
    ⟨fun τ => MvPolynomial.aeval (theta_series_zero_linear_term M τ) P, proj_aeval M hP⟩
  have h_aeval_bound_3 : ∀ x : invertible_matrix_opens g, ‖(MvPolynomial.aeval (theta_series_with_characteristic M) P).1 x‖ ≤
      C * ‖fun f => (frame_polynomial_gaussian_theta_transformations M f).1 x‖ ^ T := by
    intro x
    have hx : symmetric_positive_definite_complex_matrix (matrix_from_extended_function x.1) := x.2
    have h0 : 0 ≤ ‖x.1 none‖ ^ (dimension_formula_g g * T) := by positivity
    calc ‖(MvPolynomial.aeval (theta_series_with_characteristic M) P).1 x‖
        = ‖x.1 none‖ ^ (dimension_formula_g g * T) * ‖MvPolynomial.aeval (theta_series_zero_linear_term M (matrix_from_extended_function x.1)) P‖ := by
          rw [proj_aeval M hP x, norm_mul, norm_pow]
      _ ≤ ‖x.1 none‖ ^ (dimension_formula_g g * T) * (C * ‖extended_frame_determinant M (matrix_from_extended_function x.1)‖ ^ T) :=
          mul_le_mul_of_nonneg_left (hC _ hx) h0
      _ = C * ‖fun f => (frame_polynomial_gaussian_theta_transformations M f).1 x‖ ^ T := by
          rw [evaluation_function_identity, norm_smul, norm_pow, mul_pow, ← pow_mul]
          ring
  obtain ⟨m, Q, hQ, heq⟩ := hB (Frame g M) (dimension_formula_g g) T (frame_polynomial_gaussian_theta_transformations M) (MvPolynomial.aeval (theta_series_with_characteristic M) P)
    group_convolution_form hk (aeval_in_ideal M P) degree_bound_8 ⟨C, h_aeval_bound_3⟩
  refine ⟨m, Q, hQ, fun τ hτ => ?_⟩
  obtain ⟨x, h_decomposition_11, hx1⟩ := extend_invertible_matrix hτ 1
  have hθ : ∀ c, (theta_series_with_characteristic M c).1 x = theta_series_zero_linear_term M τ c := fun c => by
    rw [eval_of_single_coefficient, hx1, h_decomposition_11, one_mul]
  have left_kernel_of_one_minus_eps : ∀ f, (frame_polynomial_gaussian_theta_transformations M f).1 x = extended_frame_determinant M τ f := fun f => by
    rw [eval_of_frame_construction, hx1, h_decomposition_11, one_pow, one_mul]
  have h0 := congrArg (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x) heq
  simp only [map_add, map_sum, map_mul, map_pow, map_zero, valuation_of_aeval_bounded, hθ, left_kernel_of_one_minus_eps] at h0
  exact h0

end bounded_height_framework_2.gaussian_theta_transformations
