import Proofs.height_proportionality_relation
import Proofs.voronoi_lattice_morphism
import Proofs.rational_linear_map

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix shimura_data_matrix_quadratic_forms

namespace theta_map_rational_linear

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem theta_map_bijective_for_symmetric_positive_definite (h : symmetric_positive_definite_imaginary Ω) : Function.Bijective (affine_transform Ω) := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  exact hP ▸ P.bijective

theorem opaque_map_commutes_with_smul (h : symmetric_positive_definite_imaginary Ω) (n : ℕ) (z : V (Fin g)) : affine_transform Ω (n • z) = n • affine_transform Ω z := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  rw [← hP]
  exact map_nsmul P n z

theorem lattice_surjectivity_onto_integer_submodule (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ q ∈ growth_condition_transcendence_degree_bounds_6 (Fin g), replace_form q = lattice_span l := by
  have e : replace_form ((fun i => (l.1 i : ℚ)), fun i => (l.2 i : ℚ)) = lattice_span l := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [replace_form, lattice_span]
  exact ⟨_, integral_lattice_valuation.integral_iff_image_in_lattice.2 ⟨l, e⟩, e⟩

variable {g' k' k : ℕ} {Γ : Subgroup (RingAut ℂ)} {Y : shimura_data_matrix_quadratic_forms g' k' Γ} {X : shimura_data_matrix_quadratic_forms g k Γ}

theorem isometry_implies_real_injective {φ : Hom Y X} (h : φ.isometry_reflects_lattice) : Function.Injective φ.real := by
  refine (injective_iff_map_eq_zero φ.real).2 fun a ha => ?_
  have key : ∀ b, sym a b = 0 := fun b => by rw [← h.isometry, ha]; simp [sym]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa [sym, dotProduct, Pi.single_apply] using key (0, Pi.single i 1)
  · simpa [sym, dotProduct, Pi.single_apply] using key (Pi.single i 1, 0)

end theta_map_rational_linear

theorem even_power_vanishing_implies_rational_intertwining : symplectic_form_nondegeneracy → theta_map_rational_linear := by
  intro cut g k Γ X G W ψ χ g' k' Y φ a b ν hψ h_real_eq hφ hν hsep hab
  classical
  obtain ⟨psi_linear, h_linear_map_3⟩ := ψ.linear
  obtain ⟨lin_pair, h_lin_indep_2⟩ := φ.linear
  obtain ⟨h_linear, h_linear_2⟩ := χ.linear
  have height_of_variable_algebraic_adjoin_dependence := theta_map_rational_linear.theta_map_bijective_for_symmetric_positive_definite X.symm_implies
  have right_gap_positive_part_langlands_T_sequence_bounds := theta_map_rational_linear.theta_map_bijective_for_symmetric_positive_definite Y.symm_implies
  have coefficient_sum_norm := theta_map_rational_linear.theta_map_bijective_for_symmetric_positive_definite W.symm_implies
  have full : (LinearMap.range φ.bounded_degree_polynomial_representation_height_integrality_etal).comap ψ.bounded_degree_polynomial_representation_height_integrality_etal = ⊤ := by
    by_contra hU
    set U := (LinearMap.range φ.bounded_degree_polynomial_representation_height_integrality_etal).comap ψ.bounded_degree_polynomial_representation_height_integrality_etal with submatrix_def
    have sub : Submodule.span ℝ (replace_form '' (U : Set (pair_of_rational_vectors (Fin g)))) ≤ (LinearMap.range φ.real).comap ψ.real := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 hu)
      exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨replace_form y, by rw [φ.real_replace_form_eq, hy, ψ.real_replace_form_eq]⟩)
    have hcx : imaginary_multiplication_submodule_closed X.Ω U := by
      intro v ratio_le_sum_cross w hw
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 (sub ratio_le_sum_cross))
      obtain ⟨y', hy'⟩ := right_gap_positive_part_langlands_T_sequence_bounds.2 (Complex.I • affine_transform Y.Ω y)
      refine theta_map_rational_linear.membership_in_span_comap_range ψ.bounded_degree_polynomial_representation_height_integrality_etal ψ.real ψ.real_replace_form_eq φ.bounded_degree_polynomial_representation_height_integrality_etal φ.real φ.real_replace_form_eq w y' (coefficient_sum_norm.1 ?_)
      rw [h_linear_map_3, hw, Matrix.mulVec_smul, ← h_linear_map_3, ← hy, h_lin_indep_2, h_lin_indep_2, hy', Matrix.mulVec_smul]
    obtain ⟨w, -, hw⟩ := matrix_quadratic_forms_2.shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.1 hab
    obtain ⟨x₀, y₀, h₀⟩ := theta_map_rational_linear.existence_of_preimage_decomposition ψ.bounded_degree_polynomial_representation_height_integrality_etal ψ.real ψ.real_replace_form_eq φ.bounded_degree_polynomial_representation_height_integrality_etal φ.real
      φ.real_replace_form_eq w (ν • a) b (by rw [map_nsmul, hw])
    have hE : ν • a - replace_form x₀ ∈ Submodule.span ℝ (replace_form '' (U : Set (pair_of_rational_vectors (Fin g)))) := by
      refine theta_map_rational_linear.membership_in_span_comap_range ψ.bounded_degree_polynomial_representation_height_integrality_etal ψ.real ψ.real_replace_form_eq φ.bounded_degree_polynomial_representation_height_integrality_etal φ.real φ.real_replace_form_eq _ (b - replace_form y₀) ?_
      have e₁ : replace_form (ψ.bounded_degree_polynomial_representation_height_integrality_etal x₀) = replace_form (φ.bounded_degree_polynomial_representation_height_integrality_etal y₀) + replace_form w := by
        rw [← h₀]
        exact (congrArg replace_form (add_sub_cancel (φ.bounded_degree_polynomial_representation_height_integrality_etal y₀) (ψ.bounded_degree_polynomial_representation_height_integrality_etal x₀))).symm.trans
          (map_add rational_to_vector_embedding_matrix_quadratic_forms (φ.bounded_degree_polynomial_representation_height_integrality_etal y₀) (ψ.bounded_degree_polynomial_representation_height_integrality_etal x₀ - φ.bounded_degree_polynomial_representation_height_integrality_etal y₀))
      rw [map_sub, map_sub, map_nsmul, ψ.real_replace_form_eq, φ.real_replace_form_eq, e₁, hw]
      abel
    obtain ⟨m, hm, h_support_finite_7⟩ := integral_lattice_valuation.norm_le_one_clears_denominator x₀
    have hν' : k * m * ν ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero X.ne_zero hm) hν
    obtain ⟨r, hr, hasFDeriv_re_of_hasDerivAt, F, hF0, hF, h_homogeneous_in_set⟩ := cut g k Γ X U (k * m * ν) hU hν' hcx
    refine hF0 (hsep r hr hasFDeriv_re_of_hasDerivAt F hF ?_)
    rintro _ ⟨j, rfl⟩
    have ratio_le_sum_cross : j • ((k * m) • (ν • a - replace_form x₀)) ∈ Submodule.span ℝ (replace_form '' (U : Set (pair_of_rational_vectors (Fin g)))) :=
      zsmul_mem (nsmul_mem hE _) j
    refine h_homogeneous_in_set (j • a) _ ratio_le_sum_cross (matrix_quadratic_forms_2.shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.2
      ⟨j • (k • (m • x₀)), zsmul_mem (X.exponent _ h_support_finite_7) j, ?_⟩)
    have e : replace_form (j • (k • (m • x₀))) = j • (k • (m • replace_form x₀)) := by
      change rational_to_vector_embedding_matrix_quadratic_forms _ = _
      rw [map_zsmul, map_nsmul, map_nsmul]
      rfl
    rw [e]
    module
  have phi_psi_repr_exists : ∀ u, ∃ y, φ.bounded_degree_polynomial_representation_height_integrality_etal y = ψ.bounded_degree_polynomial_representation_height_integrality_etal u := fun u =>
    LinearMap.mem_range.1 (Submodule.mem_comap.1 (full.ge Submodule.mem_top))
  have surj_real_part : ∀ x, ∃ y, φ.real y = ψ.real x := by
    have hle : Submodule.span ℝ (Set.range replace_form) ≤ (LinearMap.range φ.real).comap ψ.real := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, rfl⟩
      obtain ⟨y, hy⟩ := phi_psi_repr_exists u
      exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨replace_form y, by rw [φ.real_replace_form_eq, hy, ψ.real_replace_form_eq]⟩)
    exact fun x => LinearMap.mem_range.1 (Submodule.mem_comap.1 (hle (theta_map_rational_linear.span_range_is_top.ge Submodule.mem_top)))
  have h_mul_vec_inj : Function.Injective lin_pair.mulVecLin := by
    intro z z' hz
    obtain ⟨y, rfl⟩ := right_gap_positive_part_langlands_T_sequence_bounds.2 z
    obtain ⟨y', rfl⟩ := right_gap_positive_part_langlands_T_sequence_bounds.2 z'
    simp only [Matrix.mulVecLin_apply, ← h_lin_indep_2] at hz
    rw [theta_map_rational_linear.isometry_implies_real_injective hφ (coefficient_sum_norm.1 hz)]
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective lin_pair.mulVecLin (LinearMap.ker_eq_bot.2 h_mul_vec_inj)
  have log_height_comp : ∀ z, LinearMap.toMatrix' P *ᵥ (lin_pair *ᵥ z) = z := fun z => by
    rw [LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hP z
  refine ⟨LinearMap.toMatrix' P * psi_linear, k' • (h_linear * lin_pair), ?_, ?_, ?_⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    obtain ⟨x, rfl⟩ := height_of_variable_algebraic_adjoin_dependence.2 v
    obtain ⟨y, hy⟩ := surj_real_part x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← h_linear_map_3, ← hy, h_lin_indep_2,
      log_height_comp, ← h_lin_indep_2, hy, ← h_linear_2, h_real_eq]
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := matrix_quadratic_forms_2.shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.1 hx
    obtain ⟨y, hy⟩ := phi_psi_repr_exists u
    have hyL : y ∈ Y.lattice := hφ.reflects y (by rw [hy]; exact ψ.lattice u hu)
    obtain ⟨l, hl⟩ := integral_lattice_valuation.integral_iff_image_in_lattice.1 (Y.le hyL)
    refine ⟨l, ?_⟩
    rw [← Matrix.mulVec_mulVec, ← h_linear_map_3, ψ.real_replace_form_eq, ← hy, ← φ.real_replace_form_eq, h_lin_indep_2, log_height_comp, hl]
  · intro l
    obtain ⟨q, hq, q_ne_zero_2⟩ := theta_map_rational_linear.lattice_surjectivity_onto_integer_submodule l
    refine ⟨replace_form (χ.bounded_degree_polynomial_representation_height_integrality_etal (φ.bounded_degree_polynomial_representation_height_integrality_etal (k' • q))),
      matrix_quadratic_forms_2.shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.2 ⟨_, χ.lattice _ (φ.lattice _ (Y.exponent q hq)), rfl⟩, ?_⟩
    have e : replace_form (k' • q) = k' • replace_form q := map_nsmul rational_to_vector_embedding_matrix_quadratic_forms k' q
    rw [← χ.real_replace_form_eq, ← φ.real_replace_form_eq, e, map_nsmul, map_nsmul, theta_map_rational_linear.opaque_map_commutes_with_smul X.symm_implies, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, ← q_ne_zero_2, ← h_lin_indep_2, ← h_linear_2]

end matrix_quadratic_forms_2.height_approximation_main
