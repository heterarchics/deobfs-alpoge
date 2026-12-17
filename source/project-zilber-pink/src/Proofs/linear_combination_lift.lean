import Proofs.polynomial_growth_subalgebra
import Proofs.rational_matrix_cast
import Proofs.cayley_transform_properties
import Proofs.automorphic_transfer_hypotheses_3

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace automorphic_transfer_framework.theta_operator_algebra
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S automorphic_transfer_framework.analytic_coordinate_subalgebra
open matrix_quadratic_form_bounds (fin_g_coproduct matrix_over triplet_structure anti_commutes_with_J symm_implies cast_to_complex inverse_sq_list tau_matrix extract_row_from_torus)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (restrict_upper sym)
open theta_series_lie_algebra (submodule_of_sub make_tuple seminorm_axioms orbit_decomposition_axioms complex_conjugation_axioms real_cast_bound_at_level delta_i abs_ev at_5 extended_siegel_domain is_product_function neighborhood_structure g_inverse_lipschitz)
section
variable {ι a b : Type} {R : Subalgebra ℂ (ι → ℂ)} {F : ι → Matrix a b ℂ}
theorem max_bound_bounded_arithmetic_instances_3_2 (h : weakly_in_subalgebra R F) : algebraic_structure_data_centralizer_adjoin_approximation R F := fun i j => h (entryLinearMap ℂ ℂ i j)
theorem algebraic_structure_data_centralizer_adjoin_approximation.int_to_real_add_hom [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (h : algebraic_structure_data_centralizer_adjoin_approximation R F) : weakly_in_subalgebra R F :=
  weakly_in_subalgebra.iInf_mem_x (E := b → ℂ) fun i => .iInf_mem_x fun j => .of_exists_and_bound (h i j)
end
variable {n g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ s ξ : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) {F : period_domain_seminorm_axiom_bundle D μ₀}
section
variable (R : Type) [Field R] [CharZero R] {R' : Type} [Field R'] [CharZero R']
def first_coord_increases : vec_2 n R →ₗ[R] matrix_over (g + r) R := Fintype.linearCombination R fun i => map_int_poly_to_rat R (e.ρ (Pi.single i 1))
variable {R}
theorem lift_agrees_with_rho_on_rationals (x : vec_2 n ℚ) : first_coord_increases e ℚ x = e.ρ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  simp [first_coord_increases, Fintype.linearCombination_apply, matrix_map_rat_cast_rat]
theorem lift_commutes_with_additive_map (f : R →+ R') (x : vec_2 n R) : (first_coord_increases e R x).map f = first_coord_increases e R' (f ∘ x) := by
  ext; simp [first_coord_increases, Fintype.linearCombination_apply, Matrix.sum_apply, map_int_poly_to_rat, mul_comm (x _), ← Rat.smul_def, mul_comm (f _), map_rat_smul]
theorem lift_of_scaled_rational (x : vec_2 n ℚ) : first_coord_increases e R (bounded_of_le R x) = map_int_poly_to_rat R (e.ρ x) := lift_agrees_with_rho_on_rationals e x ▸ (lift_commutes_with_additive_map e (Rat.castHom R).toAddMonoidHom x).symm
theorem lift_preserves_commutator (x y : vec_2 n R) : first_coord_increases e R (ad D.L R x *ᵥ y) = first_coord_increases e R x * first_coord_increases e R y - first_coord_increases e R y * first_coord_increases e R x := ad_commutator_expansion _ (fun i j => by
  rw [← matrix_map_rat_cast_mul, ← matrix_map_rat_cast_mul, ← show ∀ P Q : matrix_over (g + r) ℚ, map_int_poly_to_rat R (P - Q) = map_int_poly_to_rat R P - map_int_poly_to_rat R Q from map_sub (Rat.castHom R).mapMatrix,
    ← (e.commutator_x _).2.2, ← lift_of_scaled_rational]
  exact congrArg (first_coord_increases e R) (funext fun k => by simp [bounded_of_le, ad, Pi.single_apply])) x y
theorem scaled_commutator_identity (x y : vec_2 n R) : map_int_poly_to_rat R e.α *ᵥ ad D.L R x *ᵥ y = ad B.D.L R (map_int_poly_to_rat R e.α *ᵥ x) *ᵥ map_int_poly_to_rat R e.α *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec, show map_int_poly_to_rat R e.α * ad D.L R x = ad B.D.L R (map_int_poly_to_rat R e.α *ᵥ x) * map_int_poly_to_rat R e.α from
    matrix_eq_of_map_linear_eq fun φ => by rw [map_mul_coe_commute, right_mul_map_phi_commutes, S.ad_map_linear_eq, S.ad_map_linear_eq, map_mulVec_rational_matrix, (e.commutator_x _).2.1]]
theorem inj {x : vec_2 n R} (h : first_coord_increases e R x = 0) (h' : map_int_poly_to_rat R e.α *ᵥ x = 0) : x = 0 := vec_eq_of_map_linear_eq_zero fun φ => e.inj.2.1 _
  ((lift_agrees_with_rho_on_rationals e _).symm.trans ((lift_commutes_with_additive_map e φ.toAddMonoidHom x).symm.trans (by rw [h]; exact Matrix.map_zero _ φ.map_zero)))
  (by rw [← map_mulVec_rational_matrix, h']; exact funext fun _ => φ.map_zero)
theorem lift_of_W_action (x : vec_2 n R) : first_coord_increases e R (W D R *ᵥ x) = first_coord_increases e R x * submodule_of_sub 1 0 0 0 - submodule_of_sub 1 0 0 0 * first_coord_increases e R x := by
  rw [W, lift_preserves_commutator, lift_of_scaled_rational, e.inj.2.2.1, show map_int_poly_to_rat R (-theta_series_lie_algebra.central_element g r) = -submodule_of_sub 1 0 0 0 from (map_neg (Rat.castHom R).mapMatrix _).trans
    (congrArg _ ((embed_single_slice (Rat.castHom R) _ _ _ _).trans (by simp))), neg_mul, mul_neg, neg_sub_neg]
theorem top {s : vec_2 n R} (h : s ∈ G D R 2) (x : vec_2 n R) : ad D.L R s *ᵥ x ∈ G D R 2 := by
  rw [← c_vertex_element (D := D) x, mulVec_add, mulVec_add, ad_grade_two_times_grade_one_is_zero h (identity_map_ofReal x), ad_grade_two_times_grade_two_is_zero h (double_poly_map x), add_zero, add_zero]
  exact ad_preserves_grading h (zero_ring_subsingleton x)
end
theorem exponential_inverse_for_level_two (h : s ∈ G D ℂ 2) : parabolic_automorphism_structure D.L (1 + ad D.L ℂ s) ∧ (1 + ad D.L ℂ s) * (1 + ad D.L ℂ (-s)) = 1 := by
  have z : ∀ u ∈ G D ℂ 2, ad D.L ℂ u * ad D.L ℂ s = 0 := fun u m => eigenvector_separation fun v => by rw [← mulVec_mulVec, ad_grade_two_times_grade_two_is_zero m (top h v), zero_mulVec]
  refine ⟨fun x => ?_, by rw [ad_negation_simultaneous_diagonalization_lie, add_mul, mul_add, mul_add, mul_neg (ad D.L ℂ s), z s h]; simp⟩
  rw [add_mulVec, one_mulVec, ad_additive_adjoint_structure_constants, add_mul (ad D.L ℂ x), mul_add (ad D.L ℂ (_ *ᵥ _)), z _ (top h x), ad_antisymmetry_lie_algebra_adjoint_properties]
  noncomm_ring
theorem unitary_inverse_product {a : sq_matrix n ℝ} (h : preserves_structure D μ₀ a) : parabolic_automorphism_structure D.L (real_cast_bound_at_level a) ∧ real_cast_bound_at_level a * real_cast_bound_at_level a⁻¹ = 1 := by
  refine ⟨fun x => ?_, by rw [← multiplicative_theta_operator_algebra, mul_nonsing_inv _ h.1.isUnit]; exact Matrix.map_one _ ofReal_zero ofReal_one⟩
  have k : ∀ u, real_cast_bound_at_level a * ad D.L ℂ (unit_conjugate u) = ad D.L ℂ (real_cast_bound_at_level a *ᵥ unit_conjugate u) * real_cast_bound_at_level a := fun u => by
    rw [real_cast_bound_at_level, ← mat_vec_mul_commutes_real_embedding, ad_complex_lifts_real, ad_complex_lifts_real]; exact (multiplicative_theta_operator_algebra _ _).symm.trans ((congrArg real_cast_bound_at_level (h.2.1 u)).trans (multiplicative_theta_operator_algebra _ _))
  rw [show x = unit_conjugate (re ∘ x) + I • unit_conjugate (im ∘ x) from funext fun i => by simp [unit_conjugate, mul_comm I], mulVec_add, mulVec_smul, ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants,
    ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, k, k]
theorem apply_group_element_at_index {a a' : sq_matrix n ℂ} (h : parabolic_automorphism_structure D.L a ∧ a * a' = 1) (f : matrix_factorization_of_submodule D μ₀ μ F) (m : a' *ᵥ μ ∈ affine_set D μ₀) :
    matrix_factorization_of_submodule D μ₀ (a' *ᵥ μ) (aᵀ * of F :) := by
  refine ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (det_transpose a ▸ isUnit_det_of_right_inverse h.2)).trans f.2.2⟩
  change _ * (aᵀ * of F) = -(aᵀ * of F)
  rw [← Matrix.mul_assoc, ← transpose_mul, h.1, mulVec_mulVec, h.2, one_mulVec, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
theorem scaled_y0 (m : μ ∈ affine_set D μ₀) : (e.σ μ).1 ∈ extended_siegel_domain g r ∧ (e.σ μ).2 ∈ B.D.X ∧ unit_conjugate (e.σ μ).2 = I • map_int_poly_to_rat ℂ e.α *ᵥ μ ∧
    theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1 = (2 * I) • first_coord_increases e ℂ μ := have := (e.pt μ _).1 ⟨m, rfl⟩; ⟨this.1.1, this.1.2, this.2⟩
variable (l : inverse_sq_list) (M : seminorm_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms) (property_N : structural_axioms) (h₀ : μ₀ ∈ special_mu_set D)
include property_N h₀ in
theorem equiv_extension_pointwise_iff (f : matrix_factorization_of_submodule D μ₀ μ F) {x} (h : (of F)ᵀ *ᵥ x = 0) : ∃ z, x = ad D.L ℂ μ *ᵥ z + z := by
  obtain ⟨a, s, ha, hs, q⟩ := ((property_N n D μ₀ h₀).2.1 μ f.1).2.1
  have i : real_cast_bound_at_level a * (1 + ad D.L ℂ s) * ((1 + ad D.L ℂ (-s)) * real_cast_bound_at_level a⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc (1 + _), (exponential_inverse_for_level_two hs).2, one_mul, (unitary_inverse_product ha).2]
  have k : (ad D.L ℂ μ + 1).rank = (ad D.L ℂ μ₀ + 1).rank := by
    rw [← rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_right_inverse i), ← rank_mul_eq_right_of_isUnit_det _ (ad D.L ℂ μ₀ + 1)
      (isUnit_det_of_right_inverse i), add_mul, mul_add _ (ad D.L ℂ μ₀), (unitary_inverse_product ha).1.mul (exponential_inverse_for_level_two hs).1 μ₀, one_mul, mul_one, q]
    rfl
  have d := (of F)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  have b := (ad D.L ℂ μ₀ + 1).rank_le_width
  obtain ⟨z, e⟩ := (Submodule.eq_of_le_of_finrank_le (S₁ := LinearMap.range (ad D.L ℂ μ + 1).mulVecLin) (S₂ := LinearMap.ker (of F)ᵀ.mulVecLin)
    (by
      rintro _ ⟨z, rfl⟩
      change (of F)ᵀ *ᵥ _ *ᵥ z = 0
      rw [mulVec_mulVec, Matrix.mul_add, show (of F)ᵀ * ad D.L ℂ μ = -(of F)ᵀ by
        rw [← transpose_neg, ← f.2.1, transpose_mul, transpose_transpose], Matrix.mul_one, neg_add_cancel, zero_mulVec]) (by
      rw [← Matrix.rank, rank_transpose, f.2.2, Module.finrank_fin_fun] at d
      rw [← Matrix.rank, k]
      have : good_dim D μ₀ = n - (ad D.L ℂ μ₀ + 1).rank := rfl
      omega)).ge h
  exact ⟨z, by rw [← e, mulVecLin_apply, add_mulVec, one_mulVec]⟩
include l M valuation_integral_closure_convergence
theorem imaginary_part_invariance {a} (ha : preserves_structure D μ₀ a) (m : μ ∈ affine_set D μ₀) : (at_5 (e.σ (real_cast_bound_at_level a *ᵥ μ)).1).map im = (at_5 (e.σ μ).1).map im := by
  have k : ∀ μ ∈ affine_set D μ₀, first_coord_increases e ℝ (ad D.L ℝ (im ∘ ((2 * I) • μ)) *ᵥ (re ∘ ((2 * I) • μ))) = submodule_of_sub 0 0 0 ((4 : ℝ) • (at_5 (e.σ μ).1).map im) :=
    fun μ m => by
      rw [← T_imaginary_real_commutator l M valuation_integral_closure_convergence (scaled_y0 e m).1, (scaled_y0 e m).2.2.2, ← map_smul, lift_preserves_commutator]
      exact congrArg₂ (fun P Q => P * Q - Q * P) (lift_commutes_with_additive_map e imAddGroupHom _).symm (lift_commutes_with_additive_map e reAddGroupHom _).symm
  have z : map_int_poly_to_rat ℝ e.α *ᵥ (im ∘ ((2 * I) • μ)) = 0 := funext fun i => by
    simpa [unit_conjugate, map_int_poly_to_rat, mulVec, dotProduct, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum] using congrArg im (congrFun (scaled_y0 e m).2.2.1 i).symm
  have c : ∀ f : ℂ →ₗ[ℝ] ℝ, f ∘ ((2 * I) • real_cast_bound_at_level a *ᵥ μ) = a *ᵥ (f ∘ ((2 * I) • μ)) := fun f => by
    rw [← mulVec_smul]
    generalize (2 * I) • μ = ν
    exact funext fun i => by simp [real_cast_bound_at_level, mulVec, dotProduct, ← real_smul]
  have k' := k _ (ha.2.2.2.le ⟨μ, m, rfl⟩)
  erw [c imLm, c reLm, ← parabolic_automorphism_structure.commutator_x ha.2.1, ha.2.2.1 _ (sub_eq_zero.1 (inj e ?_ ?_)), k μ m] at k'
  · have := congrArg block_extract_lower_right k'
    rw [block_extract_lower_right_recovers_original, block_extract_lower_right_recovers_original] at this
    exact smul_right_injective _ (by norm_num) this.symm
  · erw [map_sub, map_smul, lift_of_W_action, k μ m, digit_weighted_with_piecewise_gamma.2 (by rw [block_extract_lower_right_recovers_original])]
    simp
  · erw [mulVec_sub, mulVec_smul, scaled_commutator_identity, scaled_commutator_identity e (im ∘ _), z]
    simp [ad_zero_simultaneous_diagonalization_lie]
include property_N h₀
theorem shift (m : μ ∈ affine_set D μ₀) (h : s ∈ G D ℂ 2) : let x := e.σ ((1 + ad D.L ℂ s) *ᵥ μ)
    x.2 = (e.σ μ).2 ∧ delta_i x.1 = delta_i (e.σ μ).1 ∧ abs_ev x.1 = abs_ev (e.σ μ).1 ∧ at_5 x.1 = at_5 (e.σ μ).1 + block_extract_lower_right (first_coord_increases e ℂ s) := by
  have d := ((property_N n D μ₀ h₀).2.1 μ m).1
  refine ⟨funext fun i => ?_, T_prime_commutation_relation l M valuation_integral_closure_convergence (scaled_y0 e m).1 (scaled_y0 e (d s h)).1 ?_⟩
  · have k : ∀ s ∈ G D ℂ 2, ((e.σ ((1 + ad D.L ℂ s) *ᵥ μ)).2 i : ℂ) = (e.σ μ).2 i + I * (map_int_poly_to_rat ℂ e.α *ᵥ ad D.L ℂ s *ᵥ μ) i := fun s h => by
      have := (scaled_y0 e (d s h)).2.2.1
      conv_rhs at this => rw [add_mulVec, one_mulVec, mulVec_add, smul_add, ← (scaled_y0 e m).2.2.1]
      exact congrFun this i
    have a := congrArg im (k _ ((G D ℂ 2).smul_mem I h))
    conv_rhs at a => rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul]
    have b := congrArg re (k s h)
    simp only [Pi.smul_apply, smul_eq_mul, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im] at a b
    linarith
  · rw [← digit_weighted_with_piecewise_gamma.1 ((lift_of_W_action e s).symm.trans ((congrArg _ h).trans (map_smul _ _ _))), (scaled_y0 e (d s h)).2.2.2, (scaled_y0 e m).2.2.2, add_mulVec, one_mulVec,
      map_add, lift_preserves_commutator, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]
theorem index_type_constructor (f : matrix_factorization_of_submodule D μ₀ μ F) (x : ad D.L ℂ μ₀ *ᵥ ξ = -ξ) (c : ℂ) (h : (of F)ᵀ *ᵥ (c • μ₀ + ξ) = 0) :
    let H := theta_series_lie_algebra.to_onnf_abbrev (e.σ μ₀).1; let X := (2 * I) • first_coord_increases e ℂ ξ; let y := (e.σ μ).2; let y₁ := (e.σ μ₀).2
    (H + I • 1) * X = 0 ∧ (theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1 - I • 1) * (c • (H + I • 1) + X) = 0 ∧
      (B.D.pm y * B.D.pm y₁ + (1 - B.D.pm y) * (1 - B.D.pm y₁)) *ᵥ map_int_poly_to_rat ℂ e.α *ᵥ ξ = (c * I) • B.D.pm y *ᵥ unit_conjugate y₁ := by
  intro H X y y₁
  obtain ⟨z, q⟩ := equiv_extension_pointwise_iff property_N h₀ f h
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := scaled_y0 e f.1
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := scaled_y0 e (mem_connectedComponentIn h₀)
  obtain ⟨c1, c2⟩ := matrix_left_inverse (X := X) (sigma_mu_first_component_times_inverse valuation_integral_closure_convergence bound_iterated).1 (by
    rw [block_matrix_assembly, smul_mul_assoc, mul_smul_comm _ X, ← smul_sub, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← lift_preserves_commutator, x, map_neg, smul_neg, smul_neg,
      neg_smul])
  refine ⟨by rw [add_mul, c1, smul_one_mul, neg_smul, neg_add_cancel], unit_shift_lemma (sigma_mu_first_component_times_inverse valuation_integral_closure_convergence a1).1 (sigma_mu_first_component_times_inverse valuation_integral_closure_convergence bound_iterated).1 (T_plus_T_prime_is_unit l M valuation_integral_closure_convergence a1 bound_iterated) c2 ?_, ?_⟩
  · rw [← matrix_right_inverse (sigma_mu_first_component_times_inverse valuation_integral_closure_convergence a1).1 (first_coord_increases e ℂ z), block_matrix_assembly, smul_comm, ← map_smul _ c, ← smul_add, ← map_add, q, map_add, lift_preserves_commutator]
    congr 2
    rw [a_le_t_minus_invR_times_J_with_Q, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
  · have w : B.D.embed_right_real y₁ *ᵥ map_int_poly_to_rat ℂ e.α *ᵥ ξ = -I • map_int_poly_to_rat ℂ e.α *ᵥ ξ := by
      rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, card_le_two_pow_T, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, ← scaled_commutator_identity, x, mulVec_neg, smul_neg, neg_smul]
    have p : B.D.pm y₁ *ᵥ map_int_poly_to_rat ℂ e.α *ᵥ ξ = map_int_poly_to_rat ℂ e.α *ᵥ ξ := by
      rw [data_bundle_almost_complex_lattice_automorphic.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w, mulVec_smul, w]
      match_scalars; simp; norm_num
    have p' : I • B.D.pm y *ᵥ map_int_poly_to_rat ℂ e.α *ᵥ (c • μ₀ + ξ) = 0 := by
      rw [q, mulVec_add, scaled_commutator_identity, ← mulVec_smul, smul_add, ← smul_mulVec, ← ad_smul_linear_bilinear_symplectic_bounds, ← a3, mulVec_add, mulVec_mulVec _ (B.D.pm y)]
      erw [(transcendence_degree.pm_eigenvalue_relations a2).2.1]
      rw [smul_mulVec, mulVec_smul, neg_smul, neg_add_cancel]
    rw [smul_eq_zero_iff_right I_ne_zero, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul] at p'
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (B.D.pm y₁), one_mulVec, p, sub_self, mulVec_zero, add_zero, card_le_two_pow_T,
      mulVec_smul, smul_smul, mul_assoc, I_mul_I, mul_neg_one, neg_smul]
    exact eq_neg_of_add_eq_zero_right p'
theorem construction_under_conditions (ch : N.arc_relation_property) (approx_of_leq_R : N.structural_axioms) : let R := proportional_entries_from {z : vec_2 n ℂ × period_domain_seminorm_axiom_bundle D μ₀ | matrix_factorization_of_submodule D μ₀ z.1 z.2} fun z (p : _ × _) => z.2 p.1 p.2
    algebraic_structure_data_centralizer_adjoin_approximation R (fun z => (e.σ z.1).1) ∧ weakly_in_subalgebra R fun z => B.D.co B.D.y₀ (e.σ z.1).2 := by
  intro R
  obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := scaled_y0 e (mem_connectedComponentIn h₀)
  have b := Module.finBasisOfFinrankEq ℂ (LinearMap.ker (ad D.L ℂ μ₀ + 1).mulVecLin) (n := good_dim D μ₀)
    (Nat.eq_sub_of_add_eq' ((LinearMap.finrank_range_add_finrank_ker _).trans (Module.finrank_fin_fun ℂ)))
  obtain ⟨A, hA⟩ := toLin'.surjective ((Submodule.subtype _).comp b.equivFun.symm.toLinearMap)
  have eA : ∀ c, A *ᵥ c = b.equivFun.symm c := LinearMap.congr_fun hA
  have a1 : ∀ c, ad D.L ℂ μ₀ *ᵥ A *ᵥ c = -(A *ᵥ c) := fun c => eq_neg_of_add_eq_zero_left (by
    rw [eA]; simpa only [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec] using (b.equivFun.symm c).2)
  have dt := fun y m => (((ch B.D).1 _ k_leq_R_bound).2 y m).2.2.1
  have u : ∀ z : vec_2 n ℂ × period_domain_seminorm_axiom_bundle D μ₀, matrix_factorization_of_submodule D μ₀ z.1 z.2 → ((of z.2)ᵀ * A).det ≠ 0 := fun z f d => by
    obtain ⟨c, ne, q⟩ := exists_mulVec_eq_zero_iff.2 d
    obtain ⟨p1, p2, two_pow_le_ack_three⟩ := index_type_constructor e l M valuation_integral_closure_convergence property_N h₀ f (a1 c) 0 (by rwa [zero_smul, zero_add, mulVec_mulVec])
    rw [zero_smul, zero_add] at p2
    rw [zero_mul, zero_smul] at two_pow_le_ack_three
    have := inj e ((smul_eq_zero_iff_right (mul_ne_zero two_ne_zero I_ne_zero)).1 ((T_plus_T_prime_is_unit l M valuation_integral_closure_convergence (scaled_y0 e f.1).1 bound_iterated).mul_right_eq_zero.1
      (by rw [← sub_add_add_cancel (theta_series_lie_algebra.to_onnf_abbrev _) (theta_series_lie_algebra.to_onnf_abbrev _) (I • 1), add_mul, p2, p1, add_zero]))) (eq_zero_of_mulVec_eq_zero (dt _ (scaled_y0 e f.1).2.1) two_pow_le_ack_three)
    exact ne (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext ((eA c).symm.trans this)))
  have linear_combination_ofR : weakly_in_subalgebra R fun z => (of z.2)ᵀ := algebraic_structure_data_centralizer_adjoin_approximation.int_to_real_add_hom fun i j => coordinate_function_in_subalgebra (j, i)
  obtain ⟨η, v⟩ : ∃ η : vec_2 n ℂ × period_domain_seminorm_axiom_bundle D μ₀ → vec_2 (good_dim D μ₀) ℂ, ∀ z, matrix_factorization_of_submodule D μ₀ z.1 z.2 → ((of z.2)ᵀ * A) *ᵥ η z = (of z.2)ᵀ *ᵥ (-μ₀) :=
    ⟨fun z => ((of z.2)ᵀ * A)⁻¹ *ᵥ (of z.2)ᵀ *ᵥ (-μ₀), fun z f => by rw [mulVec_mulVec, mul_nonsing_inv _ (u z f).isUnit, one_mulVec]⟩
  have eta_idempotent_on_image : weakly_in_subalgebra R η := .solve ((max_bound_bounded_arithmetic_instances_3_2 linear_combination_ofR).mul (max_bound_bounded_arithmetic_instances_3_2 (.const A))).int_to_real_add_hom (linear_combination_ofR.bilinear_deriv_lift (.const (-μ₀)) toLin'.toLinearMap) fun z f => ⟨u z f, v z f⟩
  have k := fun z (f : matrix_factorization_of_submodule D μ₀ z.1 z.2) => index_type_constructor e l M valuation_integral_closure_convergence property_N h₀ f (a1 (η z)) 1 (by
    rw [one_smul, mulVec_add, mulVec_mulVec, v z f, mulVec_neg, add_neg_cancel])
  let V := fun z => (theta_series_lie_algebra.to_onnf_abbrev (e.σ μ₀).1 + I • 1 + (2 * I) • first_coord_increases e ℂ (A *ᵥ η z)) * extract_row_from_torus (e.σ μ₀).1
  have radius_volume_bound : algebraic_structure_data_centralizer_adjoin_approximation R V := (max_bound_bounded_arithmetic_instances_3_2 ((weakly_in_subalgebra.const _).add (eta_idempotent_on_image.linear_combination_of_evaluations ((2 * I) • first_coord_increases e ℂ ∘ₗ A.mulVecLin)))).mul (max_bound_bounded_arithmetic_instances_3_2 (.const _))
  refine ⟨fun i j => weakly_in_subalgebra.solve (M := fun z => (V z).toRows₂ᵀ) (b := fun z => (V z).toRows₁ i) (η := fun z => (e.σ z.1).1 i)
    (algebraic_structure_data_centralizer_adjoin_approximation.int_to_real_add_hom fun p q => radius_volume_bound (.inr q) p) (.iInf_mem_x fun p => .of_exists_and_bound (radius_volume_bound (.inl i) p)) (fun z f => ?_) (LinearMap.proj j),
    cayley_transform_composition_bound ch approx_of_leq_R k_leq_R_bound (mem_connectedComponentIn B.D.mem) (fun z f => (scaled_y0 e f.1).2.1)
      (.solve (.const 1) (eta_idempotent_on_image.linear_combination_of_evaluations ((map_int_poly_to_rat ℂ e.α).mulVecLin ∘ₗ A.mulVecLin)) fun z f => ⟨by simp, ?_⟩)⟩
  · exact row valuation_integral_closure_convergence (scaled_y0 e f.1).1 bound_iterated (k z f).1 (by simpa only [one_smul] using (k z f).2.1) i
  · have := (k z f).2.2
    rw [one_mul] at this
    rw [one_mulVec, data_bundle_almost_complex_lattice_automorphic.co, ← mulVec_smul, ← this, mulVec_mulVec, nonsing_inv_mul _ (dt _ (scaled_y0 e f.1).2.1).isUnit, one_mulVec]
    rfl
end automorphic_transfer_framework.theta_operator_algebra
