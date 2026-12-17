import Proofs.matrix_block_decomposition

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.ideal_saturation_main_theorems
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S
open matrix_quadratic_form_bounds (fin_g_coproduct anti_commutes_with_J matrix_over cast_to_complex omega_is_good multiplicative_submultiplicative)
open theta_series_lie_algebra (submodule_of_sub make_tuple fromBlocks_2 six_zero_instance g_inverse_lipschitz is_product_function neighborhood_structure delta_i real_cast_bound_at_level fixes_low_vectors stabilizes_low_vectors)
variable {n g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ μ' : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)

theorem ring_hom_maps_integer_cast {R : Type} [Field R] [CharZero R] (γ : gl_int n) : map_int_poly_to_rat R (int_vec_to_rat γ) = γ.1.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem is_unit_inverse (γ : gl_int n) : int_vec_to_rat γ * int_vec_to_rat γ⁻¹ = 1 ∧ int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 := gl_int_to_matrix_R_inv γ
theorem diagonal_mul_2 {G : ℕ} (β β' : multiplicative_submultiplicative G) : omega_is_good (β * β').1 = omega_is_good β.1 * omega_is_good β'.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem diagonal_one_root_group_frobenius {G : ℕ} : omega_is_good (1 : multiplicative_submultiplicative G).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem diagonal_inv {G : ℕ} (β : multiplicative_submultiplicative G) : omega_is_good β.1 * omega_is_good β⁻¹.1 = 1 ∧ omega_is_good β⁻¹.1 * omega_is_good β.1 = 1 := by
  rw [← diagonal_mul_2, ← diagonal_mul_2, mul_inv_cancel, inv_mul_cancel, diagonal_one_root_group_frobenius, and_self]
theorem integrality_iff_real_cast {L : structure_alt_jac n} {G : sq_matrix n ℚ} : parabolic_automorphism_structure L G ↔ parabolic_automorphism_structure L (map_int_poly_to_rat ℝ G) :=
  ⟨fun h x => matrix_eq_of_map_linear_eq fun φ => by rw [map_mul_coe_commute, right_mul_map_phi_commutes, S.ad_map_linear_eq, S.ad_map_linear_eq, map_mulVec_rational_matrix, h], fun h x => pseudo_inverse_injective (R := ℝ) (by
    rw [matrix_map_rat_cast_mul, matrix_map_rat_cast_mul, show map_int_poly_to_rat ℝ (ad L ℚ x) = _ from map_ad_map (Rat.castHom ℝ) x, show map_int_poly_to_rat ℝ (ad L ℚ _) = _ from map_ad_map (Rat.castHom ℝ) _, h,
      show (Rat.castHom ℝ ∘ x) = bounded_of_le ℝ x from rfl, map_rational_matrix_mulVec]; rfl)⟩
theorem integrality_from_condition {E : data_bundle_almost_complex_lattice_automorphic} {δ : gl_int E.n} (h : almost_complex_lattice_automorphic.preserves_structure E.L E.y₀ δ) : parabolic_automorphism_structure E.L (int_vec_to_rat δ) := ad_int_equivariance h
theorem rational_linear_map_preserves_property_G_D {R : Type} [Field R] [CharZero R] {s : vec_2 n R} (h : s ∈ G D R 2) (φ : R →ₗ[ℚ] ℚ) : φ ∘ s ∈ G D ℚ 2 := by
  rw [← (e_operators_on_grade_two h).2.2, ← base_change_from_Q_special_eigenspace_transform_4, map_mulVec_rational_matrix]; exact double_poly_map _
theorem functions_equal_if_all_rationals_agree {R a : Type} [Field R] [CharZero R] {x y : a → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ x = φ ∘ y) : x = y :=
  sub_eq_zero.1 (vec_eq_of_map_linear_eq_zero fun φ => funext fun i => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun (h φ) i)))
theorem sigma_mem_BX_iff_conditions {x : B.P r} : (μ ∈ affine_set D μ₀ ∧ x = e.σ μ) ↔
    x ∈ B.X r ∧ unit_conjugate x.2 = map_int_poly_to_rat ℂ e.α *ᵥ (I • μ) ∧ theta_series_lie_algebra.to_onnf_abbrev x.1 = ex ℂ e.ρ ((2 * I) • μ) := by
  rw [e.pt, mulVec_smul, map_smul]; rfl
theorem sigma_mu_in_BX (m : μ ∈ affine_set D μ₀) : e.σ μ ∈ B.X r ∧ unit_conjugate (e.σ μ).2 = map_int_poly_to_rat ℂ e.α *ᵥ (I • μ) ∧ theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1 = ex ℂ e.ρ ((2 * I) • μ) :=
  (sigma_mem_BX_iff_conditions e).1 ⟨m, rfl⟩
theorem sigma_injective (m : μ ∈ affine_set D μ₀) (m' : μ' ∈ affine_set D μ₀) (h : e.σ μ = e.σ μ') : μ = μ' := by
  obtain ⟨-, p, q⟩ := sigma_mu_in_BX e m
  obtain ⟨-, p', q'⟩ := sigma_mu_in_BX e m'
  rw [h, p', mulVec_smul, mulVec_smul] at p
  rw [h, q', map_smul, map_smul] at q
  refine functions_equal_if_all_rationals_agree fun φ => inj e ?_ ?_
  · rw [← extend_scalars_map_commutes, ← extend_scalars_map_commutes, smul_right_injective _ (by simp) q]
  · rw [← map_mulVec_rational_matrix, ← map_mulVec_rational_matrix, smul_right_injective _ I_ne_zero p]
theorem of_eq_map_ex : theta_series_lie_algebra.cons_bit (theta_series_lie_algebra.pair_well_formed g 𝔲) = (theta_series_lie_algebra.span_rational_set ℂ (D.u : Set (vec_2 n ℚ))).map (ex ℂ e.ρ) := by
  rw [theta_series_lie_algebra.span_rational_set, Submodule.map_span, Set.image_image, theta_series_lie_algebra.cons_bit, show (theta_series_lie_algebra.pair_well_formed g 𝔲 : Set _) = e.ρ '' D.u from
    Set.ext fun A => (e.witt_trunc_lift.2 A).trans (by simp [eq_comm]), Set.image_image]
  refine congrArg _ (Set.image_congr fun x _ => matrix_eq_of_map_linear_eq fun φ => ?_)
  rw [extend_scalars_map_commutes, ← one_smul ℂ (theta_series_lie_algebra.toC _), show theta_series_lie_algebra.toC (e.ρ x) = map_int_poly_to_rat ℂ _ from rfl, map_smul_rational_matrix_special_eigenspace_transform, ← map_smul]
  exact congrArg _ (funext fun i => by simpa [mul_comm] using (φ.map_smul (x i) 1).symm)
theorem subset_G {s} (h : s ∈ theta_series_lie_algebra.span_rational_set ℂ (D.u : Set (vec_2 n ℚ))) : s ∈ G D ℂ 2 :=
  Submodule.span_le.2 (by rintro _ ⟨x, m, rfl⟩; exact G_map_ring_hom (Rat.castHom ℂ) (D.low m)) h
theorem a_le_t_minus_invR_times_J_t_eq_one {s} (h : s ∈ G D ℂ 2) : map_int_poly_to_rat ℂ e.α *ᵥ s = 0 := vec_eq_of_map_linear_eq_zero fun φ => by rw [map_mulVec_rational_matrix, alpha_vanishes_on_higher_filtration e (rational_linear_map_preserves_property_G_D h φ)]
def real_part_of_2i_mu (μ : vec_2 n ℂ) : vec_2 n ℝ := fun i => (2 * I * μ i).re
theorem gram_matrix_analysis_matrix_tools (m : μ ∈ affine_set D μ₀) : map_int_poly_to_rat ℝ e.α *ᵥ real_part_of_2i_mu μ = (2 : ℝ) • (e.σ μ).2 := functions_equal_if_all_rationals_agree fun φ => by
  have := map_mulVec_rational_matrix (φ ∘ₗ reLm.restrictScalars ℚ) e.α ((2 * I) • μ)
  rw [map_mulVec_rational_matrix]
  refine this.symm.trans ?_
  rw [mul_smul, mulVec_smul, ← (sigma_mu_in_BX e m).2.1]
  exact funext fun i => by simp [unit_conjugate]

def projection_pair_data (β : matrix_over (g + r) ℚ) (δ : sq_matrix B.D.n ℚ) (γ : sq_matrix n ℚ) : Prop := e.α * γ = δ * e.α ∧ ∀ x, e.ρ (γ *ᵥ x) * β = β * e.ρ x
theorem bounded_homogeneous_vanishing : projection_pair_data e 1 1 1 := ⟨by simp, by simp⟩
section
variable {e} {β β' : matrix_over (g + r) ℚ} {δ δ' : sq_matrix B.D.n ℚ} {γ γ' : sq_matrix n ℚ}
theorem projection_pair_data.one_2 (h : projection_pair_data e 1 1 γ) : γ = 1 := eigenvector_separation fun v => inj e (by simpa using h.2 v) (by rw [mulVec_mulVec, h.1]; simp)
variable (h : projection_pair_data e β δ γ)
include h
theorem projection_pair_data.property_z_monotone_in_R (x : vec_2 n ℚ) : e.α *ᵥ γ *ᵥ x = δ *ᵥ e.α *ᵥ x := by rw [mulVec_mulVec, h.1, mulVec_mulVec]
theorem projection_pair_data.mul (h' : projection_pair_data e β' δ' γ') : projection_pair_data e (β * β') (δ * δ') (γ * γ') :=
  ⟨by rw [← Matrix.mul_assoc, h.1, Matrix.mul_assoc, h'.1, Matrix.mul_assoc],
    fun x => by rw [← mulVec_mulVec, ← mul_assoc, h.2, mul_assoc, h'.2, mul_assoc]⟩
theorem projection_pair_data.action_preserves_membership (i : β' * β = 1) (j : δ' * δ = 1) (k : γ * γ' = 1) : projection_pair_data e β' δ' γ' := by
  refine ⟨by rw [← Matrix.one_mul e.α, ← j, Matrix.mul_assoc δ', ← h.1, Matrix.mul_assoc, Matrix.mul_assoc, k, h.1, ← Matrix.mul_assoc δ' δ, j]; simp,
    fun x => ?_⟩
  have := h.2 (γ' *ᵥ x)
  rw [mulVec_mulVec, k, one_mulVec] at this
  rw [← one_mul (_ * β'), ← i, mul_assoc, ← mul_assoc β, ← this, mul_assoc, mul_eq_one_comm.1 i, mul_one]
theorem projection_pair_data.ext (i : β * β' = 1) {x y} (p : e.ρ y * β = β * e.ρ x) (q : e.α *ᵥ y = δ *ᵥ e.α *ᵥ x) : γ *ᵥ x = y :=
  inj e (by rw [← mul_one (e.ρ _), ← i, ← mul_assoc, h.2, ← p, mul_assoc, i, mul_one]) (by rw [h.property_z_monotone_in_R, q])
theorem projection_pair_data.ad_mul_vec_swap_right (i : β * β' = 1) (j : parabolic_automorphism_structure B.D.L δ) : parabolic_automorphism_structure D.L γ := fun x => eigenvector_separation fun y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine h.ext i ?_ (by rw [operator_factorization, operator_factorization, h.property_z_monotone_in_R, h.property_z_monotone_in_R, j.commutator_x])
  simp only [(e.commutator_x _).2.2, sub_mul, mul_sub, mul_assoc, h.2]
  simp only [← mul_assoc, h.2]
end
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3)
include a
theorem matrix_conjugate {γ₀ : matrix_over g ℚ} (s : γ₀ ∈ symplecticGroup (Fin g) ℚ) (b : is_product_function g r ℚ) (c t) {A} (v S) (h : anti_commutes_with_J A) :
    six_zero_instance γ₀ b c * submodule_of_sub t A v S = submodule_of_sub t (γ₀ * A * γ₀⁻¹) (γ₀ * v - γ₀ * A * γ₀⁻¹ * b + t • b)
      (S + make_tuple b (γ₀ * v) - (2 : ℚ)⁻¹ • make_tuple b (γ₀ * A * γ₀⁻¹ * b) + (2 * t) • c) * six_zero_instance γ₀ b c :=
  (((a.l.symplectic_embedding_axioms_2 g r).1 ℚ).2.2 γ₀ s b c).2.2 t A v S h
section
variable {e} {β : multiplicative_submultiplicative (g + r)} {δ : gl_int B.D.n} (p : fixes_low_vectors β) (q : almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ)
include p
theorem membership_and_commutation_property {T} (m : T ∈ theta_series_lie_algebra.extended_siegel_domain g r) : matrix_quadratic_form_bounds.multiplicative_action_instance β.1 T ∈ theta_series_lie_algebra.extended_siegel_domain g r ∧ theta_series_lie_algebra.to_onnf_abbrev (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 T) * map_int_poly_to_rat ℂ (omega_is_good β.1) = map_int_poly_to_rat ℂ (omega_is_good β.1) * theta_series_lie_algebra.to_onnf_abbrev T := by
  obtain ⟨u, v, -⟩ := (a.l.complex_conjugation_axioms_2 g r T m).2.2.2 _ ((a.l.symplectic_embedding_axioms_2 g r).2.2.1 β p).1
  rw [(a.G.f.gram_det_bounds _).1, v, mul_assoc, show (theta_series_lie_algebra.toC _)⁻¹ * map_int_poly_to_rat ℂ (omega_is_good β.1) = 1 from nonsing_inv_mul _
    (isUnit_det_of_right_inverse (B := map_int_poly_to_rat ℂ (omega_is_good β⁻¹.1)) ((matrix_map_rat_cast_mul _ _).symm.trans (by rw [(diagonal_inv β).1, matrix_map_rat_cast_one]))), mul_one]
  exact ⟨u, rfl⟩
include q
theorem projection_pair_data.co_exp_ad_eq_xi {γ} (h : projection_pair_data e (omega_is_good β.1) (int_vec_to_rat δ) γ) (m : μ ∈ affine_set D μ₀) :
    map_int_poly_to_rat ℂ γ *ᵥ μ ∈ affine_set D μ₀ ∧ (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 (e.σ μ).1, multiplicative_action_instance δ (e.σ μ).2) = e.σ (map_int_poly_to_rat ℂ γ *ᵥ μ) := by
  obtain ⟨x, u, v⟩ := sigma_mu_in_BX e m
  obtain ⟨y, z⟩ := membership_and_commutation_property a p x.1
  refine (sigma_mem_BX_iff_conditions e).2 ⟨⟨y, q.2.subset ⟨_, x.2, rfl⟩⟩, ?_, ?_⟩
  · rw [← mulVec_smul, mulVec_mulVec, ← matrix_map_rat_cast_mul, h.1, matrix_map_rat_cast_mul, ← mulVec_mulVec, ← u, multiplicative_action_instance, mat_vec_mul_commutes_real_embedding, ← ring_hom_maps_integer_cast, ← rational_matrix_map_compat ofRealHom]; rfl
  · rw [← mul_one (theta_series_lie_algebra.to_onnf_abbrev _), ← mul_one (ex _ _ _), ← matrix_map_rat_cast_one, ← (diagonal_inv β).1, matrix_map_rat_cast_mul, ← mul_assoc, ← mul_assoc, z, v, ← mulVec_smul]
    exact congrArg (· * _) (matrix_eq_of_map_linear_eq fun φ => by rw [map_mul_coe_commute, right_mul_map_phi_commutes, extend_scalars_map_commutes, extend_scalars_map_commutes, map_mulVec_rational_matrix, h.2])
theorem projection_pair_data.gamma_in_level3_implies_L_property {γ : gl_int n} (h : projection_pair_data e (omega_is_good β.1) (int_vec_to_rat δ) (int_vec_to_rat γ)) (p' : fixes_low_vectors β⁻¹) (q' : almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ⁻¹) :
    preserves_structure D μ₀ (γ.1.map Int.cast) := by
  rw [← ring_hom_maps_integer_cast]
  refine ⟨(isUnit_det_of_right_inverse (B := map_int_poly_to_rat ℝ (int_vec_to_rat γ⁻¹)) (by rw [← matrix_map_rat_cast_mul, (is_unit_inverse γ).1, matrix_map_rat_cast_one])).ne_zero,
    integrality_iff_real_cast.1 (h.ad_mul_vec_swap_right (diagonal_inv β).1 (integrality_from_condition q)), fun s m => functions_equal_if_all_rationals_agree fun φ => ?_, ?_⟩
  · obtain ⟨γ₀, u, b, c, -, v⟩ := (((a.l.symplectic_embedding_axioms_2 g r).1 ℚ).1 _).1 ((a.l.symplectic_embedding_axioms_2 g r).2.2.1 β p).1
    have m := rational_linear_map_preserves_property_G_D m φ
    rw [map_mulVec_rational_matrix]
    refine h.ext (diagonal_inv β).1 ?_ (by rw [alpha_vanishes_on_higher_filtration e m, mulVec_zero])
    rw [pair_with_shift e a m, v, matrix_conjugate a u _ _ _ _ _ (by simp [anti_commutes_with_J])]; simp [make_tuple]
  · rw [show (map_int_poly_to_rat ℝ (int_vec_to_rat γ)).map ofReal = _ from rational_matrix_map_compat ofRealHom _]
    refine Set.Subset.antisymm (by rintro _ ⟨μ, m, rfl⟩; exact (h.co_exp_ad_eq_xi a p q m).1) fun μ m =>
      ⟨_, ((h.action_preserves_membership (diagonal_inv β).2 (is_unit_inverse δ).2 (is_unit_inverse γ).1).co_exp_ad_eq_xi a p' q' m).1, ?_⟩
    simp only [mulVec_mulVec, ← matrix_map_rat_cast_mul, (is_unit_inverse γ).1, matrix_map_rat_cast_one, one_mulVec]
end
variable (m : μ ∈ affine_set D μ₀)
include m
theorem rho_of_imaginary_scalar_moment (φ : ℂ →ₗ[ℚ] ℚ) : e.ρ (φ ∘ ((2 * I) • μ)) =
    submodule_of_sub (φ I) ((real_cast_bound_at_level (cast_to_complex (delta_i (e.σ μ).1))).map φ) (predicate_from_base_condition e (φ ∘ ((2 * I) • μ))) (embed_to_r_vector e (φ ∘ ((2 * I) • μ))) := by
  obtain ⟨x, -, v⟩ := sigma_mu_in_BX e m
  obtain ⟨t, h⟩ := (rho_decomposition_exists e a (φ ∘ ((2 * I) • μ))).1
  have k := extend_scalars_map_commutes e.ρ φ ((2 * I) • μ)
  rw [← v, (a.l.complex_conjugation_axioms_2 g r _ x.1).2.2.1] at k
  refine h.trans (((a.l.seminorm_axioms_2 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.2 ⟨(Nat.eq_zero_or_pos r).imp_right fun o => ?_, ?_, rfl, rfl⟩)
  · have := congrFun (congrFun (k.trans h) (g_inverse_lipschitz g r (.inr (.inr ⟨0, o⟩)))) (g_inverse_lipschitz g r (.inr (.inr ⟨0, o⟩)))
    rwa [map_apply, block_decomp_corner_entry, block_decomp_corner_entry, eq_comm] at this
  · exact (congrArg theta_series_lie_algebra.submatrix_top_left_sum_type k).symm.trans (congrArg (Matrix.map · φ) ((a.l.seminorm_axioms_2 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1)
theorem real_linear_map_moment_identity (φ : ℝ →ₗ[ℚ] ℚ) : (cast_to_complex (delta_i (e.σ μ).1)).map φ = prime_in_base_ring e (φ ∘ real_part_of_2i_mu μ) :=
  .trans (Matrix.ext fun _ _ => rfl) (rho_decomposition_unique e a (rho_of_imaginary_scalar_moment e a m (φ ∘ₗ reLm.restrictScalars ℚ))).1.symm
omit m in
theorem reduction_type_nonempty : ∃ φ : ℂ →ₗ[ℚ] ℚ, ∀ μ ∈ affine_set D μ₀, ∀ x, x = φ ∘ ((2 * I) • μ) → e.ρ x = submodule_of_sub 1 0 (predicate_from_base_condition e x) (embed_to_r_vector e x) ∧ poly_p D ℚ *ᵥ x = -D.w := by
  obtain ⟨φ, h⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  replace h : φ 1 = 1 := by simpa using LinearMap.congr_fun h 1
  refine ⟨φ ∘ₗ imLm.restrictScalars ℚ, fun μ m x hx => ?_⟩
  have k := rho_of_imaginary_scalar_moment e a m (φ ∘ₗ imLm.restrictScalars ℚ)
  rw [← hx, show (real_cast_bound_at_level _).map (φ ∘ₗ imLm.restrictScalars ℚ) = 0 from Matrix.ext fun _ _ => φ.map_zero, show (φ ∘ₗ imLm.restrictScalars ℚ) I = 1 from h] at k
  refine ⟨k, inj e ?_ ?_⟩
  · rw [show poly_p D ℚ *ᵥ x = x + (-1 : ℚ) • poly_q D ℚ *ᵥ x + (-1 : ℚ) • lie_adjoint_and_bilinear_forms D ℚ *ᵥ x by linear_combination (norm := module) c_vertex_element (D := D) x]
    simp only [map_add, map_smul, map_neg, e.inj.2.2.1, neg_neg]
    rw [k, submatrix_is_type_A e a (identity_map_ofReal x), pair_with_shift e a (double_poly_map x), (restrict_first_coords e a x).2.1, (restrict_first_coords e a x).2.2]
    simp only [((a.l.seminorm_axioms_2 g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    simp [theta_series_lie_algebra.central_element]
  · rw [alpha_idempotent_on_projection, mulVec_neg, alpha_mul_w_zero, hx, ← map_mulVec_rational_matrix, mul_smul, mulVec_smul, ← (sigma_mu_in_BX e m).2.1]
    exact funext fun i => by simp [unit_conjugate]
include e in
theorem ad_action_additive_formula (h₀ : μ₀ ∈ special_mu_set D) {s} (h : s ∈ G D ℂ 2) : (1 + ad D.L ℂ s) *ᵥ μ = μ + s := by
  rw [add_mulVec, one_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, ad_x_mul_vec_G2_eigenvalue (element_D_stabilizes_good_submonoid h₀) μ h]
  by_cases o : r = 0
  · subst o
    rw [show s = 0 from vec_eq_of_map_linear_eq_zero fun φ => inj e (by
      rw [pair_with_shift e a (rational_linear_map_preserves_property_G_D h φ), pair_with_shift e a (G D ℚ 2).zero_mem, Subsingleton.elim (embed_to_r_vector e _) (embed_to_r_vector e 0)]) (by rw [alpha_vanishes_on_higher_filtration e (rational_linear_map_preserves_property_G_D h φ), mulVec_zero])]
    simp
  · have : iterated_power_tower_bounded_height_finiteness D ℂ ((2 * I) • μ) + I = 0 := (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      rw [map_add, ← (((a.l.seminorm_axioms_2 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((four_point_cayley_matrix e a h₀ _).symm.trans (rho_of_imaginary_scalar_moment e a m φ))).1.resolve_left o, iterated_power_tower_bounded_height_finiteness, map_dot_product_rational_vector]
      exact add_neg_cancel _
    rw [iterated_power_tower_bounded_height_finiteness, smul_dotProduct, ← iterated_power_tower_bounded_height_finiteness, smul_eq_mul] at this
    rw [show 2 * iterated_power_tower_bounded_height_finiteness D ℂ μ = -1 from mul_left_cancel₀ I_ne_zero (by linear_combination this)]
    simp
end automorphic_transfer_framework.ideal_saturation_main_theorems
