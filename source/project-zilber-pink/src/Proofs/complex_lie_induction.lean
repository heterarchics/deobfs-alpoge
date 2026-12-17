import Proofs.block_diagonal_determinant_2
import Proofs.skew_form_symplectic_map
import Proofs.period_points_embedding

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.linear_map_determinant_properties
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S augmented_filter_structure
open matrix_quadratic_form_bounds (fin_g_coproduct matrix_over triplet_structure anti_commutes_with_J tau_matrix extract_row_from_torus)
open theta_series_lie_algebra (submodule_of_sub make_tuple is_product_function neighborhood_structure seminorm_axioms symplectic_embedding_axioms orbit_decomposition_axioms complex_conjugation_axioms g_inverse_lipschitz real_cast_bound_at_level)

variable {n g r k : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ x y s s' : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)
theorem lift_equiv {P : vec_2 n ℂ → Prop} (h : ∀ x, P (bounded_of_le ℂ x)) (a : ∀ x y (t : ℂ), P x → P y → P (x + t • y)) (x : vec_2 n ℂ) : P x := by
  have z : P 0 := by convert h 0; ext; simp [bounded_of_le]
  rw [pi_eq_sum_univ' x]
  refine Finset.sum_induction _ _ (fun x y p q => by simpa using a x y 1 p q) z fun i _ => ?_
  have := a 0 _ (x i) z (h (Pi.single i 1))
  rw [zero_add] at this
  convert this; ext j; simp [bounded_of_le, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
def complex_matrix_linear_combination : vec_2 n ℂ →ₗ[ℂ] matrix_over (g + r) ℂ := Fintype.linearCombination ℂ fun i => theta_series_lie_algebra.toC (e.ρ (Pi.single i 1))
theorem linear_map_commutes_with_q_linear (φ : ℂ →ₗ[ℚ] ℚ) (x : vec_2 n ℂ) : (complex_matrix_linear_combination e x).map φ = e.ρ (φ ∘ x) := by
  conv_rhs => rw [pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext a b
  simp [complex_matrix_linear_combination, Fintype.linearCombination_apply, Matrix.sum_apply, theta_series_lie_algebra.toC, mul_comm (x _), ← Rat.smul_def, mul_comm (φ _)]
theorem linear_map_on_rational_vectors (x : vec_2 n ℚ) : complex_matrix_linear_combination e (bounded_of_le ℂ x) = map_int_poly_to_rat ℂ (e.ρ x) := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b; simp [complex_matrix_linear_combination, Fintype.linearCombination_apply, Matrix.sum_apply, theta_series_lie_algebra.toC, map_int_poly_to_rat, bounded_of_le]
theorem linear_map_respects_commutator (x y : vec_2 n ℂ) : complex_matrix_linear_combination e (ad D.L ℂ x *ᵥ y) = complex_matrix_linear_combination e x * complex_matrix_linear_combination e y - complex_matrix_linear_combination e y * complex_matrix_linear_combination e x := by
  induction x using lift_equiv with
  | h x =>
    refine matrix_eq_of_map_linear_eq fun φ => ?_
    rw [linear_map_commutes_with_q_linear, show ad D.L ℂ (bounded_of_le ℂ x) = map_int_poly_to_rat ℂ (ad D.L ℚ x) from (map_ad_map (Rat.castHom ℂ) x).symm, map_mulVec_rational_matrix, (e.commutator_x x).2.2,
      Matrix.map_sub _ (map_sub φ), linear_map_on_rational_vectors, map_mul_coe_commute, right_mul_map_phi_commutes, linear_map_commutes_with_q_linear]
  | a x z t p q =>
    rw [ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, add_mulVec, smul_mulVec, map_add, map_smul, p, q, map_add, map_smul]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
theorem alpha_star_conjugates_ad (x : vec_2 n ℂ) : map_int_poly_to_rat ℂ e.α * ad D.L ℂ x = ad B.D.L ℂ (map_int_poly_to_rat ℂ e.α *ᵥ x) * map_int_poly_to_rat ℂ e.α :=
  matrix_eq_of_map_linear_eq fun φ => by rw [map_mul_coe_commute, right_mul_map_phi_commutes, S.ad_map_linear_eq, S.ad_map_linear_eq, map_mulVec_rational_matrix, (e.commutator_x _).2.1]
theorem alpha_star_conjugates_ad_dot (x y : vec_2 n ℂ) : map_int_poly_to_rat ℂ e.α *ᵥ ad D.L ℂ x *ᵥ y = ad B.D.L ℂ (map_int_poly_to_rat ℂ e.α *ᵥ x) *ᵥ map_int_poly_to_rat ℂ e.α *ᵥ y := by
  rw [mulVec_mulVec, alpha_star_conjugates_ad, mulVec_mulVec]
theorem B'_matvec_ker_trivial (h : complex_matrix_linear_combination e x = 0) (h' : map_int_poly_to_rat ℂ e.α *ᵥ x = 0) : x = 0 := vec_eq_of_map_linear_eq_zero fun φ => e.inj.2.1 _
  (by rw [← linear_map_commutes_with_q_linear, h]; exact Matrix.map_zero _ (map_zero φ)) (by rw [← map_mulVec_rational_matrix, h']; exact funext fun _ => map_zero φ)
theorem inj (h : complex_matrix_linear_combination e x = complex_matrix_linear_combination e y) (h' : map_int_poly_to_rat ℂ e.α *ᵥ x = map_int_poly_to_rat ℂ e.α *ᵥ y) : x = y :=
  sub_eq_zero.1 (B'_matvec_ker_trivial e (by rw [map_sub, h, sub_self]) (by rw [mulVec_sub, h', sub_self]))
theorem trivial_parameters (x : vec_2 n ℂ) : anti_commutes_with_J (complex_matrix_linear_combination e x) ∧ ∃ c : ℂ, ∀ j, complex_matrix_linear_combination e x *ᵥ theta_series_lie_algebra.low ℂ g j = -c • theta_series_lie_algebra.low ℂ g j := by
  induction x using lift_equiv with
  | h x =>
    obtain ⟨a, c, b⟩ := (e.commutator_x x).1
    rw [linear_map_on_rational_vectors]
    refine ⟨antisymmetric_map (Rat.castHom ℂ) a, -c, fun j => funext fun i => ?_⟩
    have := congrFun (b j) i
    simp [theta_series_lie_algebra.low, map_int_poly_to_rat, Pi.single_apply] at this ⊢
    rw [this]; split_ifs <;> simp
  | a x z t p q =>
    obtain ⟨p, c, p'⟩ := p
    obtain ⟨q, c', q'⟩ := q
    rw [map_add, map_smul]
    refine ⟨?_, c + t * c', fun j => by rw [add_mulVec, smul_mulVec, p', q']; module⟩
    rw [anti_commutes_with_J, transpose_add, transpose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_add_add_comm, ← smul_add,
      show _ + _ = _ from p, show _ + _ = _ from q, smul_zero, add_zero]
theorem alpha_star_has_right_inverse : ∃ β : Matrix (Fin n) (Fin B.D.n) ℂ, map_int_poly_to_rat ℂ e.α * β = 1 :=
  (height_inv_le (e.inj.1.trans (Fintype.card_fin _).symm)).elim fun β b => ⟨map_int_poly_to_rat ℂ β, by rw [← matrix_map_rat_cast_mul, b, matrix_map_rat_cast_one]⟩
theorem kernel_membership_annihilated (h : x ∈ G D ℂ (k + 1)) : map_int_poly_to_rat ℂ e.α *ᵥ x = 0 := by
  obtain ⟨β, b⟩ := alpha_star_has_right_inverse e
  have key : ∀ j, ∀ u ∈ G D ℂ j, (map_int_poly_to_rat ℂ e.α *ᵥ x) ⬝ᵥ transpose_relation B.D.L ℂ *ᵥ map_int_poly_to_rat ℂ e.α *ᵥ u = 0 := fun j u m => by
    have := ad_skew_orthogonality (L := B.D.L) (map_int_poly_to_rat ℂ e.α *ᵥ bounded_of_le ℂ D.w) (map_int_poly_to_rat ℂ e.α *ᵥ x) (map_int_poly_to_rat ℂ e.α *ᵥ u)
    rw [← alpha_star_conjugates_ad_dot, ← alpha_star_conjugates_ad_dot, show ad D.L ℂ (bounded_of_le ℂ D.w) *ᵥ x = _ from h, show ad D.L ℂ (bounded_of_le ℂ D.w) *ᵥ u = _ from m] at this
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 (by push_cast at this ⊢; linear_combination this)).resolve_left
      (Nat.cast_ne_zero.2 (by omega) : ((k + 1 + j : ℕ) : ℂ) ≠ 0)
  refine eq_zero_of_mulVec_eq_zero (M_nonsingular B.D.mem) (funext fun i => ?_)
  rw [← single_one_dotProduct i (_ *ᵥ _), dot_product_symmetry, ← one_mulVec (Pi.single i 1), ← b, ← mulVec_mulVec, ← c_vertex_element (D := D) (β *ᵥ _)]
  simp only [mulVec_add, dotProduct_add, key _ _ (zero_ring_subsingleton _), key _ _ (identity_map_ofReal _), key _ _ (double_poly_map _), add_zero, Pi.zero_apply]
theorem zeta_eval_pair (a : ad D.L ℂ μ *ᵥ x = -x) (h : map_int_poly_to_rat ℂ e.α *ᵥ x = 0) : poly_p D ℂ *ᵥ x = 0 := by
  rw [← c_vertex_element (D := D) x, mulVec_add, mulVec_add, kernel_membership_annihilated e (identity_map_ofReal x), kernel_membership_annihilated e (double_poly_map x), add_zero, add_zero] at h
  have : ad D.L ℂ (poly_p D ℂ *ᵥ x) * map_int_poly_to_rat ℂ (poly_p D ℚ) = 0 := matrix_eq_of_map_linear_eq fun φ => by
    rw [right_mul_map_phi_commutes, S.ad_map_linear_eq, Matrix.map_zero _ (map_zero φ)]
    refine eigenvector_separation fun v => ?_
    rw [← mulVec_mulVec, zero_mulVec]
    exact e.inj.2.2.2 _ (by rw [← base_change_from_Q_special_eigenspace_transform_2, map_mulVec_rational_matrix]; exact zero_ring_subsingleton _) (by rw [← map_mulVec_rational_matrix, h]; exact funext fun _ => map_zero φ) _ (zero_ring_subsingleton v)
  rw [base_change_from_Q_special_eigenspace_transform_2] at this
  rw [← neg_eq_zero, ← mulVec_neg, ← a, (commutator_span μ x).1, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, this, zero_mulVec, neg_zero]
section
variable (M : seminorm_axioms)
include M
theorem theta_proportionality (x : vec_2 n ℂ) : ∃ c a v S, anti_commutes_with_J a ∧ complex_matrix_linear_combination e x = submodule_of_sub c a v S := by
  obtain ⟨p, c, q⟩ := trivial_parameters e x
  obtain ⟨a, v, S, h, -, h'⟩ := ((M g r).2.1 ℂ _ c).1 ⟨p, q⟩
  exact ⟨c, a, v, S, h, h'⟩
theorem action_on_decomposition {c a v S} (p : anti_commutes_with_J a) (h : complex_matrix_linear_combination e x = submodule_of_sub c a v S) : complex_matrix_linear_combination e (W D ℂ *ᵥ x) = submodule_of_sub 0 0 v ((2 : ℂ) • S) := by
  have : complex_matrix_linear_combination e (bounded_of_le ℂ D.w) = submodule_of_sub (-1) 0 0 0 := by
    rw [linear_map_on_rational_vectors, e.inj.2.2.1, map_int_poly_to_rat, Matrix.map_neg _ Rat.cast_neg, ← neg_one_smul ℂ, theta_series_lie_algebra.central_element,
      show Matrix.map _ Rat.cast = _ from map_ring_hom_special_eigenspace_transform_2 (Rat.castHom ℂ) _ _ _ _, smul_compat_integral_fixed_point_symplectic _ _ _ _ M]
    simp
  rw [W, linear_map_respects_commutator, this, h, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 zero_is_symplectic p]
  simp [make_tuple]
theorem submatrix_is_type_A (h : x ∈ G D ℂ 1) : ∃ v S, complex_matrix_linear_combination e x = submodule_of_sub 0 0 v S := by
  obtain ⟨c, a, v, S, p, q⟩ := theta_proportionality e M x
  exact ⟨_, _, by rw [← action_on_decomposition e M p q, group_G_membership.1 h, Nat.cast_one, one_smul]⟩
theorem pair_with_shift (h : x ∈ G D ℂ 2) : ∃ S, complex_matrix_linear_combination e x = submodule_of_sub 0 0 0 S := by
  obtain ⟨c, a, v, S, p, q⟩ := theta_proportionality e M x
  have b := action_on_decomposition e M p q
  rw [group_G_membership.1 h, map_smul, Nat.cast_ofNat] at b
  obtain rfl : v = 0 := Matrix.ext fun i j => by
    have := congrFun (congrFun b (g_inverse_lipschitz g r (.inl i))) (g_inverse_lipschitz g r (.inr (.inr j)))
    rw [Matrix.smul_apply, q, inl_inr_extraction, inl_inr_extraction, smul_eq_mul] at this
    rw [Matrix.zero_apply]; linear_combination this
  exact ⟨S, smul_right_injective _ (two_ne_zero' ℂ) (b.trans (by simp [smul_compat_integral_fixed_point_symplectic _ _ _ _ M]))⟩
end
theorem sigma_mu_properties_linear_map_determinant_properties (h : μ ∈ affine_set D μ₀) : (e.σ μ).1 ∈ theta_series_lie_algebra.extended_siegel_domain g r ∧ (e.σ μ).2 ∈ B.D.X ∧ map_int_poly_to_rat ℂ e.α *ᵥ μ = -I • unit_conjugate (e.σ μ).2 ∧
    theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1 = (2 * I) • complex_matrix_linear_combination e μ := by
  obtain ⟨a, b, c⟩ := (e.pt μ _).1 ⟨h, rfl⟩
  exact ⟨a.1, a.2, by rw [b, smul_smul]; simp [map_int_poly_to_rat], c⟩
theorem sigma_mu_first_component_property (l : matrix_quadratic_form_bounds.inverse_sq_list) (h : μ ∈ affine_set D μ₀) : anti_commutes_with_J (real_cast_bound_at_level (matrix_quadratic_form_bounds.cast_to_complex (theta_series_lie_algebra.delta_i (e.σ μ).1))) :=
  antisymmetric_map ofRealHom ((l g).1 _ (sigma_mu_properties_linear_map_determinant_properties e h).1.2).2.1
theorem doubled_fin : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
theorem T_imaginary_real_commutator (h : μ ∈ affine_set D μ₀) (x : vec_2 n ℂ) :
    theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1 * complex_matrix_linear_combination e x - complex_matrix_linear_combination e x * theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1 = (2 * I) • complex_matrix_linear_combination e (ad D.L ℂ μ *ᵥ x) := by
  rw [(sigma_mu_properties_linear_map_determinant_properties e h).2.2.2, linear_map_respects_commutator, smul_mul_assoc, mul_smul_comm, smul_sub]
def Y (T : triplet_structure (g + r)) : vec_2 n ℂ →ₗ[ℂ] triplet_structure (g + r) where
  toFun x := tau_matrix T * complex_matrix_linear_combination e x * extract_row_from_torus T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' t x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem Y_apply (T : triplet_structure (g + r)) (x : vec_2 n ℂ) : Y e T x = tau_matrix T * complex_matrix_linear_combination e x * extract_row_from_torus T := rfl
section
variable (M : complex_conjugation_axioms) (h : μ ∈ affine_set D μ₀)
include M h
theorem shifted_operator_product_zero : theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1 * theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1 = -1 := by
  have u := (M g r _ (sigma_mu_properties_linear_map_determinant_properties e h).1).1.isUnit
  have d : (fromBlocks (I • 1) 0 0 (-I • 1) * fromBlocks (I • 1) 0 0 (-I • 1) : matrix_over (g + r) ℂ) = -1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp [smul_smul]
  rw [theta_series_lie_algebra.to_onnf_abbrev, mul_assoc, mul_assoc (theta_series_lie_algebra.lifted_char_poly_eval _) _ (theta_series_lie_algebra.lifted_char_poly_eval _)⁻¹, nonsing_inv_mul_cancel_left _ _ u, mul_assoc, ← mul_assoc (fromBlocks _ _ _ _), d,
    neg_mul, one_mul, mul_neg, mul_nonsing_inv _ u]
theorem sigma_mu_first_component_times_inverse : theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1 * extract_row_from_torus (e.σ μ).1 = I • extract_row_from_torus (e.σ μ).1 := (((M g r _ (sigma_mu_properties_linear_map_determinant_properties e h).1).2.1 _).2 rfl).1
include e in
theorem split (x : vec_2 n ℂ) : ∃ x' z, ad D.L ℂ μ *ᵥ x' = -x' ∧ x = x' + (ad D.L ℂ μ + 1) *ᵥ z := by
  have c : ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x = ad D.L ℂ μ *ᵥ x := by
    refine inj e ?_ ?_
    · have q := shifted_operator_product_zero e M h
      rw [(sigma_mu_properties_linear_map_determinant_properties e h).2.2.2, smul_mul_smul_comm, show 2 * I * (2 * I) = -4 by linear_combination 4 * I_mul_I, neg_smul, neg_inj,
        ← eq_inv_smul_iff₀ (by norm_num)] at q
      simp only [linear_map_respects_commutator]
      generalize complex_matrix_linear_combination e μ = X at q ⊢
      generalize complex_matrix_linear_combination e x = Z
      calc _ = X * X * (X * Z) - 3 • (X * X * (Z * X)) + 3 • (X * Z * (X * X)) - Z * X * (X * X) := by noncomm_ring
        _ = _ := by simp only [q, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
    · have q := ad_left_cubed_is_neg_self (good_tuple_structure_polynomial_representation_and_determinant_solvers.scaled_y0 (sigma_mu_properties_linear_map_determinant_properties e h).2.1)
      simp only [alpha_star_conjugates_ad_dot, (sigma_mu_properties_linear_map_determinant_properties e h).2.2.1, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, smul_smul]
      rw [mulVec_mulVec, mulVec_mulVec, ← pow_three' (ad _ _ _), q, neg_mulVec, smul_neg, ← neg_smul]
      congr 1; linear_combination I * I_mul_I
  refine ⟨(2 : ℂ)⁻¹ • (ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x - ad D.L ℂ μ *ᵥ x), x - (2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ x, ?_, ?_⟩ <;>
    simp only [mulVec_smul, mulVec_sub, add_mulVec, one_mulVec, c] <;> module
theorem Y_kills_image (z : vec_2 n ℂ) : Y e (e.σ μ).1 ((ad D.L ℂ μ + 1) *ᵥ z) = 0 := by
  have s : anti_commutes_with_J (theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1) := by rw [(sigma_mu_properties_linear_map_determinant_properties e h).2.2.2, ← map_smul]; exact (trivial_parameters e _).1
  have l := symm_commutation_identity (sigma_mu_properties_linear_map_determinant_properties e h).1.1 s
  rw [sigma_mu_first_component_times_inverse e M h, transpose_smul, Matrix.smul_mul, ← symm_adjugate_relation (sigma_mu_properties_linear_map_determinant_properties e h).1.1] at l
  refine (smul_eq_zero.1 ?_).resolve_left doubled_fin
  rw [add_mulVec, one_mulVec, map_add, smul_add, ← map_smul, Y_apply, map_smul, ← T_imaginary_real_commutator e h, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.mul_assoc _ (theta_series_lie_algebra.to_onnf_abbrev _), sigma_mu_first_component_times_inverse e M h, Y_apply]
  simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]; module
theorem eigen_and_kernel_implies_zero (a : ad D.L ℂ μ *ᵥ x = -x) (b : Y e (e.σ μ).1 x = 0) : complex_matrix_linear_combination e x = 0 := by
  have p := T_imaginary_real_commutator e h x
  have q := shifted_operator_product_zero e M h
  have o := sigma_mu_first_component_times_inverse e M h
  have l := symm_commutation_identity (sigma_mu_properties_linear_map_determinant_properties e h).1.1 (trivial_parameters e x).1
  rw [a, map_neg] at p
  rw [Y_apply] at b
  generalize complex_matrix_linear_combination e x = Z at *
  generalize theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1 = X at *
  have c : X * Z = -I • Z := by
    have : (2 * I) • (X * Z + Z * X) = 0 := by
      calc _ = -(X * ((2 * I) • -Z) + ((2 * I) • -Z) * X) := by
            simp only [smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul]; module
        _ = Z * (X * X) - X * X * Z := by rw [← p]; noncomm_ring
        _ = 0 := by rw [q]; noncomm_ring
    linear_combination (norm := module) (2 : ℂ)⁻¹ • p + (2 : ℂ)⁻¹ • (smul_eq_zero.1 this).resolve_left doubled_fin
  have k : ∀ u, tau_matrix (e.σ μ).1 *ᵥ Z *ᵥ u = 0 → Z *ᵥ u = 0 := fun u => eigenvector_triviality o (by rw [mulVec_mulVec, c, smul_mulVec])
  have z : Z * extract_row_from_torus (e.σ μ).1 = 0 := eigenvector_separation fun u => by
    rw [← mulVec_mulVec, zero_mulVec]; exact k _ (by rw [mulVec_mulVec, mulVec_mulVec, b, zero_mulVec])
  exact eigenvector_separation fun u => (k u (by rw [mulVec_mulVec, l, z]; simp)).trans (zero_mulVec u).symm
include e in
theorem bound_qa_le_j_negation_vector_bounds_3 (M' : seminorm_axioms) (l : matrix_quadratic_form_bounds.inverse_sq_list) (m : s ∈ G D ℂ 2) : ad D.L ℂ μ *ᵥ s = -s := by
  obtain ⟨S, q⟩ := pair_with_shift e M' m
  refine inj e (smul_right_injective _ doubled_fin ((T_imaginary_real_commutator e h s).symm.trans ?_)) (by rw [alpha_star_conjugates_ad_dot, mulVec_neg, kernel_membership_annihilated e m]; simp)
  rw [(M g r _ (sigma_mu_properties_linear_map_determinant_properties e h).1).2.2.1, q, ((M' g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (sigma_mu_first_component_property e l h) zero_is_symplectic]
  beta_reduce
  rw [map_neg, q, smul_neg, ← neg_smul, smul_compat_integral_fixed_point_symplectic _ _ _ _ M']
  simp [make_tuple]
end
section
variable {is_eisenstein_conjugate : almost_complex_lattice_automorphic.period_domain_seminorm_axiom_bundle B.D.L B.D.y₀} (h : μ ∈ affine_set D μ₀) (f : almost_complex_lattice_automorphic.matrix_factorization_of_submodule B.D.L B.D.y₀ (e.σ μ).2 is_eisenstein_conjugate)
include h f
theorem composition_operator_annihilates_eigenspace : (of is_eisenstein_conjugate)ᵀ * transpose_relation B.D.L ℂ * map_int_poly_to_rat ℂ e.α * (ad D.L ℂ μ + 1) = 0 := by
  have a := congrArg (fun Z => Zᵀ * transpose_relation B.D.L ℂ * map_int_poly_to_rat ℂ e.α) f.2.1
  simp only [← ad_complex_lifts_real, transpose_mul, transpose_smul, Matrix.smul_mul, Matrix.mul_assoc (of is_eisenstein_conjugate)ᵀ, ad_transpose_anti_commute, Matrix.neg_mul,
    Matrix.mul_neg, neg_eq_iff_eq_neg] at a
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc _ _ (ad D.L ℂ μ), alpha_star_conjugates_ad, (sigma_mu_properties_linear_map_determinant_properties e h).2.2.1, ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (transpose_relation _ _), a, Matrix.mul_assoc, smul_neg, smul_smul]
  simp
theorem eigenvalue_zero_from_two_conditions (hc : Lie.main_structural_properties) (a : ad D.L ℂ μ *ᵥ x = -x) (b : ((of is_eisenstein_conjugate)ᵀ * transpose_relation B.D.L ℂ * map_int_poly_to_rat ℂ e.α) *ᵥ x = 0) : map_int_poly_to_rat ℂ e.α *ᵥ x = 0 := by
  have p := good_tuple_structure_polynomial_representation_and_determinant_solvers.orthogonal_projection (good_tuple_structure_polynomial_representation_and_determinant_solvers.at_J0_eq_one hc f.1) (good_tuple_structure_polynomial_representation_and_determinant_solvers.scaled_y0 f.1) f.2.1 f.2.2
  have c := alpha_star_conjugates_ad_dot e μ x
  rw [a, mulVec_neg, (sigma_mu_properties_linear_map_determinant_properties e h).2.2.1, ad_smul_linear_bilinear_symplectic_bounds, neg_smul, neg_mulVec, neg_inj, smul_mulVec] at c
  rw [← mulVec_mulVec] at b
  generalize map_int_poly_to_rat ℂ e.α *ᵥ x = z at *
  have d : ad B.D.L ℂ (unit_conjugate (e.σ μ).2) *ᵥ z = -I • z := by
    conv_rhs => rw [c, smul_smul]
    simp
  have q : ((B.D.filter_add_step (e.σ μ).2)ᵀ * transpose_relation B.D.L ℂ) *ᵥ z = 0 := by
    rw [p, transpose_mul, Matrix.mul_assoc, ← mulVec_mulVec, b, mulVec_zero]
  refine eq_zero_of_mulVec_eq_zero (M_nonsingular B.D.mem) (Eq.trans ?_ q)
  simp only [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.embed_right_real, transpose_neg, transpose_smul, transpose_add, pow_two, transpose_mul, neg_mul, smul_mul_assoc, add_mul,
    mul_assoc, ad_transpose_anti_commute, mul_neg]
  rw [← mul_assoc _ᵀ, ad_transpose_anti_commute]
  simp only [neg_mul, neg_mulVec, smul_mulVec, add_mulVec, ← mulVec_mulVec, d, mulVec_smul, neg_neg, smul_neg, smul_smul]
  simp only [mul_neg, I_mul_I, neg_neg]; module
end
section
variable {R : Type} [Field R] [CharZero R] {s s' : vec_2 n R}
theorem big_O_add (h : s ∈ G D R 2) (v : vec_2 n R) : ad D.L R s *ᵥ v ∈ G D R 2 := by
  rw [← c_vertex_element (D := D) v, mulVec_add, mulVec_add, ad_grade_two_times_grade_one_is_zero h (identity_map_ofReal v), ad_grade_two_times_grade_two_is_zero h (double_poly_map v), add_zero, add_zero]; simpa only [add_zero] using ad_preserves_grading h (zero_ring_subsingleton v)
theorem ad_mul_ad_eq_zero (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : ad D.L R s * ad D.L R s' = 0 :=
  eigenvector_separation fun v => by rw [← mulVec_mulVec, ad_grade_two_times_grade_two_is_zero h (big_O_add h' v), zero_mulVec]
theorem one_plus_ad_is_invertible (h : s ∈ G D R 2) : parabolic_automorphism_structure D.L (1 + ad D.L R s) ∧ (1 + ad D.L R s) * (1 + ad D.L R (-s)) = 1 := ⟨fun x => by
    rw [add_mulVec, one_mulVec, ad_additive_adjoint_structure_constants, add_mul (ad D.L R x), mul_add (ad D.L R (_ *ᵥ _)), ad_mul_ad_eq_zero (big_O_add h x) h, ad_antisymmetry_lie_algebra_adjoint_properties]
    noncomm_ring, by
  rw [add_mul, mul_add (ad D.L R s), ad_mul_ad_eq_zero h (neg_mem h), ad_negation_simultaneous_diagonalization_lie]; noncomm_ring⟩
end
theorem complex_decomposition_graded_complex_eigenspace (x : vec_2 n ℂ) : x = unit_conjugate (re ∘ x) + I • unit_conjugate (im ∘ x) := funext fun i => by simp [unit_conjugate, mul_comm I]
theorem matrix_map_ofReal_mul {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (A' : Matrix b c ℝ) : (A * A').map ofReal = A.map ofReal * A'.map ofReal :=
  Matrix.map_mul (f := ofRealHom)
theorem map_ofReal_invertible {a : sq_matrix n ℝ} (h : preserves_structure D μ₀ a) : parabolic_automorphism_structure D.L (a.map ofReal) ∧ a.map ofReal * a⁻¹.map ofReal = 1 := ⟨fun x => by
    have e : ∀ u, a.map ofReal * ad D.L ℂ (unit_conjugate u) = ad D.L ℂ (a.map ofReal *ᵥ unit_conjugate u) * a.map ofReal := fun u => by
      rw [← mat_vec_mul_commutes_real_embedding, ad_complex_lifts_real, ad_complex_lifts_real, ← matrix_map_ofReal_mul, ← matrix_map_ofReal_mul, h.2.1]
    rw [complex_decomposition_graded_complex_eigenspace x]
    simp only [mulVec_add, mulVec_smul, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, e], by
  rw [← matrix_map_ofReal_mul, mul_nonsing_inv _ h.1.isUnit]; exact Matrix.map_one _ ofReal_zero ofReal_one⟩
theorem rank_invariant_under_conjugation {c c' : sq_matrix n ℂ} (h : parabolic_automorphism_structure D.L c ∧ c * c' = 1) : (ad D.L ℂ (c *ᵥ μ) + 1).rank = (ad D.L ℂ μ + 1).rank := by
  rw [← rank_mul_eq_right_of_isUnit_det c (ad D.L ℂ μ + 1) (isUnit_det_of_right_inverse h.2),
    ← rank_mul_eq_left_of_isUnit_det c' (c * _) (isUnit_det_of_left_inverse h.2), h.1.ad_linear_expansion h.2, mul_add, add_mul, mul_one, h.2]
theorem rank_in_subset (property_N : structural_axioms) (h₀ : μ₀ ∈ special_mu_set D) (h : μ ∈ affine_set D μ₀) : (ad D.L ℂ μ + 1).rank + good_dim D μ₀ = n := by
  obtain ⟨a, s, p, q, rfl⟩ := ((property_N n D μ₀ h₀).2.1 μ h).2.1
  rw [← mulVec_mulVec, rank_invariant_under_conjugation (map_ofReal_invertible p), rank_invariant_under_conjugation (one_plus_ad_is_invertible q), good_dim, Nat.add_sub_cancel' (rank_le_width _)]
theorem orthogonal_complement_image_characterization (property_N : structural_axioms) (h₀ : μ₀ ∈ special_mu_set D) {F : period_domain_seminorm_axiom_bundle D μ₀} (f : matrix_factorization_of_submodule D μ₀ μ F) :
    (of F)ᵀ *ᵥ x = 0 ↔ ∃ z, (ad D.L ℂ μ + 1) *ᵥ z = x := by
  have : LinearMap.range (ad D.L ℂ μ + 1).mulVecLin = LinearMap.ker (of F)ᵀ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨z, rfl⟩
      have := congrArg transpose f.2.1
      rw [transpose_mul, transpose_transpose, transpose_neg] at this
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.mul_add, this, Matrix.mul_one,
        neg_add_cancel, zero_mulVec]
    · have a := (of F)ᵀ.mulVecLin.finrank_range_add_finrank_ker
      have b := rank_in_subset property_N h₀ f.1
      have c := (rank_transpose (of F)).trans f.2.2
      rw [Module.finrank_fin_fun] at a
      unfold rank at b c
      omega
  exact (SetLike.ext_iff.1 this x).symm
theorem transport_of_F_under_scaling {c c' : sq_matrix n ℂ} (h : parabolic_automorphism_structure D.L c ∧ c * c' = 1) {F : period_domain_seminorm_axiom_bundle D μ₀} (f : matrix_factorization_of_submodule D μ₀ μ F) (m : c *ᵥ μ ∈ affine_set D μ₀) :
    matrix_factorization_of_submodule D μ₀ (c *ᵥ μ) (c'ᵀ * of F :) := by
  refine ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_transpose]; exact isUnit_det_of_left_inverse h.2)).trans f.2.2⟩
  change _ * (c'ᵀ * of F) = -(c'ᵀ * of F)
  rw [h.1.ad_linear_expansion h.2, ← Matrix.mul_assoc, ← transpose_mul, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 h.2, one_mul, transpose_mul,
    Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
end automorphic_transfer_framework.linear_map_determinant_properties
