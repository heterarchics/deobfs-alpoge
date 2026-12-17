import Proofs.jordan_block_gauss_sum
import Proofs.gaussian_sum_period_domain

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds theta_series_lie_algebra.lie_algebra_height_and_submodule theta_series_lie_algebra.lie_algebra_height_and_submodule.I
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence quotient_ker_one_minus_sigma_mod_range)
open theta_series_lie_algebra.derivation_eval_structure (orbit_embedding)
open bilinear_form_shift_operator (apply_group_element_at_index evaluate_over_D structure_morphism_data map_int_to_rat)
variable {g r : ℕ}

lemma kronecker_mul_compat {R : Type} [CommRing R] (A : matrix_over g R) (y : theta_series_lie_algebra.is_product_function g r R) : extract_witness_from_existential_bounded_field_degree_framework (Fin r) A *ᵥ orbit_embedding y = orbit_embedding (A * y) := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_apply, orbit_embedding, mul_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
lemma transpose_kronecker_product {R : Type} [CommRing R] (u y : theta_series_lie_algebra.is_product_function g r R) : orbit_embedding u ⬝ᵥ orbit_embedding y = (uᵀ * y).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, orbit_embedding, trace, diag_apply, mul_apply, transpose_apply]
  exact Finset.sum_comm
lemma antisymmetric_trace_identity {χ : neighborhood_structure r ℚ} (witt_trunc_lift : χᵀ = χ) (w u : theta_series_lie_algebra.is_product_function g r ℚ) :
    (χ * make_tuple w u).trace = 2 * (uᵀ * (J (Fin g) ℚ * (w * χ))).trace := by
  rw [make_tuple, mul_sub, trace_sub, trace_mul_comm, ← trace_transpose (χ * (wᵀ * _ * _)), transpose_mul, transpose_mul,
    transpose_mul, transpose_transpose, witt_trunc_lift, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, trace_neg,
    Matrix.mul_assoc uᵀ _ w, Matrix.mul_assoc uᵀ _ χ, Matrix.mul_assoc _ w χ]
  ring
lemma projector_annihilates_twisted_vector {τ : triplet_structure g} {D : ℕ} {P : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ} (h : derivation_eval_structure.trace_equality_condition τ D P)
    {U : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)} (hU : ∀ w, w ∈ U ↔ derivation_eval_structure.symplectic_structure D P w) {χ : neighborhood_structure r ℤ} (hχ : is_orthogonal_family χ U) {w : theta_series_lie_algebra.is_product_function g r ℚ}
    (hw : w ∈ U) : map_int_to_rat P *ᵥ orbit_embedding (w * χ.map (Int.cast : ℤ → ℚ)) = 0 := by
  have diagonal_torus_element_root_group_frobenius : ∀ X : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ, map_int_to_rat X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have symplectic_block_from_XZ : map_int_to_rat (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ)) = extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℚ) := by
    rw [← integer_jordan_block_rational]; exact blockDiagonal_map _ _ Int.cast_zero
  have p1 : map_int_to_rat P * map_int_to_rat P = (D : ℚ) • map_int_to_rat P := by
    rw [diagonal_torus_element_root_group_frobenius, ← map_mul, h.2.1, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
  have p2 : (map_int_to_rat P)ᵀ * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℚ) = extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℚ) * map_int_to_rat P := by
    have := congrArg map_int_to_rat h.2.2.1
    rwa [diagonal_torus_element_root_group_frobenius, diagonal_torus_element_root_group_frobenius, map_mul, map_mul, ← diagonal_torus_element_root_group_frobenius (extract_witness_from_existential_bounded_field_degree_framework _ _), symplectic_block_from_XZ] at this
  have witt_trunc_lift : (χ.map (Int.cast : ℤ → ℚ))ᵀ = χ.map Int.cast := hχ.1.map _
  have z : extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℚ) *ᵥ (map_int_to_rat P *ᵥ orbit_embedding (w * χ.map (Int.cast : ℤ → ℚ))) = 0 := dotProduct_eq_zero _ fun x => by
    have m := (hU (of fun i j => (map_int_to_rat P *ᵥ x) (i, j))).2 (by
      change map_int_to_rat P *ᵥ (map_int_to_rat P *ᵥ x) = (D : ℚ) • map_int_to_rat P *ᵥ x
      rw [mulVec_mulVec, p1, smul_mulVec])
    have t := hχ.2 w hw _ m
    rw [dotProduct_comm, mulVec_mulVec, ← p2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, kronecker_mul_compat]
    refine (transpose_kronecker_product (of fun i j => (map_int_to_rat P *ᵥ x) (i, j)) _).trans ?_
    exact (mul_eq_zero.1 ((antisymmetric_trace_identity witt_trunc_lift _ _).symm.trans t)).resolve_left two_ne_zero
  have := congrArg (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℚ) *ᵥ ·) z
  simp only [mulVec_zero] at this
  rw [mulVec_mulVec, extract_witness_from_existential_bounded_field_degree_framework, ← blockDiagonal_mul] at this
  simp only [J_squared] at this
  rwa [show (blockDiagonal fun _ : Fin r => (-1 : matrix_over g ℚ)) = -1 from
    (blockDiagonal_neg (1 : Fin r → matrix_over g ℚ)).trans (by rw [blockDiagonal_one]), neg_mulVec, one_mulVec,
    neg_eq_zero] at this
lemma projector_eigenvalue_and_annihilation_over_reals {τ : triplet_structure g} {D : ℕ} {P : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ} (h : derivation_eval_structure.trace_equality_condition τ D P)
    {U : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)} (hU : ∀ w, w ∈ U ↔ derivation_eval_structure.symplectic_structure D P w) {χ : neighborhood_structure r ℤ} (hχ : is_orthogonal_family χ U) {w : theta_series_lie_algebra.is_product_function g r ℝ}
    (hw : w ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U) : bilinear_form_shift_operator.map_to_real_x (map_int_to_rat P) *ᵥ orbit_embedding w = (D : ℝ) • orbit_embedding w ∧ 
      bilinear_form_shift_operator.map_to_real_x (map_int_to_rat P) *ᵥ orbit_embedding (w * χ.map (Int.cast : ℤ → ℝ)) = 0 := by
  have va : ∀ a b : theta_series_lie_algebra.is_product_function g r ℝ, orbit_embedding (a + b) = orbit_embedding a + orbit_embedding b := fun _ _ => rfl
  have eval_theta : ∀ (t : ℝ) (a : theta_series_lie_algebra.is_product_function g r ℝ), orbit_embedding (t • a) = t • orbit_embedding a := fun _ _ => rfl
  have v0 : orbit_embedding (0 : theta_series_lie_algebra.is_product_function g r ℝ) = 0 := rfl
  induction hw using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨w, hw, rfl⟩ := m
    constructor <;> ext p
    · have := congrArg (Rat.cast : ℚ → ℝ) (congrFun ((hU w).1 hw) p)
      simpa only [mulVec, dotProduct, orbit_embedding, bilinear_form_shift_operator.map_to_real_x, map_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
        Rat.cast_natCast] using this
    · have := congrArg (Rat.cast : ℚ → ℝ) (congrFun (projector_annihilates_twisted_vector h hU hχ hw) p)
      have e : w.map (Rat.cast : ℚ → ℝ) * χ.map (Int.cast : ℤ → ℝ) = (w * χ.map (Int.cast : ℤ → ℚ)).map Rat.cast := by
        rw [show χ.map (Int.cast : ℤ → ℝ) = (χ.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℝ) by ext; simp]
        exact (Matrix.map_mul (f := Rat.castHom ℝ)).symm
      simpa only [e, mulVec, dotProduct, orbit_embedding, bilinear_form_shift_operator.map_to_real_x, map_apply, Rat.cast_sum, Rat.cast_mul,
        Pi.zero_apply, Rat.cast_zero] using this
  | zero => simp only [Matrix.zero_mul, v0, mulVec_zero, smul_zero, and_self]
  | add a b _ _ h1 h2 => simp only [Matrix.add_mul, va, mulVec_add, h1.1, h1.2, h2.1, h2.2, smul_add, add_zero, and_self]
  | smul t a _ h1 =>
    simp only [Matrix.smul_mul, eval_theta, mulVec_smul, h1.1, h1.2, smul_zero, and_true]; exact smul_comm _ _ _
lemma exponential_never_zero (a : ℂ) : ex a ≠ 0 := Complex.exp_ne_zero _
lemma ex_sum_to_prod {ι : Type} (s : Finset ι) (f : ι → ℂ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl
lemma sum_of_columns_equals_trace (s : triplet_structure r) (A : neighborhood_structure r ℤ) : ∑ j, zeta_first_n_coords s (fun i => A i j) =
    ((A.map (Int.cast : ℤ → ℂ))ᵀ * (s * A.map (Int.cast : ℤ → ℂ))).trace := rfl

theorem beta (nz : hypothesis_bundle_lie_algebra_height_and_submodule) : derivation_eval_structure.ext_implies_character_exponential_bound_chain := by
  intro E h0 h1 period_domain_implies_product_expansion existence_of_commuting_projection triple_product_cubic_bound submatrix_2 dg g
  refine derivation_eval_structure.subset_of_null_is_null (fiber_image_set_finite_branch_covering E h0 h1 triple_product_cubic_bound submatrix_2 dg g) fun M M0 V' r => ?_
  obtain ⟨ne, c, C, V⟩ := V'.2 r
  obtain ⟨e, existence_of_commuting_projection⟩ := existence_of_commuting_projection g r
  obtain ⟨c₁, b₁⟩ := (derivation_eval_structure.e7_structure.iterate_R_ge_two.add (((((derivation_eval_structure.e7_structure.const 4).mul ((derivation_eval_structure.e7_structure.identity_is_polynomial_growth.pow e).pow 2)).mul derivation_eval_structure.e7_structure.identity_is_polynomial_growth).add derivation_eval_structure.e7_structure.iterate_R_ge_two).pow c)).add
    ((((derivation_eval_structure.e7_structure.const (2 * r * c)).mul ((((derivation_eval_structure.e7_structure.const r).mul derivation_eval_structure.e7_structure.identity_is_polynomial_growth).pow 2).add derivation_eval_structure.e7_structure.one_2)).mul (derivation_eval_structure.e7_structure.const (C + 2))).add
      ((derivation_eval_structure.e7_structure.iterate_R_ge_two.mul (derivation_eval_structure.e7_structure.identity_is_polynomial_growth.pow e)).pow (Fintype.card (fin_g_coproduct g × Fin r))))
  refine ⟨c₁, fun T k X Y q v₀ U pt q0 dehydrate_polynomial sp st mem => ?_⟩
  have hT := pt.1
  have hτ : delta_i T ∈ symm_implies g := hT.2
  have covering_property_fast_growing_bounds_algebraic : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have compact_uniform_bound_adjoint_nilpotent_bilinear := (b₁ (Y + 2) (by linarith)).2
  beta_reduce at compact_uniform_bound_adjoint_nilpotent_bilinear
  obtain ⟨D, P, hD, pj, hU⟩ := existence_of_commuting_projection _ hτ U Y sp st
  have hD' : (D : ℝ) ≤ (Y + 2) ^ e := by exact_mod_cast hD
  have zero_pos_def := pj.1
  have h_d_ne_zero_3 : (D : ℝ) ≠ 0 := by exact_mod_cast zero_pos_def.ne'
  have ev_negation_identity : (0 : ℝ) ≤ (2 * (Y + 2) ^ e) ^ Fintype.card (fin_g_coproduct g × Fin r) := by positivity
  have four_arg_typed_product : (0 : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by positivity
  have field_extension_rational_function_closure : (0 : ℝ) ≤ (2 * r * c : ℕ) * ((r * (Y + 2)) ^ 2 + 1) * (C + 2 : ℕ) := by positivity
  refine ⟨2, two_pos, by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Y + 2) ^ c₁), fun χ hχ h_character_bound => ?_⟩
  have a1 : bilinear_form_shift_operator.map_to_real_x (map_int_to_rat ((2 : ℤ) • P - (D : ℤ) • 1)) = (2 : ℝ) • bilinear_form_shift_operator.map_to_real_x (map_int_to_rat P) - (D : ℝ) • 1 := by
    ext i j
    simp only [bilinear_form_shift_operator.map_to_real_x, map_int_to_rat, map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    split_ifs <;> simp
  have ball_norm_equivalence : ∀ {R : Type} [CommRing R] (A : matrix_over g R), extract_witness_from_existential_bounded_field_degree_framework (Fin r) (-A) = -extract_witness_from_existential_bounded_field_degree_framework (Fin r) A := fun A =>
    blockDiagonal_neg fun _ => A
  obtain ⟨σ, h_prime_order, key⟩ := period_domain_implies_product_expansion.2 g _ hτ (Fin r) ((2 : ℤ) • P - (D : ℤ) • 1) D ⟨zero_pos_def, by
    have two_pow_le_ack_three : Pᵀ * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ) * P = (D : ℤ) • (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ) * P) := by
      rw [pj.2.2.1, mul_assoc, pj.2.1, mul_smul_comm]
    simp only [ball_norm_equivalence, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_neg, neg_mul, two_pow_le_ack_three]
    rw [pj.2.2.1]; module, by
    have : extract_witness_from_existential_bounded_field_degree_framework (Fin r) (cast_to_complex (delta_i T)) * bilinear_form_shift_operator.map_to_real_x (map_int_to_rat P) = bilinear_form_shift_operator.map_to_real_x (map_int_to_rat P) * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (cast_to_complex (delta_i T)) := pj.2.2.2
    change _ * bilinear_form_shift_operator.map_to_real_x _ = bilinear_form_shift_operator.map_to_real_x _ * _
    rw [a1, ball_norm_equivalence]
    exact ((Commute.smul_right this (2 : ℝ)).sub_right ((Commute.one_right _).smul_right (D : ℝ))).neg_left⟩
  rw [show theta_series_lie_algebra.map_to_real_x (map_int_to_rat ((2 : ℤ) • P - (D : ℤ) • 1)) = _ from a1] at key
  have triangular_action_conditions : 2 * D ^ 2 * 2 * q ≠ 0 := by positivity
  have N2 : 2 * (2 * D ^ 2 * 2 * q) ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, k_prime_bound, fd, le, seminorm_vanishes_on_j, conditional_vector_map, local_coefficient, one_point_weighted_sum_probabilistic_independence_bounds, ok⟩ := V T k ⟨hT, pt.2.1, pt.2.2.1, pt.2.2.2.1⟩
    (2 * D ^ 2 * 2 * q) (r * (Y + 2)) (Fintype.piFinset fun _ => Finset.Icc (-(Y + 2)) (Y + 2)) (Nat.pos_of_ne_zero triangular_action_conditions)
    fun m hm => (Finset.sum_le_card_nsmul _ _ (Y + 2 : ℤ) fun j _ =>
      abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hm j))).trans (by simp)
  generalize ha : c * ((r * (Y + 2)) ^ 2 + 1) = a at ok
  have index_three : ∀ i j, map_to_real_x (scale_integer_matrix q v₀) i j = v₀ i j / q := fun i j => by simp [map_to_real_x, scale_integer_matrix, div_eq_inv_mul]
  have prod_card_bound : ∀ (A : neighborhood_structure r ℤ), (∀ i j, |A i j| ≤ Y + 2) → ∀ N', N' ∣ 2 * D ^ 2 * 2 * q → ∀ x : fin_g_coproduct g × Fin r → ℤ,
      base_change_data k' Z (r * a) (r * a) ((∏ j, structure_morphism_data (-J (Fin g) ℤ) (apply_group_element_at_index N' fun i => x (i, j)) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra (delta_i T))
        fun i => orbit_embedding ((abs_ev T + map_to_real_x (scale_integer_matrix q v₀)) * A.map (Int.cast : ℤ → ℝ)) (i, j)) *
          ex ((∑ j, zeta_first_n_coords (Q_a_le_J T (scale_integer_matrix q v₀)) fun i => A i j) / 2) / ϑ ^ r) := fun A hA N' d x => by
    have := base_change_data.height_prod_le (k := k') (Z := Z) (a := a) (b := a) Finset.univ
      (f := fun j => lower_tail_sup (delta_i T) (apply_group_element_at_index N' fun i => x (i, j)) ((abs_ev T + map_to_real_x (scale_integer_matrix q v₀)) *ᵥ evaluate_over_D fun i => A i j) *
        ex (zeta_first_n_coords (Q_a_le_J T (scale_integer_matrix q v₀)) (fun i => A i j) / 2) / ϑ) fun j => by
      obtain ⟨a₁, e1⟩ := divisibility_lift_trace_identities_and_valuation_bounds d triangular_action_conditions fun i => x (i, j)
      obtain ⟨a₂, e2⟩ := divisibility_lift_trace_identities_and_valuation_bounds (N := q * 1) ⟨4 * D ^ 2, by ring⟩ triangular_action_conditions (v₀ *ᵥ fun i => A i j)
      rw [← scaled_matrix_vector_product v₀ index_three, identity_coeff_at_index] at e2
      rw [Q_a_le_J, theta_shift_transformation_trace_identities_and_valuation_bounds, e1, e2, ← scaling_additive_bilinear_form_shift_operator, mul_div_assoc]
      exact base_change_data.factorization_exponent_stability_result N2 conditional_vector_map (exponential_root_of_unity_trace_identities_and_valuation_bounds triangular_action_conditions _ _)
        (ok _ _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hA i j))))
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ex_sum_to_prod, ← Finset.sum_div] at this
    simp only [trace_norm_lt_one]
    exact this
  have coefficient_true_branch := ((gaussian_sum_period_domain.period_domain_gaussian_sum_triple_product E.fr.complexification_tensor_lift_2 E.fr.base_exists_all_c (gaussian_sum_period_domain.D1_lt_d E.fr.complexification_tensor_lift_2) g).2 _ hτ).1
  have h_coefficient_true := nz _ _ _ _ g coefficient_true_branch (gaussian_sum_period_domain.two_pow_d_le_D g _ hτ)
  have two : ∀ A B : neighborhood_structure r ℤ, (∀ i j, |A i j| ≤ Y + 2) → (∀ i j, |B i j| ≤ Y + 2) →
      (D : ℝ)⁻¹ • ((2 : ℝ) • bilinear_form_shift_operator.map_to_real_x (map_int_to_rat P) - (D : ℝ) • 1) *ᵥ orbit_embedding ((abs_ev T + map_to_real_x (scale_integer_matrix q v₀)) * A.map (Int.cast : ℤ → ℝ)) =
        orbit_embedding ((abs_ev T + map_to_real_x (scale_integer_matrix q v₀)) * B.map (Int.cast : ℤ → ℝ)) → ∃ F G : ℂ, F ≠ 0 ∧ base_change_data k' Z (r * a) (r * a) F ∧
      base_change_data k' Z (r * a + (Finset.univ : Finset (fin_g_coproduct g × Fin r → Fin (2 * D))).card) (r * a) G ∧
      σ * F * ex ((∑ j, zeta_first_n_coords (Q_a_le_J T (scale_integer_matrix q v₀)) fun i => A i j) / 2) =
        G * ex ((∑ j, zeta_first_n_coords (Q_a_le_J T (scale_integer_matrix q v₀)) fun i => B i j) / 2) := fun A B hA hB e => by
    choose η hη using fun j => h_coefficient_true fun i => orbit_embedding ((abs_ev T + map_to_real_x (scale_integer_matrix q v₀)) * B.map (Int.cast : ℤ → ℝ)) (i, j)
    obtain ⟨ζ, x, hζ, matrix_right_inverse⟩ := key 2 two_pos fun p => ((η p.2 p.1 : ℕ) : ℤ)
    have matrix_left_inverse := matrix_right_inverse (orbit_embedding ((abs_ev T + map_to_real_x (scale_integer_matrix q v₀)) * A.map (Int.cast : ℤ → ℝ)))
    rw [e] at matrix_left_inverse
    refine ⟨_, _, ?_, prod_card_bound B hB 2 ⟨D ^ 2 * 2 * q, by ring⟩ fun p => ((η p.2 p.1 : ℕ) : ℤ),
      base_change_data.height_sum_le_bounded_arithmetic_instances_3 _ fun m => base_change_data.factorization_exponent_stability_result N2 conditional_vector_map (x := ζ m) (by
        rw [mul_pow _ q, ← mul_assoc, pow_mul, hζ, one_pow]) (prod_card_bound A hA _ (Dvd.intro _ rfl) (x m)), ?_⟩
    · refine div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_) (exponential_never_zero _)) (pow_ne_zero _ k_prime_bound)
      have : apply_group_element_at_index 2 (fun i => ((η j i : ℕ) : ℤ)) = bilinear_form_shift_operator.unit_factor_two (η j) := by ext i; simp [apply_group_element_at_index, bilinear_form_shift_operator.unit_factor_two]
      rw [this]; exact mul_ne_zero (ne_zero_graded_complex_eigenspace _) (hη j)
    · simp only [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul, ← matrix_left_inverse]
      ring
  obtain ⟨r1, r2⟩ := projector_eigenvalue_and_annihilation_over_reals pj hU hχ mem
  have va : ∀ a b : theta_series_lie_algebra.is_product_function g r ℝ, orbit_embedding (a + b) = orbit_embedding a + orbit_embedding b := fun _ _ => rfl
  have eval_theta : ∀ a b : theta_series_lie_algebra.is_product_function g r ℝ, orbit_embedding (a - b) = orbit_embedding a - orbit_embedding b := fun _ _ => rfl
  have cast_vec_int_to_rat : ∀ (R : Type) [CommRing R] (A : neighborhood_structure r ℤ), A.map (Int.cast : ℤ → R) = (Int.castRingHom R).mapMatrix A :=
    fun _ _ _ => rfl
  have one_le_I_one : ∀ i j, |(1 : neighborhood_structure r ℤ) i j| ≤ 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
  obtain ⟨F, G, ackermann_13, delta_mul_preserves_relation, h_coeff_bound_5, e1⟩ := two (1 + χ) (1 - χ)
    (fun i j => (abs_add_le _ _).trans (by linarith [one_le_I_one i j, h_character_bound i j]))
    (fun i j => (abs_sub _ _).trans (by linarith [one_le_I_one i j, h_character_bound i j])) (by
      rw [cast_vec_int_to_rat, cast_vec_int_to_rat, map_add, map_sub, map_one, ← cast_vec_int_to_rat, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, va _ (_ * _), eval_theta,
        sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_add, r1, r2, inv_smul_eq_iff₀ h_d_ne_zero_3]
      module)
  obtain ⟨F', G', solve_linear_system, h_two_witness_2, weighted_summable_zero, e2⟩ := two 0 0 (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (by
    rw [cast_vec_int_to_rat, map_zero, Matrix.mul_zero]
    exact (congrArg _ (mulVec_zero _)).trans (smul_zero _))
  rw [mul_left_inj' (exponential_never_zero _)] at e2
  have witt_trunc_lift : (χ.map (Int.cast : ℤ → ℂ))ᵀ = χ.map Int.cast := hχ.1.map _
  rw [show (∑ j, zeta_first_n_coords (Q_a_le_J T (scale_integer_matrix q v₀)) fun i => (1 + χ) i j) / 2 = 
      (2 : ℕ) * (χ.map (Int.cast : ℤ → ℂ) * Q_a_le_J T (scale_integer_matrix q v₀)).trace +
      (∑ j, zeta_first_n_coords (Q_a_le_J T (scale_integer_matrix q v₀)) fun i => (1 - χ) i j) / 2 by
    rw [sum_of_columns_equals_trace, sum_of_columns_equals_trace, cast_vec_int_to_rat, cast_vec_int_to_rat ℂ (1 - χ), map_add, map_sub, map_one, ← cast_vec_int_to_rat]
    simp only [transpose_add, transpose_sub, transpose_one, witt_trunc_lift, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      trace_add, trace_sub, trace_mul_comm (Q_a_le_J T (scale_integer_matrix q v₀)) (χ.map (Int.cast : ℤ → ℂ))]
    push_cast; ring, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.exp_addition_formula, ← mul_assoc, mul_left_inj' (exponential_never_zero _)] at e1
  intro β
  replace e1 : σ * F * β = G := e1
  clear_value β
  obtain ⟨norm_of_matrix_mul_vec, ht⟩ := scaled_vector_bound_trace_identities_and_valuation_bounds (k := k') (x := ![1, β]) h1 local_coefficient (mul_ne_zero (mul_ne_zero h_prime_order solve_linear_system) ackermann_13)
    (Function.ne_iff.2 ⟨0, by simp⟩) (Fin.forall_fin_two.2 ⟨by
      rw [cons_val_zero, mul_one, e2]; exact weighted_summable_zero.mul delta_mul_preserves_relation, by
      rw [show σ * F' * F * ![1, β] 1 = G * F' by rw [← e1]; simp only [cons_val_one, cons_val_zero]; ring]
      exact h_coeff_bound_5.mul h_two_witness_2⟩)
  have := pt.2.1
  have p0 := norm_nonneg_trace_identities_and_valuation_bounds h0 (linear_form_nonzero_image h0 (ne T hT) pt.2.2.2.1).2
  have h_q_le_y2 : (q : ℝ) ≤ Y + 2 := by exact_mod_cast dehydrate_polynomial.trans (Nat.le_add_right Y 2)
  refine ⟨k', fd, le, seminorm_vanishes_on_j.trans (Nat.mul_le_mul_left _ ?_), by simpa using norm_of_matrix_mul_vec 1 0, ?_⟩
  · have : (((2 * D ^ 2 * 2 * q + 2) ^ c : ℕ) : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by
      rw [show 2 * D ^ 2 * 2 = 4 * D ^ 2 by ring]; push_cast; gcongr
    exact_mod_cast this.trans (by linarith : _ ≤ ((Y : ℝ) + 2) ^ c₁)
  · have pm_identity : ((Finset.univ : Finset (fin_g_coproduct g × Fin r → Fin (2 * D))).card : ℝ) ≤
        (2 * (Y + 2) ^ e) ^ Fintype.card (fin_g_coproduct g × Fin r) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr
    have idempotent_commutes_with_a : ((2 * r * c : ℕ) : ℝ) * ((r * (Y + 2)) ^ 2 + 1) = 2 * (r * a : ℕ) := by rw [← ha]; push_cast; ring
    rw [idempotent_commutes_with_a, Nat.cast_add C] at compact_uniform_bound_adjoint_nilpotent_bilinear
    generalize r * a = b at ht compact_uniform_bound_adjoint_nilpotent_bilinear
    have e0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right compact_uniform_bound_adjoint_nilpotent_bilinear (by linarith))
    have := mul_le_mul_of_nonneg_left one_point_weighted_sum_probabilistic_independence_bounds e0
    rw [show ((2 : ℕ) : ℝ) = 2 from rfl]
    nlinarith [mul_nonneg ev_negation_identity p0, mul_nonneg four_arg_typed_product p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0]

end theta_series_lie_algebra.valuation_gauss_sum_transcendence
