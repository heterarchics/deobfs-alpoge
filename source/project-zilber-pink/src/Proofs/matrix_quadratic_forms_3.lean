import Mathlib
import Proofs.holomorphic_domain_equivalence
import Proofs.trace_posdef_geodesic

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix Complex
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)

theorem map_ofReal_mulVec_commute {n : ℕ} (A : sq_matrix n ℝ) (z : vec_2 n ℝ) : A.map ofReal *ᵥ unit_conjugate z = unit_conjugate (A *ᵥ z) := by
  ext i
  simp [unit_conjugate, Matrix.mulVec, dotProduct]

theorem eq_map_ofReal (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : D.embed_right_real y = (ad D.L ℝ y).map ofReal := by
  ext i j
  simp [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad, unit_conjugate, Matrix.sum_apply]

theorem ad_L_zero_is_zero (D : data_bundle_almost_complex_lattice_automorphic) : ad D.L ℝ (0 : vec_2 D.n ℝ) = 0 := by
  simp [ad]

theorem fixed_point_implies_zero_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) (t : sq_matrix D.n ℝ)
    (ht : ∀ x, t * ad D.L ℝ x = ad D.L ℝ (t *ᵥ x) * t) (h_bound_97 : t *ᵥ D.y₀ = D.y₀)
    (h0 : ∀ ξ : vec_2 D.n ℂ, D.pm D.y₀ *ᵥ ξ = ξ → t.map ofReal *ᵥ ξ = ξ → ξ = 0)
    (v : vec_2 D.n ℝ) (boolean_component_weight : v ∈ D.pp D.y₀) (htv : t *ᵥ v = v) : v = 0 := by
  have h3 : ad D.L ℝ D.y₀ ^ 3 = -ad D.L ℝ D.y₀ := D.mem.1
  have hc : t * ad D.L ℝ D.y₀ = ad D.L ℝ D.y₀ * t := by
    have := ht D.y₀
    rwa [h_bound_97] at this
  rw [data_bundle_almost_complex_lattice_automorphic.pp, LinearMap.mem_range] at boolean_component_weight
  obtain ⟨w, hw⟩ := boolean_component_weight
  simp only [Matrix.mulVecLin_apply] at hw
  have hAv : ad D.L ℝ D.y₀ *ᵥ (ad D.L ℝ D.y₀ *ᵥ v) = -v := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_three', h3, Matrix.neg_mulVec]
  set u := ad D.L ℝ D.y₀ *ᵥ v with hu
  have imaginary_part_inequality : D.embed_right_real D.y₀ *ᵥ unit_conjugate v = unit_conjugate u := by rw [eq_map_ofReal, map_ofReal_mulVec_commute]
  have main_implication_one_holds_number_theoretic_transfer : D.embed_right_real D.y₀ *ᵥ unit_conjugate u = -unit_conjugate v := by
    rw [eq_map_ofReal, map_ofReal_mulVec_commute, hAv]
    ext i
    simp [unit_conjugate]
  have htu : t *ᵥ u = u := by
    rw [hu, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, htv]
  set ξ : vec_2 D.n ℂ := (2 : ℂ)⁻¹ • (I • unit_conjugate u + unit_conjugate v) with hξ
  have h_aux_degree_bound : D.embed_right_real D.y₀ *ᵥ ξ = (2 : ℂ)⁻¹ • (-(I • unit_conjugate v) + unit_conjugate u) := by
    rw [hξ, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer]
    simp
  have h_aux_degree_sq : D.embed_right_real D.y₀ *ᵥ (D.embed_right_real D.y₀ *ᵥ ξ) = -ξ := by
    rw [h_aux_degree_bound, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer, hξ]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have pm_intertwining : D.pm D.y₀ *ᵥ ξ = ξ := by
    rw [data_bundle_almost_complex_lattice_automorphic.pm, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec,
      h_aux_degree_sq, h_aux_degree_bound]
    ext i
    simp only [hξ, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (-(1 / 4 : ℂ) * unit_conjugate v i) * Complex.I_sq
  have hT : t.map ofReal *ᵥ ξ = ξ := by
    rw [hξ, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, map_ofReal_mulVec_commute, map_ofReal_mulVec_commute, htu, htv]
  have hz := h0 ξ pm_intertwining hT
  ext i
  have hi := congrFun hz i
  simp [hξ, unit_conjugate] at hi
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re hi
  simpa using hasFDeriv_re_of_hasDerivAt

theorem quadratic_form_transpose_identity {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (K : sq_matrix n ℝ) (w : Fin j → ℝ) :
    (B *ᵥ w) ⬝ᵥ (K *ᵥ (B *ᵥ w)) = w ⬝ᵥ ((Bᵀ * K * B) *ᵥ w) := by
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem projection_annihilates_null_column (D : data_bundle_almost_complex_lattice_automorphic) (t P : sq_matrix D.n ℝ) (hI : structure_involution_properties D t D.y₀)
    (hW : ∀ W : Submodule ℝ (vec_2 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥)
    (hP : P * P = P) (c : ℕ) (β : (Fin 0 → ℂ) →L[ℂ] vec_2 D.n ℂ) (χ : (Fin 0 → ℂ) → vec_2 D.n ℝ)
    (hch : matrix_inverse_data c D t D.y₀ (d := 0) β χ) (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ)
    (hB : Bᵀ * transpose_relation D.L ℝ * B = 0) (hA : ∃ A : sq_matrix j ℝ, P * B = B * A) : P * B = 0 := by
  have h0 : ∀ ξ : vec_2 D.n ℂ, D.pm D.y₀ *ᵥ ξ = ξ → t.map ofReal *ᵥ ξ = ξ → ξ = 0 := by
    intro ξ h1 h2
    obtain ⟨a, rfl⟩ := (hch.height_range_card ξ).2 ⟨h1, h2⟩
    rw [Subsingleton.elim a 0, map_zero]
  have hfix : ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → v = 0 := fun v boolean_component_weight htv =>
    fixed_point_implies_zero_matrix_determinant_diophantine_approximation D t hI.1.1.2 hI.2.2.1 h0 v boolean_component_weight htv
  obtain ⟨A, hA⟩ := hA
  have h_bound_96 := hW (LinearMap.range (P * B).mulVecLin) (by
    intro x hx
    obtain ⟨u, rfl⟩ := hx
    simp only [Matrix.mulVecLin_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP]
    · rw [hA, ← Matrix.mulVec_mulVec, quadratic_form_transpose_identity, hB]
      simp
    · intro v boolean_component_weight htv
      rw [hfix v boolean_component_weight htv, ad_L_zero_is_zero, Matrix.zero_mulVec]
      exact Submodule.zero_mem _)
  have hz : ∀ u, (P * B) *ᵥ u = 0 := fun u => by
    have hm : (P * B) *ᵥ u ∈ LinearMap.range (P * B).mulVecLin := ⟨u, rfl⟩
    rw [h_bound_96] at hm
    exact (Submodule.mem_bot ℝ).1 hm
  ext i k
  have := congrFun (hz (Pi.single k 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem irreducibility_dimension_positive (D : data_bundle_almost_complex_lattice_automorphic) (t P : sq_matrix D.n ℝ) (hI : structure_involution_properties D t D.y₀)
    (hW : ∀ W : Submodule ℝ (vec_2 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥)
    (hP : P * P = P) (c d : ℕ) (β : (Fin d → ℂ) →L[ℂ] vec_2 D.n ℂ) (χ : (Fin d → ℂ) → vec_2 D.n ℝ)
    (hch : matrix_inverse_data c D t D.y₀ (d := d) β χ) (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ)
    (hB : Bᵀ * transpose_relation D.L ℝ * B = 0) (hA : ∃ A : sq_matrix j ℝ, P * B = B * A) (theta_in_nonunits : P * B ≠ 0) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact absurd (projection_annihilates_null_column D t P hI hW hP c β χ hch j B hB hA) theta_in_nonunits
  · exact hd


theorem bilinear_form_matrix_pullback {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (K : sq_matrix n ℝ) (v w : Fin j → ℝ) :
    (B *ᵥ v) ⬝ᵥ (K *ᵥ (B *ᵥ w)) = v ⬝ᵥ ((Bᵀ * K * B) *ᵥ w) := by
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem trace_int_cast_commutes_with_product (D : data_bundle_almost_complex_lattice_automorphic) (i j : Fin D.n) :
    ((D.L.c i).map (Int.cast : ℤ → ℝ) * (D.L.c j).map (Int.cast : ℤ → ℝ)).trace =
      (((D.L.c i * D.L.c j).trace : ℤ) : ℝ) := by
  have h := Matrix.map_mul (L := D.L.c i) (M := D.L.c j) (f := Int.castRingHom ℝ)
  simp only [Int.coe_castRingHom] at h
  rw [← h]
  simp [Matrix.trace, Matrix.diag]

theorem dot_product_equals_ad_trace (D : data_bundle_almost_complex_lattice_automorphic) (x y : vec_2 D.n ℝ) :
    x ⬝ᵥ (transpose_relation D.L ℝ *ᵥ y) = (ad D.L ℝ x * ad D.L ℝ y).trace := by
  have rhs : (ad D.L ℝ x * ad D.L ℝ y).trace =
      ∑ i, ∑ j, x i * (y j * (((D.L.c i * D.L.c j).trace : ℤ) : ℝ)) := by
    simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, trace_int_cast_commutes_with_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [rhs]
  simp only [dotProduct, Matrix.mulVec, transpose_relation, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem group_action_preserves_K (D : data_bundle_almost_complex_lattice_automorphic) (g : sq_matrix D.n ℝ) (hg : N.is_good_transform D g) : gᵀ * transpose_relation D.L ℝ * g = transpose_relation D.L ℝ := by
  obtain ⟨hu, hc⟩ := hg
  have hinv : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hu
  have hinv' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hu
  have block_sign_matrix : ∀ x, ad D.L ℝ (g *ᵥ x) = g * ad D.L ℝ x * g⁻¹ := by
    intro x
    calc ad D.L ℝ (g *ᵥ x) = ad D.L ℝ (g *ᵥ x) * (g * g⁻¹) := by rw [hinv, mul_one]
      _ = (ad D.L ℝ (g *ᵥ x) * g) * g⁻¹ := by rw [mul_assoc]
      _ = g * ad D.L ℝ x * g⁻¹ := by rw [← hc x]
  have group_convolution_form : ∀ x y, x ⬝ᵥ ((gᵀ * transpose_relation D.L ℝ * g) *ᵥ y) = x ⬝ᵥ (transpose_relation D.L ℝ *ᵥ y) := by
    intro x y
    rw [← bilinear_form_matrix_pullback, dot_product_equals_ad_trace, dot_product_equals_ad_trace, block_sign_matrix, block_sign_matrix]
    have e : g * ad D.L ℝ x * g⁻¹ * (g * ad D.L ℝ y * g⁻¹) = g * (ad D.L ℝ x * ad D.L ℝ y) * g⁻¹ := by
      simp only [mul_assoc]
      rw [← mul_assoc g⁻¹ g, hinv', one_mul]
    rw [e, Matrix.trace_mul_cycle, hinv', one_mul]
  ext a b
  have := group_convolution_form (Pi.single a 1) (Pi.single b 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem equivariant_map_under_group_action (D : data_bundle_almost_complex_lattice_automorphic) (g : sq_matrix D.n ℝ) (hg : N.is_good_transform D g) (y : vec_2 D.n ℝ) :
    gᵀ * D.real_quadratic_operator (g *ᵥ y) * g = D.real_quadratic_operator y := by
  have hk := group_action_preserves_K D g hg
  have block_sign_matrix : ad D.L ℝ (g *ᵥ y) * g = g * ad D.L ℝ y := (hg.2 y).symm
  have hA2 : ad D.L ℝ (g *ᵥ y) ^ 2 * g = g * ad D.L ℝ y ^ 2 := by
    calc ad D.L ℝ (g *ᵥ y) ^ 2 * g = ad D.L ℝ (g *ᵥ y) * (ad D.L ℝ (g *ᵥ y) * g) := by rw [pow_two, mul_assoc]
      _ = ad D.L ℝ (g *ᵥ y) * (g * ad D.L ℝ y) := by rw [block_sign_matrix]
      _ = (ad D.L ℝ (g *ᵥ y) * g) * ad D.L ℝ y := by rw [mul_assoc]
      _ = (g * ad D.L ℝ y) * ad D.L ℝ y := by rw [block_sign_matrix]
      _ = g * ad D.L ℝ y ^ 2 := by rw [mul_assoc, pow_two]
  have h2 : (1 + (2 : ℝ) • ad D.L ℝ (g *ᵥ y) ^ 2) * g = g * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) := by
    rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hA2]
  simp only [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, mul_neg, neg_mul, neg_inj, mul_assoc]
  rw [h2]
  simp only [← mul_assoc]
  rw [hk]


theorem cauchy_schwarz_rank_bound (hG : analytic_disc_continuation) (D : data_bundle_almost_complex_lattice_automorphic) (x : vec_2 D.n ℝ) (hx : x ∈ D.X) (hx' : N.coefficient_true_branch D D.y₀ *ᵥ x ∈ D.X)
    (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ) (hB : B.rank = j) :
    h_mu_property (D.real_quadratic_operator D.y₀) B ^ 2 ≤ h_mu_property (D.real_quadratic_operator x) B * h_mu_property (D.real_quadratic_operator (N.coefficient_true_branch D D.y₀ *ᵥ x)) B ∧
    (h_mu_property (D.real_quadratic_operator x) B * h_mu_property (D.real_quadratic_operator (N.coefficient_true_branch D D.y₀ *ᵥ x)) B ≤ h_mu_property (D.real_quadratic_operator D.y₀) B ^ 2 →
      ∃ A : sq_matrix j ℝ, (L.left_mult_conjugation D.L D.y₀ * L.left_mult_conjugation D.L x) * B = B * A) := by
  have hy : D.y₀ ∈ special_mu_set D.L := D.mem
  have hxp : x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hx
  have u_eval : N.coefficient_true_branch D D.y₀ *ᵥ x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hx'
  have main_implication_13 : (L.left_mult_conjugation D.L D.y₀ * L.left_mult_conjugation D.L x) * (L.left_mult_conjugation D.L x * L.left_mult_conjugation D.L D.y₀) = 1 := by
    simp only [mul_assoc]
    rw [← mul_assoc (L.left_mult_conjugation D.L x) (L.left_mult_conjugation D.L x), L.left_mult_involution hxp.1, one_mul, L.left_mult_involution hy.1]
  have hinv : (L.left_mult_conjugation D.L D.y₀ * L.left_mult_conjugation D.L x)⁻¹ = L.left_mult_conjugation D.L x * L.left_mult_conjugation D.L D.y₀ := Matrix.inv_eq_right_inv main_implication_13
  have h1 : D.real_quadratic_operator D.y₀ * (L.left_mult_conjugation D.L D.y₀ * L.left_mult_conjugation D.L x) = D.real_quadratic_operator x := by
    have q := galois_descent_framework.geodesic_trace_ball_properties.imag_det_def (L := D.L) (x := x) (y := D.y₀) hxp
    show L.neg_j_times_tau D.L D.y₀ * (L.left_mult_conjugation D.L D.y₀ * L.left_mult_conjugation D.L x) = L.neg_j_times_tau D.L x
    rw [← q]
    simp only [mul_assoc]
    rw [← mul_assoc (L.left_mult_conjugation D.L D.y₀) (L.left_mult_conjugation D.L D.y₀), L.left_mult_involution hy.1, one_mul, L.left_mult_involution hxp.1, mul_one]
  have htx : L.left_mult_conjugation D.L (L.left_mult_conjugation D.L D.y₀ *ᵥ x) = L.left_mult_conjugation D.L D.y₀ * L.left_mult_conjugation D.L x * L.left_mult_conjugation D.L D.y₀ :=
    L.parabolic_automorphism_structure.left_mult_conjugation (L.left_mult_matrix_is_invertible hy.1) (L.left_mult_involution hy.1)
  have h2 : D.real_quadratic_operator D.y₀ * (L.left_mult_conjugation D.L x * L.left_mult_conjugation D.L D.y₀) = D.real_quadratic_operator (N.coefficient_true_branch D D.y₀ *ᵥ x) := by
    have q := galois_descent_framework.geodesic_trace_ball_properties.imag_det_def (L := D.L) (x := N.coefficient_true_branch D D.y₀ *ᵥ x) (y := D.y₀) u_eval
    show L.neg_j_times_tau D.L D.y₀ * (L.left_mult_conjugation D.L x * L.left_mult_conjugation D.L D.y₀) = L.neg_j_times_tau D.L (L.left_mult_conjugation D.L D.y₀ *ᵥ x)
    have q' : L.neg_j_times_tau D.L (L.left_mult_conjugation D.L D.y₀ *ᵥ x) * (L.left_mult_conjugation D.L (L.left_mult_conjugation D.L D.y₀ *ᵥ x) * L.left_mult_conjugation D.L D.y₀) =
      L.neg_j_times_tau D.L D.y₀ := q
    rw [← q', htx]
    simp only [mul_assoc]
    rw [← mul_assoc (L.left_mult_conjugation D.L D.y₀) (L.left_mult_conjugation D.L D.y₀), L.left_mult_involution hy.1, one_mul,
      ← mul_assoc (L.left_mult_conjugation D.L x) (L.left_mult_conjugation D.L x), L.left_mult_involution hxp.1, one_mul, L.left_mult_involution hy.1, mul_one]
  have hQ : (D.real_quadratic_operator D.y₀).PosDef := hy.2
  have h_q_lt_two_pow : (D.real_quadratic_operator D.y₀ * (L.left_mult_conjugation D.L D.y₀ * L.left_mult_conjugation D.L x)).PosDef := by rw [h1]; exact hxp.2
  have g := hG D.n j (D.real_quadratic_operator D.y₀) (L.left_mult_conjugation D.L D.y₀ * L.left_mult_conjugation D.L x) B hQ h_q_lt_two_pow hB
  rw [hinv, h1, h2] at g
  exact g

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
