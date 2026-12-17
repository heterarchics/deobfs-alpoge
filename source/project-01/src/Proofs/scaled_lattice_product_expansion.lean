import Proofs.integrality_unit_existence
import Proofs.gauss_sum_quadratic_forms

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix vanishing_ideal_cone_geometry

variable {h k r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ : ℂ} {R : Subring ℂ} {z : V (Fin h)}

theorem weighted_product_expansion (hW : symmetric_positive_definite_imaginary W) (r₀ : r ≠ 0) : ∃ c : extended_index_type_sieve_bilinear_intersection_axioms (Fin h) r → ℚ, ∀ (J : Type) [Fintype J],
    Fintype.card J = 2 * r → ∀ (A β : J → V (Fin h)) B δ, ∑ j, A j = r • B → ∑ j, β j = r • δ →
      (r : ℂ) ^ h * ∏ j, sqrt_eight_lambda_eta 1 (β j) (relation_data_fast_growing_bounds_algebraic W) (A j) =
        ∑ b, ex (c b) * ex ((-r : ℤ) * sym (scaled_y0 b) δ) * ∏ j, sqrt_eight_lambda_eta 1 (β j - δ + scaled_y0 b) (relation_data_fast_growing_bounds_algebraic W) (A j - B) := by
  obtain ⟨c, hc⟩ := (linear_form_preservation hW r₀).differentiable_division_holds
  have dense : DenseRange (replace_form : pair_of_rational_vectors (Fin h) → V (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast)
  have cont := hW.c_prime_is_valid.continuous_2
  have real (a : Fin (2 * r) → V (Fin h)) : (r : ℂ) ^ h * ∏ i, relation_data_fast_growing_bounds_algebraic W (a i - (r : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, ex (c b + sym (scaled_y0 b) (∑ j, a j)) * ∏ i, relation_data_fast_growing_bounds_algebraic W (a i + scaled_y0 b) := by
    refine (DenseRange.piMap fun _ => dense).induction_on a (isClosed_eq (by fun_prop) (by
      unfold ex sym
      fun_prop)) fun a => ?_
    let ρ := AddMonoidHom.mk' (replace_form : pair_of_rational_vectors (Fin h) → V (Fin h)) eval_additive_on_positive_definite_manifold
    have sum : replace_form (∑ j, a j) = ∑ j, replace_form (a j) := map_sum ρ _ _
    have sub (u v) : replace_form (u - v) = replace_form u - replace_form v := map_sub ρ u v
    have form (u v : pair_of_rational_vectors (Fin h)) : ((cross_term_matrix u v : ℚ) : ℂ) = sym (replace_form u) (replace_form v) := by rw [sym_via_eval, Complex.ofReal_ratCast]
    simpa only [Fintype.card_fin, sub, eval_smul_rat, sum, eval_additive_on_positive_definite_manifold, eval_inclusion, Rat.cast_add, form, Rat.cast_inv,
      Rat.cast_natCast, Pi.map_apply] using hc a
  refine ⟨c, fun J _ left_kernel_of_one_minus_eps A β B δ hA hδ => ?_⟩
  let q := (Fintype.equivFinOfCardEq left_kernel_of_one_minus_eps).symm
  have s₁ (A : J → V (Fin h)) (B) (h : ∑ j, A j = r • B) : ∑ j, (A j - B) = -(r • B) := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, left_kernel_of_one_minus_eps]
    module
  have s₂ : ∑ j, (A j - B + (β j - δ)) = (r : ℝ) • -(B + δ) := by
    rw [Finset.sum_add_distrib, s₁ A B hA, s₁ β δ hδ]
    module
  have e := real fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s₂, inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀),
    q.prod_comp fun j => relation_data_fast_growing_bounds_algebraic W (A j - B + (β j - δ) - -(B + δ))] at e
  simp only [fun b => q.prod_comp fun j => relation_data_fast_growing_bounds_algebraic W (A j - B + (β j - δ) + scaled_y0 (m := r) b),
    show ∀ j, A j - B + (β j - δ) - -(B + δ) = A j + β j from fun j => by abel] at e
  simp only [sqrt_eight_lambda_eta, Finset.prod_mul_distrib, ← complex_exp_finset_sum, ← add_assoc]
  rw [mul_left_comm, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← ex_additive_law, ← ex_additive_law, ← ex_additive_law]
  congr 2
  let σ := LinearMap.mk₂ ℝ (sym : V (Fin h) → _) sym_add_left_theta_exponential_symmetry (fun t a b => sym_smul_left_theta_exponential_symmetry a b t) sym_add_right_theta_exponential_symmetry
    fun t a b => sym_smul_right_theta_exponential_symmetry a b t
  have : ∑ j, σ (β j) (A j) + σ (scaled_y0 b) ((r : ℝ) • -(B + δ)) = -r * σ (scaled_y0 b) δ + ∑ j, σ (β j - δ + scaled_y0 b) (A j - B) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ, map_neg, map_nsmul, map_smul,
      LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, left_kernel_of_one_minus_eps]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  replace := congrArg Complex.ofReal this
  simp only [σ, LinearMap.mk₂_apply] at this
  push_cast at this ⊢
  simp only [one_mul]
  linear_combination this

noncomputable def additive_map_from_pair (h k : ℕ) : (Fin h → ℤ) × (Fin h → ℤ) →+ V (Fin h) :=
  .mk' (main_result_degree_four k) fun a b => by rw [main_result_degree_four, isogeny_addition_formula, smul_add, main_result_degree_four, main_result_degree_four]

theorem scaling_invariance_of_additive_map (k₀ : k ≠ 0) (l : (Fin h → ℤ) × (Fin h → ℤ)) : main_result_degree_four (r * k) (k • l) = main_result_degree_four r l := by
  rw [main_result_degree_four, ← natCast_zsmul, embed_int_smul, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 k₀), main_result_degree_four]

theorem negation_symmetry_of (l) : scaled_lattice_function_definition W κ k (-z) l = scaled_lattice_function_definition W κ k z (-l) := by
  rw [scaled_lattice_function_definition, scaled_lattice_function_definition, show main_result_degree_four k (-l) = -main_result_degree_four k l from map_neg (additive_map_from_pair h k) l, sqrt_eight_lambda_eta, sqrt_eight_lambda_eta,
    ← gaussian_even_symmetry, neg_add, neg_neg, sym_antisymmetric_theta_exponential_symmetry, sym_neg_left, sym_neg_left, neg_neg, sym_antisymmetric_theta_exponential_symmetry]

namespace integrality_condition_matrix_quadratic_forms_2

theorem invertibility_of (b : integrality_condition_matrix_quadratic_forms_2 r W κ R) (r₀ : r ≠ 0) (k₀ : k ≠ 0) (l) :
    ∃ p, ∃ u ∈ R, u * scaled_lattice_function_definition W κ (r * k) 0 (l + k • p) = 1 := by
  obtain ⟨p, u, hu, e⟩ := b.exists_unit_inverse (x := main_result_degree_four (r * k) l) (inverse_scalar_preserves_rational (is_rat_theta_exponential_symmetry_2 l) (mul_ne_zero r₀ k₀))
  refine ⟨p, u, hu, ?_⟩
  rw [scaled_lattice_function_definition, show main_result_degree_four _ (l + k • p) = main_result_degree_four _ l + main_result_degree_four _ (k • p) from map_add (additive_map_from_pair h _) _ _,
    scaling_invariance_of_additive_map k₀, sqrt_eight_lambda_eta, sym_zero_right, zero_add]
  simpa [ex_zero] using e

theorem product_expansion_with_coefficients_ring_integrality_and_unit_existence (b : integrality_condition_matrix_quadratic_forms_2 r W κ R) (hW : symmetric_positive_definite_imaginary W) (r₀ : r ≠ 0) (k₀ : k ≠ 0) {n : ℕ} (m : Fin n → ℕ)
    (A : Fin n → V (Fin h)) (l : Fin n → _) (B d) (hm : ∑ i, m i = 2 * r) (hA : ∑ i, m i • A i = r • B)
    (hl : ∑ i, m i • l i = r • d) : ∃ u : extended_index_type_sieve_bilinear_intersection_axioms (Fin h) r → ℂ, (∀ c, u c ∈ R) ∧
      ∏ i, scaled_lattice_function_definition W κ (r * k) (A i) (l i) ^ m i =
        ∑ c, u c * ∏ i, scaled_lattice_function_definition W κ (r * k) (A i - B) (l i - d + k • up c) ^ m i := by
  obtain ⟨c, hc⟩ := weighted_product_expansion hW r₀
  let t := additive_map_from_pair h (r * k)
  have e := hc (Σ i, Fin (m i)) (by simpa using hm) (A ·.1) (fun j => t (l j.1)) B (t d)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hA)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_sum, map_nsmul]
      using congrArg t hl)
  have point (c : extended_index_type_sieve_bilinear_intersection_axioms (Fin h) r) (i) : main_result_degree_four (r * k) (l i - d + k • up c) = t (l i) - t d + scaled_y0 c := by
    rw [eq_scaled_up, ← map_sub, ← main_result_degree_four, ← show t (k • up c) = _ from scaling_invariance_of_additive_map k₀ _, ← map_add]
    rfl
  refine ⟨_, fun a => mul_mem (pow_mem b.1 h) (mul_mem (b.2.1 (c a)) (b.rat_sym_ex (is_rat_theta_exponential_symmetry_3 a)
    (inverse_scalar_preserves_rational (is_rat_theta_exponential_symmetry_2 d) (mul_ne_zero r₀ k₀)) (-r))), ?_⟩
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  simp only [scaled_lattice_function_definition, mul_pow, Finset.prod_mul_distrib, point, mul_left_comm _ (∏ i, κ ^ m i),
    mul_assoc (_⁻¹ ^ h), ← Finset.mul_sum]
  rw [inv_pow]
  exact congrArg _ ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero h (Nat.cast_ne_zero.2 r₀))).2 e)

end integrality_condition_matrix_quadratic_forms_2

end matrix_quadratic_forms_2
