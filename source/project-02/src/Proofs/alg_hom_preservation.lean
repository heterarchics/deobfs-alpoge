import Proofs.hypothesis_chain_props

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation

section
variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {R : Subalgebra k K}

private theorem alg_hom_val_coe_discriminant_height_main_3 (φ : complex_points_of_subalgebra R) {a : K} (ha : a ∈ R) :
    φ.val a = (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ := by
  simp [complex_points_of_subalgebra.val, ha]

private theorem alg_hom_preserves_mul (φ : complex_points_of_subalgebra R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) :
    φ.val (a * b) = φ.val a * φ.val b := by
  rw [alg_hom_val_coe_discriminant_height_main_3 φ (R.mul_mem ha hb), alg_hom_val_coe_discriminant_height_main_3 φ ha, alg_hom_val_coe_discriminant_height_main_3 φ hb]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem alg_hom_preserves_pow (φ : complex_points_of_subalgebra R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  induction e with
  | zero =>
    rw [pow_zero, pow_zero, alg_hom_val_coe_discriminant_height_main_3 φ R.one_mem]
    exact map_one (show R →ₐ[k] ℂ from φ)
  | succ e ih => rw [pow_succ, alg_hom_preserves_mul φ (R.pow_mem ha e) ha, ih, pow_succ]

private theorem alg_hom_nonzero_inverse (φ : complex_points_of_subalgebra R) {a : K} (ha : a ∈ R) (ha' : a⁻¹ ∈ R) (h0 : a ≠ 0) : φ.val a ≠ 0 := by
  intro h
  have h1 := alg_hom_preserves_mul φ ha ha'
  rw [mul_inv_cancel₀ h0, h, zero_mul] at h1
  rw [alg_hom_val_coe_discriminant_height_main_3 φ R.one_mem] at h1
  exact one_ne_zero ((map_one (show R →ₐ[k] ℂ from φ)).symm.trans h1)

omit [Algebra k ℂ] in
private theorem linear_dependence_scalar_mult {κ : Type} (g : κ → K) (f c : K) (h : valuation_dominance_condition_main_multivariable_approximation k g f) :
    valuation_dominance_condition_main_multivariable_approximation k (fun j => c * g j) (c * f) := by
  intro O hO
  obtain ⟨j, hj⟩ := h O hO
  exact ⟨j, by rw [map_mul, map_mul]; gcongr⟩

end

theorem three_hypothesis_vanishing_solution : prop_vanishing_solution_chain := by
  intro homogeneous_poly_eval_bound_galois_valuation_analytic_structure hcp k K _ _ _ _ n ξ t Δ Z morphism_evaluation_at_points ι _ g f hg hf hdom
  obtain ⟨-, hrange, h_delta_nonneg, complex_sign_to_zmod2, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hcp k K n ξ t Δ Z morphism_evaluation_at_points
  set R := adjoin_with_inverted_polynomial ξ t Δ
  set δ := MvPolynomial.aeval ξ Δ
  have hδ : δ ∈ R := by
    have h1 : δ ∈ Algebra.adjoin k (Set.range ξ) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨Δ, rfl⟩
    exact Algebra.adjoin_mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)) h1
  have h_delta_prime_bound : δ⁻¹ ∈ R := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have cubic_diophantine_bound_for_helper_fn : ∀ᶠ e : ℕ in Filter.atTop, (∃ S : Polynomial (MvPolynomial (Fin n) k), eval_poly_at_point_lift_preservation_main_theorems ξ t S = δ ^ e * f) ∧
      ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), eval_poly_at_point_lift_preservation_main_theorems ξ t S = δ ^ e * g i :=
    (homogeneous_form_eval_diophantine_approximation_main_2 f hf).and (Filter.eventually_all.2 fun i => homogeneous_form_eval_diophantine_approximation_main_2 (g i) (hg i))
  obtain ⟨e, ⟨F, hF⟩, hG⟩ := cubic_diophantine_bound_for_helper_fn.exists
  choose G hG using hG
  obtain ⟨B, hB⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure k K ι n ξ t Δ Z F G morphism_evaluation_at_points (by
    simp only [hF, hG]
    exact linear_dependence_scalar_mult g f _ hdom)
  refine ⟨B, fun φ => ?_⟩
  have hp : (φ.evaluate_tag ξ, φ.val t) ∈ Z.adjoin_element_of_sequence := hrange ▸ ⟨φ, rfl⟩
  have hB' := hB _ hp
  have h_exp_eq_2 : δ ^ e ∈ R := R.pow_mem hδ e
  rw [← (complex_sign_to_zmod2 F).2 φ, hF, alg_hom_preserves_mul φ h_exp_eq_2 hf, alg_hom_preserves_pow φ hδ] at hB'
  have map_is_unit : (fun j => ring_hom_from_pq (map_polynomial_to_complex (G j)) (φ.evaluate_tag ξ, φ.val t)) = fun j => φ.val δ ^ e * φ.val (g j) := by
    funext j
    rw [← (complex_sign_to_zmod2 (G j)).2 φ, hG, alg_hom_preserves_mul φ h_exp_eq_2 (hg j), alg_hom_preserves_pow φ hδ]
  rw [map_is_unit] at hB'
  have kernel_nonzero : 0 < ‖φ.val δ ^ e‖ ^ 2 := by
    have := alg_hom_nonzero_inverse φ hδ h_delta_prime_bound h_delta_nonneg
    exact pow_pos (norm_pos_iff.2 (pow_ne_zero _ this)) 2
  have analytic_at_squared_norm : squared_norm_sum_main_multivariable_approximation (fun j => φ.val δ ^ e * φ.val (g j)) = ‖φ.val δ ^ e‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag g) := by
    simp only [squared_norm_sum_main_multivariable_approximation, complex_points_of_subalgebra.evaluate_tag, norm_mul, mul_pow, Finset.mul_sum]
  rw [analytic_at_squared_norm, norm_mul, mul_pow, mul_left_comm] at hB'
  exact le_of_mul_le_mul_left hB' kernel_nonzero

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
