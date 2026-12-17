import Proofs.gaussian_sum_theta

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.theta_function_gaussian_sum_identities

open Complex Matrix ring_automorphism_lifting.K matrix_quadratic_forms_2 MvPolynomial

theorem homogeneous_poly_vanishing_via_matrix (g N k : ℕ) (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (derivation_rank_kernel_structure g N) ℂ) (hτ : symmetric_positive_definite_complex_matrix τ) (hG : G.IsHomogeneous k)
    (h_homogeneous_in_set : ∀ p q, eval (theta_function_gaussian_theta_transformations_3 N τ (combined_index_map τ (N * k.factorial) p q)) G = 0) (z : Fin g → ℂ) :
    eval (theta_function_gaussian_theta_transformations_3 N τ z) G = 0 := by
  have h : symmetric_positive_definite_imaginary τ := hτ
  by_contra hz
  set G' : MvPolynomial (derivation_rank_kernel_structure g N) ℂ :=
    bind₁ (fun c => C (ex (first_component_normalized N c ⬝ᵥ second_component_normalized N c)) * X c) G with bind_result
  have hG' : G'.IsHomogeneous k := by
    simpa using hG.aeval (fun c => C (ex (first_component_normalized N c ⬝ᵥ second_component_normalized N c)) * X c)
      (fun c => (isHomogeneous_X ℂ c).C_mul _)
  have ev : ∀ a : V (Fin g), eval (evaluation_2 N τ a) G' =
      ex (cast_to_complex a.1 ⬝ᵥ affine_transform τ a) ^ k * eval (theta_function_gaussian_theta_transformations_3 N τ (affine_transform τ a)) G := by
    intro a
    rw [← eval_homogeneous_scalar_mul_gaussian_theta_transformations hG, bind_result]
    change eval₂Hom (RingHom.id ℂ) (evaluation_2 N τ a) (bind₁ _ G) = _
    rw [eval₂Hom_bind₁]
    change eval (fun c => eval (evaluation_2 N τ a)
      (C (ex (first_component_normalized N c ⬝ᵥ second_component_normalized N c)) * X c)) G = _
    refine congrArg (fun x => eval x G) ?_
    funext c
    simp only [eval_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, theta_function_gaussian_theta_transformations_3, theta_lattice_translation_identity h,
      ← mul_assoc, ← complex_exp_add_complex_exponential_fundamentals]
    congr 2
    ring
  obtain ⟨a0, rfl⟩ := omega_surjective h z
  set H : MvPolynomial (Fin 1 × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) ℂ := rename (fun c : derivation_rank_kernel_structure g N => ((0 : Fin 1), c)) G'
    with h_height_def
  have hw : H.IsWeightedHomogeneous (fun v : Fin 1 × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N => (Pi.single v.1 1 : Fin 1 → ℕ)) fun _ => k := by
    intro d hd
    have hH : H.IsHomogeneous k := hG'.rename_isHomogeneous
    have := hH hd
    funext j
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
    rw [← this, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Subsingleton.elim v.1 j, Pi.single_eq_same, smul_eq_mul, mul_one]
  obtain ⟨l, hl⟩ := weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3 g N (N * k.factorial) k 1 τ {H} h (even_iff_two_dvd.2 hN2)
    (Nat.mul_pos hN (Nat.factorial_pos k)).ne' dvd_rfl
    (by rw [Finset.sum_singleton]; exact (totalDegree_rename_le _ _).trans hG'.totalDegree_le)
    (by
      intro H' h_apply_14
      rw [Finset.mem_singleton] at h_apply_14
      subst h_apply_14
      refine ⟨⟨fun _ => k, hw⟩, fun _ => a0, ?_⟩
      rw [h_height_def, eval_rename]
      change eval (evaluation_2 N τ a0) G' ≠ 0
      rw [ev]
      exact mul_ne_zero (pow_ne_zero _ (complex_exp_ne_zero_complex_exponential_fundamentals _)) hz)
  have h_last_bound_2 := hl H (Finset.mem_singleton_self _)
  rw [h_height_def, eval_rename] at h_last_bound_2
  change eval (evaluation_2 N τ (main_result_degree_four (N * k.factorial) (l 0))) G' ≠ 0 at h_last_bound_2
  rw [ev, linear_map_of_lattice_point, h_homogeneous_in_set, mul_zero] at h_last_bound_2
  exact h_last_bound_2 rfl

end bounded_height_framework_2.gaussian_theta_transformations.theta_function_gaussian_sum_identities

