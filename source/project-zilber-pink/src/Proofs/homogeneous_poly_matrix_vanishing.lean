import Proofs.gaussian_sum_theta

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_sum_identities

open Complex Matrix ring_automorphism_lifting.K matrix_quadratic_forms MvPolynomial

theorem homogeneous_poly_vanishing_via_matrix (g N k : ℕ) (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (shift_pair g N) ℂ) (hτ : symmetric_positive_definite_imag τ) (hG : G.IsHomogeneous k)
    (h_homogeneous_in_set : ∀ p q, eval (theta_function_gaussian_theta_transformations_3 N τ (combined_index_map τ (N * k.factorial) p q)) G = 0) (z : Fin g → ℂ) :
    eval (theta_function_gaussian_theta_transformations_3 N τ z) G = 0 := by
  have h : pure_shimura_bounds_composite_structure τ := hτ
  by_contra hz
  set G' : MvPolynomial (shift_pair g N) ℂ :=
    bind₁ (fun c => C (ex (first_component_normalized N c ⬝ᵥ second_component_normalized N c)) * X c) G with bind_result
  have hG' : G'.IsHomogeneous k := by
    simpa using hG.aeval (fun c => C (ex (first_component_normalized N c ⬝ᵥ second_component_normalized N c)) * X c)
      (fun c => (isHomogeneous_X ℂ c).C_mul _)
  have ev : ∀ a : V (Fin g), eval (pointwise_algebraic_independence_and_height_bound N τ a) G' =
      ex (cast_to_complex a.1 ⬝ᵥ affine_transform τ a) ^ k * eval (theta_function_gaussian_theta_transformations_3 N τ (affine_transform τ a)) G := by
    intro a
    rw [← homogeneous_eval_scaling_group_action_height_bounds hG, bind_result]
    change eval₂Hom (RingHom.id ℂ) (pointwise_algebraic_independence_and_height_bound N τ a) (bind₁ _ G) = _
    rw [eval₂Hom_bind₁]
    change eval (fun c => eval (pointwise_algebraic_independence_and_height_bound N τ a)
      (C (ex (first_component_normalized N c ⬝ᵥ second_component_normalized N c)) * X c)) G = _
    refine congrArg (fun x => eval x G) ?_
    funext c
    simp only [eval_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, theta_function_gaussian_theta_transformations_3, elim_tag_construction_formula h,
      ← mul_assoc, ← complex_exp_add_complex_exponential_fundamentals]
    congr 2
    ring
  obtain ⟨a0, rfl⟩ := linear_map_surjective h z
  set H : MvPolynomial (Fin 1 × separating_model_data (Fin g) N) ℂ := rename (fun c : shift_pair g N => ((0 : Fin 1), c)) G'
    with h_height_def
  have hw : H.IsWeightedHomogeneous (fun v : Fin 1 × separating_model_data (Fin g) N => (Pi.single v.1 1 : Fin 1 → ℕ)) fun _ => k := by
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
      intro H' h_apply_11
      rw [Finset.mem_singleton] at h_apply_11
      subst h_apply_11
      refine ⟨⟨fun _ => k, hw⟩, fun _ => a0, ?_⟩
      rw [h_height_def, eval_rename]
      change eval (pointwise_algebraic_independence_and_height_bound N τ a0) G' ≠ 0
      rw [ev]
      exact mul_ne_zero (pow_ne_zero _ (complex_exp_ne_zero_complex_exponential_fundamentals _)) hz)
  have h_last_bound_4 := hl H (Finset.mem_singleton_self _)
  rw [h_height_def, eval_rename] at h_last_bound_4
  change eval (pointwise_algebraic_independence_and_height_bound N τ (local_contribution_at_prime (N * k.factorial) (l 0))) G' ≠ 0 at h_last_bound_4
  rw [ev, linear_map_of_lattice_point, h_homogeneous_in_set, mul_zero] at h_last_bound_4
  exact h_last_bound_4 rfl

end bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_sum_identities

