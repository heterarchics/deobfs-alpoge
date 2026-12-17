import Proofs.star_matrix_relations

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.S
open Matrix Complex Filter Topology MvPolynomial
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (E symplectic_family_condition E_relates_diag_y0_diag_y p_adic_lift_bound gamma_decomposition_galois_analytic_approximation group_action_preserves_subset zero_mem_V)
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) {x y : vec_2 D.n ℝ} {f : function_fin_to_complex D} {k m r : ℕ} {S : Set (vec_2 D.n ℝ)} {s : ℂ}

theorem bounded_degree_poly_eval_conclusion (ch : N.arc_relation_property) (property_N : N.structural_axioms) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (it : analytic_function_axioms) (minimal_bound_implies_main : structure_full_axioms) (witt_trunc_lift : uniform_growth_bound) (rk : jet_polynomial_factorization) : is_bounded_degree_poly_eval := by
  intro D K k r θ bs y hy j
  obtain ⟨⟨𝒢, -, g1, g2⟩, s2⟩ := witt_trunc_lift D K k r θ bs
  obtain ⟨⟨m, G⟩, eta2_over_eta3_cubed, d⟩ := g2 y hy
  obtain ⟨ho, Q, hQ⟩ := unique_solution_bound K ch property_N it minimal_bound_implies_main witt_trunc_lift bs (g1 _ eta2_over_eta3_cubed)
  obtain ⟨R, hR⟩ := zmod_char_group_homomorphism K minimal_bound_implies_main Q k m
  have c := hR (.id ℂ) 1 θ G _ 1 det_one D_DX ho (fun q h => ⟨_, hQ q h⟩) 1 one_ne_zero y hy d
  simp only [pair_action_identity] at c
  have hU : ∀ j, hypothesis_structure_nonzero_weights K.V (1, K.cd y) (and_for_large_k K k m θ G 1) (and_for_large_k K k m θ G 1 j) := fun j => ⟨(c j).1, fun z => ⟨_, (c j).2 z⟩⟩
  have fiber_norm_scaling := nonzero_cd_image_in_nhds K D_DX hy one_ne_zero
  have mt : ∀ i, K.hat k (θ · i) ∈ monotone_predicate_le (1, K.cd y) (and_for_large_k K k m θ G 1) := fun i => monotone_predicate_le.projection_2 (U := and_for_large_k K k m θ G 1) (.inl i)
  have coefficient_true_branch : ∀ s, ∀ x ∈ D.X, (fun i => K.hat k (θ · i) (s, K.cd x)) = s ^ k • θ x := fun s x h => funext fun i => hat_eval_at_cd K (f := (θ · i)) h
  refine ⟨fun f hf => ?_, fun G' h' a b => lie_ideal_is_full hU ?_⟩
  · obtain ⟨j₁, f₁, 𝒪, P, P', _, a1, a2, -, a3, -, -, a_le_t_minus_invR_times_J_with_Q⟩ := (rk D K k r θ bs).2 Unit (fun _ => j) (fun _ => f) (fun _ => hf) y hy
    have e : ∀ q ∈ differential_matrix_data K D.X, (P.map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) = 0 ∧
        K.hat (k * j) f q * (P.derivative.map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) =
          ((P' ()).map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) := by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      rw [coefficient_true_branch s x hx, hat_eval_at_cd K hx, hat_eval_at_cd K hx, pow_mul, pow_mul]
      refine ⟨?_, ((a_le_t_minus_invR_times_J_with_Q _ x hx).2 ()).2⟩
      rw [(a_le_t_minus_invR_times_J_with_Q _ x hx).1, Polynomial.eval_prod]
      refine Finset.prod_eq_zero a2 ?_
      rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one, show integer_cast_bound_at_level D 1 = 1 from L.gl_int_to_matrix_R_one, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn hx]
      simp
    obtain ⟨U, u1, double_submodule_via_product⟩ := factorization_exponent_stability_result hU mt (hat_analytic_at_cd K hy ((it D _).1.1 a1.1.1 y hy)) P (P' ()) (Eventually.mono fiber_norm_scaling e) (invariant_submodule_trivial a3 (by
      simpa only [coefficient_true_branch 1 y hy, one_pow, one_mul] using (a_le_t_minus_invR_times_J_with_Q 1 y hy).1) (e _ (mem_of_mem_nhds fiber_norm_scaling)).1)
    exact lie_ideal_is_full u1 double_submodule_via_product
  choose P p1 p2 using fun l => ((((s2 m G (g1 _ eta2_over_eta3_cubed)).2.2 a).2 l b).2.2 j G' h' :)
  refine monotone_predicate_le.congr (mul_mem (monotone_predicate_le.projection_2 (.inr (.inr ()))) (map_finset_sum_matrix (fun l => monotone_predicate_le.projection_2 (.inr (.inl (a, l)))) fun l => eval_mvpolynomial_in_subalgebra mt (P l))) ?_
  have analytic : AnalyticAt ℂ (fun q => (of fun i j => K.hat (k * m) (G · i j) q).det) (1, K.cd y) :=
    (det_adjugate_in_subalgebra (𝓡 := analytic_at_subalgebra_analytic_approximation_and_hat_transform _) (F := fun q => of fun i j => K.hat (k * m) (G · i j) q) fun i j => hat_analytic_at_cd K hy ((ho y hy).2 i j)).1
  filter_upwards [fiber_norm_scaling, analytic.continuousAt.eventually_ne (by rwa [hat_matrix_eval_at_cd K hy, one_pow, one_smul])]
  rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩ n
  simp only [Pi.mul_apply, height_bind_le, Sum.elim_inr, Sum.elim_inl, hat_matrix_eval_at_cd K hx, coefficient_true_branch s x hx, P_holds_for_algebra_map (p1 _), ← p2 _ x hx] at n ⊢
  simp only [hat_eval_at_cd K hx]
  exact scaled_matrix_entry_expansion n _ a b

end almost_complex_lattice_automorphic.galois_descent_framework.S
